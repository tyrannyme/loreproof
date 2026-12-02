//! The canon store on disk (system spec 2): the append-only log with its hash chain and verdicts, pending
//! contributions, and `state.json`, a cache that `replay` rebuilds from the log alone.
use crate::authority::{Class, Reason};
use crate::canon::{Canon, Cont, Status, TellingVerdict};
use crate::contrib::{self, Contribution, Section, Stance};
use crate::pipeline::{self, Approval, ArtifactRec, Decision, Derived, Input, Outcome, Verdict, World};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime};

pub fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

const ZERO: &str = "0000000000000000000000000000000000000000000000000000000000000000";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContState {
    pub name: String,
    pub parent: Option<String>,
    pub created_by: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retired_by: Option<u32>,
    /// For a merged continuity, the continuities it merges (spec 4.4).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub merges: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryState {
    pub entry: u32,
    pub title: String,
    pub author: String,
    pub status: Status,
    /// When its content was decided (spec 12); empty when not recorded.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub date: String,
}

/// Today's date, `YYYY-MM-DD` in UTC: the default date of what a contribution decides (spec 12).
pub fn today() -> String {
    let days = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_secs() / 86_400) as i64;
    // Civil date from days since 1970-01-01 (proleptic Gregorian).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}")
}

/// The texts of a contribution's artifacts (path, text) from their bytes.
pub fn texts_of(artifacts: &[(ArtifactRec, Vec<u8>)]) -> Vec<(String, String)> {
    artifacts.iter().map(|(a, b)| (a.path.clone(), String::from_utf8_lossy(b).into_owned())).collect()
}

/// `state.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateFile {
    pub head: u32,
    pub chain_sha256: String,
    pub rules_sha256: String,
    pub kernel: String,
    /// The gate version that wrote this state; empty for states written before versions were recorded.
    #[serde(default)]
    pub gate: String,
    pub continuities: Vec<ContState>,
    pub entries: Vec<EntryState>,
    /// Stored witnesses: evidence that a completion exists, not canon.
    pub witness: BTreeMap<String, BTreeMap<String, String>>,
    #[serde(flatten)]
    pub derived: Derived,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingMeta {
    pub id: String,
    pub author: String,
    pub title: String,
    pub submitted_at_head: u32,
    pub class: Class,
    pub class_reasons: Vec<Reason>,
    pub approvals: Vec<Approval>,
    /// `open`, `accepted` or `rejected`.
    pub state: String,
    #[serde(default)]
    pub notes: Vec<String>,
    #[serde(default)]
    pub entry: Option<u32>,
}

pub struct Store {
    pub dir: PathBuf,
}

pub fn empty_world() -> World {
    let mut canon = Canon::default();
    canon.conts.push(Cont { name: "trunk".into(), parent: None, owner: 0, retired: None, merges: vec![] });
    World { canon, derived: Derived::default() }
}

fn json<T: Serialize>(v: &T) -> String {
    serde_json::to_string_pretty(v).expect("serializable") + "\n"
}

fn io<E: std::fmt::Display>(p: &Path) -> impl Fn(E) -> String + '_ {
    move |e| format!("{}: {e}", p.display())
}

/// A temporary name in the same directory as `p`, unique to this process.
fn tmp_of(p: &Path) -> PathBuf {
    let name = p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    p.with_file_name(format!(".tmp-{name}-{}", std::process::id()))
}

/// Writes a file atomically: a temporary file in the same directory, synced, then renamed over the target. A reader
/// sees the old content or the new, never part of it.
pub fn write_atomic(p: &Path, bytes: &[u8]) -> Result<(), String> {
    let t = tmp_of(p);
    let mut f = fs::File::create(&t).map_err(io(&t))?;
    f.write_all(bytes).and_then(|_| f.sync_all()).map_err(io(&t))?;
    fs::rename(&t, p).map_err(io(p))
}

/// Builds a directory under a temporary name with `fill`, then renames it into place, so that it appears whole.
fn create_dir_atomic(d: &Path, fill: impl FnOnce(&Path) -> Result<(), String>) -> Result<(), String> {
    if d.exists() {
        return Err(format!("{} already exists", d.display()));
    }
    let t = tmp_of(d);
    let _ = fs::remove_dir_all(&t);
    fs::create_dir_all(&t).map_err(io(&t))?;
    fill(&t)?;
    fs::rename(&t, d).map_err(io(d))
}

fn write_artifacts(d: &Path, artifacts: &[(ArtifactRec, Vec<u8>)]) -> Result<(), String> {
    for (a, b) in artifacts {
        let p = d.join("artifacts").join(&a.path);
        fs::create_dir_all(p.parent().unwrap_or(d)).map_err(io(&p))?;
        fs::write(&p, b).map_err(io(&p))?;
    }
    Ok(())
}

/// The exclusive lock on a world (spec 15: one writer). It is an operating-system lock on `WORLD/.lock`, released
/// when the holder ends however it ends, so a killed process never leaves a lock behind; the file itself stays and
/// records the last holder for messages.
pub struct WorldLock {
    _file: fs::File,
    /// Set when `state.json` was written by another gate version and has been rebuilt from the log.
    pub rebuilt: Option<String>,
}

/// The artifacts a contribution names, read from `artifacts/` next to the contribution file.
pub fn read_artifacts(c: &Contribution, file: &Path) -> Result<Vec<(ArtifactRec, Vec<u8>)>, String> {
    let base = file.parent().unwrap_or(Path::new(".")).join("artifacts");
    let mut out = vec![];
    for s in &c.sections {
        if let Section::Artifact { path, stance, line } = s {
            let p = base.join(path);
            let bytes = fs::read(&p).map_err(|e| format!("line {line}: artifact {}: {e}", p.display()))?;
            let stance = match stance {
                Stance::Narration => "narration".to_string(),
                Stance::InWorld(s) => format!("in-world {s}"),
            };
            out.push((ArtifactRec { path: path.clone(), stance, sha256: sha256_hex(&bytes) }, bytes));
        }
    }
    Ok(out)
}

impl Store {
    pub fn new(dir: &Path) -> Store {
        Store { dir: dir.to_path_buf() }
    }
    fn entry_dir(&self, n: u32) -> PathBuf {
        self.dir.join("log").join(format!("{n:06}"))
    }
    pub fn exists(&self) -> bool {
        self.dir.join("log").is_dir()
    }
    /// Entry numbers present in the log, which must be 1..=N without gaps.
    pub fn entries(&self) -> Result<Vec<u32>, String> {
        let p = self.dir.join("log");
        let mut ns: Vec<u32> = fs::read_dir(&p).map_err(io(&p))?.filter_map(|e| e.ok()?.file_name().to_str()?.parse().ok()).collect();
        ns.sort();
        if ns.iter().enumerate().any(|(i, &n)| n != i as u32 + 1) {
            return Err("the log has a gap in its entry numbers".into());
        }
        Ok(ns)
    }
    pub fn read_entry(&self, n: u32) -> Result<(Vec<u8>, Verdict), String> {
        let d = self.entry_dir(n);
        let bytes = fs::read(d.join("contribution.lore")).map_err(io(&d))?;
        let vp = d.join("verdict.json");
        let v: Verdict = serde_json::from_slice(&fs::read(&vp).map_err(io(&vp))?).map_err(io(&vp))?;
        Ok((bytes, v))
    }
    /// Takes the world's exclusive lock, waiting a bounded time, and completes anything an interrupted writer left:
    /// temporary files are removed, and a log entry that `state.json` does not yet reflect is folded in by replay.
    pub fn lock(&self) -> Result<WorldLock, String> {
        let p = self.dir.join(".lock");
        let mut f = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&p).map_err(io(&p))?;
        let wait = Duration::from_secs(crate::just::settings::lock_wait());
        let deadline = Instant::now() + wait;
        loop {
            match f.try_lock() {
                Ok(()) => break,
                Err(fs::TryLockError::WouldBlock) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(20)),
                Err(fs::TryLockError::WouldBlock) => {
                    let holder = fs::read_to_string(&p).unwrap_or_default();
                    return Err(format!(
                        "the world is locked by another command ({}) and was not released within {} s (--lock-wait SECONDS waits longer)",
                        holder.trim(),
                        wait.as_secs()
                    ));
                }
                Err(fs::TryLockError::Error(e)) => return Err(io(&p)(e)),
            }
        }
        let since = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |d| d.as_secs());
        f.set_len(0)
            .and_then(|_| f.rewind())
            .and_then(|_| writeln!(f, "pid {} since unix time {since}", std::process::id()))
            .map_err(io(&p))?;
        for d in [self.dir.join("log"), self.pending_dir()] {
            for e in fs::read_dir(&d).into_iter().flatten().flatten().filter(|e| e.file_name().to_string_lossy().starts_with(".tmp-")) {
                let _ = fs::remove_dir_all(e.path()).or_else(|_| fs::remove_file(e.path()));
            }
        }
        let mut rebuilt = None;
        if self.dir.join("state.json").exists() {
            let st = self.read_state()?;
            // A state written by another gate version is that version's cache of derived results: a change built on
            // it would record verdicts that replay cannot reproduce, so it is rebuilt from the log first.
            let other = st.gate != pipeline::GATE;
            if other || self.entries()?.len() as u32 > st.head {
                let (fresh, _) = self.replay(None).map_err(|e| format!("rebuilding state.json from the log failed: {e}"))?;
                write_atomic(&self.dir.join("state.json"), state_json(&fresh).as_bytes())?;
                if other {
                    let was = if st.gate.is_empty() { "an earlier gate (no version recorded)".to_string() } else { st.gate.clone() };
                    rebuilt =
                        Some(format!("state.json was written by {was}; rebuilt from the log by {} before this command", pipeline::GATE));
                }
            }
        }
        Ok(WorldLock { _file: f, rebuilt })
    }

    pub fn read_state(&self) -> Result<StateFile, String> {
        let p = self.dir.join("state.json");
        serde_json::from_slice(&fs::read(&p).map_err(io(&p))?).map_err(io(&p))
    }

    /// Loads the world: the log's structure, with statuses, witnesses and derived results from `state.json`, and that
    /// state. Only the entries `state.json` covers are read: a later one is still being written. Verdicts are not read:
    /// the state records each entry's author.
    pub fn load(&self) -> Result<(World, StateFile), String> {
        let st = self.read_state()?;
        let mut w = empty_world();
        for n in self.entries()?.into_iter().filter(|&n| n <= st.head) {
            let d = self.entry_dir(n);
            let bytes = fs::read(d.join("contribution.lore")).map_err(io(&d))?;
            let c = contrib::parse("contribution.lore", &bytes).map_err(|e| format!("entry {n}: {e}"))?;
            let author = st
                .entries
                .get(n as usize - 1)
                .filter(|e| e.entry == n)
                .map(|e| e.author.clone())
                .ok_or("state.json does not match the log: run loreproof replay")?;
            w.canon.apply(n, &author, &c).map_err(|p| format!("entry {n}: {}", p[0].message))?;
        }
        if w.canon.head() != st.head {
            return Err("state.json does not match the log: run loreproof replay".into());
        }
        for e in &st.entries {
            w.canon.entries[e.entry as usize - 1].status = e.status;
            w.canon.entries[e.entry as usize - 1].date.clone_from(&e.date);
        }
        w.canon.witness = st.witness.clone();
        w.derived = st.derived.clone();
        w.canon.verdicts = self.telling_verdicts(st.head)?;
        if !w.canon.tellings.is_empty() {
            self.load_texts(&mut w)?;
        }
        Ok((w, st))
    }

    /// Loads the texts of every logged entry's artifacts into the canon, for the telling rules (spec 11.1).
    pub fn load_texts(&self, w: &mut World) -> Result<(), String> {
        for e in &w.canon.entries {
            let mut texts = vec![];
            for s in &e.contrib.sections {
                if let Section::Artifact { path, .. } = s {
                    let p = self.entry_dir(e.n).join("artifacts").join(path);
                    texts.push((path.clone(), String::from_utf8_lossy(&fs::read(&p).map_err(io(&p))?).into_owned()));
                }
            }
            if !texts.is_empty() {
                w.canon.texts.insert(e.n, texts);
            }
        }
        Ok(())
    }

    /// Every reviewer's verdict on a telling rule recorded for entries up to `upto`, in the order recorded.
    pub fn telling_verdicts(&self, upto: u32) -> Result<Vec<TellingVerdict>, String> {
        let mut out = vec![];
        for n in self.entries()?.into_iter().filter(|&n| n <= upto) {
            let d = self.entry_dir(n).join("attestations");
            let Ok(rd) = fs::read_dir(&d) else { continue };
            let mut files: Vec<PathBuf> = rd.flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "json")).collect();
            files.sort();
            for f in files {
                let v: serde_json::Value = serde_json::from_slice(&fs::read(&f).map_err(io(&f))?).map_err(io(&f))?;
                let Some(ts) = v.get("telling").and_then(|t| t.as_array()) else { continue };
                for t in ts {
                    let field = |k: &str| t.get(k).and_then(|x| x.as_str()).unwrap_or_default().to_string();
                    out.push(TellingVerdict {
                        entry: n,
                        artifact: v.get("artifact").and_then(|x| x.as_str()).unwrap_or_default().to_string(),
                        rule: field("rule"),
                        verdict: field("verdict"),
                        quote: field("quote"),
                        reviewer: v.get("reviewer").and_then(|x| x.as_str()).unwrap_or_default().to_string(),
                    });
                }
            }
        }
        Ok(out)
    }

    pub fn state_file(world: &World, chain: &str) -> StateFile {
        let c = &world.canon;
        StateFile {
            head: c.head(),
            chain_sha256: chain.to_string(),
            rules_sha256: sha256_hex(c.rules_text().as_bytes()),
            kernel: pipeline::kernel_version(),
            gate: pipeline::GATE.to_string(),
            continuities: c
                .conts
                .iter()
                .map(|x| ContState {
                    name: x.name.clone(),
                    parent: x.parent.clone(),
                    created_by: x.owner,
                    retired_by: x.retired,
                    merges: x.merges.clone(),
                })
                .collect(),
            entries: c
                .entries
                .iter()
                .map(|e| EntryState {
                    entry: e.n,
                    title: e.contrib.title.clone(),
                    author: e.author.clone(),
                    status: e.status,
                    date: e.date.clone(),
                })
                .collect(),
            witness: c.witness.clone(),
            derived: world.derived.clone(),
        }
    }

    fn chain(&self) -> Result<String, String> {
        if self.dir.join("state.json").exists() {
            Ok(self.read_state()?.chain_sha256)
        } else {
            Ok(ZERO.into())
        }
    }

    /// Appends an accepted outcome as the next log entry and rewrites `state.json`.
    pub fn append(&self, out: &mut Outcome, bytes: &[u8], artifacts: &[(ArtifactRec, Vec<u8>)]) -> Result<Verdict, String> {
        let prev = self.chain()?;
        let mut v = out.verdict.clone().ok_or("nothing to append")?;
        seal(&mut v, &prev, bytes);
        fs::create_dir_all(self.dir.join("log")).map_err(io(&self.dir))?;
        create_dir_atomic(&self.entry_dir(v.entry), |d| {
            write_artifacts(d, artifacts)?;
            fs::write(d.join("contribution.lore"), bytes).map_err(io(d))?;
            write_atomic(&d.join("verdict.json"), json(&v).as_bytes())
        })?;
        let world = out.world.as_ref().ok_or("nothing to append")?;
        write_atomic(&self.dir.join("state.json"), json(&Self::state_file(world, &v.chain_sha256)).as_bytes())?;
        out.verdict = Some(v.clone());
        Ok(v)
    }

    pub fn pending_dir(&self) -> PathBuf {
        self.dir.join("pending")
    }

    /// Parks a valid contribution that needs approval; returns its id.
    pub fn park(
        &self,
        out: &Outcome,
        author: &str,
        title: &str,
        bytes: &[u8],
        artifacts: &[(ArtifactRec, Vec<u8>)],
    ) -> Result<String, String> {
        let pd = self.pending_dir();
        fs::create_dir_all(&pd).map_err(io(&pd))?;
        let n = self.list_pending()?.len() + 1;
        let id = format!("p{n}");
        create_dir_atomic(&pd.join(&id), |d| {
            write_artifacts(d, artifacts)?;
            fs::write(d.join("contribution.lore"), bytes).map_err(io(d))
        })?;
        let meta = PendingMeta {
            id: id.clone(),
            author: author.into(),
            title: title.into(),
            submitted_at_head: out.head,
            class: out.class,
            class_reasons: out.class_reasons.clone(),
            approvals: vec![],
            state: "open".into(),
            notes: vec![],
            entry: None,
        };
        self.write_meta(&meta)?;
        Ok(id)
    }

    pub fn read_meta(&self, id: &str) -> Result<PendingMeta, String> {
        if !contrib::is_ident(id) {
            return Err(format!("{id} is not a pending id"));
        }
        let p = self.pending_dir().join(id).join("meta.json");
        serde_json::from_slice(&fs::read(&p).map_err(|_| format!("no pending contribution {id}"))?).map_err(io(&p))
    }
    pub fn write_meta(&self, m: &PendingMeta) -> Result<(), String> {
        write_atomic(&self.pending_dir().join(&m.id).join("meta.json"), json(m).as_bytes())
    }
    pub fn list_pending(&self) -> Result<Vec<PendingMeta>, String> {
        let pd = self.pending_dir();
        if !pd.exists() {
            return Ok(vec![]);
        }
        let mut ids: Vec<String> = fs::read_dir(&pd)
            .map_err(io(&pd))?
            .filter_map(|e| e.ok()?.file_name().to_str().map(str::to_string))
            .filter(|i| !i.starts_with('.'))
            .collect();
        ids.sort_by_key(|i| i.trim_start_matches('p').parse::<u32>().unwrap_or(0));
        ids.iter().map(|i| self.read_meta(i)).collect()
    }

    /// Re-establishes the whole state from the log with the kernel (spec 2): every hash, every recorded witness,
    /// every proof and every derived status, up to entry `upto` (all of them with `None`); returns the rebuilt state,
    /// a line per entry, and the entries the current rules would class or decide differently. An entry accepted by
    /// this gate version must reproduce its verdict exactly; one accepted by another version must be re-established
    /// (chain, consistency under its recorded witnesses, proofs), and its differences are listed, not enforced.
    pub fn replay(&self, upto: Option<u32>) -> Result<(StateFile, Vec<String>), String> {
        self.replay_full(upto).map(|(s, l, _, _)| (s, l))
    }

    /// Replay, also returning the rebuilt world. An entry recorded by this gate version is re-established at the cost
    /// of its kernel checks (`pipeline::recheck`), and the derived statuses are recomputed once at the end; an entry
    /// recorded by another version goes through the whole pipeline, which also lists what the current rules would
    /// decide differently.
    pub fn replay_full(&self, upto: Option<u32>) -> Result<(StateFile, Vec<String>, Vec<Differs>, World), String> {
        let mut diffs: Vec<Differs> = vec![];
        let mut world = empty_world();
        world.canon.verdicts = self.telling_verdicts(upto.unwrap_or(u32::MAX))?;
        let mut prev = ZERO.to_string();
        let mut log = vec![];
        let mut derive = false;
        for n in self.entries()?.into_iter().filter(|&n| upto.is_none_or(|u| n <= u)) {
            let (bytes, recorded) = self.read_entry(n)?;
            let content = sha256_hex(&bytes);
            if recorded.content_sha256 != content {
                return Err(format!("entry {n}: the contribution's SHA-256 does not match its verdict"));
            }
            if recorded.previous_chain_sha256 != prev || recorded.chain_sha256 != chain_hash(&prev, &content) {
                return Err(format!("entry {n}: the hash chain is broken"));
            }
            let mut texts = vec![];
            for a in &recorded.artifacts {
                let p = self.entry_dir(n).join("artifacts").join(&a.path);
                let b = fs::read(&p).map_err(io(&p))?;
                if sha256_hex(&b) != a.sha256 {
                    return Err(format!("entry {n}: artifact {} does not match its recorded hash", a.path));
                }
                texts.push((a.path.clone(), String::from_utf8_lossy(&b).into_owned()));
            }
            let c = contrib::parse("contribution.lore", &bytes).map_err(|e| format!("entry {n}: {e}"))?;
            if recorded.gate == pipeline::GATE {
                let (mut w, mut v) =
                    pipeline::recheck(world, &c, &recorded).map_err(|e| format!("entry {n}: the kernel does not re-establish it: {e}"))?;
                if !texts.is_empty() {
                    w.canon.texts.insert(n, texts);
                }
                seal(&mut v, &prev, &bytes);
                if v != recorded {
                    return Err(format!("entry {n}: the recomputed verdict differs in: {}", differing(&v, &recorded)));
                }
                log.push(format!("entry {n}: hash chain ok, kernel checks ok, verdict reproduced"));
                prev = v.chain_sha256.clone();
                world = w;
                derive = true;
                continue;
            }
            let input = Input {
                contrib: &c,
                author: &recorded.author,
                approvals: &recorded.approvals,
                artifacts: recorded.artifacts.clone(),
                replay: Some(&recorded),
                date: &recorded.submitted,
                texts,
            };
            let out = pipeline::run(&world, input);
            if out.decision != Decision::Accepted {
                let mut why: Vec<String> = out.problems.iter().map(|p| p.message.clone()).collect();
                why.extend(out.violations.iter().map(|v| format!("{} in {}", v.violation, v.continuity)));
                why.extend(out.proof_failures.clone());
                why.extend(out.notes.clone());
                return Err(format!("entry {n}: the kernel does not re-establish it ({:?}): {}", out.decision, why.join("; ")));
            }
            let mut v = out.verdict.clone().expect("accepted outcomes carry a verdict");
            seal(&mut v, &prev, &bytes);
            if recorded.gate != pipeline::GATE {
                let version =
                    if recorded.gate.is_empty() { "an earlier gate (no version recorded)".to_string() } else { recorded.gate.clone() };
                if !out.replay_diff.is_empty() {
                    diffs.push((n, version.clone(), out.replay_diff.clone()));
                }
                log.push(format!("entry {n}: hash chain ok, kernel checks ok (accepted by {version})"));
                prev = v.chain_sha256.clone();
                world = out.world.expect("accepted outcomes carry a world");
                derive = false;
                continue;
            }
            if v != recorded {
                return Err(format!("entry {n}: the recomputed verdict differs in: {}", differing(&v, &recorded)));
            }
            log.push(format!("entry {n}: hash chain ok, kernel checks ok, verdict reproduced"));
            prev = v.chain_sha256.clone();
            world = out.world.expect("accepted outcomes carry a world");
            derive = false;
        }
        if derive {
            world = pipeline::derive(&world)?;
        }
        Ok((Self::state_file(&world, &prev), log, diffs, world))
    }
}

/// The fields in which two verdicts differ.
fn differing(a: &Verdict, b: &Verdict) -> String {
    let (a, b) = (serde_json::to_value(a).unwrap_or_default(), serde_json::to_value(b).unwrap_or_default());
    let fields: Vec<String> =
        a.as_object().into_iter().flatten().filter(|(k, x)| b.get(k.as_str()) != Some(x)).map(|(k, _)| k.clone()).collect();
    fields.join(", ")
}

/// An entry accepted by another gate version that the current rules would class or decide differently: its number,
/// that version, and the differences.
pub type Differs = (u32, String, Vec<String>);

pub fn chain_hash(prev: &str, content: &str) -> String {
    sha256_hex(format!("{prev}{content}").as_bytes())
}

/// Fills in a verdict's hashes.
pub fn seal(v: &mut Verdict, prev: &str, bytes: &[u8]) {
    v.content_sha256 = sha256_hex(bytes);
    v.previous_chain_sha256 = prev.to_string();
    v.chain_sha256 = chain_hash(prev, &v.content_sha256);
}

/// Serializes `state.json` as written on disk.
pub fn state_json(s: &StateFile) -> String {
    json(s)
}

/// Serializes any record as pretty JSON.
pub fn to_json<T: Serialize>(v: &T) -> String {
    json(v)
}
