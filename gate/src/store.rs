//! The canon store on disk (system spec 2): the append-only log with its hash chain over each entry's contribution,
//! artifacts and decision record; the attestation chain; pending contributions; and `state.json`, a cache that
//! `replay` rebuilds from the log alone by running every entry through the pipeline again.
use crate::authority::{self, Class, Reason};
use crate::canon::{Canon, Cont, Status, TellingVerdict};
use crate::contrib::{self, Contribution, Section, Stance};
use crate::pipeline::{self, Approval, ArtifactRec, Decision, Derived, Input, Outcome, Replay, Verdict, World};
use crate::text::{control, quoted};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime};

pub fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

/// What a command that did what it was asked says when the cache after it could not be written.
pub const AFTER: &str = "the next command that changes the world reconciles it, so do not repeat this one";

/// The largest search budget a record may hold (spec 2): a thousand times the default, so that a record cannot make a
/// replay search without end.
pub const MAX_SEARCH: u64 = 65_536;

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
    /// The pending record it was approved from, if any.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub pending: String,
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

/// An artifact's path and its text; no text when it is not UTF-8 text (a NUL is in no text, and in most UTF-16).
pub type ArtifactText = (String, Option<String>);

fn text_of(path: &str, bytes: &[u8]) -> ArtifactText {
    (path.to_string(), std::str::from_utf8(bytes).ok().filter(|t| !t.contains('\0')).map(str::to_string))
}

/// The texts of a contribution's artifacts from their bytes.
pub fn texts_of(artifacts: &[(ArtifactRec, Vec<u8>)]) -> Vec<ArtifactText> {
    artifacts.iter().map(|(a, b)| text_of(&a.path, b)).collect()
}

/// Reads the artifact `path` under `base` (an `artifacts` directory), never following a symbolic link (spec 3.4).
pub fn read_artifact(base: &Path, path: &str) -> Result<Vec<u8>, String> {
    let mut p = base.to_path_buf();
    let mut parts = path.split('/');
    let kind = loop {
        let kind = fs::symlink_metadata(&p).map_err(io(&p))?.file_type();
        if kind.is_symlink() {
            return Err(format!("{} is a symbolic link, which is not followed", p.display()));
        }
        match parts.next() {
            Some(x) => p.push(x),
            None => break kind,
        }
    };
    if !kind.is_file() {
        return Err(format!("{} is not a regular file", p.display()));
    }
    fs::read(&p).map_err(io(&p))
}

/// `state.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateFile {
    pub head: u32,
    pub chain_sha256: String,
    /// How many attestation records the statuses reflect (spec 2).
    #[serde(default)]
    pub attestations: usize,
    /// The hash of the last of them, as the decision record of an entry has it (spec 2); empty in a state written before
    /// it was recorded.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub attestations_sha256: String,
    /// The digest of everything else in this file (`digest`); empty in a state written before it was recorded.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub state_sha256: String,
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

impl StateFile {
    /// The SHA-256 of the state as JSON with sorted keys and no spaces, without `state_sha256` itself.
    fn digest(&self) -> String {
        let mut v = serde_json::to_value(self).expect("serializable");
        v.as_object_mut().map(|o| o.remove("state_sha256"));
        sha256_hex(v.to_string().as_bytes())
    }

    /// This state as that of the attestation chain with `n` records, the last with the hash `sha`.
    pub fn bound_to(mut self, n: usize, sha: &str) -> StateFile {
        (self.attestations, self.attestations_sha256) = (n, sha.to_string());
        self.state_sha256 = self.digest();
        self
    }

    /// Why this is not the state that a gate wrote for this attestation chain, if it is not (spec 2, the cache).
    fn unbound(&self, atts: &[Attestation]) -> Option<&'static str> {
        let head = if self.attestations == 0 { Some(ZERO) } else { atts.get(self.attestations - 1).map(|a| a.sha256.as_str()) };
        if self.state_sha256.is_empty() {
            Some("state.json was written before it recorded what binds it to the log")
        } else if self.state_sha256 != self.digest() {
            Some("state.json was edited (its content is not what its digest covers)")
        } else if head != Some(self.attestations_sha256.as_str()) {
            Some("state.json was not this log's (another attestation chain)")
        } else {
            None
        }
    }

    /// Whether this state is the one that replay rebuilt, the versions that wrote it apart (spec 2).
    pub fn reproduces(&self, rebuilt: &StateFile) -> bool {
        let old = self.state_sha256.is_empty();
        let mut x = self.clone();
        (x.gate, x.kernel) = (rebuilt.gate.clone(), rebuilt.kernel.clone());
        if old && x.attestations_sha256.is_empty() {
            x.attestations_sha256.clone_from(&rebuilt.attestations_sha256);
        }
        x.state_sha256.clone_from(&rebuilt.state_sha256);
        (old || self.state_sha256 == self.digest()) && x == *rebuilt
    }
}

/// A pending contribution's record (spec 7.6). `class`, `class_reasons`, `quarantine` and `stale` are the effect that
/// was last shown to a reviewer: an approval approves that effect and no other.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingMeta {
    pub id: String,
    pub author: String,
    pub title: String,
    pub submitted_at_head: u32,
    pub class: Class,
    pub class_reasons: Vec<Reason>,
    /// The entries it would quarantine and make stale, as shown.
    #[serde(default)]
    pub quarantine: Vec<u32>,
    #[serde(default)]
    pub stale: Vec<u32>,
    pub approvals: Vec<Approval>,
    /// `open`, `accepted` or `rejected`.
    pub state: String,
    #[serde(default)]
    pub notes: Vec<String>,
    #[serde(default)]
    pub entry: Option<u32>,
}

/// One record of the attestation chain (spec 2, 11.2): the previous record's hash, the attestation, and this record's
/// hash over both.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attestation {
    pub previous_sha256: String,
    pub record: Value,
    pub sha256: String,
}

fn attestation_hash(prev: &str, record: &Value) -> String {
    sha256_hex(format!("{prev}\n{record}").as_bytes())
}

/// Why a JSON record is malformed as text (spec 2): a control character, or a line break where the gate writes none, in
/// some string of it, so that nothing printed from a record can pass for a line of the gate's. The identities are left
/// to the rules for identities, which are stricter.
fn unclean(v: &Value, key: &str) -> Option<String> {
    let lines = ["certificate", "certificates", "notes", "approval note"].contains(&key);
    match v {
        Value::String(s) if !["author", "by", "reviewer"].contains(&key) => s
            .chars()
            .any(|c| control(c) || (c == '\n' && !lines))
            .then(|| format!("{} holds a control character or a line break", quoted(key))),
        Value::Array(xs) => xs.iter().find_map(|x| unclean(x, key)),
        Value::Object(o) => o.iter().find_map(|(k, x)| {
            let key = if k == "note" && o.contains_key("by") { "approval note" } else { k };
            unclean(&Value::String(k.clone()), "key").or_else(|| unclean(x, key))
        }),
        _ => None,
    }
}

/// Parses a JSON record whose text is clean, so that no error about it repeats anything else.
fn parse_record<T: serde::de::DeserializeOwned>(v: Value) -> Result<T, String> {
    unclean(&v, "").map_or(Ok(()), Err)?;
    serde_json::from_value(v).map_err(|e| e.to_string())
}

/// Whether a recorded version is short plain ASCII (spec 2), or empty, as before versions were recorded.
fn is_version(s: &str) -> bool {
    s.len() <= 64 && s.chars().all(|c| c.is_ascii_alphanumeric() || " ._+-()".contains(c))
}

/// What is malformed about the versions and the date of a record, if anything is.
fn bad_labels(gate: &str, kernel: &str, date: &str) -> Option<String> {
    if !is_version(gate) || !is_version(kernel) {
        Some("its gate or kernel version is not short plain ASCII".into())
    } else if !date.is_empty() && !contrib::is_date(date) {
        Some(format!("{} is not a date", quoted(date)))
    } else {
        None
    }
}

/// What is malformed about a state, if anything is: its hashes are printed, and its identities, versions and dates.
fn bad_state(st: &StateFile) -> Option<String> {
    let hex = |s: &str| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit());
    if !hex(&st.chain_sha256) {
        return Some("its chain hash is not a SHA-256".into());
    }
    bad_labels(&st.gate, &st.kernel, "").or_else(|| {
        st.entries.iter().find_map(|e| {
            let who = (!authority::is_identity(&e.author, false)).then(|| format!("{} is not an identity", quoted(&e.author)));
            who.or_else(|| bad_labels("", "", &e.date))
        })
    })
}

/// What is malformed about an attestation record besides its identity, if anything is.
fn bad_attestation(r: &Value) -> Option<String> {
    let words = ["upheld", "broken", "not applicable"];
    let judged = r
        .get("telling")
        .and_then(|t| t.as_array())
        .into_iter()
        .flatten()
        .all(|t| t["verdict"].as_str().is_some_and(|v| words.contains(&v)));
    unclean(r, "").or_else(|| match r.get("entry").and_then(Value::as_u64) {
        Some(n) if (1..=u64::from(u32::MAX)).contains(&n) && judged => None,
        Some(_) if !judged => Some("its verdict on a telling rule is not upheld, broken or not applicable".into()),
        _ => Some("it names no entry".into()),
    })
}

/// Why `attest` would not have recorded this for the entry it names, if it would not (spec 11.2): its reviewer, or an
/// artifact that the entry does not have.
fn attestation_problem(r: &Value, canon: &Canon) -> Result<Option<(u32, String)>, String> {
    let n = r.get("entry").and_then(Value::as_u64).and_then(|n| u32::try_from(n).ok()).unwrap_or(0);
    if n == 0 || n > canon.head() {
        return Err(format!("an attestation is of entry {n}, which does not exist"));
    }
    let text = |k: &str| r.get(k).and_then(Value::as_str).unwrap_or_default();
    let has = canon.entry(n).contrib.sections.iter().any(|s| matches!(s, Section::Artifact { path, .. } if path == text("artifact")));
    let why = authority::reviewer_problem(text("reviewer"), &canon.entry(n).author)
        .or_else(|| (!has).then(|| format!("it has no artifact {}, which an attestation names", quoted(text("artifact")))));
    Ok(why.map(|w| (n, w)))
}

/// What in an entry's record is not as the command line would have recorded it (spec 7.1): its author, or an approver.
fn identity_problems(v: &Verdict) -> Vec<String> {
    let author = (!authority::is_identity(&v.author, false))
        .then(|| format!("the recorded author {} is not an identity (spec 7.1)", quoted(&v.author)));
    author.into_iter().chain(v.approvals.iter().filter_map(|a| authority::approver_problem(&a.by, &v.author))).collect()
}

/// Refuses a pending record whose author is not its contribution's: what would be recorded is refused by replay.
pub fn same_author(m: &PendingMeta, c: &Contribution) -> Result<(), String> {
    if m.author == c.author {
        return Ok(());
    }
    Err(format!("pending {}: its record names the author {}, its contribution {}", m.id, quoted(&m.author), quoted(&c.author)))
}

/// Why a world was not replayed: what its log says and what it gives differ (`differs`), or it cannot be read or used.
#[derive(Debug)]
pub struct Failed {
    pub msg: String,
    pub differs: bool,
}

impl From<String> for Failed {
    fn from(msg: String) -> Failed {
        Failed { msg, differs: false }
    }
}

impl From<Failed> for String {
    fn from(e: Failed) -> String {
        e.msg
    }
}

fn differs<T>(msg: String) -> Result<T, Failed> {
    Err(Failed { msg, differs: true })
}

/// The reviewers' verdicts on telling rules in attestation records, in order (spec 11.2).
pub fn tellings_of(records: &[Value]) -> Vec<TellingVerdict> {
    let mut out = vec![];
    for v in records {
        let s = |x: &Value, k: &str| x.get(k).and_then(|y| y.as_str()).unwrap_or_default().to_string();
        let entry = v.get("entry").and_then(|x| x.as_u64()).unwrap_or(0) as u32;
        for t in v.get("telling").and_then(|t| t.as_array()).into_iter().flatten() {
            out.push(TellingVerdict {
                entry,
                artifact: s(v, "artifact"),
                rule: s(t, "rule"),
                verdict: s(t, "verdict"),
                quote: s(t, "quote"),
                reviewer: s(v, "reviewer"),
            });
        }
    }
    out
}

/// How the message of a lock that was not released in time begins (its exit status is its own, spec 14).
pub const LOCKED: &str = "the world is locked by another command";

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
    move |e| format!("{}: {e}", shown(p))
}

/// A path as messages show it: a name in a received world may hold anything.
fn shown(p: &Path) -> String {
    let s = p.display().to_string();
    if s.chars().any(|c| c.is_control() || control(c)) {
        quoted(&s)
    } else {
        s
    }
}

/// A temporary name in the same directory as `p`, unique to this process.
fn tmp_of(p: &Path) -> PathBuf {
    let name = p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    p.with_file_name(format!(".tmp-{name}-{}", std::process::id()))
}

/// Whether a name in a world directory is a temporary name of `tmp_of` for something the gate writes there.
fn is_tmp(name: &str, of: impl Fn(&str) -> bool) -> bool {
    let parts = name.strip_prefix(".tmp-").and_then(|x| x.rsplit_once('-'));
    parts.is_some_and(|(x, pid)| of(x) && !pid.is_empty() && pid.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether a name is a pending id, as `park` gives them: `p` and a number without leading zeros.
fn is_pending_id(s: &str) -> bool {
    s.strip_prefix('p').is_some_and(|n| !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit()) && n.parse::<u32>().is_ok())
}

/// Writes a file and syncs it.
fn write_synced(p: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut f = fs::File::create(p).map_err(io(p))?;
    f.write_all(bytes).and_then(|_| f.sync_all()).map_err(io(p))
}

/// Syncs a directory, so that the names in it are durable (nothing to do on Windows, which does not open directories as
/// files).
fn sync_dir(d: &Path) -> Result<(), String> {
    if cfg!(unix) {
        fs::File::open(d).and_then(|f| f.sync_all()).map_err(io(d))?;
    }
    Ok(())
}

/// Syncs a directory and every directory in it.
fn sync_dirs(d: &Path) -> Result<(), String> {
    for e in fs::read_dir(d).map_err(io(d))? {
        let e = e.map_err(io(d))?;
        if e.file_type().map_err(io(d))?.is_dir() {
            sync_dirs(&e.path())?;
        }
    }
    sync_dir(d)
}

/// Writes a file atomically: a temporary file in the same directory, synced, then renamed over the target. A reader
/// sees the old content or the new, never part of it. An error means that the target has not changed: after the rename
/// there is none to report (the directory is synced as far as the platform does it).
pub fn write_atomic(p: &Path, bytes: &[u8]) -> Result<(), String> {
    let t = tmp_of(p);
    write_synced(&t, bytes)?;
    fs::rename(&t, p).map_err(io(p))?;
    let _ = sync_dir(p.parent().unwrap_or(p));
    Ok(())
}

/// Builds a directory under a temporary name with `fill`, syncs it, then renames it into place, so that it appears
/// whole. An error means that it has not appeared, as for `write_atomic`.
fn create_dir_atomic(d: &Path, fill: impl FnOnce(&Path) -> Result<(), String>) -> Result<(), String> {
    if d.exists() {
        return Err(format!("{} already exists", d.display()));
    }
    let t = tmp_of(d);
    let _ = fs::remove_dir_all(&t);
    fs::create_dir_all(&t).map_err(io(&t))?;
    fill(&t)?;
    sync_dirs(&t)?;
    fs::rename(&t, d).map_err(io(d))?;
    let _ = sync_dir(d.parent().unwrap_or(d));
    Ok(())
}

fn write_artifacts(d: &Path, artifacts: &[(ArtifactRec, Vec<u8>)]) -> Result<(), String> {
    for (a, b) in artifacts {
        let p = d.join("artifacts").join(&a.path);
        fs::create_dir_all(p.parent().unwrap_or(d)).map_err(io(&p))?;
        // A new file in the directory being built: an existing one, or a link, is never written through.
        let mut f = fs::File::create_new(&p).map_err(io(&p))?;
        f.write_all(b).and_then(|_| f.sync_all()).map_err(io(&p))?;
    }
    Ok(())
}

/// Refuses a world directory that holds, at its top level or anywhere under `log/` and `pending/`, anything but regular
/// files and directories: a symbolic link, which could name a file or directory outside the world, or a pipe, socket or
/// device, which could block whoever opens it. Nothing is opened to find out.
fn refuse_special(dir: &Path, top: bool) -> Result<(), String> {
    let entries = match fs::read_dir(dir) {
        Ok(x) => x,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(io(dir)(e)),
    };
    for e in entries {
        let e = e.map_err(io(dir))?;
        let (p, t) = (e.path(), e.file_type().map_err(io(dir))?);
        if t.is_symlink() {
            return Err(format!("{} is a symbolic link: the gate follows none in a world directory, so this world is refused", shown(&p)));
        }
        if !t.is_dir() && !t.is_file() {
            return Err(format!("{} is not a regular file, so this world is refused", shown(&p)));
        }
        if t.is_dir() && (!top || e.file_name() == "log" || e.file_name() == "pending") {
            refuse_special(&p, false)?;
        }
    }
    Ok(())
}

/// The log format a verdict states (1 when it states none); one this gate does not know is refused (spec 2).
fn format_of(n: u32, f: Option<&Value>) -> Result<u32, String> {
    match f {
        None => Ok(1),
        Some(f) => match f.as_u64() {
            Some(f) if (1..=u64::from(pipeline::FORMAT)).contains(&f) => Ok(f as u32),
            Some(f) if f > u64::from(pipeline::FORMAT) => Err(format!(
                "entry {n} is in log format {f}; this gate ({}) knows formats up to {}, so it neither reads nor changes this world: use a newer gate",
                pipeline::GATE,
                pipeline::FORMAT
            )),
            _ => Err(format!("entry {n}: verdict.json is malformed: {} is not a log format", quoted(&f.to_string()))),
        },
    }
}

/// What every command reads of every entry's verdict (spec 2, formats); the rest of the file is skipped.
#[derive(Deserialize)]
struct Probe {
    #[serde(default)]
    format: Option<Value>,
    #[serde(default)]
    search_budget: u64,
}

/// The exclusive lock on a world (spec 15: one writer). It is an operating-system lock on `WORLD/.lock`, released
/// when the holder ends however it ends, so a killed process never leaves a lock behind; the file itself stays and
/// records the last holder for messages.
pub struct WorldLock {
    _file: fs::File,
    /// What taking the lock reconciled, for the command's output.
    pub notices: Vec<String>,
}

/// The artifacts a contribution names, read from `artifacts/` next to the contribution file.
pub fn read_artifacts(c: &Contribution, file: &Path) -> Result<Vec<(ArtifactRec, Vec<u8>)>, String> {
    artifacts_in(c, &file.parent().unwrap_or(Path::new(".")).join("artifacts"))
}

fn artifacts_in(c: &Contribution, base: &Path) -> Result<Vec<(ArtifactRec, Vec<u8>)>, String> {
    let mut out = vec![];
    for s in &c.sections {
        if let Section::Artifact { path, stance, line } = s {
            let bytes = read_artifact(base, path).map_err(|e| format!("line {line}: artifact {e}"))?;
            let stance = match stance {
                Stance::Narration => "narration".to_string(),
                Stance::InWorld(s) => format!("in-world {s}"),
            };
            out.push((ArtifactRec { path: path.clone(), stance, sha256: sha256_hex(&bytes) }, bytes));
        }
    }
    Ok(out)
}

/// The decision record of an entry in canonical form (spec 2): what replay takes as given. Everything else in a
/// verdict is derived again and compared.
pub fn decision(v: &Verdict) -> String {
    let witnesses: Vec<(&str, &BTreeMap<String, String>)> = v.continuities.iter().map(|c| (c.continuity.as_str(), &c.witness)).collect();
    let mut d = json!({
        "format": v.format,
        "author": v.author,
        "approvals": v.approvals,
        "class": v.class,
        "class_reasons": v.class_reasons,
        "gate": v.gate,
        "kernel": v.kernel,
        "submitted": v.submitted,
        "search_budget": v.search_budget,
        "witnesses": witnesses,
        "attestations": v.attestations,
        "attestations_sha256": v.attestations_sha256,
        "pending": v.pending,
    });
    if v.max_work > 0 {
        d["max_work"] = json!(v.max_work);
    }
    // An upgraded entry: what the upgrade did, and what it then quarantined.
    if !v.upgraded.is_empty() {
        d["upgraded"] = json!(v.upgraded);
        d["quarantined"] = json!(v.quarantined.iter().map(|q| q.entry).collect::<Vec<_>>());
    }
    d.to_string()
}

/// An entry's hash (spec 2): over the previous entry's hash, the contribution's, each artifact's in path order, and
/// the decision record's.
pub fn entry_hash(prev: &str, content: &str, artifacts: &[ArtifactRec], decision: &str) -> String {
    let mut arts: Vec<(&str, &str)> = artifacts.iter().map(|a| (a.path.as_str(), a.sha256.as_str())).collect();
    arts.sort();
    let arts: String = arts.iter().map(|(p, h)| format!("artifact {p} {h}\n")).collect();
    sha256_hex(format!("{prev}\n{content}\n{arts}{decision}").as_bytes())
}

/// The chain hash of a format-1 entry: the previous hash and the contribution's only.
fn legacy_hash(prev: &str, content: &str) -> String {
    sha256_hex(format!("{prev}{content}").as_bytes())
}

/// Fills in a verdict's hashes for its format.
pub fn seal(v: &mut Verdict, prev: &str, bytes: &[u8]) {
    v.content_sha256 = sha256_hex(bytes);
    v.previous_chain_sha256 = prev.to_string();
    if v.format < 2 {
        v.decision_sha256 = String::new();
        v.chain_sha256 = legacy_hash(prev, &v.content_sha256);
    } else {
        v.decision_sha256 = sha256_hex(decision(v).as_bytes());
        v.chain_sha256 = entry_hash(prev, &v.content_sha256, &v.artifacts, &v.decision_sha256);
    }
}

/// The result of a replay: the rebuilt state and world, a line per entry, the entries that are not reproduced, and
/// whether the world was replayed under the earlier rules (format 1, read-only).
pub struct Replayed {
    pub state: StateFile,
    pub world: World,
    pub log: Vec<String>,
    pub diffs: Vec<Differs>,
    pub legacy: bool,
    /// For `upgrade`, the verdicts that this gate derives in the current format where they are not the recorded ones.
    verdicts: Vec<Verdict>,
}

/// An entry that replay does not reproduce (in format 1, that the current rules would class or decide differently): its
/// number, the version that accepted it, and the differences.
pub type Differs = (u32, String, Vec<String>);

/// Why a state is not rebuilt from a log that replay does not reproduce.
pub const REBUILD_DIFFERS: &str = "this gate does not reproduce the log (loreproof replay WORLD lists the differences), so state.json is not rebuilt from it; a world whose entries an older gate decided differently is brought forward with loreproof replay WORLD --write --upgrade";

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
        let names: Vec<_> =
            fs::read_dir(&p).map_err(io(&p))?.map(|e| e.map(|e| e.file_name())).collect::<Result<_, _>>().map_err(io(&p))?;
        let mut ns: Vec<u32> = names.iter().filter_map(|n| n.to_str()?.parse().ok()).collect();
        ns.sort();
        if ns.iter().enumerate().any(|(i, &n)| n != i as u32 + 1) {
            return Err("the log has a gap in its entry numbers".into());
        }
        Ok(ns)
    }
    /// An entry's contribution bytes and verdict; a verdict that does not parse is an error naming the entry.
    pub fn read_entry(&self, n: u32) -> Result<(Vec<u8>, Verdict), String> {
        let d = self.entry_dir(n);
        let bytes = fs::read(d.join("contribution.lore")).map_err(io(&d))?;
        Ok((bytes, self.read_verdict(n)?))
    }
    fn read_verdict(&self, n: u32) -> Result<Verdict, String> {
        let v = self.recorded_verdict(n)?;
        identity_problems(&v).first().map_or(Ok(()), |p| Err(format!("entry {n}: verdict.json is malformed: {p}")))?;
        Ok(v)
    }
    /// A verdict as recorded, whoever it names: replay lists what is wrong with that.
    fn recorded_verdict(&self, n: u32) -> Result<Verdict, String> {
        let vp = self.entry_dir(n).join("verdict.json");
        let malformed = |e: String| format!("entry {n}: verdict.json is malformed: {e}");
        let v: Value = serde_json::from_slice(&fs::read(&vp).map_err(io(&vp))?).map_err(|e| malformed(e.to_string()))?;
        format_of(n, v.get("format"))?;
        let v: Verdict = parse_record(v).map_err(malformed)?;
        if v.entry != n {
            return Err(format!("entry {n}: its verdict.json names entry {}", v.entry));
        }
        // No command records a larger budget, so no check is ever run with one that a record claims.
        if v.max_work > loreproof_kernel::DEFAULT_MAX_WORK || v.search_budget > MAX_SEARCH {
            return Err(malformed(format!(
                "its max_work ({}) or search_budget ({}) is above the largest there is",
                v.max_work, v.search_budget
            )));
        }
        let stance = |x: &str| x == "narration" || x.strip_prefix("in-world ").is_some_and(contrib::is_ident);
        if let Some(a) = v.artifacts.iter().find(|a| !stance(&a.stance)) {
            return Err(malformed(format!("{} is not a stance", quoted(&a.stance))));
        }
        bad_labels(&v.gate, &v.kernel, &v.submitted).map_or(Ok(v), |e| Err(malformed(e)))
    }
    fn probe(&self, n: u32) -> Result<Probe, String> {
        let vp = self.entry_dir(n).join("verdict.json");
        serde_json::from_slice(&fs::read(&vp).map_err(io(&vp))?).map_err(|e| format!("entry {n}: verdict.json is malformed: {e}"))
    }
    /// Refuses a world this gate must not touch: one that holds anything but regular files and directories, or any entry
    /// of which is in a log format newer than it knows.
    pub fn refuse_unsafe(&self) -> Result<(), String> {
        refuse_special(&self.dir, true)?;
        if self.exists() {
            for n in self.entries()? {
                format_of(n, self.probe(n)?.format.as_ref())?;
            }
        }
        Ok(())
    }
    /// Whether the log is in format 1, written before the chain covered decision records (spec 2): such a world is
    /// replayed read-only until it is upgraded. The first and the last entry say; replay refuses a log of both formats.
    pub fn legacy(&self) -> Result<bool, String> {
        let ns = self.entries()?;
        let mut legacy = false;
        for n in ns.first().into_iter().chain(ns.last()).copied() {
            legacy |= format_of(n, self.probe(n)?.format.as_ref())? < 2;
        }
        Ok(legacy)
    }

    /// The attestation chain, verified: every record names the hash of the one before and its own hash is right.
    pub fn attestations(&self) -> Result<Vec<Attestation>, Failed> {
        let p = self.dir.join("attest.log");
        let text = match fs::read_to_string(&p) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(vec![]),
            Err(e) => return Err(io(&p)(e).into()),
        };
        let mut out: Vec<Attestation> = vec![];
        for (i, line) in text.lines().filter(|l| !l.trim().is_empty()).enumerate() {
            let malformed = |e: String| format!("attest.log record {}: malformed: {e}", i + 1);
            let v: Value = serde_json::from_str(line).map_err(|e| malformed(e.to_string()))?;
            let a: Attestation = parse_record(v).map_err(malformed)?;
            let prev = out.last().map_or(ZERO, |x| x.sha256.as_str());
            if a.previous_sha256 != prev || a.sha256 != attestation_hash(prev, &a.record) {
                return differs(format!("attest.log record {}: the attestation chain is broken", i + 1));
            }
            bad_attestation(&a.record).map_or(Ok(()), |e| Err(malformed(e)))?;
            out.push(a);
        }
        Ok(out)
    }

    /// Appends an attestation record to the chain (spec 2) and returns how many there are and the hash of the last; the
    /// file is rewritten atomically.
    pub fn append_attestation(&self, record: Value) -> Result<(usize, String), String> {
        let mut all = self.attestations()?;
        let prev = all.last().map_or(ZERO.to_string(), |x| x.sha256.clone());
        all.push(Attestation { sha256: attestation_hash(&prev, &record), previous_sha256: prev, record });
        let text: String = all.iter().map(|a| serde_json::to_string(a).expect("serializable") + "\n").collect();
        write_atomic(&self.dir.join("attest.log"), text.as_bytes())?;
        Ok((all.len(), all.last().map_or(ZERO.to_string(), |a| a.sha256.clone())))
    }

    /// The attestations of a format-1 world, from the files under each entry, in entry and file order.
    fn legacy_attestations(&self) -> Result<Vec<Value>, String> {
        let mut out = vec![];
        for n in self.entries()? {
            let d = self.entry_dir(n).join("attestations");
            let rd = match fs::read_dir(&d) {
                Ok(rd) => rd,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(io(&d)(e)),
            };
            let paths: Vec<PathBuf> = rd.map(|e| e.map(|e| e.path())).collect::<Result<_, _>>().map_err(io(&d))?;
            let mut files: Vec<PathBuf> = paths.into_iter().filter(|p| p.extension().is_some_and(|x| x == "json")).collect();
            files.sort();
            for f in files {
                let mut v: Value = serde_json::from_slice(&fs::read(&f).map_err(io(&f))?).map_err(io(&f))?;
                let malformed = |e: String| format!("{}: malformed: {e}", shown(&f));
                v.as_object_mut().ok_or_else(|| malformed("it is not a record".into()))?.insert("entry".into(), json!(n));
                let who = v.get("reviewer").and_then(Value::as_str).unwrap_or_default();
                let bad = authority::reviewer_problem(who, "").or_else(|| bad_attestation(&v));
                bad.map_or(Ok(()), |e| Err(malformed(e)))?;
                out.push(v);
            }
        }
        Ok(out)
    }

    /// Takes the world's exclusive lock and reconciles what an interrupted writer left (spec 2, crash safety): temporary
    /// files are removed; a `state.json` that is missing, written by another gate version, or not that of the log and the
    /// attestation chain is rebuilt by replay; a pending record without its metadata is removed; and a pending record
    /// whose contribution is already in the log is marked accepted, so it is never applied twice.
    pub fn lock(&self) -> Result<WorldLock, String> {
        let mut lk = self.acquire()?;
        if !self.exists() {
            return Ok(lk);
        }
        if let Some(why) = self.stale_state()? {
            let r = self.replay().map_err(|e| format!("rebuilding state.json from the log failed: {}", e.msg))?;
            if !r.legacy && !r.diffs.is_empty() {
                return Err(format!("{why}: {REBUILD_DIFFERS}"));
            }
            bad_state(&r.state).map_or(Ok(()), |e| Err(format!("{why}: the log does not give a usable state: {e}")))?;
            write_atomic(&self.dir.join("state.json"), state_json(&r.state).as_bytes())?;
            lk.notices.push(format!("{why}; rebuilt from the log by {} before this command", pipeline::GATE));
        }
        lk.notices.extend(self.reconcile_pending()?);
        Ok(lk)
    }

    /// Why `state.json` is not the cache of this log, if it is not: it is a cache, so it is compared with the log's chain
    /// and rebuilt. One ahead of the log or of the attestation chain is refused: entries or records that it knows of are
    /// gone, and continuing would give their places to others.
    pub fn stale_state(&self) -> Result<Option<String>, String> {
        let Ok(st) = self.read_state() else { return Ok(Some("state.json was missing or unreadable".into())) };
        let ns = self.entries()?;
        let (head, legacy) = (ns.len() as u32, self.legacy()?);
        let atts = if legacy { vec![] } else { self.attestations()? };
        let records = if legacy { st.attestations } else { atts.len() };
        if st.head > head || st.attestations > records {
            return Err(format!(
                "state.json is ahead of the log: it records head {} and {} attestations, and the log has {head} entries and attest.log {records} records. Restore what is missing; only if the log is right as it is, remove state.json, which is a cache, and rebuild it with loreproof replay WORLD --write",
                st.head, st.attestations
            ));
        }
        let chain = if head == 0 { ZERO.to_string() } else { self.recorded_verdict(head)?.chain_sha256 };
        Ok(if st.head < head {
            Some(format!("state.json was at head {}, behind the log", st.head))
        } else if st.chain_sha256 != chain {
            Some("state.json was not this log's (another chain hash at the same head)".into())
        } else if st.attestations < records {
            Some("state.json was behind the attestation chain".into())
        } else if st.gate != pipeline::GATE {
            Some(format!(
                "state.json was written by {}",
                if st.gate.is_empty() { "an earlier gate (no version recorded)".to_string() } else { st.gate.clone() }
            ))
        } else {
            st.unbound(&atts).map(str::to_string)
        })
    }

    /// Takes the world's exclusive lock, waiting a bounded time, and removes the temporary files of a killed writer;
    /// nothing else is reconciled.
    pub fn acquire(&self) -> Result<WorldLock, String> {
        self.refuse_unsafe()?;
        let p = self.dir.join(".lock");
        // Never through a link, hard links included: the lock file is written to.
        if let Ok(m) = fs::symlink_metadata(&p) {
            #[cfg(unix)]
            let single = std::os::unix::fs::MetadataExt::nlink(&m) == 1;
            #[cfg(not(unix))]
            let single = true;
            if !m.is_file() || !single {
                return Err(format!("{} is not a regular file with a single name, so this world is refused", shown(&p)));
            }
        }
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
                        "{LOCKED} ({}) and was not released within {} s (--lock-wait SECONDS waits longer)",
                        // What the file says is whatever last wrote it: shown without control characters, and briefly.
                        holder.trim().chars().filter(|c| !c.is_control() && !control(*c)).take(80).collect::<String>(),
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
        // Only names the gate itself gives (`tmp_of`): anything else in the world directory is left alone.
        type Named = fn(&str) -> bool;
        let mine: [(PathBuf, Named); 3] = [
            (self.dir.clone(), |x| ["state.json", "attest.log", ".gitattributes"].contains(&x)),
            (self.dir.join("log"), |x| x.len() >= 6 && x.bytes().all(|b| b.is_ascii_digit())),
            (self.pending_dir(), is_pending_id),
        ];
        for (d, of) in mine {
            for e in fs::read_dir(&d).into_iter().flatten().flatten().filter(|e| is_tmp(&e.file_name().to_string_lossy(), of)) {
                let _ = fs::remove_dir_all(e.path()).or_else(|_| fs::remove_file(e.path()));
            }
        }
        Ok(WorldLock { _file: f, notices: vec![] })
    }

    /// Reconciles pending records with the log (spec 2): a record whose metadata is missing was never completely written
    /// and is removed; an open record whose contribution the log already has is marked accepted.
    pub fn reconcile_pending(&self) -> Result<Vec<String>, String> {
        let pd = self.pending_dir();
        let mut notices = vec![];
        for id in self.pending_ids()? {
            if !pd.join(&id).join("meta.json").exists() {
                fs::remove_dir_all(pd.join(&id)).map_err(io(&pd))?;
                notices.push(format!("pending record {id} was not completely written (no meta.json): removed"));
            }
        }
        let st = self.read_state()?;
        for mut m in self.list_pending()?.into_iter().filter(|m| m.state == "open") {
            if let Some(e) = st.entries.iter().find(|e| e.pending == m.id) {
                m.state = "accepted".into();
                m.entry = Some(e.entry);
                m.notes.push(format!("found in the log as entry {} when the world was next locked", e.entry));
                self.write_meta(&m)?;
                notices.push(format!("pending {} is already in the log as entry {}: marked accepted, not applied again", m.id, e.entry));
            }
        }
        Ok(notices)
    }

    pub fn read_state(&self) -> Result<StateFile, String> {
        let p = self.dir.join("state.json");
        let bytes = fs::read(&p).map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => {
                format!("{} is missing: it is a cache, rebuilt from the log by loreproof replay WORLD --write", p.display())
            }
            _ => io(&p)(e),
        })?;
        let v: Value = serde_json::from_slice(&bytes).map_err(io(&p))?;
        let st: StateFile = parse_record(v).map_err(io(&p))?;
        bad_state(&st).map_or(Ok(st), |e| Err(format!("{} is malformed: {e}", shown(&p))))
    }

    /// Loads the world: the log's structure, with statuses, witnesses and derived results from `state.json`, and that
    /// state. A log entry beyond the head `state.json` records is ignored here; any command that changes the world
    /// rebuilds `state.json` first (`lock`), and `replay` reads the whole log. A state that nothing binds to the log
    /// (`unbound`) is not used: it is rebuilt in memory by replay, if replay reproduces the log.
    pub fn load(&self) -> Result<(World, StateFile), String> {
        self.refuse_unsafe()?;
        let st = self.read_state()?;
        let other = || "state.json does not match the log: run loreproof replay".to_string();
        let mut w = empty_world();
        let entries = self.entries()?;
        if st.head > 0 && entries.contains(&st.head) && self.read_verdict(st.head)?.chain_sha256 != st.chain_sha256 {
            return Err(other());
        }
        let legacy = self.legacy()?;
        let atts = if legacy { vec![] } else { self.attestations()? };
        if st.entries.len() != st.head as usize || st.attestations > atts.len() && !legacy {
            return Err(other());
        }
        if let Some(why) = st.unbound(&atts) {
            let r = self.replay()?;
            if !r.legacy && !r.diffs.is_empty() {
                return Err(format!("{why}: {REBUILD_DIFFERS}"));
            }
            bad_state(&r.state).map_or(Ok(()), |e| Err(format!("{why}: the log does not give a usable state: {e}")))?;
            return Ok((r.world, r.state));
        }
        for n in entries.into_iter().filter(|&n| n <= st.head) {
            let d = self.entry_dir(n);
            let bytes = fs::read(d.join("contribution.lore")).map_err(io(&d))?;
            let c = contrib::parse("contribution.lore", &bytes).map_err(|e| format!("entry {n}: {e}"))?;
            let author = st.entries.get(n as usize - 1).filter(|e| e.entry == n).map(|e| e.author.clone()).ok_or_else(other)?;
            let (_, probs) = w.canon.apply(n, &author, &c);
            if let Some(p) = probs.first() {
                return Err(format!("entry {n}: {}", p.message));
            }
        }
        if w.canon.head() != st.head {
            return Err(other());
        }
        for e in &st.entries {
            w.canon.entries[e.entry as usize - 1].status = e.status;
            w.canon.entries[e.entry as usize - 1].date.clone_from(&e.date);
            w.canon.entries[e.entry as usize - 1].pending.clone_from(&e.pending);
        }
        w.canon.witness = st.witness.clone();
        w.derived = st.derived.clone();
        let records: Vec<Value> =
            if legacy { self.legacy_attestations()? } else { atts.into_iter().take(st.attestations).map(|a| a.record).collect() };
        for r in records.iter().filter(|_| !legacy) {
            attestation_problem(r, &w.canon)?.map_or(Ok(()), |(n, p)| Err(format!("entry {n}: malformed attestation: {p}")))?;
        }
        w.canon.verdicts = tellings_of(&records);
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
                    texts.push(text_of(path, &read_artifact(&self.entry_dir(e.n).join("artifacts"), path)?));
                }
            }
            if !texts.is_empty() {
                w.canon.texts.insert(e.n, texts);
            }
        }
        Ok(())
    }

    pub fn state_file(world: &World, chain: &str, atts: &[Attestation]) -> StateFile {
        let c = &world.canon;
        StateFile {
            head: c.head(),
            chain_sha256: chain.to_string(),
            attestations: 0,
            attestations_sha256: String::new(),
            state_sha256: String::new(),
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
                    pending: e.pending.clone(),
                })
                .collect(),
            witness: c.witness.clone(),
            derived: world.derived.clone(),
        }
        .bound_to(atts.len(), atts.last().map_or(ZERO, |a| a.sha256.as_str()))
    }

    /// Appends an accepted outcome as the next log entry and rewrites `state.json`. `pending` names the pending record
    /// it was approved from, so that a crash before that record is updated is reconciled (`lock`). An error means that
    /// the entry is not in the log; once it is, whatever fails after it is a note of the outcome (spec 2).
    pub fn append(
        &self,
        out: &mut Outcome,
        bytes: &[u8],
        artifacts: &[(ArtifactRec, Vec<u8>)],
        pending: Option<&str>,
    ) -> Result<Verdict, String> {
        // The previous hash is the log's own, never that of the cache.
        let last = if self.exists() { self.entries()?.last().copied() } else { None };
        let prev = last.map_or(Ok(ZERO.to_string()), |n| self.read_verdict(n).map(|v| v.chain_sha256))?;
        let atts = self.attestations()?;
        let mut v = out.verdict.clone().ok_or("nothing to append")?;
        v.pending = pending.unwrap_or_default().to_string();
        v.attestations = atts.len();
        v.attestations_sha256 = atts.last().map_or(ZERO.to_string(), |a| a.sha256.clone());
        seal(&mut v, &prev, bytes);
        fs::create_dir_all(self.dir.join("log")).map_err(io(&self.dir))?;
        create_dir_atomic(&self.entry_dir(v.entry), |d| {
            write_artifacts(d, artifacts)?;
            write_synced(&d.join("contribution.lore"), bytes)?;
            write_synced(&d.join("verdict.json"), json(&v).as_bytes())
        })?;
        let world = out.world.as_mut().ok_or("nothing to append")?;
        if let Some(e) = world.canon.entries.last_mut() {
            e.pending = v.pending.clone();
        }
        let state = json(&Self::state_file(world, &v.chain_sha256, &atts));
        if let Err(e) = write_atomic(&self.dir.join("state.json"), state.as_bytes()) {
            out.notes.push(format!("entry {} is in the log; state.json could not be written ({e}): {AFTER}", v.entry));
        }
        out.verdict = Some(v.clone());
        Ok(v)
    }

    pub fn pending_dir(&self) -> PathBuf {
        self.dir.join("pending")
    }

    /// The pending ids present, in numeric order; anything else in `pending/` is not the gate's and is left alone.
    fn pending_ids(&self) -> Result<Vec<String>, String> {
        let pd = self.pending_dir();
        if !pd.exists() {
            return Ok(vec![]);
        }
        let mut ids = vec![];
        for e in fs::read_dir(&pd).map_err(io(&pd))? {
            let e = e.map_err(io(&pd))?;
            let name = e.file_name().to_string_lossy().into_owned();
            // Only `p` and digits: a number that no id can have is not left alone, since the next id would be below it.
            if name.strip_prefix('p').is_some_and(|n| !n.is_empty() && !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit()))
                && !is_pending_id(&name)
            {
                return Err(format!("{}: the pending id is malformed, so this world is refused", shown(&e.path())));
            }
            if is_pending_id(&name) && e.file_type().map_err(io(&pd))?.is_dir() {
                ids.push(name);
            }
        }
        ids.sort_by_key(|i| i[1..].parse::<u32>().unwrap_or(0));
        Ok(ids)
    }

    /// Parks a valid contribution that needs approval, with the effect shown (spec 7.6); returns its id. The record,
    /// metadata included, appears whole or not at all; ids are never reused.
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
        let last = self.pending_ids()?.iter().filter_map(|i| i[1..].parse::<u32>().ok()).max().unwrap_or(0);
        let n =
            last.checked_add(1).ok_or_else(|| format!("{}: the pending ids are exhausted (p{last} is the last there is)", shown(&pd)))?;
        let id = format!("p{n}");
        let meta = PendingMeta {
            id: id.clone(),
            author: author.into(),
            title: title.into(),
            submitted_at_head: out.head,
            class: out.class,
            class_reasons: out.class_reasons.clone(),
            quarantine: out.quarantined.iter().map(|q| q.entry).collect(),
            stale: out.stale.iter().map(|q| q.entry).collect(),
            approvals: vec![],
            state: "open".into(),
            notes: vec![],
            entry: None,
        };
        create_dir_atomic(&pd.join(&id), |d| {
            write_artifacts(d, artifacts)?;
            write_synced(&d.join("contribution.lore"), bytes)?;
            write_synced(&d.join("meta.json"), json(&meta).as_bytes())
        })?;
        Ok(id)
    }

    pub fn read_meta(&self, id: &str) -> Result<PendingMeta, String> {
        if !is_pending_id(id) {
            return Err(format!("{id} is not a pending id"));
        }
        let p = self.pending_dir().join(id).join("meta.json");
        let v: Value = serde_json::from_slice(&fs::read(&p).map_err(|_| format!("no pending contribution {id}"))?).map_err(io(&p))?;
        let m: PendingMeta = parse_record(v).map_err(io(&p))?;
        // The id names the directory that `write_meta` writes to.
        if m.id != id {
            return Err(format!("{}: its id is {:?}, not the name of its directory", p.display(), m.id));
        }
        let who = (!authority::is_identity(&m.author, false)).then(|| format!("{} is not an identity", quoted(&m.author)));
        let bad = who.or_else(|| m.approvals.iter().find_map(|a| authority::approver_problem(&a.by, &m.author))).or_else(|| {
            let known =
                ["open", "accepted", "rejected"].contains(&m.state.as_str()) && m.approvals.iter().all(|a| a.assurance == "attested");
            (!known).then(|| "its state or an approval's assurance is none that the gate writes".into())
        });
        bad.map_or(Ok(m), |e| Err(format!("{} is malformed: {e}", p.display())))
    }
    pub fn write_meta(&self, m: &PendingMeta) -> Result<(), String> {
        write_atomic(&self.pending_dir().join(&m.id).join("meta.json"), json(m).as_bytes())
    }
    /// Every pending record that was completely written (one without metadata is removed by `lock`).
    pub fn list_pending(&self) -> Result<Vec<PendingMeta>, String> {
        let pd = self.pending_dir();
        self.pending_ids()?.iter().filter(|i| pd.join(i).join("meta.json").exists()).map(|i| self.read_meta(i)).collect()
    }

    /// Re-establishes the whole state from every entry in the log (spec 2), whatever head `state.json` records: both
    /// chains are verified, and every entry runs through the same pipeline as a submission with its recorded witnesses
    /// and approvals, which derives again its class, the entries it quarantines, makes stale and restores, and every
    /// status; nothing is copied from a verdict beyond its decision record, and nothing in it selects what is checked.
    /// Whatever is not reproduced, an approval that does not suffice for the class included, is listed (`diffs`).
    /// A world in the format-1 log is replayed under the earlier rules: its recorded quarantines are applied and its
    /// verdicts, which the chain does not cover, are not compared.
    pub fn replay(&self) -> Result<Replayed, Failed> {
        self.refuse_unsafe()?;
        self.replay_as(self.legacy()?, None)
    }

    /// Replays the log, under the earlier rules when `legacy`. With `upgrade`, the note an upgraded entry carries, the
    /// verdicts this gate derives are kept, in the current format, where they are not the recorded ones.
    fn replay_as(&self, legacy: bool, upgrade: Option<&str>) -> Result<Replayed, Failed> {
        let format_one = self.legacy()?;
        let atts: Vec<Attestation> = match (legacy, format_one) {
            (true, _) => vec![],
            (false, true) => chained(&self.legacy_attestations()?),
            (false, false) => self.attestations()?,
        };
        let mut world = empty_world();
        if legacy {
            world.canon.verdicts = tellings_of(&self.legacy_attestations()?);
        }
        let entries = self.entries()?;
        // What no verdict reads is left out entry by entry and computed once, at the end, under the last entry's search
        // budget; when entries were verified with different budgets it is computed where it was, so that the state is the
        // one the log was written with.
        let budgets = entries.iter().map(|&n| self.probe(n).map(|v| v.search_budget)).collect::<Result<BTreeSet<_>, _>>()?;
        let defer = budgets.len() < 2;
        let (work, budget) = (crate::just::settings::max_work(), crate::just::settings::search_budget() as u64);
        let (mut prev, mut applied, mut log, mut diffs) = (ZERO.to_string(), 0usize, vec![], vec![]);
        let (mut verdicts, mut new_prev) = (vec![], ZERO.to_string());
        for n in entries {
            let rec = self.recorded_verdict(n)?;
            let cp = self.entry_dir(n).join("contribution.lore");
            let bytes = fs::read(&cp).map_err(io(&cp))?;
            if (rec.format < 2) != format_one {
                return Err(format!(
                    "entry {n}: the log has entries of format 1 and of a later format (an interrupted upgrade, or an edited log): restore it from a copy"
                )
                .into());
            }
            if rec.content_sha256 != sha256_hex(&bytes) {
                return differs(format!("entry {n}: the contribution's SHA-256 does not match its verdict"));
            }
            let c = contrib::parse("contribution.lore", &bytes).map_err(|e| format!("entry {n}: {e}"))?;
            let arts = artifacts_in(&c, &self.entry_dir(n).join("artifacts")).map_err(|e| format!("entry {n}: {e}"))?;
            for a in &rec.artifacts {
                if !arts.iter().any(|(x, _)| x.path == a.path && x.sha256 == a.sha256) {
                    return differs(format!("entry {n}: artifact {} does not match its recorded hash", quoted(&a.path)));
                }
            }
            let mut sealed = rec.clone();
            sealed.artifacts = if format_one { rec.artifacts.clone() } else { arts.iter().map(|a| a.0.clone()).collect() };
            seal(&mut sealed, &prev, &bytes);
            if rec.previous_chain_sha256 != prev || rec.chain_sha256 != sealed.chain_sha256 || rec.decision_sha256 != sealed.decision_sha256
            {
                return differs(format!(
                    "entry {n}: the hash chain is broken (the contribution, its artifacts or its decision record changed)"
                ));
            }
            // The attestations recorded before this entry was accepted, in order (spec 2); those of a format-1 world, all
            // of them before entry 1, as the earlier rules applied them.
            if !legacy {
                let upto = if format_one { atts.len() } else { rec.attestations };
                if upto < applied || upto > atts.len() {
                    return differs(format!(
                        "entry {n}: its decision record names {upto} attestations, out of order with the attestation chain"
                    ));
                }
                let head = if upto == 0 { ZERO } else { atts[upto - 1].sha256.as_str() };
                if !format_one && head != rec.attestations_sha256 {
                    return differs(format!("entry {n}: its decision record names another head of the attestation chain"));
                }
                world = self.attest_into(world, &atts[applied..upto], defer)?;
                applied = upto;
            }
            // The recorded settings never weaken the checks: they are taken as given only above the defaults.
            crate::just::settings::set(
                Some(work.max(loreproof_kernel::DEFAULT_MAX_WORK)),
                Some(rec.search_budget.max(crate::just::settings::DEFAULT_SEARCH)),
                None,
            );
            let input = Input {
                contrib: &c,
                author: &c.author,
                approvals: &rec.approvals,
                artifacts: arts.iter().map(|a| a.0.clone()).collect(),
                replay: Some(Replay { verdict: &rec, legacy, defer }),
                date: &rec.submitted,
                texts: texts_of(&arts),
            };
            let out = pipeline::run(&world, input);
            let version = if rec.gate.is_empty() { "an earlier gate (no version recorded)".to_string() } else { rec.gate.clone() };
            if out.decision != Decision::Accepted {
                let mut why: Vec<String> = out.problems.iter().map(|p| p.message.clone()).collect();
                why.extend(out.violations.iter().map(|v| format!("{} in {}", v.violation, v.continuity)));
                why.extend(out.proof_failures.clone());
                why.extend(out.notes.clone());
                return differs(format!("entry {n}: the kernel does not re-establish it: {}", why.join("; ")));
            }
            // What replay takes as given besides the author, the approvals and the witnesses, and what only informs.
            let mut v = out.verdict.clone().expect("accepted outcomes carry a verdict");
            (v.format, v.max_work, v.pending) = (rec.format, rec.max_work, rec.pending.clone());
            (v.gate, v.kernel, v.upgraded) = (rec.gate.clone(), rec.kernel.clone(), rec.upgraded.clone());
            (v.attestations, v.attestations_sha256) = (rec.attestations, rec.attestations_sha256.clone());
            seal(&mut v, &prev, &bytes);
            // Who the record names: the contribution's own author, and identities that could have acted (spec 7.1).
            let mut who = identity_problems(&rec);
            if rec.author != c.author {
                who.insert(
                    0,
                    format!("the recorded author {} is not the contribution's author {}", quoted(&rec.author), quoted(&c.author)),
                );
            }
            let by = if rec.gate == pipeline::GATE { String::new() } else { format!(" (accepted by {version})") };
            if legacy {
                log.push(format!(
                    "entry {n}: hash chain ok (format 1: the chain covers the contribution only), kernel checks ok (accepted by {version})"
                ));
                who.extend(out.replay_diff.clone());
                if !who.is_empty() {
                    diffs.push((n, version, who));
                }
            } else {
                let mut differs = who;
                differs.extend(out.replay_diff.clone());
                if v != rec {
                    differs.push(format!("the recomputed verdict differs in: {}", differing(&v, &rec)));
                }
                log.push(if differs.is_empty() {
                    format!("entry {n}: hash chain ok, kernel checks ok, authority ok, verdict reproduced{by}")
                } else {
                    format!("entry {n}: replay does not reproduce it{by}: hash chain ok, kernel checks ok, differs")
                });
                if let Some(note) = upgrade {
                    if format_one {
                        (v.format, v.attestations) = (pipeline::FORMAT, atts.len());
                        v.attestations_sha256 = atts.last().map_or(ZERO.to_string(), |a| a.sha256.clone());
                    }
                    if v != rec {
                        v.upgraded = note.to_string();
                    }
                    seal(&mut v, &new_prev, &bytes);
                    new_prev.clone_from(&v.chain_sha256);
                    if v != rec {
                        verdicts.push(v);
                    }
                }
                if !differs.is_empty() {
                    diffs.push((n, version, differs));
                }
            }
            prev = rec.chain_sha256.clone();
            world = out.world.expect("accepted outcomes carry a world");
            if let Some(e) = world.canon.entries.last_mut() {
                e.pending.clone_from(&rec.pending);
            }
        }
        if !legacy {
            world = self.attest_into(world, &atts[applied..], defer)?;
            applied = atts.len();
        }
        for a in &atts {
            if let Some((n, why)) = attestation_problem(&a.record, &world.canon)? {
                match diffs.iter_mut().find(|d| d.0 == n) {
                    Some(d) => d.2.push(why),
                    None => diffs.push((n, self.recorded_verdict(n)?.gate, vec![why])),
                }
            }
        }
        diffs.sort_by_key(|d| d.0);
        // What no verdict reads was left out entry by entry; it is computed once, for the state (`Replay::defer`).
        if world.canon.head() > 0 {
            world = pipeline::restatus(&world, false)?;
        }
        crate::just::settings::set(Some(work), Some(budget), None);
        Ok(Replayed { state: Self::state_file(&world, &prev, &atts[..applied]), world, log, diffs, legacy, verdicts })
    }

    /// The world with attestation records added in order (spec 11.2): a reviewer's telling verdict is an input to the
    /// statuses, which are derived again.
    fn attest_into(&self, mut world: World, records: &[Attestation], defer: bool) -> Result<World, String> {
        let vs = tellings_of(&records.iter().map(|a| a.record.clone()).collect::<Vec<_>>());
        if vs.is_empty() {
            return Ok(world);
        }
        world.canon.verdicts.extend(vs);
        if world.canon.head() == 0 {
            return Ok(world);
        }
        if world.canon.texts.is_empty() {
            self.load_texts(&mut world)?;
        }
        pipeline::restatus(&world, defer)
    }

    /// Brings a world forward (spec 2, `replay --write --upgrade`): a world in format 1, and one whose entries an older
    /// gate decided differently. Every entry is verified again from its contribution, author, approvals and witnesses
    /// under the current rules, and each verdict that comes out otherwise is replaced by the one derived, in the current
    /// format, with a note that it was. The attestations under the entries of a format-1 world become the attestation
    /// chain, all of them before entry 1, as the earlier rules applied them. Nothing is written unless every entry
    /// re-establishes; what no rewriting can mend, such as an approval that does not suffice, replay goes on reporting.
    pub fn upgrade(&self) -> Result<Vec<String>, String> {
        self.refuse_unsafe()?;
        let format_one = self.legacy()?;
        let from = if format_one { "upgraded from format 1" } else { "upgraded" };
        let what = if format_one {
            "this decision record was not covered by the chain when the entry was accepted; the chain covers it as found, and"
        } else {
            "the verdict was not the one this gate derives, and"
        };
        let note = format!("{from} by {} on {}: {what} everything derived was derived again", pipeline::GATE, today());
        let r = self.replay_as(false, Some(&note))?;
        if format_one {
            let text: String =
                chained(&self.legacy_attestations()?).iter().map(|a| serde_json::to_string(a).expect("serializable") + "\n").collect();
            write_atomic(&self.dir.join("attest.log"), text.as_bytes())?;
        }
        let mut lines = vec![];
        for v in &r.verdicts {
            write_atomic(&self.entry_dir(v.entry).join("verdict.json"), json(v).as_bytes())?;
            lines.push(format!("entry {}: rewritten in format {}", v.entry, pipeline::FORMAT));
        }
        Ok(lines)
    }
}

/// The attestation chain of records in order.
fn chained(records: &[Value]) -> Vec<Attestation> {
    let mut out: Vec<Attestation> = vec![];
    for r in records {
        let prev = out.last().map_or(ZERO.to_string(), |x| x.sha256.clone());
        out.push(Attestation { sha256: attestation_hash(&prev, r), previous_sha256: prev, record: r.clone() });
    }
    out
}

/// The fields in which two verdicts differ.
fn differing(a: &Verdict, b: &Verdict) -> String {
    let (a, b) = (serde_json::to_value(a).unwrap_or_default(), serde_json::to_value(b).unwrap_or_default());
    let fields: Vec<String> =
        a.as_object().into_iter().flatten().filter(|(k, x)| b.get(k.as_str()) != Some(x)).map(|(k, _)| k.clone()).collect();
    fields.join(", ")
}

/// Serializes `state.json` as written on disk.
pub fn state_json(s: &StateFile) -> String {
    json(s)
}
