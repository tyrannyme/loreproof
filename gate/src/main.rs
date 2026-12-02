//! `loreproof`: the canon store and the command line that agents use (system spec 14).
//! Exit statuses are listed in `USAGE`.
#![forbid(unsafe_code)]

mod attest;
mod authority;
mod bounds;
mod canon;
mod changes;
mod claims;
mod contrib;
mod demo;
mod every;
mod history;
mod hypo;
mod inspect;
mod just;
mod kind;
mod open;
mod packet;
mod pipeline;
mod prover;
mod query;
mod reach;
mod report;
mod search;
mod statuses;
mod store;
mod telling;
mod text;

use pipeline::{Approval, Decision, Input, Outcome};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use store::Store;

const USAGE: &str = "usage:
  loreproof init WORLD GENESIS.lore
  loreproof check WORLD FILE [--as ID]
  loreproof submit WORLD FILE --as ID
  loreproof pending WORLD
  loreproof review-packet WORLD ID
  loreproof review WORLD ID --as ID approve|reject [--note TEXT]
  loreproof status WORLD
  loreproof query WORLD 'BODY' [--in C] [--prove]
  loreproof explain WORLD 'ATOM' [--in C] [--limit N]
  loreproof why-not WORLD 'ATOM' [--in C]
  loreproof prove WORLD 'ATOM' [--in C]
  loreproof brief WORLD ENTITY [--in C] [--at T] [--claims]
  loreproof repair-plan WORLD N
  loreproof vocab WORLD [NAME]
  loreproof blind WORLD N
  loreproof unknowns WORLD [--in C]
  loreproof proposals WORLD
  loreproof accounts WORLD [--in C]
  loreproof suppose WORLD S [S ...] [--in C] [--query 'BODY'] [--prove]
  loreproof strands WORLD M 'BODY'
  loreproof telling WORLD
  loreproof history WORLD 'ATOM' | ENTITY
  loreproof diff WORLD C
  loreproof coverage WORLD
  loreproof attest WORLD N --artifact PATH [--claims FILE] [--telling FILE] --as reviewer:NAME [--in C]
  loreproof replay WORLD [--write [--upgrade]]
  loreproof --version
  loreproof --help (-h, help)
every command takes --json; identities are owner, agent:NAME, steward:NAME (and reviewer:NAME for attest); the
name owner is reserved for the owner
options:
  --max-work N         work budget of each kernel check (default 2000000000, the kernel's own); a check that
                       exceeds it has no verdict; commands that change a world take at most the default, so that
                       what they accept can be checked without it
  --search-budget N    kernel checks per witness search of a continuity (default 64)
  --lock-wait SECONDS  how long a command that changes a world waits for another one to finish (default 120)
  --threads N          threads for independent checks (default: the cores available, at most 8, and at most one per
                       200,000 statements of the largest view, at least 1); fewer run when the models are large;
                       results do not depend on it
  --limit N            justification nodes shown by explain (default 200; 0 shows all)
exit status:
  0  accepted; the command did what it was asked; what explain or prove was asked holds
  1  rejected; replay found a difference; what explain or prove was asked does not hold, or is not shown to
  2  usage error, or input that cannot be used (malformed, missing or refused): nothing was decided or changed
  3  valid, and held as pending until approved
  4  there is no world at WORLD
  5  another command held the world's lock for the whole of --lock-wait: nothing was done; try again";

/// The most seconds `--lock-wait` takes: a year.
const LONGEST_WAIT: u64 = 31_536_000;

/// The exit status when there is no world, and when its lock was not released in time.
const NO_WORLD: i32 = 4;
const LOCKED: i32 = 5;

/// A command's printed result and exit status.
struct Done {
    text: String,
    json: Value,
    code: i32,
}

fn done(text: String, json: Value, code: i32) -> Result<Done, Done> {
    Ok(Done { text, json, code })
}

fn usage(msg: &str) -> Done {
    Done { text: format!("{msg}\n{USAGE}\n"), json: json!({"error": msg}), code: 2 }
}

fn fail(msg: impl Into<String>, code: i32) -> Done {
    let msg = msg.into();
    Done { text: format!("error: {msg}\n"), json: json!({"error": msg}), code }
}

struct Args {
    pos: Vec<String>,
    flags: std::collections::BTreeMap<String, String>,
    json: bool,
}

/// The options that apply to every command, and those that apply to one.
const EVERYWHERE: [&str; 7] = ["--max-work", "--search-budget", "--lock-wait", "--threads", "--version", "--help", "--small-limits"];

fn options(cmd: &str) -> &'static [&'static str] {
    match cmd {
        "check" | "submit" => &["--as"],
        "review" => &["--as", "--note"],
        "query" => &["--in", "--prove"],
        "explain" | "why-not" | "prove" => &["--in", "--limit"],
        "brief" => &["--in", "--at", "--claims"],
        "unknowns" | "accounts" => &["--in"],
        "suppose" => &["--in", "--query", "--prove"],
        "attest" => &["--artifact", "--claims-file", "--telling", "--as", "--in"],
        "replay" => &["--write", "--upgrade"],
        _ => &[],
    }
}

fn parse_args(raw: &[String]) -> Result<Args, Done> {
    let valued = [
        "--as",
        "--in",
        "--at",
        "--note",
        "--artifact",
        "--claims-file",
        "--telling",
        "--max-work",
        "--search-budget",
        "--lock-wait",
        "--threads",
        "--limit",
        "--query",
    ];
    let mut a = Args { pos: vec![], flags: Default::default(), json: false };
    let mut it = raw.iter();
    while let Some(x) = it.next() {
        match x.as_str() {
            "--json" => a.json = true,
            "--prove" | "--write" | "--upgrade" | "--version" => _ = a.flags.insert(x.clone(), String::new()),
            "-h" | "--help" => _ = a.flags.insert("--help".into(), String::new()),
            // For tests only, and only in a build with debug assertions: it changes the limits above which verdicts fall
            // back, so no build that writes worlds in earnest has it.
            "--small-limits" if cfg!(debug_assertions) => _ = a.flags.insert(x.clone(), String::new()),
            "--claims" if a.pos.first().map(String::as_str) == Some("attest") => {
                let v = it.next().ok_or_else(|| usage("--claims needs a value"))?;
                a.flags.insert("--claims-file".into(), v.clone());
            }
            "--claims" => _ = a.flags.insert(x.clone(), String::new()),
            f if valued.contains(&f) => {
                let v = it.next().ok_or_else(|| usage(&format!("{f} needs a value")))?;
                a.flags.insert(f.to_string(), v.clone());
            }
            f if f.starts_with("--") => return Err(usage(&format!("unknown option {f}"))),
            _ => a.pos.push(x.clone()),
        }
    }
    let cmd = a.pos.first().map(String::as_str).unwrap_or_default();
    if a.flags.contains_key("--help") || cmd == "help" {
        return Err(Done { text: format!("{USAGE}\n"), json: json!({"usage": USAGE}), code: 0 });
    }
    if let Some(f) = a.flags.keys().find(|f| !EVERYWHERE.contains(&f.as_str()) && !options(cmd).contains(&f.as_str())) {
        return Err(usage(&format!(
            "{} does not apply to {}",
            f.trim_end_matches("-file"),
            if cmd.is_empty() { "no command" } else { cmd }
        )));
    }
    Ok(a)
}

fn identity(id: &str, reviewer: bool) -> Result<String, Done> {
    if authority::reserved(id) {
        return Err(usage(&format!("'{id}' is not an identity: the name owner is reserved for the owner (spec 7.1)")));
    }
    if authority::is_identity(id, reviewer) {
        Ok(id.to_string())
    } else {
        Err(usage(&format!("'{id}' is not an identity (owner, agent:NAME, steward:NAME{})", if reviewer { ", reviewer:NAME" } else { "" })))
    }
}

/// A contribution file's bytes, its parsed form, and its artifacts.
type Read = (Vec<u8>, contrib::Contribution, Vec<(pipeline::ArtifactRec, Vec<u8>)>);

fn read_contribution(file: &Path) -> Result<Read, Done> {
    let bytes = std::fs::read(file).map_err(|e| fail(format!("{}: {e}", file.display()), 2))?;
    let c = contrib::parse(&file.display().to_string(), &bytes)
        .map_err(|e| fail(format!("malformed contribution {}: {e}", file.display()), 2))?;
    let arts = store::read_artifacts(&c, file).map_err(|e| fail(format!("malformed contribution: {e}"), 2))?;
    Ok((bytes, c, arts))
}

/// How the effect computed now differs from the one a pending record shows (spec 7.6): its class with the reasons, and the
/// entries it would quarantine or make stale.
fn effect_changes(meta: &store::PendingMeta, o: &Outcome) -> Vec<String> {
    let mut out = vec![];
    if meta.class != o.class {
        out.push(format!("its class is now {} (shown: {})", o.class.word(), meta.class.word()));
    }
    let key = |r: &authority::Reason| format!("{} [{}] {}", r.statement, r.class.word(), r.reason);
    let (was, now): (Vec<String>, Vec<String>) = (meta.class_reasons.iter().map(key).collect(), o.class_reasons.iter().map(key).collect());
    let added: Vec<&String> = now.iter().filter(|r| !was.contains(r)).collect();
    let gone: Vec<&String> = was.iter().filter(|r| !now.contains(r)).collect();
    if !added.is_empty() || !gone.is_empty() {
        out.push(format!("its reasons changed ({} new, {} no longer)", added.len(), gone.len()));
    }
    let list = |xs: &[u32]| {
        if xs.is_empty() {
            "none".to_string()
        } else {
            xs.iter().map(|x| format!("entry {x}")).collect::<Vec<_>>().join(", ")
        }
    };
    let q: Vec<u32> = o.quarantined.iter().map(|x| x.entry).collect();
    if q != meta.quarantine {
        out.push(format!("it would now quarantine {} (shown: {})", list(&q), list(&meta.quarantine)));
    }
    let st: Vec<u32> = o.stale.iter().map(|x| x.entry).collect();
    if st != meta.stale {
        out.push(format!("it would now make stale {} (shown: {})", list(&st), list(&meta.stale)));
    }
    out
}

fn render_outcome(o: &Outcome, title: &str, extra: &str) -> String {
    let mut s = String::new();
    let title = text::quoted(title);
    s += &match o.decision {
        Decision::Accepted => format!("ACCEPTED {title} as entry {} (class {})\n", o.entry, o.class.word()),
        Decision::Pending => format!("PENDING {title}: valid, class {}: {}\n", o.class.word(), o.class.needs()),
        Decision::Rejected => format!("REJECTED {title} (verified against head {})\n", o.head),
    };
    s += extra;
    for c in &o.combinations {
        s += &match c.reachable {
            Some(n) => format!(
                "choice combinations in {}: {n} of {} reachable (the unreachable statements rule out the rest; every constraint and expectation holds under each reachable one)\n",
                c.continuity, c.of
            ),
            None => format!(
                "choice combinations in {}: {}; which are reachable depends on {} (the unreachable statements mention them), so the number is not shown; every constraint and expectation holds under each reachable one\n",
                c.continuity,
                c.of,
                c.hangs_on.join(", ")
            ),
        };
    }
    let above: Vec<_> = o.class_reasons.iter().filter(|r| r.class > authority::Class::A).collect();
    if !above.is_empty() {
        s += &format!("class {}: {} statement(s) above class A ({})\n", o.class.word(), above.len(), o.class.needs());
        let shown = if o.decision == Decision::Pending { above.len() } else { 20 };
        for r in above.iter().take(shown) {
            s += &format!("  {} line {}: {}    [{}]\n", r.class.word(), r.line, r.statement, r.reason);
        }
        if above.len() > shown {
            s += &format!("  ... and {} more (see --json)\n", above.len() - shown);
        }
    }
    if !o.problems.is_empty() {
        s += "problems:\n";
        for p in &o.problems {
            s += &if p.line > 0 { format!("  line {}: {}\n", p.line, p.message) } else { format!("  {}\n", p.message) };
        }
    }
    if !o.violations.is_empty() {
        s += "violations:\n";
        let mut shared = std::collections::HashSet::new();
        for v in &o.violations {
            s += &report::render(v, &mut shared);
        }
        for x in &o.undiagnosed {
            s += &format!("  {}\n", x.text());
        }
    }
    for p in &o.proof_failures {
        s += &format!("proof failure: {p}\n");
    }
    for e in &o.expectations {
        let note = if e.holds && !e.note.is_empty() { format!("    [{}]", e.note) } else { String::new() };
        s += &format!(
            "expectation {}.{} in {}: {}  {}{note}\n",
            e.entry,
            e.index,
            e.continuity,
            e.expectation,
            e.assurance.as_deref().unwrap_or("fails")
        );
    }
    for t in &o.telling {
        s += &format!("telling rule {}: {} ({})\n", t.rule, t.result, t.assurance);
    }
    for p in &o.proposals {
        s += &format!("proposal (entry {}): {}\n", p.entry, p.status);
        for c in &p.conflicts {
            s += &format!("  would cause: {c}\n");
        }
    }
    for c in &o.claims {
        s += &format!("claim set {} in {} (declared {} in {}):\n", c.claim_set, c.continuity, c.standing.word(), c.declared_in);
        if !c.held.is_empty() {
            s += &format!("  held: {}\n", c.held.join(", "));
        }
        if let Some(u) = &c.untenable {
            s += &format!("  {u}\n");
        }
        for f in &c.facts {
            let hang = if f.hangs_on.is_empty() { String::new() } else { format!("; hangs on {}", f.hangs_text()) };
            s += &format!(
                "  {}  {}{}    [{}{}]\n",
                f.fact,
                f.word(),
                f.assurance.as_deref().map(|a| format!(" ({a})")).unwrap_or_default(),
                f.note,
                hang
            );
        }
    }
    for nw in &o.narrowing {
        s += &format!(
            "narrows {} {} in {}: feasible before {:?}, after {:?}\n",
            nw.marking(),
            nw.unknown,
            nw.continuity,
            nw.before,
            nw.after
        );
    }
    for q in &o.quarantined {
        s += &format!(
            "{} entry {} ({}): {}\n",
            if o.decision == Decision::Accepted { "quarantined" } else { "would quarantine" },
            q.entry,
            q.continuity,
            q.reason
        );
        for l in &q.detail {
            s += &format!("    {l}\n");
        }
        for l in o.leaving.iter().filter(|l| l.entry == q.entry) {
            s += &format!(
                "  {}: {}    [in {}]\n",
                if o.decision == Decision::Accepted { "left" } else { "would leave" },
                l.statement,
                l.continuity
            );
        }
    }
    for st in &o.stale {
        s += &format!(
            "{} entry {} ({}): {}\n",
            if o.decision == Decision::Accepted { "made stale" } else { "would make stale" },
            st.entry,
            st.continuity,
            st.reason
        );
        for l in &st.detail {
            s += &format!("    {l}\n");
        }
    }
    for r in &o.restored {
        s += &format!("entry {r} is active again\n");
    }
    for n in &o.notes {
        s += &format!("note: {n}\n");
    }
    s
}

fn outcome_json(o: &Outcome, extra: Value) -> Value {
    let mut v = serde_json::to_value(o).unwrap_or(Value::Null);
    if let (Some(m), Some(e)) = (v.as_object_mut(), extra.as_object()) {
        for (k, x) in e {
            m.insert(k.clone(), x.clone());
        }
    }
    v
}

fn exit_of(d: Decision) -> i32 {
    match d {
        Decision::Accepted => 0,
        Decision::Rejected => 1,
        Decision::Pending => 3,
    }
}

fn no_world(store: &Store) -> Done {
    fail(format!("{} is not a world (run loreproof init)", store.dir.display()), NO_WORLD)
}

/// A lock that could not be taken.
fn lock_failed(e: String) -> Done {
    let code = if e.starts_with(store::LOCKED) { LOCKED } else { 2 };
    fail(e, code)
}

fn world_of(store: &Store) -> Result<pipeline::World, Done> {
    Ok(state_of(store)?.0)
}

/// The world and its `state.json`, read once.
fn state_of(store: &Store) -> Result<(pipeline::World, store::StateFile), Done> {
    if !store.exists() {
        return Err(no_world(store));
    }
    store.load().map_err(|e| fail(e, 2))
}

/// The exclusive lock on a world, for a command that changes it. A world in the format-1 log is read-only until it is
/// upgraded (spec 2).
fn lock(store: &Store) -> Result<store::WorldLock, Done> {
    if !store.exists() {
        return Err(no_world(store));
    }
    store.refuse_unsafe().map_err(|e| fail(e, 2))?;
    if store.legacy().map_err(|e| fail(e, 2))? {
        return Err(fail(LEGACY, 2));
    }
    store.lock().map_err(lock_failed)
}

/// Why a world written before the log covered decision records accepts no change (spec 2).
const LEGACY: &str = "this world was written before the log's hash chain covered each entry's decision record (format 1): it is replayed read-only (loreproof replay WORLD), and accepts changes once rewritten in the current format with loreproof replay WORLD --write --upgrade";

/// The world for a dry run: when `state.json` was written by another gate version, the state is rebuilt from the log
/// in memory (nothing is written), so that the dry run says what `submit` would do.
fn current_world(store: &Store) -> Result<(pipeline::World, Option<String>), Done> {
    if !store.exists() {
        return Err(no_world(store));
    }
    store.refuse_unsafe().map_err(|e| fail(e, 2))?;
    if store.read_state().map_err(|e| fail(e, 2))?.gate == pipeline::GATE {
        return Ok((world_of(store)?, None));
    }
    let r = store.replay().map_err(|e| fail(format!("rebuilding the state from the log failed: {}", e.msg), 2))?;
    if !r.legacy && !r.diffs.is_empty() {
        return Err(fail(store::REBUILD_DIFFERS, 2));
    }
    Ok((r.world, Some("state.json was written by another gate version; this dry run used the state rebuilt from the log (submit rebuilds it on disk; so does loreproof replay WORLD --write)".to_string())))
}

/// Loads the artifact texts of the log when the contribution adds a telling rule that they may break (spec 11.1).
fn with_texts(store: &Store, world: &mut pipeline::World, c: &contrib::Contribution) -> Result<(), Done> {
    let adds = c.sections.iter().any(|s| matches!(s, contrib::Section::Telling { .. }));
    if adds && world.canon.texts.is_empty() {
        store.load_texts(world).map_err(|e| fail(e, 2))?;
    }
    Ok(())
}

/// The value of a numeric option.
fn num(a: &Args, k: &str) -> Result<Option<u64>, Done> {
    a.flags.get(k).map(|v| v.parse::<u64>().map_err(|_| usage(&format!("{k} takes a non-negative integer")))).transpose()
}

fn cont_of(a: &Args) -> String {
    a.flags.get("--in").cloned().unwrap_or_else(|| "trunk".into())
}

fn run(raw: &[String]) -> Result<Done, Done> {
    let a = parse_args(raw)?;
    if a.flags.contains_key("--version") {
        let text = format!(
            "{} (gate)\nkernel: loreproof-kernel, kernel specification {}\nexplainer: loreproof-explain, explain specification {}\nsystem specification {}\n",
            pipeline::GATE,
            loreproof_kernel::VERSION,
            loreproof_explain::VERSION,
            pipeline::SPEC
        );
        let j = json!({"gate": pipeline::GATE, "kernel_spec": loreproof_kernel::VERSION, "explain_spec": loreproof_explain::VERSION, "system_spec": pipeline::SPEC});
        return done(text, j, 0);
    }
    if num(&a, "--lock-wait")?.is_some_and(|n| n > LONGEST_WAIT) {
        return Err(usage(&format!("--lock-wait takes at most {LONGEST_WAIT} seconds")));
    }
    just::settings::set(num(&a, "--max-work")?, num(&a, "--search-budget")?, num(&a, "--lock-wait")?);
    // For tests only: the limits above which the gate falls back are made tiny, so that the fallbacks run on small worlds.
    just::settings::set_small(a.flags.contains_key("--small-limits"));
    if a.flags.contains_key("--small-limits") && !cfg!(debug_assertions) {
        return Err(usage("unknown option --small-limits"));
    }
    match num(&a, "--threads")? {
        Some(0) => return Err(usage("--threads needs at least 1")),
        n => just::settings::set_threads(n),
    }
    let cmd = a.pos.first().cloned().unwrap_or_default();
    // What is written never rests on a smaller search than the default (spec 5.6).
    let least = just::settings::DEFAULT_SEARCH;
    let writes = ["init", "submit", "review", "attest"].contains(&cmd.as_str());
    if writes && num(&a, "--search-budget")?.is_some_and(|n| n < least) {
        return Err(usage(&format!("{cmd} takes a --search-budget of at least {least}, the default")));
    }
    // Nor does a record hold a larger one than replay would search with (spec 2).
    if writes && num(&a, "--search-budget")?.is_some_and(|n| n > store::MAX_SEARCH) {
        return Err(usage(&format!("{cmd} takes a --search-budget of at most {}", store::MAX_SEARCH)));
    }
    // What is accepted can be checked by everyone who does not raise the work budget (spec 2, 5.6).
    let most = loreproof_kernel::DEFAULT_MAX_WORK;
    let writes = ["init", "submit", "review", "attest"].contains(&cmd.as_str()) || a.flags.contains_key("--write");
    if writes && num(&a, "--max-work")?.is_some_and(|n| n > most) {
        let cmd = if cmd == "replay" { "replay --write" } else { &cmd };
        return Err(usage(&format!(
            "{cmd} takes a --max-work of at most {most}, the default: a world that needs more could not be checked by anyone who does not raise it"
        )));
    }
    let need = |k: usize| if a.pos.len() == k { Ok(()) } else { Err(usage(&format!("{cmd} takes {} argument(s)", k - 1))) };
    let store = Store::new(&PathBuf::from(a.pos.get(1).cloned().unwrap_or_default()));
    match cmd.as_str() {
        "init" => {
            need(3)?;
            let (bytes, c, arts) = read_contribution(Path::new(&a.pos[2]))?;
            if c.author != "owner" {
                return Err(fail("the genesis contribution is written with owner authority: its author must be 'owner'", 2));
            }
            let in_use = std::fs::read_dir(&store.dir)
                .map(|d| d.flatten().any(|e| e.file_name() != ".lock" && e.file_name() != ".gitattributes"))
                .unwrap_or(false);
            if in_use {
                return Err(fail(format!("{} already exists and is not empty", store.dir.display()), 2));
            }
            std::fs::create_dir_all(&store.dir).map_err(|e| fail(e.to_string(), 2))?;
            let _lock = store.lock().map_err(lock_failed)?;
            if store.exists() {
                return Err(fail(format!("{} already exists and is not empty", store.dir.display()), 2));
            }
            let world = store::empty_world();
            let recs: Vec<_> = arts.iter().map(|x| x.0.clone()).collect();
            let today = store::today();
            let input = Input {
                contrib: &c,
                author: "owner",
                approvals: &[],
                artifacts: recs,
                replay: None,
                date: &today,
                texts: store::texts_of(&arts),
            };
            let mut out = pipeline::run(&world, input);
            if out.decision == Decision::Accepted {
                // Exact bytes are what the chain covers: git must not convert line endings here (spec 2).
                let ga = store.dir.join(".gitattributes");
                if !ga.exists() {
                    store::write_atomic(&ga, b"* -text\n").map_err(|e| fail(e, 2))?;
                }
                store.append(&mut out, &bytes, &arts, None).map_err(|e| fail(e, 2))?;
            }
            let conts: Vec<String> = out.verdict.iter().flat_map(|v| v.continuities.iter().map(|c| c.continuity.clone())).collect();
            let extra = if out.decision == Decision::Accepted {
                format!("continuities consistent (checked): {}\n", conts.join(", "))
            } else {
                String::new()
            };
            done(render_outcome(&out, &c.title, &extra), outcome_json(&out, json!({"continuities": conts})), exit_of(out.decision))
        }
        "check" | "submit" => {
            need(3)?;
            let (bytes, c, arts) = read_contribution(Path::new(&a.pos[2]))?;
            let author = match a.flags.get("--as") {
                Some(x) => identity(x, false)?,
                None if cmd == "check" => identity(&c.author, false)?,
                None => return Err(usage("submit needs --as ID")),
            };
            if c.author != author {
                return Err(fail(format!("the contribution's author field is '{}' but it is submitted as '{author}'", c.author), 2));
            }
            // A submission holds the world's lock from reading the head to writing the result (spec 15).
            let lk = if cmd == "submit" { Some(lock(&store)?) } else { None };
            let (mut world, rebuilt) = if cmd == "submit" {
                (world_of(&store)?, lk.as_ref().map(|l| l.notices.clone()).unwrap_or_default())
            } else {
                let (w, n) = current_world(&store)?;
                (w, n.into_iter().collect())
            };
            with_texts(&store, &mut world, &c)?;
            let recs: Vec<_> = arts.iter().map(|x| x.0.clone()).collect();
            let today = store::today();
            let input = Input {
                contrib: &c,
                author: &author,
                approvals: &[],
                artifacts: recs,
                replay: None,
                date: &today,
                texts: store::texts_of(&arts),
            };
            let mut out = pipeline::run(&world, input);
            out.notes.extend(rebuilt);
            let mut extra = String::new();
            let mut ej = json!({});
            if c.base != world.canon.head() {
                extra += &format!("written against {}, verified against the current head {}\n", c.base, world.canon.head());
            }
            if cmd == "submit" {
                match out.decision {
                    Decision::Accepted => {
                        store.append(&mut out, &bytes, &arts, None).map_err(|e| fail(e, 2))?;
                    }
                    Decision::Pending => {
                        let id = store.park(&out, &author, &c.title, &bytes, &arts).map_err(|e| fail(e, 2))?;
                        let who = if out.class == authority::Class::C { "owner" } else { "steward:NAME" };
                        extra += &format!("parked as pending {id}; approve with: loreproof review WORLD {id} --as {who} approve\n");
                        ej = json!({"pending_id": id});
                    }
                    Decision::Rejected => {}
                }
            } else if out.decision != Decision::Rejected {
                extra += "dry run: nothing stored\n";
            }
            done(render_outcome(&out, &c.title, &extra), outcome_json(&out, ej), exit_of(out.decision))
        }
        "pending" => {
            need(2)?;
            world_of(&store)?;
            let ps: Vec<_> = store.list_pending().map_err(|e| fail(e, 2))?.into_iter().filter(|p| p.state == "open").collect();
            let mut s = String::new();
            for p in &ps {
                s += &format!(
                    "{}  class {}  by {}  {}  (submitted at head {})\n",
                    p.id,
                    p.class.word(),
                    p.author,
                    text::quoted(&p.title),
                    p.submitted_at_head
                );
                for r in p.class_reasons.iter().filter(|r| r.class > authority::Class::A) {
                    s += &format!("    {} line {}: {}    [{}]\n", r.class.word(), r.line, r.statement, r.reason);
                }
                for ap in &p.approvals {
                    s += &format!("    approved by {} ({})\n", ap.by, ap.assurance);
                }
            }
            if ps.is_empty() {
                s += "no pending contributions\n";
            }
            done(s, serde_json::to_value(&ps).unwrap_or_default(), 0)
        }
        "review-packet" => {
            need(3)?;
            let world = world_of(&store)?;
            let (text, j) = packet::packet(&store, &world, &a.pos[2]).map_err(|e| fail(e, 2))?;
            done(text, j, 0)
        }
        "review" => {
            need(4)?;
            let who = identity(a.flags.get("--as").ok_or_else(|| usage("review needs --as ID"))?, false)?;
            let lk = lock(&store)?;
            let mut meta = store.read_meta(&a.pos[2]).map_err(|e| fail(e, 2))?;
            if meta.state != "open" {
                return Err(fail(format!("{} is already {}", meta.id, meta.state), 2));
            }
            if !(who == "owner" || who.starts_with("steward:")) {
                return Err(fail("only a steward or the owner can review", 2));
            }
            let note = a.flags.get("--note").cloned().unwrap_or_default();
            if note.chars().any(text::control) {
                return Err(usage("--note is text without control or invisible format characters"));
            }
            match a.pos[3].as_str() {
                "reject" => {
                    meta.state = "rejected".into();
                    meta.notes.push(format!("rejected by {who}: {note}"));
                    store.write_meta(&meta).map_err(|e| fail(e, 2))?;
                    done(format!("REJECTED pending {} by {who}\n", meta.id), json!({"decision": "rejected", "id": meta.id}), 1)
                }
                "approve" => {
                    if who != "owner" && authority::party(&who) == authority::party(&meta.author) {
                        return Err(fail(
                            format!(
                                "{who} is the same party as the author {}: an author cannot approve their own contribution",
                                meta.author
                            ),
                            2,
                        ));
                    }
                    meta.approvals.push(Approval { by: who.clone(), assurance: "attested".into(), note, class: Some(meta.class) });
                    let file = store.pending_dir().join(&meta.id).join("contribution.lore");
                    let (bytes, c, arts) = read_contribution(&file)?;
                    store::same_author(&meta, &c).map_err(|e| fail(e, 2))?;
                    let mut world = world_of(&store)?;
                    with_texts(&store, &mut world, &c)?;
                    let recs: Vec<_> = arts.iter().map(|x| x.0.clone()).collect();
                    let today = store::today();
                    let input = Input {
                        contrib: &c,
                        author: &meta.author,
                        approvals: &meta.approvals,
                        artifacts: recs,
                        replay: None,
                        date: &today,
                        texts: store::texts_of(&arts),
                    };
                    let mut out = pipeline::run(&world, input);
                    out.notes.extend(lk.notices.clone());
                    let mut extra = format!(
                        "approved by {who} (attested: a reviewer's judgement, not a formal result); verified again against head {}\n",
                        world.canon.head()
                    );
                    // An approval approves the effect that was shown (spec 7.6): if the effect at the current head is another,
                    // nothing is applied, the record shows the new effect, and a new review is needed.
                    let changed = if out.decision == Decision::Rejected { vec![] } else { effect_changes(&meta, &out) };
                    if !changed.is_empty() {
                        extra = format!(
                            "NOT APPLIED: the effect at head {} differs from the one shown for review, which is what an approval approves: {}; the pending record now shows the new effect, the approvals given for the old one are set aside, and a new review is needed\n",
                            world.canon.head(),
                            changed.join("; ")
                        );
                        meta.notes.push(format!(
                            "at head {}, approval by {who} not applied: the effect changed ({})",
                            world.canon.head(),
                            changed.join("; ")
                        ));
                        meta.approvals.clear();
                        meta.class = out.class;
                        meta.class_reasons = out.class_reasons.clone();
                        meta.quarantine = out.quarantined.iter().map(|q| q.entry).collect();
                        meta.stale = out.stale.iter().map(|q| q.entry).collect();
                        store.write_meta(&meta).map_err(|e| fail(e, 2))?;
                        out.decision = Decision::Pending;
                        return done(
                            render_outcome(&out, &c.title, &extra),
                            outcome_json(&out, json!({"id": meta.id, "message": extra.trim_end(), "effect_changed": changed})),
                            3,
                        );
                    }
                    match out.decision {
                        Decision::Accepted => {
                            let v = store.append(&mut out, &bytes, &arts, Some(&meta.id)).map_err(|e| fail(e, 2))?;
                            meta.state = "accepted".into();
                            meta.entry = Some(v.entry);
                        }
                        Decision::Pending if out.class == authority::Class::C && who != "owner" => {
                            extra += "still pending: the steward's approval is recorded (attested), but class C needs the owner's approval, which is still required\n"
                        }
                        Decision::Pending => extra += "still pending: the approvals so far are not enough for its class\n",
                        // Nothing was decided, so the record stays open.
                        Decision::Rejected if out.exhausted => {}
                        Decision::Rejected => {
                            meta.state = "rejected".into();
                            meta.notes.push("rejected when verified again against the current head".into());
                        }
                    }
                    // Once the entry is in the log the command has done what it was asked (spec 2).
                    match store.write_meta(&meta) {
                        Err(e) if out.decision == Decision::Accepted => out.notes.push(format!(
                            "the entry is in the log; the pending record {} could not be updated ({e}): {}",
                            meta.id,
                            store::AFTER
                        )),
                        r => r.map_err(|e| fail(e, 2))?,
                    }
                    done(
                        render_outcome(&out, &c.title, &extra),
                        outcome_json(&out, json!({"id": meta.id, "message": extra.trim_end()})),
                        exit_of(out.decision),
                    )
                }
                _ => Err(usage("review takes approve or reject")),
            }
        }
        "status" => {
            need(2)?;
            let (world, st) = state_of(&store)?;
            let mut s = format!("head {}  chain {}\n", st.head, &st.chain_sha256[..16]);
            s += "continuities:\n";
            for c in &st.continuities {
                let n = world.canon.stmts_in(&c.name).len();
                let merging = if c.merges.is_empty() { String::new() } else { format!(", merging {}", c.merges.join(", ")) };
                let from = c.parent.as_ref().map(|p| format!(" (from {p}{merging})")).unwrap_or_default();
                s += &match c.retired_by {
                    Some(r) => format!("  {}{from}: retired by entry {r}; no longer evaluated, accepts no contributions\n", c.name),
                    None => format!("  {}{from}: {n} statements, consistent (checked) under a stored witness\n", c.name),
                };
            }
            let mut counts = std::collections::BTreeMap::new();
            for e in &st.entries {
                *counts.entry(e.status.word()).or_insert(0) += 1;
            }
            s += &format!("contributions: {}\n", counts.iter().map(|(k, v)| format!("{v} {k}")).collect::<Vec<_>>().join(", "));
            for e in st.entries.iter().filter(|e| matches!(e.status, canon::Status::Stale | canon::Status::Quarantined)) {
                s += &format!("  entry {} {} {} by {}\n", e.entry, e.status.word(), text::quoted(&e.title), e.author);
                for r in st.derived.reasons_of(e.entry) {
                    s += &format!("    {r}\n");
                }
            }
            let pending = store.list_pending().map_err(|e| fail(e, 2))?.into_iter().filter(|p| p.state == "open").count();
            s += &format!("pending: {pending}\n");
            let mut sj = serde_json::to_value(&st).unwrap_or_default();
            if let Some(o) = sj.as_object_mut() {
                // The stored witness is an audit record, not an answer about the world (spec 13.1).
                o.remove("witness");
            }
            done(s, json!({"state": sj, "pending": pending}), 0)
        }
        "query" => {
            need(3)?;
            let world = world_of(&store)?;
            let cont = cont_of(&a);
            let q = query::query(&world, &cont, &a.pos[2], a.flags.contains_key("--prove")).map_err(|e| fail(e, 2))?;
            let mut s = format!("{} answer(s) in {cont}:\n", q.answers.len());
            for an in &q.answers {
                let b: Vec<String> =
                    q.variables.iter().map(|v| format!("{v} = {}", an.bindings.get(v).cloned().unwrap_or_default())).collect();
                let mut flags = vec![an.assurance.clone()];
                if !an.relies_on_absence.is_empty() {
                    flags.push(format!("relies on nothing recorded for {}", an.relies_on_absence.join(", ")));
                }
                s += &format!("  {}    [{}]\n", if b.is_empty() { "yes".into() } else { b.join(", ") }, flags.join("; "));
                if let Some(c) = &an.certificate {
                    for l in c.lines() {
                        s += &format!("      {l}\n");
                    }
                }
            }
            s += &q.left_out.text("answer(s)");
            if !q.recorded_with_unknowns.is_empty() {
                s += &format!("recorded with unknowns, as written: {}\n", q.recorded_with_unknowns.join(", "));
            }
            for n in &q.notes {
                s += &format!("note: {n}\n");
            }
            done(s, serde_json::to_value(&q).unwrap_or_default(), 0)
        }
        "explain" | "prove" | "why-not" => {
            need(3)?;
            let world = world_of(&store)?;
            let cont = cont_of(&a);
            let atom = a.pos[2].trim().trim_end_matches('.').to_string();
            // An atom that does not parse, or a continuity that does not exist, is input that cannot be used, as for `query`.
            query::parse_atom(&atom).map_err(|e| fail(e, 2))?;
            if world.canon.cont(&cont).is_none() {
                return Err(fail(format!("continuity {cont} does not exist"), 2));
            }
            let limit = num(&a, "--limit")?.map_or(report::NODE_LIMIT, |n| n as usize);
            let f = query::find(&world, &cont, &atom, cmd == "prove", limit).map_err(|e| fail(e, 1))?;
            let code_open = if cmd == "why-not" { 0 } else { 1 };
            let notes_text = |notes: &[String]| notes.iter().map(|n| format!("note: {n}\n")).collect::<String>();
            match f {
                query::Found::Undeclared(msg) => Err(fail(msg, 2)),
                query::Found::Missing(msg) => done(format!("{msg}\n"), json!({"holds": false, "missing": msg}), code_open),
                query::Found::LeftOut { hangs_on, choices, notes } => {
                    let s = query::Found::left_out_text(&atom, &hangs_on, &choices);
                    let mut j = json!({"holds": Value::Null, "left_out": true, "hangs_on": hangs_on, "notes": notes});
                    if !choices.is_empty() {
                        j["choices"] = json!(choices);
                    }
                    done(format!("{s}\n{}", notes_text(&notes)), j, code_open)
                }
                query::Found::NotDecided { hangs_on, choices, notes } => {
                    let s = query::Found::not_decided_text(&atom, &hangs_on, &choices);
                    let mut j = json!({"holds": Value::Null, "not_decided": true, "hangs_on": hangs_on, "notes": notes});
                    if !choices.is_empty() {
                        j["choices"] = json!(choices);
                    }
                    done(format!("{s}\n{}", notes_text(&notes)), j, code_open)
                }
                query::Found::No { why_not, notes } => {
                    let mut s = format!("{atom} does not hold in {cont} under any values of the unknowns\n");
                    for l in &why_not {
                        s += &format!("  {l}\n");
                    }
                    s += &notes_text(&notes);
                    done(s, json!({"holds": false, "why_not": why_not, "notes": notes}), code_open)
                }
                query::Found::Holds { assurance, lines, json: tree, certificate, notes } => {
                    let aka = query::aka_lines(&world, &cont, &atom);
                    if cmd == "why-not" {
                        return done(
                            format!("{atom} holds in {cont} ({assurance}); use explain\n{}", notes_text(&notes)),
                            json!({"holds": true, "assurance": assurance, "notes": notes}),
                            0,
                        );
                    }
                    let mut s = format!("{atom} holds in {cont} ({assurance})\n");
                    for k in &aka {
                        s += &format!("  {k}: the kernel reads every name of it as one\n");
                    }
                    match (&certificate, cmd == "prove" || lines.is_empty()) {
                        (Some(c), true) => {
                            s += "certificate (accepted by the kernel's proof checker):\n";
                            s += c;
                        }
                        _ => {
                            for l in &lines {
                                s += &format!("{l}\n");
                            }
                        }
                    }
                    s += &notes_text(&notes);
                    done(
                        s,
                        json!({"holds": true, "assurance": assurance, "justification": tree, "certificate": certificate, "also_known_as": aka, "notes": notes}),
                        0,
                    )
                }
            }
        }
        "brief" => {
            need(3)?;
            let world = world_of(&store)?;
            let cont = cont_of(&a);
            // A year, or a time as reads show it (`?u+5`).
            let at = match a.flags.get("--at") {
                Some(t) if !t.starts_with('?') => Some(t.parse::<i64>().map_err(|_| usage("--at takes a year (an integer)"))?.to_string()),
                t => t.cloned(),
            };
            let b = query::brief(&world, &cont, &a.pos[2], at.as_deref(), a.flags.contains_key("--claims")).map_err(|e| fail(e, 2))?;
            let mut s = format!("{} : {} in {cont}\n", b.entity, b.sort.clone().unwrap_or_else(|| "(alleged)".into()));
            if !b.also_known_as.is_empty() {
                s += &format!(
                    "  also known as {} (same): the facts of every name are shown under {}\n",
                    b.also_known_as.join(", "),
                    b.shown_as
                );
            }
            for d in &b.declared {
                s += &format!("  declared at {d}\n");
            }
            s += "recorded (as written):\n";
            for r in &b.recorded {
                s += &format!(
                    "  {}    [{}]\n",
                    r["fact"].as_str().unwrap_or(""),
                    r["stated"].as_array().map(|x| x.iter().filter_map(|y| y.as_str()).collect::<Vec<_>>().join("; ")).unwrap_or_default()
                );
            }
            s += "derived, in every completion of the unknowns (checked):\n";
            for d in &b.derived {
                let t = d.get("T").and_then(|t| t.as_str()).map(|t| format!("  T: {t}")).unwrap_or_default();
                let p = if d["assurance"] == "proved" { "    [proved: a certificate the kernel accepted]" } else { "" };
                s += &format!("  {}{}{p}\n", d["fact"].as_str().unwrap_or(""), t);
            }
            for l in &b.left_out {
                let strs = |k: &str| -> Vec<String> {
                    l[k].as_array().map(|x| x.iter().filter_map(|y| y.as_str().map(str::to_string)).collect()).unwrap_or_default()
                };
                let left = query::LeftOut {
                    count: l["count"].as_u64().unwrap_or(0) as usize,
                    hangs_on: strs("hangs_on"),
                    choices: strs("choices"),
                    symbolic: l["symbolic"] == true,
                    not_decided: l["not_decided"].as_u64().unwrap_or(0) as usize,
                };
                s += &left.text(&format!("{} fact(s)", l["predicate"].as_str().unwrap_or("")));
            }
            for c in &b.candidate_of {
                let still = match &c["still_feasible"] {
                    Value::Bool(true) => "; still feasible",
                    Value::Bool(false) => "; no longer feasible",
                    Value::String(_) => "; whether it is still feasible is not decided",
                    _ => "",
                };
                s += &format!(
                    "candidate of {}{}{still}\n",
                    c["unknown"].as_str().unwrap_or(""),
                    if c["sealed"] == true { " (sealed)" } else { "" }
                );
            }
            for c in &b.claim_sets {
                let name = c["claim_set"].as_str().unwrap_or("");
                match c["content"].as_array() {
                    // With --claims: each line about it, attributed, with its computed status (spec 6.1).
                    Some(lines) => {
                        s += &format!("claim set {name} (entry {}) says, about it:\n", c["entry"]);
                        for f in lines {
                            let word = match (f["status"].as_str(), f["vacuously"] == true) {
                                (Some(w), true) => format!("{w} (vacuously)"),
                                (Some(w), false) => w.to_string(),
                                _ => String::new(),
                            };
                            let a = f["assurance"].as_str().map(|a| format!(" ({a})")).unwrap_or_default();
                            s += &format!("  {}  {word}{a}    [{}]\n", f["fact"].as_str().unwrap_or(""), f["note"].as_str().unwrap_or(""));
                        }
                    }
                    None => s += &format!("claim set {name} mentions it in {} line(s) (not shown; use --claims)\n", c["mentions"]),
                }
            }
            for n in &b.notes {
                s += &format!("note: {n}\n");
            }
            s += &format!("note: {}\n", b.note);
            done(s, serde_json::to_value(&b).unwrap_or_default(), 0)
        }
        "vocab" => {
            if !(2..=3).contains(&a.pos.len()) {
                return Err(usage("vocab takes WORLD [NAME]"));
            }
            let world = world_of(&store)?;
            let (s, j) = inspect::vocab(&world, &store, a.pos.get(2).map(String::as_str)).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "blind" => {
            need(3)?;
            let world = world_of(&store)?;
            let n: u32 = a.pos[2].parse().map_err(|_| usage("blind takes an entry number"))?;
            let (s, j) = inspect::blind(&world, &store, n).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "unknowns" => {
            need(2)?;
            let world = world_of(&store)?;
            let (s, j) = inspect::unknowns(&world, &cont_of(&a)).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "proposals" => {
            need(2)?;
            let world = world_of(&store)?;
            let (s, j) = inspect::proposals(&world);
            done(s, j, 0)
        }
        "accounts" => {
            need(2)?;
            let world = world_of(&store)?;
            let cont = cont_of(&a);
            let acc = hypo::accounts(&world.canon, &cont).map_err(|e| fail(e, 2))?;
            done(accounts_text(&acc), serde_json::to_value(&acc).unwrap_or_default(), 0)
        }
        "suppose" => {
            if a.pos.len() < 3 {
                return Err(usage("suppose takes WORLD and one or more claim sets"));
            }
            let world = world_of(&store)?;
            let cont = cont_of(&a);
            let (s, j) = suppose(&world, &cont, &a.pos[2..], a.flags.get("--query").map(String::as_str), a.flags.contains_key("--prove"))
                .map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "strands" => {
            need(4)?;
            let world = world_of(&store)?;
            let (s, j) = query::strands(&world, &a.pos[2], &a.pos[3]).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "telling" => {
            need(2)?;
            let world = world_of(&store)?;
            let (s, j) = telling::list(&world);
            done(s, j, 0)
        }
        "history" => {
            need(3)?;
            let world = world_of(&store)?;
            let (s, j) = history::history(&world, a.pos[2].trim().trim_end_matches('.')).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "diff" => {
            need(3)?;
            let world = world_of(&store)?;
            let (s, j) = inspect::diff(&world, &a.pos[2]).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "coverage" => {
            need(2)?;
            let world = world_of(&store)?;
            let (s, j) = inspect::coverage(&world).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "repair-plan" => {
            need(3)?;
            let world = world_of(&store)?;
            let n: u32 = a.pos[2].parse().map_err(|_| usage("repair-plan takes an entry number"))?;
            let (s, j) = packet::repair_plan(&world, n).map_err(|e| fail(e, 2))?;
            done(s, j, 0)
        }
        "attest" => {
            need(3)?;
            let who = identity(a.flags.get("--as").ok_or_else(|| usage("attest needs --as reviewer:NAME"))?, true)?;
            let n: u32 = a.pos[2].parse().map_err(|_| usage("attest takes an entry number"))?;
            let art = a.flags.get("--artifact").ok_or_else(|| usage("attest needs --artifact PATH"))?;
            let file = a.flags.get("--claims-file");
            let tell = a.flags.get("--telling");
            if file.is_none() && tell.is_none() {
                return Err(usage("attest needs --claims FILE or --telling FILE"));
            }
            let lk = lock(&store)?;
            let world = world_of(&store)?;
            let note: String = lk.notices.iter().map(|n| format!("note: {n}\n")).collect();
            let (s, j) = attest::attest(
                &store,
                &world,
                n,
                art,
                file.map(Path::new),
                tell.map(Path::new),
                &who,
                a.flags.get("--in").map(String::as_str),
            )
            .map_err(|e| fail(e, 2))?;
            done(note + &s, j, 0)
        }
        "replay" => {
            need(2)?;
            if !store.exists() {
                return Err(no_world(&store));
            }
            // A world that is refused is input that cannot be used (exit 2), like one that cannot be read; 1 is a difference.
            store.refuse_unsafe().map_err(|e| fail(e, 2))?;
            let failed = |what: &str, e: store::Failed| fail(format!("{what}: {}", e.msg), if e.differs { 1 } else { 2 });
            // The whole log, whatever head `state.json` records (spec 2); with --write, under the lock.
            let (write, upgrade) = (a.flags.contains_key("--write"), a.flags.contains_key("--upgrade"));
            if upgrade && !write {
                return Err(usage("--upgrade rewrites the log, so it goes with --write"));
            }
            let _lk = if write { Some(store.acquire().map_err(lock_failed)?) } else { None };
            let stale = if write { store.stale_state().map_err(|e| fail(e, 2))? } else { None };
            let disk_state = store.read_state().ok();
            let mut r = store.replay().map_err(|e| failed("replay failed", e))?;
            let mut s = String::new();
            if r.legacy {
                s += "note: this world was written before the log's hash chain covered each entry's decision record (format 1): its verdicts are not covered by the chain, and it was replayed under the earlier rules, read-only\n";
            }
            let mut upgraded = vec![];
            if upgrade && (r.legacy || !r.diffs.is_empty()) {
                s += &r.log.iter().map(|l| format!("{l}\n")).collect::<String>();
                upgraded = store.upgrade().map_err(|e| fail(format!("upgrade failed: {e}"), 2))?;
                s += &upgraded.iter().map(|l| format!("{l}\n")).collect::<String>();
                r = store.replay().map_err(|e| failed("replay after the upgrade failed", e))?;
            } else if upgrade {
                s += "note: the log is in the current format and reproduced; nothing to upgrade\n";
            }
            let rebuilt = store::state_json(&r.state);
            let disk = std::fs::read_to_string(store.dir.join("state.json")).ok();
            let exact = disk.as_deref() == Some(rebuilt.as_str());
            // The versions that wrote a state are information: the same state written by another version is the same.
            let older = disk_state.as_ref().is_some_and(|x| x.gate != pipeline::GATE);
            let same = exact || disk_state.as_ref().is_some_and(|x| x.reproduces(&r.state));
            // Entries that are not reproduced (in format 1, what the current rules would decide differently, is only listed).
            let failing = !r.legacy && !r.diffs.is_empty();
            // A state this gate does not reproduce the log of is written only when that was asked for, with --upgrade.
            let rewrite = write && !exact && (!failing || upgrade);
            if rewrite {
                store::write_atomic(&store.dir.join("state.json"), rebuilt.as_bytes()).map_err(|e| fail(e, 2))?;
            }
            if write && (same || rewrite) {
                s += &store.reconcile_pending().map_err(|e| fail(e, 2))?.iter().map(|n| format!("note: {n}\n")).collect::<String>();
            }
            s += &r.log.iter().map(|l| format!("{l}\n")).collect::<String>();
            if !upgraded.is_empty() {
                s += &format!("upgraded: the log is in format {}, as this gate derives it\n", pipeline::FORMAT);
            }
            s += &match (same, disk.is_some(), older) {
                (true, ..) if exact => "state.json reproduced byte for byte\n".to_string(),
                (true, _, false) => {
                    format!(
                        "state.json reproduced, but not byte for byte{}\n",
                        if rewrite { "; rewritten" } else { " (replay --write rewrites it)" }
                    )
                }
                (true, ..) => {
                    format!("state.json reproduced; it was written by another gate version{}\n", if rewrite { "; rewritten" } else { "" })
                }
                (false, ..) if !upgraded.is_empty() => "state.json rewritten for the upgraded log\n".to_string(),
                (false, false, _) => {
                    format!(
                        "state.json was missing{}\n",
                        if rewrite {
                            "; rebuilt from the log"
                        } else if failing {
                            ""
                        } else {
                            " (replay --write rebuilds it)"
                        }
                    )
                }
                (false, true, true) => format!(
                    "state.json was written by another gate version and differs from the state this version rebuilds{}\n",
                    if rewrite {
                        "; rewritten"
                    } else if failing {
                        ""
                    } else {
                        " (replay --write rewrites it)"
                    }
                ),
                (false, true, false) => format!(
                    "state.json differs from the state rebuilt from the whole log (it records head {}; the log has {} entries){}\n",
                    disk_state.as_ref().map_or(0, |x| x.head),
                    r.state.head,
                    if rewrite { "; rewritten" } else { "" }
                ),
            };
            if !r.diffs.is_empty() {
                let n = r.diffs.len();
                let (entries, differ) = if n == 1 { ("entry", "differs") } else { ("entries", "differ") };
                s += &if r.legacy {
                    format!("{n} {entries} accepted by another gate version would be classed or decided differently by the current rules (not changed):\n")
                } else {
                    format!("{n} {entries} {differ}: what the verdict records is not what its log gives, or its approvals do not suffice, or an identity in its records is not one that can act there, under the rules of this gate:\n")
                };
                for (n, version, ds) in &r.diffs {
                    s += &format!("  entry {n} (accepted by {version}):\n");
                    for d in ds {
                        s += &format!("    {d}\n");
                    }
                }
            }
            let dj: Vec<Value> = r.diffs.iter().map(|(n, v, d)| json!({"entry": n, "gate": v, "differences": d})).collect();
            let state_ok = same || (rewrite && (stale.is_some() || !upgraded.is_empty())) || (r.legacy && !write);
            let ok = state_ok && !failing;
            done(
                s,
                json!({"entries": r.log, "state_reproduced": same, "state_missing": disk.is_none(), "state_from_other_version": older, "format": if r.legacy { 1 } else { pipeline::FORMAT }, "upgraded": upgraded, "would_differ": dj}),
                if ok { 0 } else { 1 },
            )
        }
        "" => Err(usage("")),
        _ => Err(usage(&format!("unknown command {cmd}"))),
    }
}

/// The text of `accounts` (spec 6.4).
fn accounts_text(acc: &hypo::Accounts) -> String {
    let mut s =
        format!("accounts in {} (each claim set supposed true: hypotheses, not canon; nothing here enters canon)\n", acc.continuity);
    if acc.singles.is_empty() {
        s += "no claim sets\n";
    }
    s += "alone:\n";
    for t in &acc.singles {
        s += &format!("  {}: {}\n", t.claim_sets.join(", "), t.word());
        if !t.tenable() {
            s += &t.render("    ");
        } else {
            for u in &t.unsupported {
                s += &format!("    unsupported (missing): {u}\n");
            }
        }
    }
    s += &format!("pairs that cannot be true together ({}):\n", acc.pairs.len());
    for t in &acc.pairs {
        s += &format!("  {}: {}\n", t.claim_sets.join(" + "), t.word());
        s += &t.render("    ");
    }
    if !acc.undecided.is_empty() {
        s += &format!("pairs not decided, neither a clash nor a compatibility, and in no dispute ({}):\n", acc.undecided.len());
        for t in &acc.undecided {
            s += &format!("  {}: {}\n", t.claim_sets.join(" + "), t.word());
            s += &t.render("    ");
        }
    }
    s += &format!("disputes: claim sets grouped by the clashes that connect them ({}):\n", acc.disputes.len());
    for (k, d) in acc.disputes.iter().enumerate() {
        s += &format!("  dispute {}: {}\n", k + 1, d.claim_sets.join(", "));
        match &d.families {
            Some(fs) => {
                s += &format!("    families: the largest sets of its claim sets that can be true together ({}):\n", fs.len());
                for f in fs {
                    s += &format!("      {{{}}}\n", f.join(", "));
                }
            }
            None => s += "    families: not computed\n",
        }
    }
    if !acc.compatible_with_all.is_empty() {
        s += &format!("compatible with every family (they clash with nothing): {}\n", acc.compatible_with_all.join(", "));
    }
    if !acc.not_decided.is_empty() {
        s += &format!("clash with nothing decided, with a pair not decided: {}\n", acc.not_decided.join(", "));
    }
    for n in &acc.notes {
        s += &format!("note: {n}\n");
    }
    s += "this says which accounts can be true, alone and together; it does not choose between tenable accounts\n";
    s
}

/// `suppose S ... [--query BODY]` (spec 6.4): every line says that it holds under the hypothesis and names the claim
/// sets supposed; no answer carries an assurance word.
fn suppose(world: &pipeline::World, cont: &str, names: &[String], body: Option<&str>, prove: bool) -> Result<(String, Value), String> {
    let sp = hypo::Space::new(&world.canon, cont)?;
    let which = hypo::resolve(&sp, names)?;
    let label = which.iter().map(|&i| sp.names[i].clone()).collect::<Vec<_>>().join(", ");
    let pre = format!("under the hypothesis {label}: ");
    let t = sp.suppose(&which);
    let mut s = format!("{pre}supposing {label} true in {cont} (a hypothesis: not canon, and nothing in canon can read it)\n");
    s += &format!("{pre}the hypothesis is {}\n", t.word());
    for l in t.render("").lines() {
        s += &format!("{pre}{l}\n");
    }
    let mut j = json!({"supposed": t.claim_sets, "continuity": cont, "hypothesis": t});
    let Some(body) = body else { return Ok((s, j)) };
    if !t.tenable() {
        s += &format!("{pre}no answers: the hypothesis is not tenable, and from a hypothesis that cannot be true anything follows\n");
        j["answers"] = json!([]);
        return Ok((s, j));
    }
    // Under each tenable case of its or and if lines; an answer is shown when it holds under all of them.
    let cases = sp.tenable_cases(&which);
    let mut outs = vec![];
    for c in &cases {
        outs.push(query::query_with(world, cont, body, prove, &sp.statements(&which, c))?);
    }
    let Some(first) = outs.first() else { return Ok((s, j)) };
    let key = |a: &query::Answer| a.bindings.clone();
    let shown: Vec<&query::Answer> =
        first.answers.iter().filter(|a| outs.iter().all(|o| o.answers.iter().any(|b| key(b) == key(a)))).collect();
    let varying = outs.iter().flat_map(|o| o.answers.iter()).map(key).collect::<std::collections::BTreeSet<_>>().len() - shown.len();
    s += &format!("{pre}{} answer(s) to {body}:\n", shown.len());
    let mut aj = vec![];
    for an in &shown {
        let b: Vec<String> = first.variables.iter().map(|v| format!("{v} = {}", an.bindings.get(v).cloned().unwrap_or_default())).collect();
        let basis = if an.certificate.is_some() {
            "a certificate accepted by the kernel against the hypothesis view"
        } else if an.assurance == "proved" {
            "every completion, by a certificate accepted against the hypothesis view"
        } else {
            "every completion of the hypothesis view"
        };
        s += &format!("{pre}{}    [holds under the hypothesis: {basis}]\n", if b.is_empty() { "yes".into() } else { b.join(", ") });
        if let Some(c) = &an.certificate {
            for l in c.lines() {
                s += &format!("{pre}    {l}\n");
            }
        }
        aj.push(json!({"bindings": an.bindings, "holds": "under the hypothesis", "basis": basis, "certificate": an.certificate}));
    }
    for l in first.left_out.text("answer(s)").lines() {
        s += &format!("{pre}{l}\n");
    }
    if varying > 0 {
        s += &format!("{pre}left out: {varying} answer(s) that hold under some cases of its or and if lines and not others\n");
    }
    for n in &first.notes {
        s += &format!("{pre}note: {n}\n");
    }
    j["answers"] = json!(aj);
    j["left_out"] = json!({"count": first.left_out.count, "not_decided": first.left_out.not_decided, "hangs_on": first.left_out.hangs_on, "between_cases": varying});
    j["notes"] = json!(first.notes);
    Ok((s, j))
}

fn main() {
    use std::io::Write;
    let args: Vec<Result<String, std::ffi::OsString>> = std::env::args_os().skip(1).map(std::ffi::OsString::into_string).collect();
    let json_mode = args.iter().any(|a| a.as_deref() == Ok("--json"));
    let raw: Result<Vec<String>, _> = args.into_iter().collect();
    let d = match raw {
        Ok(raw) => run(&raw).unwrap_or_else(|d| d),
        Err(a) => usage(&format!("the argument {a:?} is not valid UTF-8")),
    };
    // Output to a pipe that was closed (`loreproof ... | head`) ends quietly: what could not be written is dropped.
    if json_mode {
        let _ = writeln!(std::io::stdout().lock(), "{}", serde_json::to_string_pretty(&d.json).unwrap_or_default());
    } else if [2, NO_WORLD, LOCKED].contains(&d.code) {
        let _ = write!(std::io::stderr().lock(), "{}", d.text);
    } else {
        let _ = write!(std::io::stdout().lock(), "{}", d.text);
    }
    let _ = std::io::stdout().flush();
    if std::env::var_os("LP_TIME").is_some() {
        let _ = writeln!(std::io::stderr(), "kernel checks: {}", just::CHECKS.load(std::sync::atomic::Ordering::Relaxed));
        if let Ok(m) = just::PARTS.lock() {
            for (k, (t, c, n)) in m.iter() {
                let _ = writeln!(std::io::stderr(), "{k}: {t:?}, {c} checks, {n} calls");
            }
        }
    }
    std::process::exit(d.code)
}
