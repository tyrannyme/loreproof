//! Resource bounds of explanations: the findings of the kernel audits that concern them, at sizes that would exceed
//! these bounds by far if the old behaviour came back. Each `lpx` run has a time bound generous enough for a debug
//! build and, on Linux, an address-space cap (`ulimit -v`). macOS does not let a process lower its address-space limit
//! and Windows has no `ulimit`, so there the time bounds are the check.
use loreproof_explain::{check_json, Justifier};
use loreproof_kernel::{check, load, Checked, DEFAULT_MAX_WORK};
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

fn file(name: &str, text: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).unwrap();
    path
}

/// Runs `lpx` with an address-space cap in KiB (Linux only, see above); returns exit status, standard output and wall
/// time.
fn lpx(cap_kib: u64, args: &[&str], files: &[PathBuf]) -> (Option<i32>, String, Duration) {
    let start = Instant::now();
    let mut cmd = if cfg!(target_os = "linux") {
        let mut c = Command::new("sh");
        c.arg("-c").arg(format!("ulimit -v {cap_kib} && exec \"$@\"")).arg("sh").arg(env!("CARGO_BIN_EXE_lpx"));
        c
    } else {
        Command::new(env!("CARGO_BIN_EXE_lpx"))
    };
    let out = cmd.args(args).args(files).output().unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap(), start.elapsed())
}

fn chain(n: usize) -> String {
    let mut s = String::from("pred e(int, int). pred t(int).\n");
    for i in 0..n {
        s += &format!("e({i}, {}).\n", i + 1);
    }
    s + "t(0) :- e(0, _).\nt(Y) :- t(X), e(X, Y).\nconstraint c(X) :- t(X).\n"
}

/// A 20,000-step chain (the 1.2 audit's 5,000-step one needed more than 3.6 GB) explained in 1 GB.
#[test]
fn long_chain_explanations_are_linear() {
    let (code, json, t) = lpx(1_000_000, &["check", "--json"], &[file("chain.lore", &chain(20_000))]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(20), "{t:?}");
    // One expanded rule node per derived atom over the whole output; each later violation refers back with `seen`.
    assert_eq!(json.matches("\"kind\": \"rule\"").count(), 20_001);
    assert_eq!(json.matches("\"kind\": \"seen\"").count(), 20_000);
}

/// 4,000 copies of a fact with an unknown (393 MB before 1.2) are one fact, and a fact node lists one source.
#[test]
fn duplicate_facts_with_unknowns() {
    let mut s = String::from("pred p(int). pred q(int). unknown ?u : int in [0, 0].\n");
    s += &"p(?u).\n".repeat(4000);
    s += &(0..4000).map(|i| format!("q({i}).\n")).collect::<String>();
    s += "constraint c(Y) :- q(Y), p(X).\n";
    let (code, json, t) = lpx(150_000, &["check", "--json", "--witness"], &[file("dup.w", "?u = 0."), file("dup.lore", &s)]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(10), "{t:?}");
    assert_eq!(json.matches("\"sources\": [\"p(?u)\"]").count(), 4000);
}

/// Finding A of the 2.0 audit: one derivation per derived fact was recorded, with its body rows, so a rule with
/// 20,000 body atoms over 30,000 facts (389 KB) needed 8·K·M bytes and aborted after a failed 2.6 GB allocation.
/// Nothing is recorded now; `lpx` explains on request, in memory proportional to what is asked: nothing without a
/// violation, one instance of 20,001 atoms with one.
#[test]
fn wide_derivations_are_explained_on_request() {
    let mut s = String::from("pred a(). a(). pred v(int). pred big(int).\n");
    s += &(1..=30_000).map(|i| format!("v({i}).\n")).collect::<String>();
    s += &format!("big(X) :- {}v(X).\n", "a(), ".repeat(20_000));
    let (code, json, t) = lpx(400_000, &["check", "--json"], &[file("wide_a.lore", &s)]);
    assert_eq!((code, json.as_str()), (Some(0), "{\"status\": \"consistent\", \"errors\": [], \"violations\": []}\n"));
    assert!(t < Duration::from_secs(20), "{t:?}");
    let (code, json, t) = lpx(400_000, &["check", "--json"], &[file("wide_a1.lore", &format!("{s}constraint c() :- big(7).\n"))]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(20), "{t:?}");
    assert_eq!(json.matches("\"kind\": \"rule\"").count(), 1);
    assert_eq!(json.matches("{\"kind\": \"fact\", \"atom\": \"a()\", \"sources\": [\"a()\"]}").count(), 20_000);
    assert!(json.contains("{\"kind\": \"fact\", \"atom\": \"v(7)\", \"sources\": [\"v(7)\"]}"));
}

/// Explaining has its own budget, the same `--max-work`; exceeding it is the error `resource`, which no two
/// implementations are compared on.
#[test]
fn explaining_within_a_budget() {
    let view = load(&[("c.lore".into(), chain(50).into_bytes())]).unwrap();
    let r = check(&view, None, None, DEFAULT_MAX_WORK);
    let (json, code) = check_json(&r, true, 20);
    assert_eq!(code, 2);
    assert!(json.starts_with("{\"status\": \"error\", \"errors\": [{\"code\": \"resource\", "), "{json}");
    assert!(json.ends_with("\"violations\": [], \"facts\": []}\n"), "{json}");
    assert_eq!(check_json(&r, false, DEFAULT_MAX_WORK).1, 1);
}

/// JSON keys: `errors` and `violations` always present; `facts` exactly with `--dump`, empty on error.
#[test]
fn json_keys() {
    // The file name holds a newline, which must not break the one line. Windows allows no newline in a file name, so
    // there the name reaches the explainer as a file it cannot open (an `io` error), and the line must hold it the same.
    let name = "bad\nerror name x.lore";
    let (forged, error) =
        if cfg!(windows) { (PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name), "io") } else { (file(name, "sort s. p(a)."), "name") };
    let (code, json, _) = lpx(200_000, &["check", "--json", "--dump"], std::slice::from_ref(&forged));
    assert_eq!(code, Some(2));
    assert!(
        json.starts_with(&format!("{{\"status\": \"error\", \"errors\": [{{\"code\": \"{error}\", \"message\": \""))
            && json.ends_with(", \"violations\": [], \"facts\": []}\n")
            && json.lines().count() == 1,
        "{json}"
    );
    let ok = file("ok.lore", "pred p(int). p(1).");
    let (_, json, _) = lpx(200_000, &["check", "--json"], std::slice::from_ref(&ok));
    assert_eq!(json, "{\"status\": \"consistent\", \"errors\": [], \"violations\": []}\n");
    let (_, json, _) = lpx(200_000, &["check", "--json", "--dump"], &[ok]);
    assert_eq!(json, "{\"status\": \"consistent\", \"errors\": [], \"violations\": [], \"facts\": [\"p(1)\"]}\n");
}

/// The justifier threads one `seen` set through several calls; a fresh one justifies an atom in full.
#[test]
fn justifier_sharing() {
    let view = load(&[("c.lore".into(), chain(50).into_bytes())]).unwrap();
    let Checked { model: m, violations: vs, .. } = check(&view, None, None, DEFAULT_MAX_WORK).unwrap();
    let mut shared = Justifier::new(&m, DEFAULT_MAX_WORK);
    let sizes: Vec<usize> = vs.iter().map(|v| shared.tree(v.pred, v.row).unwrap().nodes.len()).collect();
    // 51 roots, each with one slot for its t atom; t(0) has one body slot, every other t atom two, each expanded once.
    assert_eq!(sizes.iter().sum::<usize>(), 51 + 51 + 1 + 50 * 2);
    let last = vs.iter().find(|v| v.atom == "c(50)").unwrap();
    assert_eq!(Justifier::new(&m, DEFAULT_MAX_WORK).tree(last.pred, last.row).unwrap().nodes.len(), 1 + 51 * 2);
}
