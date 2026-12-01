//! Regression tests for the findings of the 1.2 audit, at sizes that would exceed these bounds by far if the old
//! quadratic or cubic behaviour came back. Each `lpk` run has an address-space cap (`ulimit -v`) and a time bound
//! generous enough for a debug build.
use loreproof_kernel::{check, load, verify, Checked, Justifier, DEFAULT_MAX_WORK};
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

fn file(name: &str, text: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).unwrap();
    path
}

/// Runs `lpk` with an address-space cap in KiB; returns exit status, standard output and wall time.
fn lpk(cap_kib: u64, args: &[&str], files: &[PathBuf]) -> (Option<i32>, String, Duration) {
    let start = Instant::now();
    let out = Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -v {cap_kib}; exec \"$@\""))
        .arg("sh")
        .arg(env!("CARGO_BIN_EXE_lpk"))
        .args(args)
        .args(files)
        .output()
        .unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap(), start.elapsed())
}

fn chain(n: usize) -> String {
    let mut s = String::from("pred e(int, int). pred t(int).\n");
    for i in 0..n {
        s += &format!("e({i}, {}).\n", i + 1);
    }
    s + "t(0) :- e(0, _).\nt(Y) :- t(X), e(X, Y).\nconstraint c(X) :- t(X).\n"
}

/// A 20,000-step chain (the audit's 5,000-step one needed more than 3.6 GB) in text and JSON mode, in 1 GB.
#[test]
fn long_chain_explanations_are_linear() {
    let f = file("chain.lore", &chain(20_000));
    let (code, text, t) = lpk(1_000_000, &["check"], std::slice::from_ref(&f));
    assert_eq!((code, text.lines().count()), (Some(1), 20_002));
    assert!(t < Duration::from_secs(10), "{t:?}");
    let (code, json, t) = lpk(1_000_000, &["check", "--json"], &[f]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(10), "{t:?}");
    // One expanded rule node per derived atom over the whole output; each later violation refers back with `seen`.
    assert_eq!(json.matches("\"kind\": \"rule\"").count(), 20_001);
    assert_eq!(json.matches("\"kind\": \"seen\"").count(), 20_000);
}

/// 4,000 copies of a fact with an unknown (393 MB before) are one fact, and a fact node lists one source.
#[test]
fn duplicate_facts_with_unknowns() {
    let mut s = String::from("pred p(int). pred q(int). unknown ?u : int in [0, 0].\n");
    s += &"p(?u).\n".repeat(4000);
    s += &(0..4000).map(|i| format!("q({i}).\n")).collect::<String>();
    s += "constraint c(Y) :- q(Y), p(X).\n";
    let (code, json, t) = lpk(150_000, &["check", "--json", "--witness"], &[file("dup.w", "?u = 0."), file("dup.lore", &s)]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(10), "{t:?}");
    assert_eq!(json.matches("\"sources\": [\"p(?u)\"]").count(), 4000);
}

/// A negative cycle through 3,200 predicates (a 1,600-cycle took 7.7 s before).
#[test]
fn stratification_is_linear() {
    let n = 3200;
    let mut s = String::from("pred b(int). b(1).\n");
    for i in 0..n {
        s += &format!("pred a{i}(int).\n");
    }
    for i in 0..n - 1 {
        s += &format!("a{i}(X) :- b(X), a{}(X).\n", i + 1);
    }
    let (code, out, t) = lpk(200_000, &["check"], &[file("negcycle.lore", &format!("{s}a{}(X) :- b(X), not a0(X).\n", n - 1))]);
    assert_eq!(
        (code, out.lines().nth(1).map(|l| l.split(' ').take(2).collect::<Vec<_>>())),
        (Some(2), Some(vec!["error", "unstratified"]))
    );
    assert!(t < Duration::from_secs(3), "{t:?}");
    // The same chain closed positively is stratified, and evaluates.
    let (code, _, t) = lpk(200_000, &["check"], &[file("poscycle.lore", &format!("{s}a{}(X) :- b(X), a0(X).\n", n - 1))]);
    assert_eq!(code, Some(0));
    assert!(t < Duration::from_secs(3), "{t:?}");
}

/// A constraint with 3,200 positive atoms (1,600 took 11.7 s and 588 MB before).
#[test]
fn join_planning_is_quadratic_at_most() {
    let atoms: Vec<String> = (0..3200).map(|i| format!("p(A{i})")).collect();
    let (code, _, t) =
        lpk(200_000, &["check"], &[file("widecon.lore", &format!("pred p(int). p(0).\nconstraint c() :- {}.\n", atoms.join(", ")))]);
    assert_eq!(code, Some(1));
    assert!(t < Duration::from_secs(5), "{t:?}");
}

fn wide_join(k: usize) -> String {
    let atoms: Vec<String> = (0..k).map(|i| format!("p(A{i})")).collect();
    format!("pred p(int).\n{}\nconstraint c() :- {}.\n", (0..10).map(|i| format!("p({i}).")).collect::<String>(), atoms.join(", "))
}

/// A million bindings with one head tuple run in a small memory bound (7 atoms took 275 MB before), and
/// a 40-atom join ends in `resource` within its budget instead of exhausting the machine.
#[test]
fn wide_joins_are_bounded() {
    let (code, out, _) = lpk(60_000, &["check"], &[file("wide6.lore", &wide_join(6))]);
    assert_eq!((code, out.as_str()), (Some(1), "status violations\nviolation c()\n"));
    let (code, out, t) = lpk(60_000, &["check", "--max-work", "20000000"], &[file("wide40.lore", &wide_join(40))]);
    assert_eq!((code, out.lines().nth(1).map(|l| l.starts_with("error resource "))), (Some(2), Some(true)));
    assert!(t < Duration::from_secs(20), "{t:?}");
    // The budget is a parameter of the library's `check`.
    let view = load(&[("w.lore".into(), wide_join(3).into_bytes())]).unwrap();
    assert_eq!(check(&view, None, None, 500).err().map(|e| e.code), Some("resource"));
    assert!(check(&view, None, None, DEFAULT_MAX_WORK).is_ok());
}

/// 200 guards of one rule instance over a chain of 300 `before` facts share one difference graph.
#[test]
fn proof_guards_share_one_graph() {
    let n = 300;
    let mut v = String::from("pred p(). p().\n");
    for i in 0..=n {
        v += &format!("unknown ?t{i} : time in [0, 100000].\n");
    }
    let using: Vec<String> = (0..n).map(|i| format!("before(?t{i},?t{},1)", i + 1)).collect();
    v += &using.iter().map(|b| format!("{b}.\n")).collect::<String>();
    let guards: Vec<String> = (1..=200).map(|k| format!("?t0 + {} <= ?t{n}", k % n)).collect();
    v += &format!("constraint late() :- p(), {}.\n", guards.join(", "));
    let proof =
        format!("proof x: violation late().\n 1: fact p().\n 2: derive violation late() from 1 using {}.\nqed.\n", using.join(", "));
    let view = load(&[("v.lore".into(), v.into_bytes())]).unwrap();
    let start = Instant::now();
    assert_eq!(verify(&view, "p", proof.as_bytes()).unwrap()[0].1, Ok(()));
    assert!(start.elapsed() < Duration::from_secs(5), "{:?}", start.elapsed());
}

/// One-line messages, the lexical whitespace set, JSON keys, error positions.
#[test]
fn output_hygiene() {
    // A file name with a newline cannot forge a second output line.
    let forged = file("bad\nerror name x.lore", "sort s. p(a).");
    let (code, text, _) = lpk(200_000, &["check"], std::slice::from_ref(&forged));
    assert_eq!(code, Some(2));
    assert_eq!(text.lines().count(), 2, "{text}");
    assert!(text.lines().nth(1).unwrap().starts_with("error name ") && text.contains("bad?error name x.lore"));
    // JSON: `errors` and `violations` always present; `facts` exactly with --dump, empty on error.
    let (_, json, _) = lpk(200_000, &["check", "--json", "--dump"], std::slice::from_ref(&forged));
    assert!(
        json.starts_with("{\"status\": \"error\", \"errors\": [{\"code\": \"name\", ")
            && json.ends_with(", \"violations\": [], \"facts\": []}\n")
    );
    let ok = file("ok.lore", "pred p(int). p(1).");
    let (_, json, _) = lpk(200_000, &["check", "--json"], std::slice::from_ref(&ok));
    assert_eq!(json, "{\"status\": \"consistent\", \"errors\": [], \"violations\": []}\n");
    let (_, json, _) = lpk(200_000, &["check", "--json", "--dump"], &[ok]);
    assert_eq!(json, "{\"status\": \"consistent\", \"errors\": [], \"violations\": [], \"facts\": [\"p(1)\"]}\n");
    // Errors carry their file and line as fields.
    let e = load(&[("t.lore".into(), b"pred p(int).\np(1).\np(a).".to_vec())]).unwrap_err();
    assert_eq!((e.code, e.file.as_str(), e.line), ("name", "t.lore", 3));
    // Vertical tab and form feed are not whitespace; any byte is allowed in a comment.
    assert_eq!(load(&[("t".into(), b"pred p(int).\x0b".to_vec())]).unwrap_err().code, "parse");
    assert!(load(&[("t".into(), b"pred p(int). % \x0b\xff\xc3\xa9\r\n\tp(1).".to_vec())]).is_ok());
}

/// The justifier threads one `seen` set through several calls; a fresh one justifies an atom in full.
#[test]
fn justifier_sharing() {
    let view = load(&[("c.lore".into(), chain(50).into_bytes())]).unwrap();
    let Checked { model: m, violations: vs, .. } = check(&view, None, None, DEFAULT_MAX_WORK).unwrap();
    let mut shared = Justifier::new(&m);
    let sizes: Vec<usize> = vs.iter().map(|v| shared.tree(v.pred, v.row).nodes.len()).collect();
    // 51 roots, each with one slot for its t atom; t(0) has one body slot, every other t atom two, each expanded once.
    assert_eq!(sizes.iter().sum::<usize>(), 51 + 51 + 1 + 50 * 2);
    let last = vs.iter().find(|v| v.atom == "c(50)").unwrap();
    assert_eq!(Justifier::new(&m).tree(last.pred, last.row).nodes.len(), 1 + 51 * 2);
}
