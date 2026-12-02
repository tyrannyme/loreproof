//! Regression tests for the findings of the 1.2 audit, at sizes that would exceed these bounds by far if the old
//! quadratic or cubic behaviour came back. Each `lpk` run has a time bound generous enough for a debug build and, on
//! Linux, an address-space cap (`ulimit -v`). macOS does not let a process lower its address-space limit and Windows has
//! no `ulimit`, so there the time bounds are the check.
use loreproof_kernel::{check, load, verify, DEFAULT_MAX_WORK};
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

fn file(name: &str, text: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, text).unwrap();
    path
}

/// Runs `lpk` with an address-space cap in KiB (Linux only, see above); returns exit status, standard output and wall
/// time.
fn lpk(cap_kib: u64, args: &[&str], files: &[PathBuf]) -> (Option<i32>, String, Duration) {
    let start = Instant::now();
    let mut cmd = if cfg!(target_os = "linux") {
        let mut c = Command::new("sh");
        c.arg("-c").arg(format!("ulimit -v {cap_kib} && exec \"$@\"")).arg("sh").arg(env!("CARGO_BIN_EXE_lpk"));
        c
    } else {
        Command::new(env!("CARGO_BIN_EXE_lpk"))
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

/// A 20,000-step chain (the audit's 5,000-step one needed more than 3.6 GB with explanations), in 1 GB. Its
/// explanations are the explainer's test.
#[test]
fn long_chain_is_linear() {
    let f = file("chain.lore", &chain(20_000));
    let (code, text, t) = lpk(1_000_000, &["check"], std::slice::from_ref(&f));
    assert_eq!((code, text.lines().count()), (Some(1), 20_002));
    assert!(t < Duration::from_secs(10), "{t:?}");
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

/// One-line messages, the lexical whitespace set, error positions.
#[test]
fn output_hygiene() {
    // A file name with a newline cannot forge a second output line. Windows allows no newline in a file name, so
    // there the name reaches the kernel as a file it cannot open (an `io` error), and the message must hold it the same.
    let name = "bad\nerror name x.lore";
    let (forged, error) =
        if cfg!(windows) { (PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name), "io") } else { (file(name, "sort s. p(a)."), "name") };
    let (code, text, _) = lpk(200_000, &["check"], std::slice::from_ref(&forged));
    assert_eq!(code, Some(2));
    assert_eq!(text.lines().count(), 2, "{text}");
    assert!(text.lines().nth(1).unwrap().starts_with(&format!("error {error} ")) && text.contains("bad?error name x.lore"), "{text}");
    // Errors carry their file and line as fields.
    let e = load(&[("t.lore".into(), b"pred p(int).\np(1).\np(a).".to_vec())]).unwrap_err();
    assert_eq!((e.code, e.file.as_str(), e.line), ("name", "t.lore", 3));
    // Vertical tab and form feed are not whitespace; any byte is allowed in a comment.
    assert_eq!(load(&[("t".into(), b"pred p(int).\x0b".to_vec())]).unwrap_err().code, "parse");
    assert!(load(&[("t".into(), b"pred p(int). % \x0b\xff\xc3\xa9\r\n\tp(1).".to_vec())]).is_ok());
}

/// Finding A of the 2.0 audit: one derivation was recorded per derived fact, with its body rows, so a rule with
/// 20,000 body atoms over 30,000 facts (389 KB) needed 8·K·M bytes and aborted after a failed 2.6 GB allocation,
/// having used about 50,000 units of work. Nothing is recorded now but a round per derived fact.
#[test]
fn wide_rules_record_nothing() {
    let mut s = String::from("pred a(). a(). pred v(int). pred big(int).\n");
    s += &(1..=30_000).map(|i| format!("v({i}).\n")).collect::<String>();
    s += &format!("big(X) :- {}v(X).\nconstraint c() :- big(30000).\n", "a(), ".repeat(20_000));
    let (code, out, t) = lpk(200_000, &["check"], &[file("wide_a.lore", &s)]);
    assert_eq!((code, out.as_str()), (Some(1), "status violations\nviolation c()\n"));
    assert!(t < Duration::from_secs(20), "{t:?}");
}

/// Finding B: planning was cubic in rule width and not counted, one plan per recursive atom made in advance (3 s and
/// 290 MB at K = 1,000, 23 s and 1.17 GB at K = 2,000, a 12 KB file). Plans are made when they have work, in time
/// `n log n`, and counted: a small budget ends in `resource` at once, the default one finishes in linear time.
#[test]
fn planning_is_counted() {
    let atoms = vec!["p(X)"; 2000].join(", ");
    let f = file("wide_b.lore", &format!("pred p(int). pred b(int). b(1). p(X) :- b(X).\np(X) :- {atoms}.\n"));
    let (code, out, t) = lpk(200_000, &["check", "--max-work", "1000"], std::slice::from_ref(&f));
    assert_eq!((code, out.lines().nth(1).map(|l| l.starts_with("error resource "))), (Some(2), Some(true)));
    assert!(t < Duration::from_secs(5), "{t:?}");
    let (code, out, t) = lpk(200_000, &["check"], &[f]);
    assert_eq!((code, out.as_str()), (Some(0), "status consistent\n"));
    assert!(t < Duration::from_secs(5), "{t:?}");
}

/// Finding C: each choice assignment cost time proportional to strata times predicates, uncounted: a chain of 2,000
/// predicates under ten binary choices took 8 s. An assignment now sets up only what a choice affects, and that
/// counts as work: a small budget ends in `resource` at once, the default one finishes in time linear in the chain.
#[test]
fn assignments_are_counted() {
    let chain = |n: usize| {
        let mut s: String = (0..10).map(|i| format!("choice ?c{i} : int in [0, 1].\n")).collect();
        s += &format!("pred p0(int). {}\n", (0..10).map(|i| format!("p0(?c{i}).")).collect::<String>());
        s += &(1..=n).map(|i| format!("pred p{i}(int). p{i}(X) :- p{}(X).\n", i - 1)).collect::<String>();
        s + &format!("constraint c(X) :- p{n}(X), X > 5.\n")
    };
    let (code, out, t) = lpk(200_000, &["check", "--max-work", "100000"], &[file("chain_c.lore", &chain(2000))]);
    assert_eq!((code, out.lines().nth(1).map(|l| l.starts_with("error resource "))), (Some(2), Some(true)));
    assert!(t < Duration::from_secs(5), "{t:?}");
    let (code, out, t) = lpk(200_000, &["check"], &[file("chain_c2.lore", &chain(200))]);
    assert_eq!((code, out.as_str()), (Some(0), "status consistent\nchoices all\n"));
    assert!(t < Duration::from_secs(20), "{t:?}");
}

fn cross(n: usize, rest: &str) -> String {
    let facts: String = (0..n).map(|i| format!("entity e{i} : s. p(e{i}).\n")).collect();
    format!("sort s. pred p(s). pred r(s, s, s).\n{facts}{rest}")
}

/// A three-way join over 1,200 entities, a kilobyte of rule or constraint, kept 1.7 billion rows within the default
/// budget of 2,000,000,000 and allocated until the machine had no memory left. It stands here at a thousandth of that
/// budget: a million rows, for which a work budget of 2,000,000 suffices, but not the 400,000 that the rows may count
/// as. The error names the rule or constraint.
#[test]
fn what_is_held_is_bounded() {
    let (rule, constraint) = ("r(X, Y, Z) :- p(X), p(Y), p(Z).\n", "constraint c(X, Y, Z) :- p(X), p(Y), p(Z).\n");
    for (name, rest) in [("rule", rule), ("constraint", constraint)] {
        let (code, out, t) = lpk(60_000, &["check", "--max-work", "2000000"], &[file(&format!("held_{name}.lore"), &cross(100, rest))]);
        assert_eq!((code, out.lines().nth(1).map(|l| l.starts_with("error resource "))), (Some(2), Some(true)), "{name}: {out}");
        assert!(out.contains(&format!("held_{name}.lore:102: ")), "{out}");
        assert!(t < Duration::from_secs(5), "{t:?}");
    }
    let run = |n, rest: &str| {
        let view = load(&[("t.lore".into(), cross(n, rest).into_bytes())]).unwrap();
        check(&view, None, None, 2_000_000).map(|c| c.violations.len()).map_err(|e| (e.code, e.line))
    };
    // Just under the bound, and just over: 26 and 27 entities give rows of 11 units, each held twice as it is merged.
    assert_eq!(run(26, rule), Ok(0));
    assert_eq!(run(27, rule), Err(("resource", 29)));
    // Violations are held as text, which counts too.
    assert_eq!(run(13, constraint), Ok(13 * 13 * 13));
    assert_eq!(run(18, constraint), Err(("resource", 20)));
    // Each choice assignment has the whole bound: what the one before held is given back.
    let choice = "choice ?c : int in [0, 9]. pred q(int). q(?c).\nr(X, Y, Z) :- p(X), p(Y), p(Z), q(_).\n";
    assert_eq!(run(26, choice), Ok(0));
    // An index counts: four more on the 17,576 rows of `r` are too many.
    let probes: String = ["X, _, _", "_, X, _", "_, _, X", "X, _, X"].iter().map(|a| format!("h(X) :- p(X), r({a}).\n")).collect();
    assert_eq!(run(26, &format!("{rule}pred h(s).\n{probes}")).map_err(|e| e.0), Err("resource"));
}
