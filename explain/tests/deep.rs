//! A justification 200,000 derivations deep is rebuilt, walked, printed and dropped without an enlarged stack:
//! by the library on a test thread (2 MiB of stack by default), and by `lpx` on its main thread.
use loreproof_explain::text::lookup;
use loreproof_explain::{check_json, Justifier, Node};
use loreproof_kernel::{check, load, DEFAULT_MAX_WORK};
use std::process::Command;

const DEPTH: usize = 200_000;

fn chain() -> String {
    let mut s = String::from("pred start(int). pred step(int, int). pred reach(int). start(0).\n");
    s += "reach(N) :- start(N).\nreach(N) :- reach(M), step(M, N).\n";
    s += &format!("constraint deep(N) :- reach(N), N >= {DEPTH}.\n");
    for i in 0..DEPTH {
        s += &format!("step({i}, {}).\n", i + 1);
    }
    s
}

#[test]
fn deep_derivation_in_the_library() {
    let view = load(&[("chain.lore".into(), chain().into_bytes())]).unwrap();
    let checked = check(&view, None, None, DEFAULT_MAX_WORK).unwrap();
    let (model, violations) = (&checked.model, &checked.violations);
    assert_eq!(violations.len(), 1);
    let why = Justifier::new(model, DEFAULT_MAX_WORK).tree(violations[0].pred, violations[0].row).unwrap();
    // The constraint, then reach(200000) down to reach(0): one rule node per derivation, each with a step fact.
    assert_eq!(why.nodes.iter().filter(|n| matches!(n, Node::Rule { .. })).count(), DEPTH + 2);
    let mut depth = 0;
    let mut at = 0;
    while let Node::Rule { body, .. } = &why.nodes[at] {
        depth += 1;
        at = body[0];
    }
    assert!(matches!(&why.nodes[at], Node::Fact { sources, .. } if sources.len() == 1));
    assert_eq!((depth, why.nodes[at].text(&view)), (DEPTH + 2, "start(0)".to_string()));
    let (p, row) = lookup(model, "reach", &[&DEPTH.to_string()]).unwrap();
    let deepest = Justifier::new(model, DEFAULT_MAX_WORK).tree(p, row).unwrap();
    assert_eq!(deepest.nodes.len(), why.nodes.len() - 2);
    let (json, code) = check_json(&Ok(checked), false, DEFAULT_MAX_WORK);
    assert_eq!(code, 1);
    assert_eq!(json.matches("\"kind\": \"rule\"").count(), DEPTH + 1);
}

#[test]
fn deep_derivation_in_lpx() {
    let file = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("deep_chain.lore");
    std::fs::write(&file, chain()).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lpx")).args(["check", "--json"]).arg(&file).output().unwrap();
    let _ = std::fs::remove_file(&file);
    assert_eq!(out.status.code(), Some(1), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.starts_with("{\"status\": \"violations\""));
    assert_eq!(text.matches("\"kind\": \"rule\"").count(), DEPTH + 1);
}
