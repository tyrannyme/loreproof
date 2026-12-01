//! One writer (system spec 12): concurrent commands on one world are serialised by the world's lock, and readers never
//! see a half-written state.
mod common;
use common::*;
use std::process::Command;

#[test]
fn concurrent_submissions_are_serialised_and_no_contradictory_pair_gets_in_together() {
    let (s, w) = ondermere("concurrent");
    // Four pairs, each valid alone and contradictory together (dead_actor), and two independent contributions.
    let mut files = vec![];
    for i in 0..4 {
        let person = format!("entity tide_{i} : person.\nborn(tide_{i}, 300).\n");
        let a = format!("@in trunk\n{person}died(tide_{i}, 340).\n");
        let b = format!(
            "@in trunk\n{person}entity ev_tide_{i} : event.\nhappened(ev_tide_{i}, saltgate, 345).\nattended(tide_{i}, ev_tide_{i}).\n"
        );
        files.push((format!("a{i}"), contribution(&s, &format!("a{i}"), &format!("agent:a{i}"), &a)));
        files.push((format!("b{i}"), contribution(&s, &format!("b{i}"), &format!("agent:b{i}"), &b)));
    }
    for i in 0..2 {
        files.push((
            format!("c{i}"),
            contribution(
                &s,
                &format!("c{i}"),
                &format!("agent:c{i}"),
                &format!("@in trunk\nentity quiet_{i} : person.\nborn(quiet_{i}, 310).\n"),
            ),
        ));
    }
    let children: Vec<_> = files
        .iter()
        .map(|(name, f)| {
            let who = format!("agent:{name}");
            (name.clone(), Command::new(env!("CARGO_BIN_EXE_loreproof")).args(["submit", &w, f, "--as", &who, "--json"]).output_spawn())
        })
        .collect();
    // Readers run meanwhile and always see a whole state.
    for _ in 0..20 {
        let o = lp(&["status", &w, "--json"]);
        assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    }
    let mut accepted = vec![];
    for (name, c) in children {
        let o = c.wait_with_output().unwrap();
        let code = o.status.code().unwrap();
        assert!(
            code == 0 || code == 1,
            "{name}: exit {code}: {}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        if code == 0 {
            accepted.push(name);
        }
    }
    for i in 0..4 {
        let both = accepted.contains(&format!("a{i}")) && accepted.contains(&format!("b{i}"));
        let one = accepted.contains(&format!("a{i}")) || accepted.contains(&format!("b{i}"));
        assert!(one && !both, "pair {i}: {accepted:?}");
    }
    assert!(accepted.contains(&"c0".to_string()) && accepted.contains(&"c1".to_string()));
    let st = state(&w);
    assert_eq!(st["head"], 1 + accepted.len() as u64);
    // The log is a valid chain and replay reproduces the state.
    let r = lp(&["replay", &w]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    assert!(r.has("state.json reproduced byte for byte"));
}

trait Spawn {
    fn output_spawn(&mut self) -> std::process::Child;
}

impl Spawn for Command {
    fn output_spawn(&mut self) -> std::process::Child {
        self.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap()
    }
}
