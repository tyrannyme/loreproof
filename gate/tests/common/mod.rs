//! Helpers for driving the real `loreproof` binary. World stores live under the git-ignored `runs/` directory.
#![allow(dead_code)]
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

pub fn runs() -> PathBuf {
    root().join("runs").join("gate-tests")
}

pub struct Out {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl Out {
    pub fn json(&self) -> Value {
        serde_json::from_str(&self.stdout).unwrap_or_else(|e| panic!("not JSON ({e}):\n{}\n{}", self.stdout, self.stderr))
    }
    pub fn has(&self, s: &str) -> bool {
        self.stdout.contains(s) || self.stderr.contains(s)
    }
}

pub fn lp(args: &[&str]) -> Out {
    let o = Command::new(env!("CARGO_BIN_EXE_loreproof")).args(args).output().expect("run loreproof");
    Out {
        code: o.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&o.stdout).into(),
        stderr: String::from_utf8_lossy(&o.stderr).into(),
    }
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        let p = e.path();
        if p.is_dir() {
            copy_dir(&p, &to.join(e.file_name()));
        } else {
            std::fs::copy(&p, to.join(e.file_name())).unwrap();
        }
    }
}

/// A fresh scratch directory for one test.
pub fn scratch(name: &str) -> PathBuf {
    let d = runs().join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

static TEMPLATE: OnceLock<PathBuf> = OnceLock::new();

/// A fresh copy of the Ondermere world (initialized once from the real genesis); returns (scratch dir, world dir).
pub fn ondermere(name: &str) -> (PathBuf, String) {
    let t = TEMPLATE.get_or_init(|| {
        let d = runs().join(format!("_ondermere_template_{}", env!("CARGO_CRATE_NAME")));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.parent().unwrap()).unwrap();
        let genesis = root().join("worlds/ondermere/genesis.lore");
        let o = lp(&["init", d.to_str().unwrap(), genesis.to_str().unwrap()]);
        assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
        d
    });
    let s = scratch(name);
    let w = s.join("world");
    copy_dir(t, &w);
    (s, w.to_str().unwrap().to_string())
}

/// A world initialized from the given genesis text.
pub fn tiny(name: &str, genesis: &str) -> (PathBuf, String) {
    let s = scratch(name);
    let g = s.join("genesis.lore");
    std::fs::write(&g, genesis).unwrap();
    let w = s.join("world");
    let o = lp(&["init", w.to_str().unwrap(), g.to_str().unwrap()]);
    assert_eq!(o.code, 0, "genesis rejected:\n{}{}", o.stdout, o.stderr);
    (s, w.to_str().unwrap().to_string())
}

/// Writes a contribution file with a standard header.
pub fn contribution(dir: &Path, name: &str, author: &str, body: &str) -> String {
    let p = dir.join(format!("{name}.lore"));
    std::fs::write(&p, format!("@contribution\ntitle: {name}\nauthor: {author}\nbase: 1\nsummary: test\n\n{body}")).unwrap();
    p.to_str().unwrap().to_string()
}

pub fn submit(world: &str, file: &str, who: &str) -> Out {
    lp(&["submit", world, file, "--as", who, "--json"])
}

pub fn check(world: &str, file: &str) -> Out {
    lp(&["check", world, file, "--json"])
}

/// The world's state.json.
pub fn state(world: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(Path::new(world).join("state.json")).unwrap()).unwrap()
}

pub fn status_of(world: &str, entry: u64) -> String {
    state(world)["entries"].as_array().unwrap().iter().find(|e| e["entry"] == entry).unwrap()["status"].as_str().unwrap().to_string()
}

/// A small world for tests that need a purpose-built vocabulary.
pub const TINY: &str = "@contribution
title: Tiny
author: owner
base: 0
summary: A purpose-built world.

@in trunk
sort person.
sort event.
pred happened(event, time).
pred culprit(event, person).
pred died(person, time).
pred alibi(person, event).
pred present(person, event).
pred colour(person, person).
%! {P} is the culprit of {E} but died before it.
constraint dead_culprit(P, E) :- culprit(E, P), happened(E, T), died(P, D), D < T.
%! {P} has an alibi for {E}.
constraint alibied(P, E) :- culprit(E, P), alibi(P, E).
%! {P} and {Q} share a colour.
constraint same_colour(P, Q) :- colour(P, Q), P = Q.
entity ann : person.
entity bob : person.
entity cy : person.
entity theft : event.
happened(theft, 10).
unknown ?thief : person in {ann, bob, cy} sealed.
culprit(theft, ?thief).
@witness trunk
?thief = ann.
";
