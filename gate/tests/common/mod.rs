//! Helpers for driving the real `loreproof` binary. World stores live under the git-ignored `runs/` directory.
#![allow(dead_code)]
use serde_json::Value;
use sha2::{Digest, Sha256};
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

pub fn copy_dir(from: &Path, to: &Path) {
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

pub fn sha(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

/// Recomputes every hash of the log the way someone editing it with the documented algorithm would (spec 2): what a
/// chain alone cannot catch, and replay must, by deriving the decision's consequences again.
pub fn reseal(w: &str) {
    let mut prev = "0".repeat(64);
    for n in 1.. {
        let vp = format!("{w}/log/{n:06}/verdict.json");
        if !Path::new(&vp).exists() {
            break;
        }
        let mut v: Value = serde_json::from_str(&std::fs::read_to_string(&vp).unwrap()).unwrap();
        let bytes = std::fs::read(format!("{w}/log/{n:06}/contribution.lore")).unwrap();
        let witnesses: Vec<Value> =
            v["continuities"].as_array().unwrap().iter().map(|c| serde_json::json!([c["continuity"], c["witness"]])).collect();
        let or = |k: &str, d: Value| v.get(k).cloned().unwrap_or(d);
        let mut d = serde_json::json!({
            "format": or("format", serde_json::json!(1)), "author": v["author"], "approvals": v["approvals"], "class": v["class"],
            "class_reasons": v["class_reasons"], "gate": or("gate", serde_json::json!("")), "kernel": v["kernel"], "submitted": or("submitted", serde_json::json!("")),
            "search_budget": or("search_budget", serde_json::json!(0)), "witnesses": witnesses, "attestations": or("attestations", serde_json::json!(0)),
            "attestations_sha256": v.get("attestations_sha256").cloned().unwrap_or(serde_json::json!("")), "pending": v.get("pending").cloned().unwrap_or(serde_json::json!("")),
        });
        if let Some(n) = v.get("max_work") {
            d["max_work"] = n.clone();
        }
        if let Some(u) = v.get("upgraded") {
            d["upgraded"] = u.clone();
            d["quarantined"] = v["quarantined"].as_array().unwrap().iter().map(|q| q["entry"].clone()).collect();
        }
        let decision = sha(d.to_string().as_bytes());
        let content = sha(&bytes);
        let mut arts: Vec<(String, String)> = v["artifacts"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| (a["path"].as_str().unwrap().to_string(), a["sha256"].as_str().unwrap().to_string()))
            .collect();
        arts.sort();
        let arts: String = arts.iter().map(|(p, h)| format!("artifact {p} {h}\n")).collect();
        let chain = sha(format!("{prev}\n{content}\n{arts}{decision}").as_bytes());
        v["content_sha256"] = serde_json::json!(content);
        v["previous_chain_sha256"] = serde_json::json!(prev);
        v["decision_sha256"] = serde_json::json!(decision);
        v["chain_sha256"] = serde_json::json!(chain);
        std::fs::write(&vp, serde_json::to_string_pretty(&v).unwrap()).unwrap();
        prev = chain;
    }
    // And the head that state.json records, as whoever wrote the log would have left it.
    let sp = format!("{w}/state.json");
    if let Ok(text) = std::fs::read_to_string(&sp) {
        let st: Value = serde_json::from_str(&text).unwrap();
        let old = st["chain_sha256"].as_str().unwrap().to_string();
        std::fs::write(&sp, text.replace(&old, &prev)).unwrap();
        reseal_state(w);
    }
}

/// Recomputes the digest that `state.json` holds over the rest of itself (spec 2), as whoever wrote it would have.
pub fn reseal_state(w: &str) {
    let sp = format!("{w}/state.json");
    let text = std::fs::read_to_string(&sp).unwrap();
    let mut st: Value = serde_json::from_str(&text).unwrap();
    let Some(old) = st.as_object_mut().unwrap().remove("state_sha256") else { return };
    std::fs::write(&sp, text.replace(old.as_str().unwrap(), &sha(st.to_string().as_bytes()))).unwrap();
}
