//! The store on disk: what replay establishes whatever the log's editor writes, settings that must not change what is
//! written, worlds received from elsewhere, and what a command that could not finish leaves behind (spec 2).
mod common;
use common::*;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;

const COOMBE: &str = "@contribution
title: Coombe
author: owner
base: 0
summary: A purpose-built world for the store's tests.

@in trunk
sort person.
pred q(person).
pred r(person).
entity alda : person.
entity corin : person.
entity vell : person.
";

fn code(o: &Out, code: i32) -> String {
    assert_eq!(o.code, code, "{}{}", o.stdout, o.stderr);
    format!("{}{}", o.stdout, o.stderr)
}

fn read(p: &str) -> Value {
    serde_json::from_str(&fs::read_to_string(p).unwrap()).unwrap()
}

fn edit(p: &str, f: impl FnOnce(&mut Value)) {
    let mut v = read(p);
    f(&mut v);
    fs::write(p, serde_json::to_string_pretty(&v).unwrap()).unwrap();
}

fn verdict(w: &str, n: u32) -> String {
    format!("{w}/log/{n:06}/verdict.json")
}

/// Coombe with entry 2, of class B, written by ann and approved by the steward sue.
fn approved(name: &str) -> (std::path::PathBuf, String) {
    let (s, w) = tiny(name, COOMBE);
    code(&submit(&w, &contribution(&s, "badge", "agent:ann", "@in trunk\npred badge(person).\nbadge(alda).\n"), "agent:ann"), 3);
    code(&lp(&["review", &w, "p1", "--as", "steward:sue", "approve"]), 0);
    (s, w)
}

/// Submits a class A fact as agent:ann.
fn fact(s: &Path, w: &str, f: &str) -> Out {
    submit(w, &contribution(s, "fact", "agent:ann", &format!("@in trunk\n{f}\n")), "agent:ann")
}

#[test]
fn nothing_written_in_a_record_reduces_what_replay_checks() {
    // Every edit is resealed, as someone who can write the directory would; the approval is by the author's own party.
    type Edit = fn(&mut Value);
    let edits: [(&str, Edit); 6] = [
        ("gate", |v| v["gate"] = json!("loreproof 0.0.1")),
        ("no_gate", |v| _ = v.as_object_mut().unwrap().remove("gate")),
        ("newer_gate", |v| v["gate"] = json!("loreproof 99.0.0")),
        ("kernel", |v| v["kernel"] = json!("loreproof-kernel (kernel spec 9.9)")),
        ("upgraded", |v| v["upgraded"] = json!("upgraded from format 1")),
        ("work", |v| v["max_work"] = json!(1)),
    ];
    for (name, e) in edits {
        let (_, w) = approved(&format!("store_b1_{name}"));
        edit(&verdict(&w, 2), |v| {
            v["approvals"][0]["by"] = json!("steward:ann");
            e(v);
        });
        reseal(&w);
        let t = code(&lp(&["replay", &w]), 1);
        assert!(t.contains("entry 2") && t.contains("differs") && t.contains("the current rules would leave it pending"), "{name}: {t}");
        // Nor what a verdict derives: the edit alone is harmless, and an edited title or list of effects is found with it.
        let (_, w) = approved(&format!("store_b1_{name}"));
        edit(&verdict(&w, 2), e);
        reseal(&w);
        code(&lp(&["replay", &w]), 0);
        edit(&verdict(&w, 2), |v| v["title"] = json!("edited"));
        let t = code(&lp(&["replay", &w]), 1);
        assert!(t.contains("differs in: title"), "{name}: {t}");
    }
    // A recorded search budget below the default, under which less would be decided, is not taken as given.
    let (_, w) = approved("store_b1_budget");
    edit(&verdict(&w, 2), |v| v["search_budget"] = json!(1));
    reseal(&w);
    assert!(code(&lp(&["replay", &w]), 1).contains("search_budget"));
    // An entry of format 1 in a log of format 2 does not select the earlier rules.
    let (s, w) = approved("store_b1_format");
    code(&fact(&s, &w, "q(corin)."), 0);
    edit(&verdict(&w, 2), |v| v["format"] = json!(1));
    assert!(code(&lp(&["replay", &w]), 2).contains("format 1 and of a later format"));
}

#[test]
fn the_state_is_compared_whatever_version_it_names() {
    let (_, w) = approved("store_state_version");
    let sp = format!("{w}/state.json");
    edit(&sp, |st| st["gate"] = json!("loreproof 0.0.1"));
    reseal_state(&w);
    assert!(code(&lp(&["replay", &w]), 0).contains("written by another gate version"));
    edit(&sp, |st| st["entries"][1]["status"] = json!("quarantined"));
    code(&lp(&["replay", &w]), 1);
    code(&lp(&["replay", &w, "--write"]), 0);
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
}

#[test]
fn a_world_an_older_gate_decided_differently_is_brought_forward_only_when_asked() {
    let (s, w) = approved("store_forward");
    // What an older gate derived, and the state it left.
    edit(&verdict(&w, 2), |v| {
        v["gate"] = json!("loreproof 0.0.1");
        v["stale"] = json!([{"entry": 1, "continuity": "trunk", "reason": "an older rule", "detail": []}]);
    });
    reseal(&w);
    edit(&format!("{w}/state.json"), |st| st["gate"] = json!("loreproof 0.0.1"));
    let log = fs::read(verdict(&w, 2)).unwrap();
    let state = fs::read(format!("{w}/state.json")).unwrap();
    assert!(code(&lp(&["replay", &w]), 1).contains("differs in: stale"));
    assert!(code(&fact(&s, &w, "q(corin)."), 2).contains("--upgrade"));
    code(&lp(&["replay", &w, "--write"]), 1);
    assert_eq!(fs::read(verdict(&w, 2)).unwrap(), log);
    assert_eq!(fs::read(format!("{w}/state.json")).unwrap(), state);
    code(&lp(&["replay", &w, "--write", "--upgrade"]), 0);
    let v = read(&verdict(&w, 2));
    assert!(v["upgraded"].as_str().unwrap().contains("derived again") && v["gate"] == "loreproof 0.0.1", "{v}");
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    code(&fact(&s, &w, "q(corin)."), 0);
    // What no rewriting can mend stays reported.
    edit(&verdict(&w, 2), |v| v["approvals"] = json!([]));
    reseal(&w);
    code(&lp(&["replay", &w, "--write", "--upgrade"]), 1);
    assert!(code(&lp(&["replay", &w]), 1).contains("leave it pending"));
}

#[test]
fn the_work_budget_never_changes_what_is_written() {
    let (s, w) = tiny("store_work", TINY);
    // An earlier entry whose status a starved check would get wrong: an expectation and a claim set.
    let people: String = (0..30).map(|i| format!("entity p{i} : person.\ndied(p{i}, {i}).\n")).collect();
    let early = contribution(
        &s,
        "early",
        "agent:ann",
        &format!("@in trunk\n{people}\n@claims rumour in trunk standing unsettled\nculprit(theft, ann).\n\n@expect trunk\nhappened(theft, 10).\ndied(p3, 3).\n"),
    );
    code(&submit(&w, &early, "agent:ann"), 0);
    let late = contribution(&s, "late", "agent:bob", "@in trunk\nentity ev : event.\nhappened(ev, 70).\ndied(bob, 80).\n");
    let full = s.join("full");
    copy_dir(Path::new(&w), &full);
    let full = full.to_str().unwrap();
    code(&submit(full, &late, "agent:bob"), 0);
    let strip = |p: &str| {
        let mut v = read(p);
        for k in ["max_work", "decision_sha256", "chain_sha256"] {
            v.as_object_mut().unwrap().remove(k);
        }
        v
    };
    let (mut accepted, mut refused) = (0, 0);
    let mut work = 10.0;
    while work < 200_000.0 {
        let c = s.join("copy");
        let _ = fs::remove_dir_all(&c);
        copy_dir(Path::new(&w), &c);
        let c = c.to_str().unwrap();
        let budget = format!("{}", work as u64);
        let o = lp(&["submit", c, &late, "--as", "agent:bob", "--max-work", &budget, "--json"]);
        if o.code == 0 {
            accepted += 1;
            assert_eq!(strip(&verdict(c, 3)), strip(&verdict(full, 3)), "--max-work {budget}");
            assert_eq!(read(&verdict(c, 3))["max_work"], json!(work as u64));
            assert!(code(&lp(&["replay", c]), 0).contains("byte for byte"));
        } else {
            refused += 1;
            assert!(code(&o, 1).contains("too expensive to check"), "--max-work {budget}: {}", o.stdout);
            assert!(!Path::new(&verdict(c, 3)).exists());
        }
        work *= 1.15;
    }
    assert!(accepted > 3 && refused > 3, "{accepted} accepted, {refused} refused");
    // Nor does a review or an attestation that ran out decide anything.
    let c = contribution(&s, "held", "agent:ann", "@in trunk\npred badge(person).\nbadge(ann).\n");
    code(&submit(&w, &c, "agent:ann"), 3);
    code(&lp(&["review", &w, "p1", "--as", "steward:sue", "approve", "--max-work", "1"]), 1);
    assert_eq!(read(&format!("{w}/pending/p1/meta.json"))["state"], "open");
    code(&lp(&["review", &w, "p1", "--as", "steward:sue", "approve"]), 0);
}

#[test]
fn what_changes_a_world_takes_no_work_budget_above_the_default() {
    let (s, w) = tiny("store_work_raised", TINY);
    let c = contribution(&s, "a", "agent:ann", "@in trunk\nentity dee : person.\ndied(dee, 5).\n");
    for args in [
        vec!["init", "never", &c],
        vec!["submit", &w, &c, "--as", "agent:ann"],
        vec!["review", &w, "p1", "approve", "--as", "owner"],
        vec!["attest", &w, "1", "--artifact", "x", "--as", "reviewer:r"],
        vec!["replay", &w, "--write"],
    ] {
        let o = lp(&[&args[..], &["--max-work", "2000000001"]].concat());
        assert!(o.code == 2 && o.has("takes a --max-work of at most 2000000000"), "{args:?}: {} {}", o.code, o.stderr);
    }
    for args in [vec!["check", &w, &c], vec!["query", &w, "died(P, T)"], vec!["replay", &w]] {
        code(&lp(&[&args[..], &["--max-work", "2000000001"]].concat()), 0);
    }
    code(&lp(&["submit", &w, &c, "--as", "agent:ann", "--max-work", "2000000000"]), 0);
}

#[test]
fn the_search_budget_is_replayed_and_never_smaller_than_the_default() {
    let (s, w) = tiny("store_search", TINY);
    let c = contribution(&s, "a", "agent:ann", "@in trunk\nentity dee : person.\ndied(dee, 5).\n");
    for args in [
        vec!["init", "never", &c],
        vec!["submit", &w, &c, "--as", "agent:ann"],
        vec!["review", &w, "p1", "approve", "--as", "owner"],
        vec!["attest", &w, "1", "--artifact", "x", "--claims", &c, "--as", "reviewer:ivo"],
    ] {
        let o = lp(&[args, vec!["--search-budget", "63"]].concat());
        assert!(code(&o, 2).contains("--search-budget of at least 64"));
    }
    // Entries verified with different budgets, and attestations and replays under yet another: the same state.
    code(&lp(&["submit", &w, &c, "--as", "agent:ann", "--search-budget", "90"]), 0);
    let d = s.join("tale");
    fs::create_dir_all(d.join("artifacts")).unwrap();
    fs::write(d.join("artifacts/tale.md"), "Dee left.\n").unwrap();
    let t = contribution(&d, "tale", "agent:bob", "@in trunk\ndied(ann, 60).\n\n@claims gossip in trunk standing unsettled\nculprit(theft, bob).\n\n@artifact tale.md stance narration\n");
    code(&submit(&w, &t, "agent:bob"), 0);
    let f = s.join("facts.lore");
    fs::write(&f, "died(dee, 5).\n").unwrap();
    let f = f.to_str().unwrap();
    code(&lp(&["attest", &w, "3", "--artifact", "tale.md", "--claims", f, "--as", "reviewer:ivo", "--search-budget", "500"]), 0);
    assert_eq!(read(&verdict(&w, 2))["search_budget"], 90);
    assert_eq!(read(&verdict(&w, 3))["search_budget"], 64);
    for b in ["1", "64", "500"] {
        assert!(code(&lp(&["replay", &w, "--search-budget", b, "--max-work", "10"]), 0).contains("byte for byte"));
    }
}

#[test]
fn a_world_of_a_newer_format_is_refused_everywhere() {
    let (s, w) = approved("store_newer");
    for n in [1, 2] {
        edit(&verdict(&w, n), |v| {
            v["format"] = json!(99);
            v["gate"] = json!("loreproof 99.0.0");
        });
    }
    reseal(&w);
    let before = fs::read(format!("{w}/state.json")).unwrap();
    let c = contribution(&s, "c", "agent:ann", "@in trunk\nq(corin).\n");
    for args in [
        vec!["replay", &w],
        vec!["replay", &w, "--write"],
        vec!["replay", &w, "--write", "--upgrade"],
        vec!["submit", &w, &c, "--as", "agent:ann"],
        vec!["check", &w, &c],
        vec!["status", &w],
        vec!["query", &w, "q(X)"],
        vec!["pending", &w],
        vec!["review", &w, "p1", "--as", "owner", "approve"],
        vec!["attest", &w, "1", "--artifact", "x", "--claims", &c, "--as", "reviewer:ivo"],
    ] {
        let o = lp(&args);
        assert!(o.code != 0 && o.has("log format 99") && o.has("use a newer gate"), "{args:?}: {}{}", o.stdout, o.stderr);
    }
    assert_eq!(fs::read(format!("{w}/state.json")).unwrap(), before);
    assert!(!Path::new(&verdict(&w, 3)).exists());
}

/// A world written in format 2, as it was when the format was fixed: a change to what is written, hashed or derived that
/// this gate can no longer replay needs a new format, not a new fixture.
#[test]
fn the_committed_format_two_world_replays() {
    let d = scratch("store_format2").join("world");
    copy_dir(&root().join("gate/tests/fixtures/format2"), &d);
    let w = d.to_str().unwrap();
    assert_eq!(read(&verdict(w, 1))["format"], 2);
    let t = code(&lp(&["replay", w]), 0);
    assert!(t.matches("authority ok, verdict reproduced").count() == 5 && t.contains("state.json reproduced"), "{t}");
    let s = d.parent().unwrap();
    code(&fact(s, w, "q(corin)."), 0);
    code(&lp(&["replay", w]), 0);
}

/// Creates a symbolic link; `false` where the platform refuses it.
fn link(to: &Path, at: &Path) -> bool {
    #[cfg(unix)]
    let r = std::os::unix::fs::symlink(to, at);
    #[cfg(windows)]
    let r = if to.is_dir() { std::os::windows::fs::symlink_dir(to, at) } else { std::os::windows::fs::symlink_file(to, at) };
    r.is_ok()
}

#[test]
fn no_symbolic_link_in_a_world_is_followed() {
    // Each place: what is replaced by a link to its content outside the world.
    for place in [
        ".lock",
        "state.json",
        "attest.log",
        "log",
        "log/000001",
        "log/000001/verdict.json",
        "pending",
        "pending/p1",
        "pending/p1/meta.json",
        "pending/p7",
    ] {
        let (s, w) = tiny(&format!("store_link_{}", place.replace(['/', '.'], "_")), COOMBE);
        code(&submit(&w, &contribution(&s, "b", "agent:ann", "@in trunk\npred badge(person).\n"), "agent:ann"), 3);
        let victim = s.join("victim");
        let at = Path::new(&w).join(place);
        if at.exists() {
            fs::rename(&at, &victim).unwrap();
        } else if place == "pending/p7" {
            fs::create_dir_all(victim.join("keep")).unwrap();
        } else {
            fs::write(&victim, "keep").unwrap();
        }
        if place == "pending" {
            fs::create_dir(victim.join("p9")).unwrap();
        }
        let all = |p: &Path| -> Vec<(std::path::PathBuf, Vec<u8>)> {
            let (mut out, mut todo) = (vec![], vec![p.to_path_buf()]);
            while let Some(p) = todo.pop() {
                if p.is_dir() {
                    todo.extend(fs::read_dir(&p).unwrap().map(|e| e.unwrap().path()));
                    out.push((p, vec![]));
                } else {
                    out.push((p.clone(), fs::read(&p).unwrap()));
                }
            }
            out.sort();
            out
        };
        let before = all(&victim);
        if !link(&victim, &at) {
            return;
        }
        let c = contribution(&s, "c", "agent:ann", "@in trunk\nq(corin).\n");
        for args in [
            vec!["submit", &w, &c, "--as", "agent:ann"],
            vec!["review", &w, "p1", "--as", "owner", "reject"],
            vec!["replay", &w, "--write"],
            vec!["replay", &w],
            vec!["status", &w],
        ] {
            let o = lp(&args);
            assert!(o.code != 0 && o.has("is a symbolic link"), "{place} {args:?}: {}{}", o.stdout, o.stderr);
        }
        assert_eq!(all(&victim), before, "{place}");
    }
    // A link to the world itself is the caller's own path, not the world's.
    let (s, w) = tiny("store_link_world", COOMBE);
    let at = s.join("link");
    if link(Path::new(&fs::canonicalize(&w).unwrap()), &at) {
        code(&fact(&s, at.to_str().unwrap(), "q(corin)."), 0);
    }
}

#[test]
fn only_what_the_gate_names_is_removed_and_a_pending_id_is_its_directorys() {
    let (s, w) = approved("store_pending");
    let pd = format!("{w}/pending");
    fs::write(format!("{pd}/notes.txt"), "keep").unwrap();
    for d in ["backup", "p01", "p", "p2x", ".tmp-backup", ".tmp-p1-x"] {
        fs::create_dir_all(format!("{pd}/{d}/inner")).unwrap();
    }
    fs::create_dir_all(format!("{w}/.tmp-mine")).unwrap();
    fs::create_dir_all(format!("{pd}/p8")).unwrap();
    let t = code(&fact(&s, &w, "q(corin)."), 0);
    assert!(t.contains("p8 was not completely written"), "{t}");
    assert!(!Path::new(&format!("{pd}/p8")).exists());
    for d in ["notes.txt", "backup/inner", "p01/inner", "p/inner", "p2x/inner", ".tmp-backup/inner", ".tmp-p1-x/inner", "../.tmp-mine"] {
        assert!(Path::new(&format!("{pd}/{d}")).exists(), "{d}");
    }
    code(&lp(&["pending", &w]), 0);
    // A record whose id is not its directory's is not read, so nothing is written where the id points.
    code(&submit(&w, &contribution(&s, "c", "agent:ann", "@in trunk\npred mark(person).\n"), "agent:ann"), 3);
    let out = s.join("out");
    fs::create_dir_all(&out).unwrap();
    fs::write(out.join("meta.json"), "keep").unwrap();
    for id in ["../../out", "p3", "P2"] {
        edit(&format!("{pd}/p2/meta.json"), |m| m["id"] = json!(id));
        let o = lp(&["review", &w, "p2", "--as", "owner", "reject"]);
        assert!(code(&o, 2).contains("not the name of its directory"));
    }
    assert_eq!(fs::read_to_string(out.join("meta.json")).unwrap(), "keep");
    edit(&format!("{pd}/p2/meta.json"), |m| m["id"] = json!("p2"));
    for id in ["../../out", "backup", "p01"] {
        assert!(code(&lp(&["review", &w, id, "--as", "owner", "reject"]), 2).contains("pending id"));
    }
}

#[test]
fn state_json_is_a_cache_of_the_log() {
    // The state of another copy, at the same head.
    let (s, w) = tiny("store_swapped", COOMBE);
    let other = s.join("other");
    copy_dir(Path::new(&w), &other);
    let other = other.to_str().unwrap();
    code(&fact(&s, &w, "q(alda)."), 0);
    code(&fact(&s, other, "r(vell)."), 0);
    fs::copy(format!("{other}/state.json"), format!("{w}/state.json")).unwrap();
    assert!(code(&lp(&["status", &w]), 2).contains("does not match the log"));
    let t = code(&fact(&s, &w, "q(corin)."), 0);
    assert!(t.contains("rebuilt from the log"), "{t}");
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    // A state ahead of the log: entries are missing, and their numbers are not given to others.
    fs::remove_dir_all(format!("{w}/log/000003")).unwrap();
    let state = fs::read(format!("{w}/state.json")).unwrap();
    for o in [fact(&s, &w, "r(alda)."), lp(&["replay", &w, "--write"])] {
        assert!(code(&o, 2).contains("ahead of the log"));
    }
    code(&lp(&["replay", &w]), 1);
    assert!(!Path::new(&verdict(&w, 3)).exists());
    assert_eq!(fs::read(format!("{w}/state.json")).unwrap(), state);
    // Deliberately: without the cache, the log is what it is.
    fs::remove_file(format!("{w}/state.json")).unwrap();
    code(&lp(&["replay", &w, "--write"]), 0);
    code(&fact(&s, &w, "r(alda)."), 0);
    code(&lp(&["replay", &w]), 0);
}

#[test]
fn an_attestation_log_that_cannot_be_read_is_not_empty() {
    let (s, w) = tiny("store_attest", COOMBE);
    let d = s.join("tale");
    fs::create_dir_all(d.join("artifacts")).unwrap();
    fs::write(d.join("artifacts/tale.md"), "Alda.\n").unwrap();
    let t = contribution(&d, "tale", "agent:bob", "@in trunk\nq(alda).\n\n@artifact tale.md stance narration\n");
    code(&submit(&w, &t, "agent:bob"), 0);
    let f = s.join("facts.lore");
    fs::write(&f, "q(alda).\n").unwrap();
    let attest = |who: &str| lp(&["attest", &w, "2", "--artifact", "tale.md", "--claims", f.to_str().unwrap(), "--as", who]);
    code(&attest("reviewer:ivo"), 0);
    let log = format!("{w}/attest.log");
    let good = fs::read(&log).unwrap();
    let bad = [good.clone(), b"\xff\n".to_vec()].concat();
    fs::write(&log, &bad).unwrap();
    assert!(code(&attest("reviewer:eve"), 2).contains("attest.log"));
    code(&lp(&["replay", &w]), 2);
    assert_eq!(fs::read(&log).unwrap(), bad);
    // Records that the state knows of and the log no longer has are missing, not absent.
    fs::remove_file(&log).unwrap();
    assert!(code(&attest("reviewer:eve"), 2).contains("ahead of the log"));
    assert!(!Path::new(&log).exists());
    fs::write(&log, &good).unwrap();
    code(&attest("reviewer:eve"), 0);
    code(&lp(&["replay", &w]), 0);
}

#[cfg(unix)]
#[test]
fn a_command_whose_entry_is_in_the_log_succeeds_whatever_follows() {
    use std::os::unix::fs::PermissionsExt;
    let mode = |p: &str, m: u32| fs::set_permissions(p, fs::Permissions::from_mode(m)).unwrap();
    let (s, w) = approved("store_committed");
    // Nothing can be created in the world directory itself, so state.json cannot be replaced; the log can grow.
    mode(&w, 0o555);
    let writable = fs::write(format!("{w}/probe"), "x").is_ok();
    let o = fact(&s, &w, "q(corin).");
    mode(&w, 0o755);
    if writable {
        return; // Permissions do not bind this user.
    }
    let t = code(&o, 0);
    assert!(t.contains("\"accepted\"") && t.contains("state.json could not be written") && t.contains("do not repeat"), "{t}");
    assert!(Path::new(&verdict(&w, 3)).exists() && read(&format!("{w}/state.json"))["head"] == 2);
    let t = code(&submit(&w, &contribution(&s, "b", "agent:ann", "@in trunk\npred mark(person).\n"), "agent:ann"), 3);
    assert!(t.contains("behind the log"), "{t}");
    // The same for the pending record that an entry came from.
    mode(&format!("{w}/pending/p2"), 0o555);
    let o = lp(&["review", &w, "p2", "--as", "steward:sue", "approve"]);
    mode(&format!("{w}/pending/p2"), 0o755);
    assert!(code(&o, 0).contains("could not be updated"));
    code(&fact(&s, &w, "r(vell)."), 0);
    let m = read(&format!("{w}/pending/p2/meta.json"));
    assert!(m["state"] == "accepted" && m["entry"] == 4, "{m}");
    code(&lp(&["replay", &w]), 0);
}

#[test]
fn init_keeps_git_from_converting_line_endings() {
    let (s, w) = tiny("store_git", COOMBE);
    let ga = format!("{w}/.gitattributes");
    assert_eq!(fs::read_to_string(&ga).unwrap(), "* -text\n");
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    // It is no part of the world: without it, nothing differs.
    fs::remove_file(&ga).unwrap();
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    code(&fact(&s, &w, "q(corin)."), 0);
}

/// Coombe with a telling rule, entry 2 by bob with an artifact, and one attestation of it.
fn told(name: &str, verdict: &str, who: &str) -> (std::path::PathBuf, String) {
    let (s, w) = tiny(name, &format!("{COOMBE}\n@telling hush\ntext: nobody is named\n"));
    let d = s.join("tale");
    fs::create_dir_all(d.join("artifacts")).unwrap();
    fs::write(d.join("artifacts/tale.md"), "A quiet tale.\n").unwrap();
    let t = contribution(&d, "tale", "agent:bob", "@in trunk\nq(alda).\n\n@artifact tale.md stance narration\n");
    code(&submit(&w, &t, "agent:bob"), 0);
    let f = s.join("told.txt");
    fs::write(&f, format!("hush: {verdict}\n")).unwrap();
    code(&lp(&["attest", &w, "2", "--artifact", "tale.md", "--telling", f.to_str().unwrap(), "--as", who]), 0);
    (s, w)
}

/// Recomputes the hashes of a one-record attestation log.
fn reseal_attestation(w: &str, f: impl FnOnce(&mut Value)) {
    let p = format!("{w}/attest.log");
    let mut a = read(&p);
    f(&mut a["record"]);
    a["sha256"] = json!(sha(format!("{}\n{}", "0".repeat(64), a["record"]).as_bytes()));
    fs::write(p, format!("{a}\n")).unwrap();
}

#[test]
fn the_cache_is_used_only_when_it_is_bound_to_the_log_and_to_itself() {
    // A status edited in place: not used by a read, and rebuilt before a change is decided.
    let (s, w) = approved("store_cache_edited");
    let sp = format!("{w}/state.json");
    edit(&sp, |st| st["entries"][1]["status"] = json!("quarantined"));
    assert!(code(&lp(&["status", &w]), 0).contains("2 active"));
    assert!(code(&fact(&s, &w, "badge(corin)."), 0).contains("state.json was edited"));
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    // Where replay does not reproduce the log, the command is refused and nothing is written.
    let (s, w) = approved("store_cache_refused");
    edit(&verdict(&w, 2), |v| v["title"] = json!("edited"));
    edit(&format!("{w}/state.json"), |st| st["entries"][1]["status"] = json!("quarantined"));
    for o in [fact(&s, &w, "q(corin)."), lp(&["status", &w]), lp(&["query", &w, "q(X)"])] {
        assert!(code(&o, 2).contains("does not reproduce the log"));
    }
    assert!(!Path::new(&verdict(&w, 3)).exists());
    // The state of another copy: the same head, chain and number of attestations, and another attestation.
    let (s, w) = told("store_cache_attest", "broken \"A quiet tale.\"", "reviewer:ivo");
    let (_, other) = told("store_cache_attest_other", "upheld", "reviewer:eve");
    fs::copy(format!("{other}/state.json"), format!("{w}/state.json")).unwrap();
    assert!(code(&lp(&["status", &w]), 0).contains("entry 2 stale"));
    assert!(code(&fact(&s, &w, "q(corin)."), 0).contains("another attestation chain"));
    assert_eq!(status_of(&w, 2), "stale");
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    // A state written before it recorded these is rebuilt.
    let (s, w) = approved("store_cache_old");
    let sp = format!("{w}/state.json");
    edit(&sp, |st| {
        st.as_object_mut().unwrap().remove("state_sha256");
        st.as_object_mut().unwrap().remove("attestations_sha256");
    });
    code(&lp(&["status", &w]), 0);
    assert!(code(&lp(&["replay", &w]), 0).contains("state.json reproduced"));
    assert!(code(&fact(&s, &w, "q(corin)."), 0).contains("rebuilt from the log"));
    assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
}

#[test]
fn no_record_claims_more_work_than_there_is() {
    for (k, x) in [("max_work", json!(u64::MAX)), ("max_work", json!(2_000_000_001u64)), ("search_budget", json!(u64::MAX))] {
        let (s, w) = approved("store_numbers");
        edit(&verdict(&w, 2), |v| v[k] = x.clone());
        reseal(&w);
        for args in [vec!["replay", &w], vec!["replay", &w, "--write"]] {
            let t = code(&lp(&args), 2);
            assert!(t.contains("entry 2: verdict.json is malformed") && t.contains("above the largest"), "{t}");
        }
        code(&fact(&s, &w, "q(corin)."), 2);
    }
    // No command writes a record that replay would refuse.
    let (s, w) = approved("store_numbers");
    let c = contribution(&s, "c", "agent:ann", "@in trunk\nq(corin).\n");
    assert!(code(&lp(&["submit", &w, &c, "--as", "agent:ann", "--search-budget", "65537"]), 2).contains("at most 65536"));
    // Numbers of entries: an attestation of entry 0 or of one that does not exist, a state that lists others.
    for n in [json!(0), json!(99), json!(4_294_967_298u64), json!("2"), json!(null)] {
        let (_, w) = told("store_numbers_told", "upheld", "reviewer:ivo");
        reseal_attestation(&w, |r| r["entry"] = n.clone());
        code(&lp(&["replay", &w]), 2);
        code(&lp(&["telling", &w]), 2);
    }
    let (_, w) = approved("store_numbers_state");
    edit(&format!("{w}/state.json"), |st| {
        let extra = st["entries"][0].clone();
        st["entries"].as_array_mut().unwrap().push(extra);
        st["entries"][2]["entry"] = json!(0);
    });
    reseal_state(&w);
    code(&lp(&["status", &w]), 2);
    edit(&format!("{w}/state.json"), |st| st["chain_sha256"] = json!("é"));
    code(&lp(&["status", &w]), 2);
}

#[test]
fn nothing_a_record_holds_is_printed_raw() {
    const EVIL: &str = "x\u{1b}[2J\nentry 9: forged";
    let raw = |o: &Out| {
        let t = format!("{}{}", o.stdout, o.stderr);
        assert!(!t.contains('\u{1b}') && !t.lines().any(|l| l.starts_with("entry 9: forged")), "{t}");
        t
    };
    for k in ["gate", "kernel", "submitted", "title", "upgraded"] {
        let (s, w) = approved("store_raw");
        edit(&verdict(&w, 2), |v| v[k] = json!(EVIL));
        reseal(&w);
        for o in [lp(&["replay", &w]), fact(&s, &w, "q(corin)."), lp(&["status", &w])] {
            raw(&o);
        }
        assert!(raw(&lp(&["replay", &w])).contains("entry 2: verdict.json is malformed"), "{k}");
    }
    // Plain ASCII, and no control character, but not a version or a date.
    for (k, x) in [("gate", "loreproof 0.9.0\u{202e}"), ("gate", "é"), ("submitted", "yesterday")] {
        let (_, w) = approved("store_raw");
        edit(&verdict(&w, 2), |v| v[k] = json!(x));
        reseal(&w);
        code(&lp(&["replay", &w]), 2);
    }
    let long = "x".repeat(65);
    type Edit = fn(&mut Value, &str);
    let edits: [Edit; 7] = [
        |st, x| st["entries"][1]["author"] = json!(format!("agent:{x}")),
        |st, x| st["gate"] = json!(x),
        |st, x| st["kernel"] = json!(x),
        |st, x| st["entries"][1]["date"] = json!(x),
        |st, x| st["entries"][1]["status"] = json!(x),
        |st, x| st["continuities"][0]["name"] = json!(x),
        |st, x| st["derived"] = json!(x),
    ];
    for (i, e) in edits.iter().enumerate() {
        let (s, w) = approved("store_raw");
        edit(&format!("{w}/state.json"), |st| {
            st["entries"][1]["status"] = json!("stale");
            e(st, if i == 1 { &long } else { EVIL });
        });
        reseal_state(&w);
        for o in [
            lp(&["status", &w]),
            lp(&["explain", &w, "badge(alda)"]),
            lp(&["history", &w, "alda"]),
            lp(&["replay", &w]),
            fact(&s, &w, "q(corin)."),
        ] {
            raw(&o);
        }
        assert!(code(&lp(&["replay", &w]), 0).contains("byte for byte"));
    }
    // An attestation's reviewer, artifact and verdict, and a pending record.
    for k in ["reviewer", "artifact"] {
        let (s, w) = told("store_raw_told", "upheld", "reviewer:ivo");
        reseal_attestation(&w, |r| r[k] = json!(EVIL));
        for o in [lp(&["telling", &w]), lp(&["status", &w]), lp(&["replay", &w]), fact(&s, &w, "q(corin).")] {
            assert!(o.code != 0, "{}", o.stdout);
            raw(&o);
        }
    }
    let (s, w) = approved("store_raw_pending");
    code(&submit(&w, &contribution(&s, "c", "agent:ann", "@in trunk\npred mark(person).\n"), "agent:ann"), 3);
    let mp = format!("{w}/pending/p2/meta.json");
    let good = fs::read(&mp).unwrap();
    for (k, x) in [("author", "agent:"), ("author", EVIL), ("state", EVIL), ("title", EVIL), ("author", "agent:bob")] {
        edit(&mp, |m| m[k] = json!(x));
        let mut all = vec![lp(&["review-packet", &w, "p2"]), lp(&["review", &w, "p2", "--as", "owner", "approve"])];
        if x != "agent:bob" {
            all.push(lp(&["pending", &w]));
        }
        for o in all {
            assert_eq!(o.code, 2, "{k} {x}: {}", o.stdout);
            raw(&o);
        }
        fs::write(&mp, &good).unwrap();
    }
    assert!(!Path::new(&verdict(&w, 3)).exists());
}

#[test]
fn replay_accepts_only_identities_that_could_have_acted() {
    let cases: [(&str, &str, &str); 8] = [
        ("agent:zoe", "steward:sue", "is not the contribution's author"),
        ("owner", "steward:sue", "is not the contribution's author"),
        ("agent:owner", "steward:sue", "is not an identity"),
        ("agent:ann\nentry 9: forged", "steward:sue", "is not an identity"),
        ("agent:ann", "steward:owner", "is not by a steward or the owner"),
        ("agent:ann", "steward:", "is not by a steward or the owner"),
        ("agent:ann", "agent:sue", "is not by a steward or the owner"),
        ("agent:ann", "steward:ann", "is by the same party"),
    ];
    for (author, by, why) in cases {
        let (s, w) = approved("store_identities");
        edit(&verdict(&w, 2), |v| {
            v["author"] = json!(author);
            v["approvals"][0]["by"] = json!(by);
        });
        reseal(&w);
        for args in [vec!["replay", &w], vec!["replay", &w, "--write"]] {
            let t = code(&lp(&args), 1);
            assert!(t.contains("entry 2") && t.contains("differs") && t.contains(why), "{author} {by}: {t}");
            assert!(!t.lines().any(|l| l.starts_with("entry 9")), "{t}");
        }
        assert_eq!(fs::read_dir(format!("{w}/log")).unwrap().count(), 2);
        // Nor is anything built upon it.
        if why != "is not the contribution's author" {
            code(&fact(&s, &w, "q(corin)."), 2);
        }
    }
    // An approval beyond what its class needs is no exception.
    let (_, w) = approved("store_identities");
    edit(&verdict(&w, 2), |v| {
        v["approvals"].as_array_mut().unwrap().push(json!({"by": "steward:ann", "assurance": "attested", "note": ""}))
    });
    reseal(&w);
    assert!(code(&lp(&["replay", &w]), 1).contains("same party"));
    // Reviewers.
    for who in ["agent:ivo", "reviewer:owner", "reviewer:", "reviewer:bob", "x\ny"] {
        let (s, w) = told("store_reviewers", "upheld", "reviewer:ivo");
        reseal_attestation(&w, |r| r["reviewer"] = json!(who));
        let t = code(&lp(&["replay", &w]), 1);
        assert!(t.contains("entry 2 (accepted by") && t.contains("the attestation by"), "{who}: {t}");
        code(&fact(&s, &w, "q(corin)."), 2);
    }
}

#[test]
fn a_pending_id_that_no_next_one_follows_is_refused() {
    let (s, w) = approved("store_last_id");
    let c = contribution(&s, "c", "agent:ann", "@in trunk\npred mark(person).\n");
    let last = format!("{w}/pending/p4294967295");
    copy_dir(Path::new(&format!("{w}/pending/p1")), Path::new(&last));
    edit(&format!("{last}/meta.json"), |m| m["id"] = json!("p4294967295"));
    assert!(code(&submit(&w, &c, "agent:ann"), 2).contains("exhausted"));
    assert!(!Path::new(&format!("{w}/pending/p0")).exists());
    fs::rename(&last, format!("{w}/pending/p4294967296")).unwrap();
    assert!(code(&submit(&w, &c, "agent:ann"), 2).contains("malformed"));
    assert_eq!(fs::read_dir(format!("{w}/pending")).unwrap().count(), 2);
}

/// A file with several names, and one that blocks whoever opens it, are made here only on Unix: the standard library
/// shows the number of names of a file only there.
#[cfg(unix)]
#[test]
fn the_gate_opens_only_regular_files_of_a_world() {
    let (s, w) = approved("store_hard_link");
    let victim = s.join("victim");
    fs::write(&victim, "keep\n").unwrap();
    fs::remove_file(format!("{w}/.lock")).unwrap();
    fs::hard_link(&victim, format!("{w}/.lock")).unwrap();
    for o in [fact(&s, &w, "q(corin)."), lp(&["replay", &w, "--write"])] {
        assert!(code(&o, 2).contains(".lock is not a regular file with a single name"));
    }
    assert_eq!(fs::read_to_string(&victim).unwrap(), "keep\n");
    let names = [
        "state.json",
        "attest.log",
        ".lock",
        "log/000001/verdict.json",
        "log/000001/contribution.lore",
        "log/000001/artifacts/x",
        "pending/p1/meta.json",
        "pending/p1/contribution.lore",
    ];
    for name in names {
        let (s, w) = approved("store_pipe");
        let p = format!("{w}/{name}");
        fs::create_dir_all(Path::new(&p).parent().unwrap()).unwrap();
        let _ = fs::remove_file(&p);
        assert!(std::process::Command::new("mkfifo").arg(&p).status().unwrap().success());
        let c = contribution(&s, "c", "agent:ann", "@in trunk\nq(corin).\n");
        for args in [
            vec!["status", &w],
            vec!["query", &w, "q(X)"],
            vec!["check", &w, &c],
            vec!["submit", &w, &c, "--as", "agent:ann"],
            vec!["review", &w, "p1", "--as", "owner", "reject"],
            vec!["replay", &w],
            vec!["replay", &w, "--write"],
        ] {
            let t = code(&lp(&args), 2);
            assert!(t.contains(name) && t.contains("is not a regular file"), "{name} {args:?}: {t}");
        }
    }
}

#[test]
fn every_entrys_format_is_checked_and_a_refused_world_exits_2() {
    let (s, w) = approved("store_middle_format");
    code(&fact(&s, &w, "q(corin)."), 0);
    edit(&verdict(&w, 2), |v| v["format"] = json!(3));
    reseal(&w);
    let c = contribution(&s, "c", "agent:ann", "@in trunk\nr(vell).\n");
    for args in [
        vec!["status", &w],
        vec!["query", &w, "q(X)"],
        vec!["pending", &w],
        vec!["check", &w, &c],
        vec!["submit", &w, &c, "--as", "agent:ann"],
        vec!["review", &w, "p1", "--as", "owner", "reject"],
        vec!["attest", &w, "1", "--artifact", "x", "--claims", &c, "--as", "reviewer:ivo"],
        vec!["replay", &w],
        vec!["replay", &w, "--write"],
        vec!["replay", &w, "--write", "--upgrade"],
    ] {
        assert!(code(&lp(&args), 2).contains("entry 2 is in log format 3"), "{args:?}");
    }
    assert!(!Path::new(&verdict(&w, 4)).exists());
    let (s, w) = approved("store_refused_link");
    if link(&s, &Path::new(&w).join("log/000001/z")) {
        for args in [vec!["replay", &w], vec!["replay", &w, "--write"]] {
            assert!(code(&lp(&args), 2).contains("is a symbolic link"));
        }
    }
    // A difference is 1: a broken chain is one.
    let (_, w) = approved("store_broken_chain");
    edit(&verdict(&w, 2), |v| v["approvals"][0]["by"] = json!("steward:eve"));
    assert!(code(&lp(&["replay", &w]), 1).contains("hash chain is broken"));
}
