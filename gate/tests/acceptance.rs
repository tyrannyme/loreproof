//! Regression tests for the review of the acceptance path (runs/review/acceptance-notes.md), each named after its
//! finding, and for what system specification 2.1 changed there: the log's two chains and the replay that derives every
//! consequence again (2), crash safety (2), approvals bound to the effect shown (7.6), the reserved name (7.1), the
//! retired-continuity rule on every route (4.3), closures of descendants (7.2), and bounds on the gate's own work (5.6).
mod common;
use common::*;
use serde_json::{json, Value};
use std::path::Path;
use std::time::{Duration, Instant};

/// An invented world: three people, a few open predicates, nothing constrained yet.
const ASHGROVE: &str = "@contribution
title: Ashgrove
author: owner
base: 0
summary: A purpose-built world for the acceptance tests.

@in trunk
sort person.
pred q(person).
pred r(person).
pred u(person).
pred t(person, time).
entity alda : person.
entity corin : person.
entity vell : person.
";

/// Asserts the exit status; returns the JSON output, or null for text output.
fn ok(o: &Out, code: i32) -> Value {
    assert_eq!(o.code, code, "{}{}", o.stdout, o.stderr);
    serde_json::from_str(&o.stdout).unwrap_or(Value::Null)
}

fn file(dir: &Path, name: &str, author: &str, body: &str) -> String {
    contribution(dir, name, author, body)
}

fn verdict_path(w: &str, n: u32) -> String {
    format!("{w}/log/{n:06}/verdict.json")
}

fn read(p: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap()
}

fn write(p: &str, v: &Value) {
    std::fs::write(p, serde_json::to_string_pretty(v).unwrap()).unwrap();
}

#[test]
fn f1_superseding_an_entry_in_a_retired_continuity_is_rejected() {
    let (s, w) = tiny("acc_f1", ASHGROVE);
    ok(&submit(&w, &file(&s, "b", "owner", "@continuity b1 from trunk\n@continuity b2 from trunk\n"), "owner"), 0);
    ok(&submit(&w, &file(&s, "ann", "agent:ann", "@in b1\nq(alda).\n"), "agent:ann"), 0);
    let merge = "@continuity m from trunk merges b1, b2\n@in m\n@carry b1\nq(alda).\n";
    ok(&submit(&w, &file(&s, "merge", "owner", merge), "owner"), 0);
    ok(&submit(&w, &file(&s, "retire", "owner", "@retire b1\n"), "owner"), 0);
    // Every route that would change b1 is closed: superseding entry 3, retracting from b1, adding to it, excluding in it.
    for (name, author, body) in [
        ("sup", "agent:bob", "@supersedes 3\n"),
        ("sup_owner", "owner", "@supersedes 3\n"),
        ("retract", "agent:bob", "@retract b1\nq(alda).\n"),
        ("add", "agent:bob", "@in b1\nq(corin).\n"),
        ("branch", "agent:bob", "@continuity b3 from b1\n"),
    ] {
        let o = submit(&w, &file(&s, name, author, body), author);
        let j = ok(&o, 1);
        assert!(j["problems"].to_string().contains("b1 is retired"), "{name}: {}", o.stdout);
    }
    assert_eq!(status_of(&w, 4), "active", "the owner's merge stands");
    ok(&lp(&["replay", &w, "--json"]), 0);
}

#[test]
fn f2_a_fact_under_a_descendants_closure_needs_a_steward() {
    let (s, w) = tiny("acc_f2", ASHGROVE);
    ok(&submit(&w, &file(&s, "b1", "owner", "@continuity b1 from trunk\n@in b1\nclosed q(_).\nq(corin).\n"), "owner"), 0);
    let o = submit(&w, &file(&s, "vell", "agent:mal", "@in trunk\nq(vell).\n"), "agent:mal");
    let j = ok(&o, 3);
    assert_eq!(j["class"], "B");
    assert!(j["class_reasons"].to_string().contains("closed q(_) in b1"), "{}", o.stdout);
    // The same for a closure of a branch created later, two levels below.
    ok(&submit(&w, &file(&s, "b2", "owner", "@continuity b2 from b1\n@in b2\nclosed r(_).\n"), "owner"), 0);
    let j = ok(&check(&w, &file(&s, "again", "agent:mal", "@in trunk\nr(corin).\n")), 3);
    assert!(j["class_reasons"].to_string().contains("closed r(_) in b2"), "{j}");
}

#[test]
fn f3_an_approval_approves_the_effect_that_was_shown() {
    let (s, w) = tiny("acc_f3", ASHGROVE);
    ok(&submit(&w, &file(&s, "ann", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    let j = ok(&submit(&w, &file(&s, "no_q", "owner", "@in trunk\nconstraint no_q(X) :- q(X).\n"), "owner"), 3);
    assert_eq!(j["quarantined"].as_array().unwrap().len(), 1);
    ok(&submit(&w, &file(&s, "bob", "agent:bob", "@in trunk\nq(vell).\n"), "agent:bob"), 0);
    // The effect now quarantines entries 2 and 3; the owner saw one. Nothing is applied, and the record shows the new effect.
    let o = lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]);
    let j = ok(&o, 3);
    assert!(j["message"].as_str().unwrap().contains("NOT APPLIED"), "{}", o.stdout);
    assert!(j["effect_changed"].to_string().contains("quarantine entry 3, entry 2 (shown: entry 2)"), "{j}");
    assert_eq!(state(&w)["head"], 3);
    let meta = read(&format!("{w}/pending/p1/meta.json"));
    assert_eq!(meta["quarantine"], json!([3, 2]));
    assert!(meta["approvals"].as_array().unwrap().is_empty());
    // Approving the effect now shown applies it.
    let j = ok(&lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]), 0);
    assert_eq!(j["quarantined"].as_array().unwrap().len(), 2);
    assert_eq!((status_of(&w, 2), status_of(&w, 3)), ("quarantined".into(), "quarantined".into()));
    ok(&lp(&["replay", &w, "--json"]), 0);
}

#[test]
fn f4_replay_derives_every_consequence_again_and_checks_authority() {
    let (s, w) = tiny("acc_f4", ASHGROVE);
    ok(&submit(&w, &file(&s, "ann", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    ok(&submit(&w, &file(&s, "bob", "agent:bob", "@in trunk\nq(corin).\n"), "agent:bob"), 0);
    ok(&lp(&["replay", &w]), 0);
    let base = Path::new(&w).parent().unwrap().to_path_buf();
    let copy = |name: &str| {
        let d = base.join(name);
        let _ = std::fs::remove_dir_all(&d);
        copy_dir(Path::new(&w), &d);
        d.to_str().unwrap().to_string()
    };
    // A: an edited verdict that says entry 3 quarantined entry 2. The chain does not cover what an entry did to others,
    // so replay derives it again and finds the difference.
    let a = copy("a");
    let mut v = read(&verdict_path(&a, 3));
    v["quarantined"] = json!([{"entry": 2, "continuity": "trunk", "reason": "edited", "detail": []}]);
    write(&verdict_path(&a, 3), &v);
    let o = lp(&["replay", &a]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("entry 3: replay does not reproduce it") && o.has("quarantined"), "{}{}", o.stdout, o.stderr);
    // B: the author of an entry edited, with the chain recomputed: the chain is whole, and authority fails.
    let b = copy("b");
    ok(&submit(&b, &file(&s, "c", "owner", "@in trunk\nconstraint no_r(X) :- r(X).\n"), "owner"), 0);
    let mut v = read(&verdict_path(&b, 4));
    v["author"] = json!("agent:mal");
    write(&verdict_path(&b, 4), &v);
    let cp = format!("{b}/log/000004/contribution.lore");
    std::fs::write(&cp, std::fs::read_to_string(&cp).unwrap().replace("author: owner", "author: agent:mal")).unwrap();
    reseal(&b);
    let o = lp(&["replay", &b]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("entry 4") && o.has("would leave it pending"), "{}{}", o.stdout, o.stderr);
    // C: an approval removed from a decision record without recomputing the chain breaks it.
    let c = copy("c");
    let mut v = read(&verdict_path(&c, 2));
    v["class"] = json!("C");
    write(&verdict_path(&c, 2), &v);
    let o = lp(&["replay", &c]);
    assert!(o.code == 1 && o.has("hash chain is broken"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn f5_one_contribution_of_chained_unknowns_does_not_slow_every_later_submission() {
    let (s, w) = tiny("acc_f5", ASHGROVE);
    let n = 1500;
    let mut body = String::from("@in trunk\n");
    for i in 0..n {
        body += &format!("unknown ?k{i} : time in [0, 100000].\n");
    }
    for i in (0..n - 1).rev() {
        body += &format!("before(?k{i}, ?k{}, 1).\n", i + 1);
    }
    ok(&submit(&w, &file(&s, "chain", "agent:ann", &body), "agent:ann"), 0);
    let t = Instant::now();
    ok(&submit(&w, &file(&s, "u", "agent:bob", "@in trunk\nu(alda).\n"), "agent:bob"), 0);
    let took = t.elapsed();
    // The review measured 16 s for n = 2000 in a release build (cubic in n); what is left is linear in the view.
    assert!(took < Duration::from_secs(20), "a later submission took {took:?}");
}

#[test]
fn f6_the_name_owner_is_reserved() {
    let (s, w) = tiny("acc_f6", ASHGROVE);
    for who in ["agent:owner", "steward:owner"] {
        let f = file(&s, &who.replace(':', "_"), who, "@in trunk\nq(alda).\n");
        let o = submit(&w, &f, who);
        assert_eq!(o.code, 2, "{}", o.stdout);
        assert!(o.has("reserved"), "{}{}", o.stdout, o.stderr);
        assert_eq!(check(&w, &f).code, 2);
    }
    let o = lp(&["attest", &w, "1", "--artifact", "x", "--telling", "x", "--as", "reviewer:owner"]);
    assert!(o.code == 2 && o.has("reserved"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn f7_withdrawing_an_entry_that_others_depend_on_needs_a_steward() {
    let (s, w) = tiny("acc_f7", ASHGROVE);
    ok(&submit(&w, &file(&s, "b1", "owner", "@continuity b1 from trunk\n@in trunk\nq(corin).\n"), "owner"), 0);
    ok(&submit(&w, &file(&s, "ex", "agent:ann", "@in b1\n@exclude\nq(corin).\n@proposed trunk\nq(alda).\n"), "agent:ann"), 3);
    ok(&lp(&["review", &w, "p1", "--as", "steward:sue", "approve"]), 0);
    ok(&submit(&w, &file(&s, "exp", "agent:bob", "@expect b1\nnot q(corin).\n"), "agent:bob"), 0);
    let o = submit(&w, &file(&s, "undo", "agent:ann", "@supersedes 3\n"), "agent:ann");
    let j = ok(&o, 3);
    assert_eq!(j["class"], "B");
    assert_eq!(j["stale"][0]["entry"], 4, "{}", o.stdout);
    // An entry with a proposal only, that nothing depends on, is the author's to withdraw (class A).
    ok(&submit(&w, &file(&s, "prop", "agent:ann", "@proposed trunk\nr(vell).\n"), "agent:ann"), 0);
    let j = ok(&submit(&w, &file(&s, "withdraw", "agent:ann", "@supersedes 5\n"), "agent:ann"), 0);
    assert_eq!(j["class"], "A");
}

#[test]
fn f8_replay_audits_the_whole_log_whatever_state_json_records() {
    let (s, w) = tiny("acc_f8", ASHGROVE);
    let early = std::fs::read(format!("{w}/state.json")).unwrap();
    ok(&submit(&w, &file(&s, "a", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    ok(&submit(&w, &file(&s, "b", "agent:ann", "@in trunk\nq(corin).\n"), "agent:ann"), 0);
    std::fs::write(format!("{w}/state.json"), early).unwrap();
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("entry 3: hash chain ok") && o.has("records head 1; the log has 3 entries"), "{}", o.stdout);
    ok(&lp(&["replay", &w, "--write"]), 0);
    assert_eq!(state(&w)["head"], 3);
}

#[test]
fn f9_open_proposals_a_submission_cannot_affect_are_not_searched_again() {
    let (s, w) = tiny("acc_f9", ASHGROVE);
    let n = 60;
    let mut first = Duration::ZERO;
    let mut last = Duration::ZERO;
    for i in 0..n {
        let body = format!("@in trunk\nunknown ?x{i} : time in [0, 1000].\n@proposed trunk\nt(alda, ?x{i}).\n");
        let t = Instant::now();
        ok(&submit(&w, &file(&s, &format!("p{i}"), "agent:ann", &body), "agent:ann"), 0);
        if i == 0 {
            first = t.elapsed();
        }
        last = t.elapsed();
    }
    assert_eq!(state(&w)["proposals"].as_array().unwrap().len(), n);
    // Each submission searches its own proposal only: the last costs about what the first did (the review measured the
    // 150th at 5.5 s in a release build, growing with the number of proposals).
    assert!(last < first * 6 + Duration::from_secs(2), "first {first:?}, last {last:?}");
    // A submission that does affect them re-examines them: a constraint on t.
    let j = ok(&check(&w, &file(&s, "c", "owner", "@in trunk\nconstraint late(P, T) :- t(P, T), T > 2000.\n")), 0);
    assert_eq!(j["decision"], "accepted");
}

#[test]
fn f10_a_crash_between_the_log_and_the_pending_record_never_applies_twice() {
    let (s, w) = tiny("acc_f10", ASHGROVE);
    ok(&submit(&w, &file(&s, "r", "agent:ann", "@in trunk\npred badge(person).\nbadge(alda).\n"), "agent:ann"), 3);
    ok(&lp(&["review", &w, "p1", "--as", "steward:sue", "approve"]), 0);
    // The state a crash after the log entry and before the pending record's update leaves.
    let mp = format!("{w}/pending/p1/meta.json");
    let mut m = read(&mp);
    m["state"] = json!("open");
    m["entry"] = Value::Null;
    write(&mp, &m);
    let o = lp(&["review", &w, "p1", "--as", "steward:tom", "approve"]);
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.has("already accepted"), "{}{}", o.stdout, o.stderr);
    assert_eq!(state(&w)["head"], 2);
    assert_eq!(read(&mp)["entry"], 2);
}

#[test]
fn f11_a_crash_while_parking_leaves_the_queue_usable() {
    let (s, w) = tiny("acc_f11", ASHGROVE);
    ok(&submit(&w, &file(&s, "a", "agent:ann", "@in trunk\npred badge(person).\nbadge(alda).\n"), "agent:ann"), 3);
    std::fs::remove_file(format!("{w}/pending/p1/meta.json")).unwrap();
    assert_eq!(lp(&["status", &w]).code, 0);
    assert_eq!(lp(&["pending", &w]).code, 0);
    let o = submit(&w, &file(&s, "b", "agent:ann", "@in trunk\npred mark(person).\nmark(alda).\n"), "agent:ann");
    let j = ok(&o, 3);
    assert_eq!(j["pending_id"], "p1", "the half-written p1 is removed, and its id is free again");
    assert!(j["notes"].to_string().contains("not completely written"), "{}", o.stdout);
    // Temporary files a crash leaves are removed when the world is next locked.
    std::fs::create_dir_all(format!("{w}/pending/.tmp-p9-1")).unwrap();
    std::fs::write(format!("{w}/.tmp-state.json-1"), "x").unwrap();
    ok(&submit(&w, &file(&s, "c", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    assert!(!Path::new(&format!("{w}/pending/.tmp-p9-1")).exists() && !Path::new(&format!("{w}/.tmp-state.json-1")).exists());
}

#[test]
fn f12_replay_reports_a_bad_verdict_and_never_crashes() {
    let (s, w) = tiny("acc_f12", ASHGROVE);
    ok(&submit(&w, &file(&s, "a", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    let mut v = read(&verdict_path(&w, 2));
    v["stale"] = json!([{"entry": 99, "continuity": "trunk", "reason": "edited", "detail": []}]);
    v["restored"] = json!([0]);
    write(&verdict_path(&w, 2), &v);
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 1, "{}{}", o.stdout, o.stderr);
    assert!(o.has("entry 2: replay does not reproduce it"), "{}{}", o.stdout, o.stderr);
    std::fs::write(verdict_path(&w, 2), "{ not json").unwrap();
    let o = lp(&["replay", &w]);
    assert!(o.code == 2 && o.has("entry 2: verdict.json is malformed"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn the_class_is_the_effects_whatever_its_phrasing_order_or_split() {
    let (s, w) = tiny("acc_phrasing", ASHGROVE);
    ok(
        &submit(
            &w,
            &file(&s, "base", "owner", "@in trunk\nq(alda).\nq(corin).\nunknown ?s : person in {alda, corin} sealed.\nr(?s).\n"),
            "owner",
        ),
        0,
    );
    let class_of = |name: &str, body: &str| {
        let j = check(&w, &file(&s, name, "agent:ann", body)).json();
        let mut cs: Vec<String> = j["class_reasons"].as_array().unwrap().iter().map(|r| r["class"].as_str().unwrap().to_string()).collect();
        cs.sort();
        (j["class"].as_str().unwrap().to_string(), cs)
    };
    let groups: [&[&str]; 4] = [
        &[
            "@in trunk\nentity mira : person.\nq(vell).\n",
            "@in trunk\nq(vell).\n@in trunk\nentity mira : person.\n",
            "@in trunk\nq(vell).\nentity mira : person.\n",
        ],
        &["@retract trunk\nq(alda).\nq(corin).\n", "@retract trunk\nq(corin).\n@retract trunk\nq(alda).\n"],
        &[
            "@continuity b from trunk\n@in b\nq(vell).\n@exclude\nq(alda).\n",
            "@in b\n@exclude\nq(alda).\n@in b\nq(vell).\n@continuity b from trunk\n",
        ],
        &["@in trunk\nr(alda).\nu(vell).\n", "@in trunk\nu(vell).\n@in trunk\nr(alda).\n"],
    ];
    let want = ["A", "B", "B", "C"];
    for (k, g) in groups.iter().enumerate() {
        let first = class_of(&format!("g{k}_0"), g[0]);
        assert_eq!(first.0, want[k], "group {k}: {first:?}");
        for (i, body) in g.iter().enumerate().skip(1) {
            assert_eq!(class_of(&format!("g{k}_{i}"), body), first, "group {k}, phrasing {i}");
        }
    }
}

#[test]
fn the_chain_covers_attestations_and_replay_applies_them_in_order() {
    let (s, w) = tiny("acc_attest", ASHGROVE);
    ok(&submit(&w, &file(&s, "rule", "owner", "@telling no_names\ntext: no narrator names vell\nforbid: vell\n"), "owner"), 0);
    let dir = s.join("tale");
    std::fs::create_dir_all(dir.join("artifacts")).unwrap();
    std::fs::write(dir.join("artifacts/tale.md"), "Alda walked to the grove.\nShe met someone there.\n").unwrap();
    let f = file(&dir, "tale", "agent:ann", "@in trunk\nq(alda).\n@artifact tale.md stance narration\n");
    ok(&submit(&w, &f, "agent:ann"), 0);
    let t = s.join("verdict.txt");
    std::fs::write(&t, "no_names: broken \"She met someone there.\"\n").unwrap();
    ok(&lp(&["attest", &w, "3", "--artifact", "tale.md", "--telling", t.to_str().unwrap(), "--as", "reviewer:ivo"]), 0);
    assert_eq!(status_of(&w, 3), "stale");
    ok(&submit(&w, &file(&s, "after", "agent:bob", "@in trunk\nq(vell).\n"), "agent:bob"), 0);
    assert_eq!(read(&verdict_path(&w, 4))["attestations"], 1);
    let o = lp(&["replay", &w]);
    assert!(o.code == 0 && o.has("state.json reproduced byte for byte"), "{}{}", o.stdout, o.stderr);
    // An edited attestation breaks its chain.
    let ap = format!("{w}/attest.log");
    std::fs::write(&ap, std::fs::read_to_string(&ap).unwrap().replace("reviewer:ivo", "reviewer:eve")).unwrap();
    let o = lp(&["replay", &w]);
    assert!(o.code == 1 && o.has("attestation chain is broken"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn crash_windows_of_the_log_and_the_attestation_chain_are_reconciled() {
    let (s, w) = tiny("acc_crash", ASHGROVE);
    ok(&submit(&w, &file(&s, "a", "agent:ann", "@in trunk\nq(alda).\n"), "agent:ann"), 0);
    let before = std::fs::read(format!("{w}/state.json")).unwrap();
    ok(&submit(&w, &file(&s, "b", "agent:ann", "@in trunk\nq(corin).\n"), "agent:ann"), 0);
    // A crash after the log entry and before state.json: the next command that changes the world folds the entry in once.
    std::fs::write(format!("{w}/state.json"), &before).unwrap();
    let o = submit(&w, &file(&s, "c", "agent:ann", "@in trunk\nq(vell).\n"), "agent:ann");
    let j = ok(&o, 0);
    assert_eq!(j["entry"], 4);
    assert!(j["notes"].to_string().contains("behind the log"), "{}", o.stdout);
    // state.json missing: read commands say how to rebuild it; replay --write rebuilds it and succeeds.
    std::fs::remove_file(format!("{w}/state.json")).unwrap();
    let o = lp(&["status", &w]);
    assert!(o.code == 2 && o.has("replay WORLD --write"), "{}{}", o.stdout, o.stderr);
    let o = lp(&["replay", &w, "--write"]);
    assert!(o.code == 0 && o.has("state.json was missing; rebuilt from the log"), "{}{}", o.stdout, o.stderr);
    ok(&lp(&["replay", &w]), 0);
}

#[test]
fn a_parked_class_c_contribution_says_who_can_release_it() {
    let (s, w) = tiny("acc_park", ASHGROVE);
    let o = lp(&["submit", &w, &file(&s, "c", "agent:ann", "@in trunk\nconstraint no_q(X) :- q(X).\n"), "--as", "agent:ann"]);
    assert_eq!(o.code, 3);
    assert!(o.stdout.contains("--as owner approve"), "{}", o.stdout);
    let o = lp(&["submit", &w, &file(&s, "b", "agent:ann", "@in trunk\npred badge(person).\n"), "--as", "agent:ann"]);
    assert!(o.stdout.contains("--as steward:NAME approve"), "{}", o.stdout);
}

#[test]
fn version_names_the_gate_kernel_and_specifications() {
    let o = lp(&["--version"]);
    assert_eq!(o.code, 0);
    assert!(o.stdout.contains(&format!("loreproof {}", env!("CARGO_PKG_VERSION"))), "{}", o.stdout);
    assert!(o.stdout.contains("kernel specification 2.0") && o.stdout.contains("system specification 2.1"), "{}", o.stdout);
}

#[test]
fn a_format_one_world_is_read_only_until_upgraded() {
    let d = scratch("acc_legacy").join("world");
    copy_dir(&root().join("eval/trial/world"), &d);
    let w = d.to_str().unwrap();
    let o = lp(&["replay", w]);
    assert!(o.code == 0 && o.has("format 1") && o.has("read-only"), "{}{}", o.stdout, o.stderr);
    let s = d.parent().unwrap();
    let f = file(s, "late", "agent:ann", "@in trunk\nentity late_comer : person.\n");
    let o = submit(w, &f, "agent:ann");
    assert!(o.code == 2 && o.has("--upgrade"), "{}{}", o.stdout, o.stderr);
    // The upgrade derives every verdict again; what the current rules do not allow, such as entries accepted without the
    // approval their class needs now, replay goes on reporting.
    let o = lp(&["replay", w, "--write", "--upgrade"]);
    assert!(o.code == 1 && o.has("upgraded"), "{}{}", o.stdout, o.stderr);
    let v = read(&verdict_path(w, 1));
    assert_eq!(v["format"], 2);
    assert!(v["upgraded"].as_str().unwrap().contains("covers it as found"));
    let differs = |o: &Out| -> Vec<u64> {
        assert_eq!(o.code, 1, "{}{}", o.stdout, o.stderr);
        o.json()["would_differ"].as_array().unwrap().iter().map(|x| x["entry"].as_u64().unwrap()).collect()
    };
    let o = lp(&["replay", w, "--json"]);
    assert_eq!(differs(&o), [4, 8, 9, 21, 22, 25]);
    assert_eq!(o.json()["state_reproduced"], true);
    ok(&submit(w, &f, "agent:ann"), 0);
    assert_eq!(differs(&lp(&["replay", w, "--json"])), [4, 8, 9, 21, 22, 25]);
}
