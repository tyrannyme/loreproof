//! Stage 6: expectations, revisions and repair (system spec 8, 10), and stage 8: attest (spec 11.2).
mod common;
use common::*;

#[test]
fn a_revision_quarantines_the_most_recent_contribution_it_contradicts() {
    let (s, w) = ondermere("quarantine");
    let a = contribution(
        &s,
        "tamsin",
        "agent:a",
        "@in trunk\nentity tamsin_fell : person.\nborn(tamsin_fell, 300).\ndied(tamsin_fell, 360).\n",
    );
    assert_eq!(submit(&w, &a, "agent:a").code, 0);
    let b = contribution(
        &s,
        "fair",
        "agent:b",
        "@in trunk\nentity ev_y : event.\nhappened(ev_y, saltgate, 350).\nattended(tamsin_fell, ev_y).\n",
    );
    assert_eq!(submit(&w, &b, "agent:b").code, 0);
    let r = contribution(&s, "revise", "agent:a", "@retract trunk\ndied(tamsin_fell, 360).\n\n@in trunk\ndied(tamsin_fell, 340).\n");
    let o = submit(&w, &r, "agent:a");
    assert_eq!(o.code, 3, "a revision needs a steward: {}", o.stdout);
    assert_eq!(o.json()["quarantined"][0]["entry"], 3, "the dry run says what it would quarantine");
    let o = lp(&["review", &w, "p1", "--as", "steward:ada", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["quarantined"][0]["entry"], 3);
    assert!(j["quarantined"][0]["reason"].as_str().unwrap().contains("dead_actor(tamsin_fell,350)"));
    assert_eq!(status_of(&w, 3), "quarantined");
    // Its facts are out of the view.
    assert_eq!(lp(&["query", &w, "attended(tamsin_fell, E)", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    // The repair plan splits the justification into the entry's own facts and canon.
    let p = lp(&["repair-plan", &w, "3", "--json"]).json();
    let item = &p["items"][0];
    assert_eq!(item["constraint"], "dead_actor");
    let yours: Vec<&str> = item["yours"].as_array().unwrap().iter().map(|f| f["fact"].as_str().unwrap()).collect();
    assert!(yours.contains(&"attended(tamsin_fell,ev_y)"));
    assert_eq!(item["canon"][0]["fact"], "died(tamsin_fell,340)");
    assert!(item["canon"][0]["stated"][0].as_str().unwrap().starts_with("entry 4 line 11, attributed to agent:a on "));
    assert!(item["bounds"][0].as_str().unwrap().contains("would need to be <= 340"), "{item}");
    assert!(lp(&["repair-plan", &w, "3"]).has("@supersedes 3"));
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_self_contradictory_revision_is_rejected() {
    let (s, w) = ondermere("self_contradictory");
    let r = contribution(&s, "hester", "owner", "@retract trunk\ndied(hester_astel, 345).\n\n@in trunk\ndied(hester_astel, 340).\n");
    let o = submit(&w, &r, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("self-contradictory"), "{}", o.stdout);
    assert_eq!(o.json()["violations"][0]["constraint"], "dead_actor");
}

#[test]
fn breaking_a_checked_expectation_makes_its_owner_stale_until_it_holds_again() {
    let (s, w) = ondermere("stale");
    let x = contribution(&s, "x", "agent:x", "@expect trunk\nnot attended(oriel_morrow, ev_masque).\n");
    assert_eq!(submit(&w, &x, "agent:x").code, 0);
    let y = contribution(&s, "y", "agent:y", "@in trunk\nattended(oriel_morrow, ev_masque).\n");
    let o = submit(&w, &y, "agent:y");
    assert_eq!(o.code, 0, "soft: someone else's checked expectation does not reject: {}", o.stdout);
    let j = o.json();
    assert_eq!(j["stale"][0]["entry"], 2);
    assert!(j["stale"][0]["reason"].as_str().unwrap().contains("expectation 2.1 fails"));
    assert_eq!(status_of(&w, 2), "stale");
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(format!("{w}/log/000003/verdict.json")).unwrap()).unwrap();
    assert_eq!(v["stale"][0]["entry"], 2, "the breaking contribution's verdict lists it");
    let p = lp(&["repair-plan", &w, "2"]);
    assert!(p.has("expectation failure in trunk") && p.has("attended(oriel_morrow,ev_masque)"), "{}", p.stdout);
    // The author of y withdraws it: own entry, nothing else depends on it, so class A.
    let undo = contribution(&s, "undo", "agent:y", "@supersedes 3\n");
    let o = submit(&w, &undo, "agent:y");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["class"], "A");
    assert_eq!(o.json()["restored"][0], 2);
    assert_eq!(status_of(&w, 2), "active");
    assert_eq!(status_of(&w, 3), "superseded");
    // Superseding someone else's entry is a revision for a steward.
    let other = contribution(&s, "other", "agent:z", "@supersedes 2\n");
    assert_eq!(submit(&w, &other, "agent:z").code, 3);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

const PROOF: &str = "@in trunk
entity ev_q : event.
happened(ev_q, saltgate, 300).
attended(gil_reed, ev_q).

@expect trunk
active(gil_reed, 300).

@proof trunk
proof gil_active: active(gil_reed, 300).
  1: fact attended(gil_reed, ev_q).
  2: fact happened(ev_q, saltgate, 300).
  3: derive active(gil_reed, 300) with P = gil_reed, E = ev_q, T = 300 from 1, 2.
qed.
";

#[test]
fn proofs_are_verified_by_the_kernel_and_re_proved_after_a_revision() {
    let (s, w) = ondermere("reprove");
    let bad = contribution(&s, "bad", "agent:x", &PROOF.replace("from 1, 2", "from 1"));
    let o = submit(&w, &bad, "agent:x");
    assert_eq!(o.code, 1);
    assert!(o.json()["proof_failures"][0].as_str().unwrap().contains("invalid at step 3"), "{}", o.stdout);
    let x = contribution(&s, "x", "agent:x", PROOF);
    let o = submit(&w, &x, "agent:x");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["expectations"][0]["assurance"], "proved");
    // The owner retracts the fact the proof used; the expectation still holds through the Reed Crown, so the gate
    // finds a new certificate and the entry stays active.
    let r = contribution(&s, "retract", "owner", "@retract trunk\nattended(gil_reed, ev_q).\n");
    let o = submit(&w, &r, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(status_of(&w, 2), "active");
    let st = state(&w);
    let e = st["expectations"].as_array().unwrap().iter().find(|e| e["entry"] == 2).unwrap();
    assert_eq!(e["assurance"], "proved");
    assert!(e["certificate"].as_str().unwrap().contains("passed(reed_crown,morwen_reed,gil_reed,300)"), "{e}");
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_contributions_own_expectations_must_hold() {
    let (s, w) = ondermere("own_expectation");
    let c = contribution(&s, "x", "agent:x", "@expect trunk\nknew(sabeth_morrow, s_deep_chord, 301).\n");
    let o = submit(&w, &c, "agent:x");
    assert_eq!(o.code, 1);
    let v = &o.json()["violations"][0];
    assert_eq!(v["expectation"], "knew(sabeth_morrow,s_deep_chord,301).");
    assert!(v["hints"].to_string().contains("fails at `learned(sabeth_morrow,s_deep_chord,L)`"), "{v}");
}

#[test]
fn attest_compares_a_blind_extraction_with_what_was_declared() {
    let (s, w) = ondermere("attest");
    std::fs::create_dir_all(s.join("artifacts/stories")).unwrap();
    std::fs::write(s.join("artifacts/stories/feast.md"), "Gil Reed kept the feast at the Reedmarch in 320.").unwrap();
    let c = contribution(
        &s,
        "feast",
        "agent:mira",
        "@in trunk\nentity ev_feast : event.\nhappened(ev_feast, reedmarch, 320).\nattended(gil_reed, ev_feast).\n\n@artifact stories/feast.md stance narration\n",
    );
    assert_eq!(submit(&w, &c, "agent:mira").code, 0);
    let claims = s.join("extracted.lore");
    std::fs::write(
        &claims,
        "attended(gil_reed, ev_feast).\nborn(gil_reed, 270).\nattended(ilse_crane, ev_feast).\nattended(tamas_reed, ev_feast).\n",
    )
    .unwrap();
    let o =
        lp(&["attest", &w, "2", "--artifact", "stories/feast.md", "--claims", claims.to_str().unwrap(), "--as", "reviewer:rin", "--json"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    let j = o.json();
    let r: Vec<&str> = j["results"].as_array().unwrap().iter().map(|x| x["result"].as_str().unwrap()).collect();
    assert_eq!(r, ["covered", "covered", "uncovered", "conflicting"]);
    assert_eq!(j["assurance"], "attested");
    assert_eq!(j["reviewer"], "reviewer:rin");
    // Recorded in the attestation chain (spec 2).
    let chain = std::fs::read_to_string(std::path::Path::new(&w).join("attest.log")).unwrap();
    assert!(chain.lines().count() == 1 && chain.contains("reviewer:rin"), "{chain}");
    assert!(lp(&["attest", &w, "2", "--artifact", "stories/feast.md", "--claims", claims.to_str().unwrap(), "--as", "reviewer:rin"])
        .has("only this comparison is mechanical"));
    // Attestations do not change the canon or what replay reproduces.
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_revision_can_need_several_quarantine_steps_in_a_row() {
    let (s, w) = ondermere("quarantine_twice");
    let a = contribution(
        &s,
        "tamsin",
        "agent:a",
        "@in trunk\nentity tamsin_fell : person.\nborn(tamsin_fell, 300).\ndied(tamsin_fell, 360).\n",
    );
    assert_eq!(submit(&w, &a, "agent:a").code, 0);
    let b = contribution(
        &s,
        "fair",
        "agent:b",
        "@in trunk\nentity ev_y : event.\nhappened(ev_y, saltgate, 350).\nattended(tamsin_fell, ev_y).\n",
    );
    assert_eq!(submit(&w, &b, "agent:b").code, 0);
    // Entry 4 builds on entry 3's event; it contradicts nothing itself.
    let c = contribution(&s, "guest", "agent:c", "@in trunk\nentity mira_q : person.\nborn(mira_q, 320).\nattended(mira_q, ev_y).\n");
    assert_eq!(submit(&w, &c, "agent:c").code, 0);
    let r = contribution(&s, "revise", "agent:a", "@retract trunk\ndied(tamsin_fell, 360).\n\n@in trunk\ndied(tamsin_fell, 340).\n");
    assert_eq!(submit(&w, &r, "agent:a").code, 3);
    let o = lp(&["review", &w, "p1", "--as", "steward:ada", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let q = o.json()["quarantined"].clone();
    // First the contradiction removes entry 3; then entry 4 no longer fits the vocabulary without ev_y.
    assert_eq!((q[0]["entry"].as_u64(), q[1]["entry"].as_u64()), (Some(3), Some(4)), "{q}");
    assert!(q[0]["reason"].as_str().unwrap().contains("dead_actor(tamsin_fell,350)"));
    assert!(q[1]["reason"].as_str().unwrap().contains("no longer fit the vocabulary"), "{q}");
    assert_eq!((status_of(&w, 3), status_of(&w, 4), status_of(&w, 5)), ("quarantined".into(), "quarantined".into(), "active".into()));
    assert_eq!(lp(&["replay", &w]).code, 0);
}

/// A revision cannot quarantine an entry whose declarations its own statements use: removing them would leave the
/// revision's statements undeclared. The violations are reported, not a name error, with choices too.
#[test]
fn a_revision_cannot_quarantine_an_entry_whose_declarations_it_uses() {
    const G: &str = "@contribution
title: Towns
author: owner
base: 0
summary: Towns that rule and fall.

@in trunk
sort town.
pred rules(town, time).
pred fell(town, time).
pred ruin(town).
%! {T} rules at {Y} after it fell at {F}.
constraint ruled_after_fall(T, Y, F) :- rules(T, Y), fell(T, F), F < Y.
";
    for (name, revision) in [
        ("plain", "@in trunk\nfell(T, 10) :- ruin(T).\nruin(harl).\n"),
        ("choice", "@in trunk\nfell(T, 10) :- ruin(T).\nchoice ?ruined : town in {harl, vost}.\nruin(?ruined).\n"),
    ] {
        let (s, w) = tiny(&format!("revision_uses_{name}"), G);
        let towns = contribution(&s, "towns", "agent:mira", "@in trunk\nentity harl : town.\nentity vost : town.\nrules(harl, 50).\n");
        assert_eq!(submit(&w, &towns, "agent:mira").code, 0);
        let r = contribution(&s, "ruin", "owner", revision);
        let o = submit(&w, &r, "owner");
        assert_eq!(o.code, 1, "{name}: {}", o.stdout);
        assert!(!o.has("undeclared entity"), "{name}: {}", o.stdout);
        let j = o.json();
        assert_eq!(j["problems"].as_array().unwrap().len(), 0, "{name}: {}", o.stdout);
        assert_eq!(j["violations"][0]["constraint"], "ruled_after_fall", "{name}: {}", o.stdout);
        assert!(j["notes"].to_string().contains("cannot quarantine because its own statements use declarations from it"), "{name}: {j}");
        assert_eq!(status_of(&w, 2), "active");
        if name == "choice" {
            assert_eq!(j["violations"][0]["choices"]["?ruined"], "harl", "{}", o.stdout);
        }
    }
    // When the revision uses nothing of the entry, the entry is quarantined as before.
    let (s, w) = tiny("revision_uses_nothing", G);
    let towns = contribution(&s, "towns", "agent:mira", "@in trunk\nentity harl : town.\nrules(harl, 50).\n");
    assert_eq!(submit(&w, &towns, "agent:mira").code, 0);
    let r = contribution(&s, "ruin", "owner", "@in trunk\nfell(T, 10) :- rules(T, Y).\n");
    let o = submit(&w, &r, "owner");
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    assert_eq!(o.json()["quarantined"][0]["entry"], 2, "{}", o.stdout);
}
