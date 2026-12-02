//! The extensions of the specification that need no kernel change: claim lines (system spec 6.2), proposals (9), telling
//! rules (11), provenance (12), continuities as entities and retirement (4.2, 4.3), reads without enumeration (13.3), and the
//! authority each needs (7.2).
mod common;
use common::*;
use serde_json::Value;
use std::path::Path;

fn claim<'a>(j: &'a Value, set: &str, cont: &str, line: &str) -> &'a Value {
    j["claims"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["claim_set"] == set && c["continuity"] == cont)
        .flat_map(|c| c["facts"].as_array().unwrap())
        .find(|f| f["fact"] == line)
        .unwrap_or_else(|| panic!("no line {line} in {j}"))
}

fn status(f: &Value) -> String {
    format!("{} {}", f["status"].as_str().unwrap(), f["assurance"].as_str().unwrap_or("-"))
}

// ------------------------------------------------------------------------------------------------- 1. claim lines

#[test]
fn claim_lines_have_computed_statuses_and_standing_is_over_lines() {
    let (s, w) = ondermere("claim_lines");
    let c = contribution(
        &s,
        "lines",
        "agent:mira",
        "@claims tale in trunk standing mistaken
not attended(anselm_crane, ev_masque).
not attended(oriel_morrow, ev_masque).
not rang(aurel_astel, bell_ommer, ev_vigil).
not died(anselm_crane, 301).
attended(anselm_crane, ev_masque) or died(anselm_crane, 301).
attended(anselm_crane, ev_masque) or attended(anselm_crane, ev_masque).
attended(anselm_crane, ev_masque) if died(anselm_crane, 301).
attended(anselm_crane, ev_masque) if attended(anselm_crane, ev_masque).
ancestor(ysolde_vane, wren_vane) if not rang(aurel_astel, bell_ommer, ev_vigil).

@in trunk
holds_belief(ezra_holm, tale, 405).
claim_from(tale, 400).
claim_until(tale, 405).
",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    let st = |l: &str| status(claim(&j, "tale", "trunk", l));
    // Silence is not knowledge; a closure is, and so is canon refuting the atom (Anselm died in 301).
    assert_eq!(st("not attended(oriel_morrow,ev_masque)"), "open -");
    assert_eq!(st("not attended(anselm_crane,ev_masque)"), "entailed proved");
    assert_eq!(st("not rang(aurel_astel,bell_ommer,ev_vigil)"), "entailed proved");
    assert_eq!(st("not died(anselm_crane,301)"), "refuted proved");
    assert_eq!(st("attended(anselm_crane,ev_masque) or died(anselm_crane,301)"), "entailed proved");
    assert_eq!(st("attended(anselm_crane,ev_masque) or attended(anselm_crane,ev_masque)"), "refuted proved");
    assert_eq!(st("attended(anselm_crane,ev_masque) if died(anselm_crane,301)"), "refuted proved");
    // Material implication: a refuted condition makes the line entailed, in that thin sense.
    let thin = claim(&j, "tale", "trunk", "attended(anselm_crane,ev_masque) if attended(anselm_crane,ev_masque)");
    assert_eq!(status(thin), "entailed proved");
    assert!(thin["note"].as_str().unwrap().contains("thin sense"));
    assert_eq!(thin["vacuously"], true, "{thin}");
    assert_eq!(st("ancestor(ysolde_vane,wren_vane) if not rang(aurel_astel,bell_ommer,ev_vigil)"), "entailed proved");
    // When the claim set was held is reported.
    let held = j["claims"][0]["held"].to_string();
    assert!(held.contains("claim_from(tale,400)") && held.contains("claim_until(tale,405)"), "{held}");
    // Standing over lines: `accurate` needs every line entailed.
    let a = contribution(&s, "acc", "agent:mira", "@claims tale2 in trunk standing accurate\nnot attended(oriel_morrow, ev_masque).\n");
    let o = check(&w, &a);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("declared accurate"));
    // A claim set may not end before it begins: a constraint of the prelude.
    let bad = contribution(
        &s,
        "ends",
        "agent:mira",
        "@claims tale3 in trunk\nborn(wren_vane, 372).\n\n@in trunk\nclaim_from(tale3, 410).\nclaim_until(tale3, 400).\n",
    );
    let o = check(&w, &bad);
    assert_eq!(o.code, 1);
    assert!(o.has("claim_until_before_from(tale3,410,400)") && o.has("cease to be held before it began"), "{}", o.stdout);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn claim_lines_never_enter_a_view_and_never_depend_on_the_witness() {
    // Content of a claim line cannot satisfy an expectation.
    let (s, w) = ondermere("claim_lines_view");
    let c = contribution(
        &s,
        "rely",
        "agent:mira",
        "@claims says in trunk\nattended(oriel_morrow, ev_masque) or attended(oriel_morrow, ev_quenching).\n\n@expect trunk\nattended(oriel_morrow, ev_masque).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.json()["violations"][0]["expectation"] == "attended(oriel_morrow,ev_masque).", "{}", o.stdout);
    // The same report whichever candidate the stored witness gives the sealed thief.
    let body = "@claims r in trunk
culprit(theft, ann) or culprit(theft, bob).
not culprit(theft, cy).
culprit(theft, ann) if culprit(theft, bob).
";
    let mut seen: Option<String> = None;
    for who in ["ann", "bob", "cy"] {
        let (s, w) = tiny(&format!("claim_lines_witness_{who}"), &TINY.replace("?thief = ann.", &format!("?thief = {who}.")));
        let c = contribution(&s, "lines", "agent:mira", body);
        let o = submit(&w, &c, "agent:mira");
        assert_eq!(o.code, 0, "{}", o.stdout);
        let facts = o.json()["claims"][0]["facts"].to_string();
        assert!(facts.contains("?thief"), "{facts}");
        match &seen {
            None => seen = Some(facts),
            Some(f) => assert_eq!(f, &facts, "the report differs when ?thief = {who}"),
        }
    }
}

// ------------------------------------------------------------------------------------------------- 2. proposals

#[test]
fn proposals_are_not_canon_and_their_status_is_recomputed() {
    let (s, w) = ondermere("proposals");
    let mira = contribution(&s, "mira", "agent:mira", "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\n");
    assert_eq!(submit(&w, &mira, "agent:mira").code, 0);
    let p = contribution(
        &s,
        "fair",
        "agent:tobi",
        "@proposed trunk\nentity ev_fair : event.\nhappened(ev_fair, saltgate, 395).\nattended(mira_quell, ev_fair).\n",
    );
    let o = submit(&w, &p, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["class"], "A");
    assert_eq!(o.json()["proposals"][0]["status"], "adoptable");
    // Not in any view: a query does not see it, and an expectation cannot rely on it.
    assert!(!lp(&["query", &w, "attended(mira_quell, E)", "--json"]).json()["answers"].to_string().contains("ev_fair"));
    let rely = contribution(&s, "rely", "agent:vera", "@expect trunk\nmember_at(ilse_crane, salt_compact, 310).\n");
    let join = contribution(&s, "join", "agent:tobi", "@proposed trunk\njoined(ilse_crane, salt_compact, 305).\n");
    assert_eq!(submit(&w, &join, "agent:tobi").code, 0);
    assert_eq!(check(&w, &rely).code, 1, "a proposal cannot satisfy an expectation");
    // Nor a constraint: what is missing stays missing.
    let reeve =
        contribution(&s, "reeve", "agent:vera", "@in trunk\ntook(harbor_reeve, ilse_crane, 310).\nleft(harbor_reeve, ilse_crane, 318).\n");
    let o = check(&w, &reeve);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("unsworn_officer"));
    // A later contribution changes what adopting would do: the status is recomputed.
    let death = contribution(&s, "death", "agent:mira", "@in trunk\ndied(mira_quell, 390).\n");
    let o = submit(&w, &death, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let st = state(&w);
    let fair = st["proposals"].as_array().unwrap().iter().find(|p| p["entry"] == 3).unwrap();
    assert_eq!(fair["status"], "conflicts", "{fair}");
    assert!(fair["conflicts"].to_string().contains("dead_actor(mira_quell,395)"));
    let o = lp(&["proposals", &w]);
    assert!(o.has("entry 3 \"fair\" by agent:tobi: conflicts") && o.has("violation in trunk: dead_actor(mira_quell,395)"), "{}", o.stdout);
    // Adopting needs at least a steward; the adopted statements become canon with their provenance.
    let adopt = contribution(&s, "adopt", "agent:tobi", "@adopts 4\n");
    let o = submit(&w, &adopt, "agent:tobi");
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert_eq!(o.json()["class"], "B");
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:sela", "approve"]).code, 0);
    let j = lp(&["query", &w, "joined(ilse_crane, salt_compact, Y)", "--json"]).json();
    assert_eq!(j["answers"][0]["bindings"]["Y"], "305");
    let h = lp(&["history", &w, "joined(ilse_crane, salt_compact, 305)"]);
    assert!(h.has("proposed in entry 4") && h.has("adopted into canon by entry 6"), "{}", h.stdout);
    // Adopted once only; a withdrawn proposal cannot be adopted.
    assert_eq!(check(&w, &adopt).code, 1);
    let withdraw = contribution(&s, "withdraw", "agent:tobi", "@supersedes 3\n");
    let o = submit(&w, &withdraw, "agent:tobi");
    assert_eq!(o.code, 0, "withdrawing one's own proposal is class A: {}", o.stdout);
    assert!(lp(&["proposals", &w]).has("no open proposals"));
    let late = contribution(&s, "late", "steward:sela", "@adopts 3\n");
    assert!(check(&w, &late).has("superseded: its proposal no longer stands"));
    assert_eq!(lp(&["replay", &w]).code, 0);
}

// ------------------------------------------------------------------------------------------------- 3. telling rules

#[test]
fn telling_rules_are_checked_mechanically_and_attested_by_reviewers() {
    let (s, w) = ondermere("telling");
    let story = |name: &str, text: &str| {
        std::fs::create_dir_all(s.join("artifacts")).unwrap();
        std::fs::write(s.join("artifacts").join(format!("{name}.md")), text).unwrap();
        contribution(&s, name, "agent:mira", &format!("@artifact {name}.md stance narration\n"))
    };
    let a = story("a", "The night was cold.\nThen someone rang the BELL of\tOmmer, and all wept.\n");
    let b = story("b", "Nobody spoke of the bell.\nShe deserved what came, the narrator said.\n");
    let c = story("c", "The bellows of Ommer wheezed.\n");
    for f in [&a, &b] {
        assert_eq!(submit(&w, f, "agent:mira").code, 0);
    }
    let rule = "@telling no_bell_name\ntext: No text names the great bell.\nforbid: Bell of Ommer\n\n@telling no_judgement\ntext: No narrator judges the ending.\n";
    // The owner's: a steward's approval does not release it.
    let t = contribution(&s, "rules", "steward:sela", rule);
    let o = submit(&w, &t, "steward:sela");
    assert_eq!(o.code, 3);
    assert_eq!(o.json()["class"], "C");
    // With the owner's approval, a rule that existing artifacts break is accepted and makes them stale.
    let o = lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let stale = o.json()["stale"].to_string();
    assert!(stale.contains("\"entry\":2") && stale.contains("rang the BELL of"), "{stale}");
    assert_eq!(status_of(&w, 2), "stale");
    let o = lp(&["telling", &w]);
    assert!(o.has("no_bell_name: \"No text names the great bell.\"") && o.has("checked"), "{}", o.stdout);
    // At submission a forbidden phrase rejects, quoting the line; a word that only contains it does not.
    let o = check(&w, &a);
    assert_eq!(o.code, 1);
    assert!(o.has("contains \\\"Bell of Ommer\\\"") && o.has("all wept"), "{}", o.stdout);
    let o = check(&w, &c);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["telling"][0]["assurance"], "checked");
    assert!(j["telling"][0]["result"].as_str().unwrap().contains("says only that the text does not contain"));
    // The judgement layer: a reviewer's verdict, attested; broken makes the entry stale with the quotation.
    let v = s.join("verdicts.txt");
    std::fs::write(&v, "no_bell_name: upheld\nno_judgement: broken \"She deserved what came, the narrator said.\"\n").unwrap();
    let o = lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", "reviewer:rhea"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(o.has("no_judgement: broken (attested)") && o.has("entry 3 is now stale"), "{}", o.stdout);
    assert!(lp(&["status", &w]).has("attested broken by reviewer:rhea: \"She deserved what came, the narrator said.\""));
    assert_eq!(lp(&["replay", &w]).code, 0, "replay reproduces the state the attestation wrote");
    // A quotation must be in the artifact; every rule in force is judged.
    std::fs::write(&v, "no_bell_name: upheld\nno_judgement: broken \"Words never written.\"\n").unwrap();
    assert!(lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", "reviewer:rhea"]).has("does not occur"));
    std::fs::write(&v, "no_bell_name: upheld\n").unwrap();
    assert!(lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", "reviewer:rhea"]).has("no verdict for"));
    // Another reviewer's upheld does not clear a broken verdict; a steward's overruling verdict does (spec 11.2).
    std::fs::write(&v, "no_bell_name: not applicable\nno_judgement: upheld\n").unwrap();
    let o = lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", "reviewer:ivo"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(o.has("the broken verdict recorded by reviewer:rhea stands") && !o.has("is now active"), "{}", o.stdout);
    assert_eq!(status_of(&w, 3), "stale");
    assert_eq!(lp(&["replay", &w]).code, 0);
    let o = lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", "steward:sela"]);
    assert!(o.has("entry 3 is now active"), "{}", o.stdout);
    assert_eq!(lp(&["replay", &w]).code, 0);
    // Nobody attests an artifact of an entry they wrote, under any role (same-name rule).
    let author = state(&w)["entries"][2]["author"].as_str().unwrap().to_string();
    let name = author.split_once(':').map_or(author.as_str(), |x| x.1).to_string();
    for who in [format!("reviewer:{name}"), format!("steward:{name}")] {
        let o = lp(&["attest", &w, "3", "--artifact", "b.md", "--telling", v.to_str().unwrap(), "--as", &who]);
        assert_eq!(o.code, 2, "{}{}", o.stdout, o.stderr);
        assert!(o.has("may not attest an artifact of an entry they wrote"), "{}{}", o.stdout, o.stderr);
    }
}

// ------------------------------------------------------------------------------------------------- 4. provenance

#[test]
fn statements_are_attributed_and_history_answers_who_decided_what_and_when() {
    let (s, w) = ondermere("provenance");
    let p = s.join("dated.lore");
    std::fs::write(
        &p,
        "@contribution\ntitle: Dated\nauthor: agent:mira\nbase: 1\nsummary: s\ndate: 2019-03-02\n\n@in trunk\nentity mira_quell : person.\n\
         born(mira_quell, 380).\n@by agent:mira on 2019-04-01 at the second table read\nattended(mira_quell, ev_vigil).\n",
    )
    .unwrap();
    assert_eq!(submit(&w, p.to_str().unwrap(), "agent:mira").code, 0);
    // An agent may attribute only to itself; the owner to anyone.
    let other = contribution(&s, "other", "agent:mira", "@in trunk\n@by agent:tobi on 2019-01-01\nborn(wren_vane, 372).\n");
    let o = check(&w, &other);
    assert_eq!(o.code, 1);
    assert!(o.has("may attribute statements only to themselves"), "{}", o.stdout);
    let import = contribution(
        &s,
        "import",
        "owner",
        "@in trunk\n@by ines on 2018-06-01 the original bible\nentity bram_holt : person.\nborn(bram_holt, 350).\n",
    );
    assert_eq!(submit(&w, &import, "owner").code, 0);
    // Shown as "attributed to" beside the entry and line, in explain, brief and diagnostics.
    let o = lp(&["explain", &w, "active(mira_quell, 412)"]);
    assert!(o.has("[fact: entry 2 line 12, attributed to agent:mira on 2019-04-01]"), "{}", o.stdout);
    let o = lp(&["brief", &w, "mira_quell"]);
    assert!(o.has("born(mira_quell,380)    [entry 2 line 10, attributed to agent:mira on 2019-03-02]"), "{}", o.stdout);
    let o = lp(&["brief", &w, "bram_holt"]);
    assert!(o.has("attributed to ines on 2018-06-01"), "{}", o.stdout);
    let early = contribution(
        &s,
        "early",
        "agent:vera",
        "@in trunk\nentity ev_early : event.\nhappened(ev_early, saltgate, 370).\nattended(mira_quell, ev_early).\n",
    );
    assert!(lp(&["check", &w, &early]).has("born(mira_quell,380)    [entry 2 line 10, attributed to agent:mira on 2019-03-02]"));
    // History, including a later change of mind.
    let change = contribution(&s, "change", "agent:mira", "@retract trunk\nborn(mira_quell, 380).\n\n@in trunk\nborn(mira_quell, 381).\n");
    let o = submit(&w, &change, "agent:mira");
    assert_eq!(o.code, 3, "a revision: {}", o.stdout);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:sela", "approve"]).code, 0);
    let o = lp(&["history", &w, "mira_quell"]);
    assert!(o.has("born(mira_quell,380).  in trunk (not in canon)"), "{}", o.stdout);
    assert!(
        o.has("attributed to agent:mira on 2019-03-02 (entry 2 line 10)") && o.has("retracted by entry 4, attributed to agent:mira on "),
        "{}",
        o.stdout
    );
    assert!(o.has("attributed to agent:mira on 2019-04-01 (entry 2 line 12), with the note \"at the second table read\""), "{}", o.stdout);
    let j = lp(&["history", &w, "born(mira_quell, Y)", "--json"]).json();
    assert_eq!(j["statements"].as_array().unwrap().len(), 2);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

// ------------------------------------------------------------------------------------------------- 5. continuities

#[test]
fn continuities_are_entities_and_a_retired_one_is_neither_evaluated_nor_open() {
    let (s, w) = ondermere("continuities");
    let j = lp(&["query", &w, "in_continuity(C)", "--in", "unburnt", "--json"]).json();
    let cs: Vec<&str> = j["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["C"].as_str().unwrap()).collect();
    assert_eq!(cs, ["trunk", "unburnt"]);
    let j = lp(&["query", &w, "in_continuity(C)", "--json"]).json();
    assert_eq!(j["answers"].as_array().unwrap().len(), 1);
    // A rule can say that something holds only in one ending.
    let b = contribution(
        &s,
        "branch",
        "owner",
        "@continuity drowned from unburnt\n\n@in drowned\nentity ev_drowning : event.\nhappened(ev_drowning, saltgate, 390).\n",
    );
    assert_eq!(submit(&w, &b, "owner").code, 0);
    let r = contribution(&s, "rule", "owner", "@in trunk\npred flooded(time).\nflooded(390) :- in_continuity(unburnt).\n");
    assert_eq!(submit(&w, &r, "owner").code, 0);
    assert_eq!(lp(&["query", &w, "flooded(T)", "--in", "drowned", "--json"]).json()["answers"][0]["bindings"]["T"], "390");
    assert_eq!(lp(&["query", &w, "flooded(T)", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    // Retiring is the owner's, and takes the descendants with it.
    let ret = contribution(&s, "retire", "steward:sela", "@retire unburnt\n");
    let o = submit(&w, &ret, "steward:sela");
    assert_eq!(o.code, 3);
    assert_eq!(o.json()["class"], "C");
    assert_eq!(lp(&["review", &w, "p1", "--as", "owner", "approve"]).code, 0);
    assert_eq!(status_of(&w, 2), "retired");
    let st = state(&w);
    let conts = st["continuities"].to_string();
    assert!(conts.contains("\"name\":\"drowned\"") && conts.matches("\"retired_by\":4").count() == 2, "{conts}");
    assert!(st["witness"].get("unburnt").is_none() && st["witness"].get("drowned").is_none());
    let late = contribution(&s, "late", "agent:mira", "@in drowned\nentity x_late : person.\n");
    assert!(check(&w, &late).has("continuity drowned is retired: it accepts no contributions"));
    let fork = contribution(&s, "fork", "owner", "@continuity again from unburnt\n");
    assert!(check(&w, &fork).has("is retired"));
    assert!(lp(&["status", &w]).has("unburnt (from trunk): retired by entry 4"));
    assert_eq!(lp(&["replay", &w]).code, 0);
}

// ------------------------------------------------------------------------------------------------- 6. reads

const WIDE: &str = "@contribution
title: Wide
author: owner
base: 0
summary: Unknowns a billion wide.

@in trunk
sort person.
sort event.
pred died(person, time).
pred happened(event, time).
pred present(person, event).
pred returned(person, event).
returned(P, E) :- present(P, E), died(P, D), happened(E, T), D < T.
entity mara : person.
entity feast : event.
entity wake : event.
unknown ?d : time in [0, 1000000000].
unknown ?t : time in [0, 1000000000].
unknown ?w : time in [0, 1000000000].
died(mara, ?d).
happened(feast, ?t).
happened(wake, ?w).
present(mara, feast).
present(mara, wake).
before(?d, ?t, 1).
";

#[test]
fn reads_need_no_enumeration_and_show_what_follows_from_bounds_and_order() {
    let (_, w) = tiny("wide", WIDE);
    // What follows from a `before` fact between two unknowns is shown, with a certificate.
    let j = lp(&["query", &w, "returned(P, E)", "--json"]).json();
    let answers = j["answers"].as_array().unwrap();
    assert_eq!(answers.len(), 1, "{j}");
    assert_eq!(answers[0]["bindings"]["E"], "feast");
    assert_eq!(answers[0]["assurance"], "proved");
    // What does not is left out, named by the unknowns it hangs on.
    assert_eq!(j["left_out"]["count"], 1, "{j}");
    assert_eq!(j["left_out"]["hangs_on"], serde_json::json!(["?d", "?w"]));
    let o = lp(&["explain", &w, "returned(mara, feast)"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.has("holds in trunk (proved)") && o.has("using before(?d,?t,1)"), "{}", o.stdout);
    let o = lp(&["explain", &w, "returned(mara, wake)"]);
    assert!(o.has("left out") && o.has("?d, ?w"), "{}", o.stdout);
    // An answer that binds a variable to an unknown is shown as written.
    let j = lp(&["query", &w, "died(mara, D)", "--json"]).json();
    assert_eq!(j["answers"][0]["bindings"]["D"], "?d");
    assert_eq!(lp(&["brief", &w, "mara"]).code, 0);
    assert_eq!(lp(&["why-not", &w, "returned(mara, wake)"]).code, 0);
    assert_eq!(lp(&["unknowns", &w]).code, 0);
}

// ------------------------------------------------------------------------------------------------- 7. versions

#[test]
fn a_world_written_by_the_previous_gate_still_replays() {
    let o = lp(&["replay", root().join("eval/trial/world").to_str().unwrap()]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(Path::new(&root().join("eval/trial/world/state.json")).exists());
}

#[test]
fn a_removal_is_proposed_with_proposed_retract_and_adopting_it_is_a_revision() {
    let (s, w) = tiny("proposed_retract", TINY);
    let death = contribution(&s, "death", "agent:mira", "@in trunk\ndied(bob, 20).\n");
    assert_eq!(submit(&w, &death, "agent:mira").code, 0);
    // Proposing the removal changes nothing in canon: class A, and the fact still holds.
    let p = contribution(&s, "doubt", "agent:tobi", "@proposed-retract trunk\ndied(bob, 20).\n");
    let o = submit(&w, &p, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["class"], "A");
    assert_eq!(o.json()["proposals"][0]["status"], "adoptable", "{}", o.stdout);
    assert_eq!(lp(&["query", &w, "died(bob, 20)", "--json"]).json()["answers"].as_array().unwrap().len(), 1);
    let l = lp(&["proposals", &w, "--json"]).json();
    assert_eq!(l["proposals"][0]["statements"][0]["retract"], true, "{l}");
    assert!(lp(&["proposals", &w]).has("retract died(bob,20)."));
    // Proposing a removal of something that is not there is a problem.
    let none = contribution(&s, "none", "agent:tobi", "@proposed-retract trunk\ndied(cy, 30).\n");
    assert!(check(&w, &none).has("nothing to propose retracting"));
    // A @retract beside @proposed is a real retraction, and the diagnostics say so.
    let mixed = contribution(&s, "mixed", "agent:tobi", "@proposed trunk\ndied(cy, 30).\n\n@retract trunk\ndied(bob, 20).\n");
    let o = check(&w, &mixed);
    assert!(o.has("a @retract is a real retraction") && o.has("@proposed-retract trunk"), "{}", o.stdout);
    assert_eq!(o.json()["class"], "B", "{}", o.stdout);
    // Adopting the proposal is a revision: at least a steward, and the fact is retracted.
    let adopt = contribution(&s, "adopt", "agent:tobi", "@adopts 3\n");
    let o = submit(&w, &adopt, "agent:tobi");
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("retracts a fact"), "{}", o.stdout);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:sela", "approve"]).code, 0);
    assert_eq!(lp(&["query", &w, "died(bob, 20)", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    assert!(lp(&["proposals", &w]).has("no open proposals"));
    assert_eq!(lp(&["replay", &w]).code, 0);
}
