//! Gate 0.7: dated claim lines over canon's unknowns, denials of identity, families per dispute, untenability by cases,
//! names read through `same` and shown under the first-declared name, what read commands leave out and how they agree,
//! verdicts on offset dates, retired strands, and a revision whose own carried facts break a rule (system spec 6.2, 6.4,
//! 13.2, 13.3, 4.4). Every world here is invented.
mod common;
use common::*;
use serde_json::Value;

/// Harrowgate: a market town counting years from two reckonings whose starts nobody recorded.
const HARROW: &str = "@contribution
title: Harrowgate
author: owner
base: 0
summary: A market town with two reckonings of unknown start.

@in trunk
sort person.
sort event.
pred happened(event, time).
pred attended(person, event).
pred died(person, time).
pred kept(event, person).
pred tells(event, event).
pred out_of_time(event).
pred active(person, time).
pred earlier(event, event).
active(P, T) :- attended(P, E), happened(E, T).
earlier(A, B) :- happened(A, S), happened(B, T), S < T.
%! {P} acts in {T} after dying in {D}.
constraint dead_actor(P, T, D) :- active(P, T), died(P, D), D < T.
%! {B} tells of {E}, which came after it.
constraint prophetic(B, E) :- tells(B, E), happened(B, TB), happened(E, TE), TB < TE, not out_of_time(B).
entity corra : person.
entity tolly : person.
entity odo : person.
entity sanna : person.
entity mira : person.
entity lighting : event.
entity fair : event.
entity wedding : event.
entity bell : event.
entity moot : event.
entity ferry : event.
entity almanac : event.
entity feast : event.
unknown ?lamp : time in [100, 140].
unknown ?tide : time in [300, 600].
unknown ?keeper : person in {odo, sanna}.
before(?lamp + 150, ?tide, 0).
happened(lighting, ?lamp).
happened(fair, ?lamp + 12).
happened(wedding, ?lamp + 20).
happened(bell, 130).
happened(moot, ?tide + 2).
happened(almanac, ?lamp + 5).
kept(ferry, ?keeper).
attended(corra, wedding).
attended(corra, bell).
attended(mira, bell).
died(tolly, ?lamp + 30).
";

fn harrow(name: &str) -> (std::path::PathBuf, String) {
    tiny(name, HARROW)
}

fn claim<'a>(j: &'a Value, set: &str, fact: &str) -> &'a Value {
    let reps = j["claims"].as_array().unwrap_or_else(|| panic!("{j}"));
    reps.iter()
        .filter(|r| r["claim_set"] == set)
        .flat_map(|r| r["facts"].as_array().unwrap())
        .find(|f| f["fact"] == fact)
        .unwrap_or_else(|| panic!("{set} {fact} not reported: {j}"))
}

fn witness(w: &str, u: &str) -> Value {
    state(w)["witness"]["trunk"][u].clone()
}

#[test]
fn claim_lines_may_be_dated_by_canons_unknowns() {
    let (d, w) = harrow("fx_dated_claims");
    let stored = witness(&w, "?lamp");
    let f = contribution(
        &d,
        "chronicle",
        "agent:ilse",
        "@claims chronicle in trunk standing mistaken
happened(fair, ?lamp + 12).
died(corra, ?lamp + 5).
died(tolly, ?lamp + 30).
died(mira, ?lamp).
before(?lamp, ?tide, 100).
before(?tide, ?lamp + 140, 0).
not happened(fair, ?lamp + 12).
",
    );
    let o = submit(&w, &f, "agent:ilse");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    // Canon's own fact, as written: entailed for every start.
    assert_eq!(claim(&j, "chronicle", "happened(fair,?lamp+12)")["status"], "entailed", "{j}");
    // Corra dies in year 5 of the reckoning and attends the wedding of year 20: refuted for every start.
    let c = claim(&j, "chronicle", "died(corra,?lamp+5)");
    assert_eq!(c["status"], "refuted", "{c}");
    assert_eq!(c["assurance"], "proved", "{c}");
    assert_eq!(claim(&j, "chronicle", "died(tolly,?lamp+30)")["status"], "entailed");
    // Mira at the bell of 130 dies in [100, 140]: true for some starts, false for others.
    let m = claim(&j, "chronicle", "died(mira,?lamp)");
    assert_eq!(m["status"], "open", "{m}");
    assert_eq!(m["hangs_on"], serde_json::json!(["?lamp"]), "{m}");
    // An order that follows from the domains and before facts, and one they rule out.
    assert_eq!(claim(&j, "chronicle", "before(?lamp,?tide,100)")["status"], "entailed");
    let r = claim(&j, "chronicle", "before(?tide,?lamp+140,0)");
    assert_eq!((r["status"].as_str(), r["assurance"].as_str()), (Some("refuted"), Some("proved")), "{r}");
    assert_eq!(claim(&j, "chronicle", "not happened(fair,?lamp+12)")["status"], "refuted");
    // A claim line constrains nothing: the stored witness is untouched.
    assert_eq!(witness(&w, "?lamp"), stored);
    // A claim set declares no unknown of its own.
    let bad = contribution(&d, "bad", "agent:ilse", "@claims rumour in trunk\nhappened(fair, ?nowhere + 1).\n");
    let o = submit(&w, &bad, "agent:ilse");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("?nowhere"), "{}", o.stdout);
    let r = lp(&["replay", &w]);
    assert!(r.code == 0 && r.has("state.json reproduced byte for byte"), "{}", r.stdout);
}

#[test]
fn a_denial_of_identity_is_refuted_by_canon_and_condemns_a_joining_hypothesis() {
    let (d, w) = harrow("fx_not_same");
    let f = contribution(
        &d,
        "kin",
        "agent:ilse",
        "@claims twins in trunk\nnot same odo = sanna.\n@claims one_man in trunk\nsame odo = sanna.\n",
    );
    let o = submit(&w, &f, "agent:ilse");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(claim(&o.json(), "twins", "not same odo = sanna")["status"], "identity");
    let a = lp(&["accounts", &w, "--json"]).json();
    let pair = a["pairs"].as_array().unwrap().iter().find(|p| p["claim_sets"] == serde_json::json!(["twins", "one_man"]));
    assert!(pair.is_some_and(|p| p["status"] == "untenable"), "{a}");
    // Once canon states the identity, the denial is refuted.
    let join = contribution(&d, "join", "owner", "@in trunk\nsame odo = sanna.\n");
    assert_eq!(submit(&w, &join, "owner").code, 0);
    let s = state(&w);
    let t = s["claims"].as_array().unwrap().iter().find(|r| r["claim_set"] == "twins").unwrap()["facts"][0].clone();
    assert_eq!((t["status"].as_str(), t["assurance"].as_str()), (Some("refuted"), Some("proved")), "{t}");
}

#[test]
fn families_are_listed_per_dispute() {
    let (d, w) = harrow("fx_disputes");
    // Two readings of Odo's end (one dispute); three papers about the undated feast, pairwise compatible but not all
    // three (another); and one unrelated page that clashes with nothing.
    let f = contribution(
        &d,
        "papers",
        "agent:ilse",
        "@claims ring_a in trunk\ndied(odo, 120).\n@claims ring_b in trunk\nattended(odo, bell).
@claims note in trunk\nhappened(feast, 200).\n@claims roll in trunk\nattended(sanna, feast).\n@claims epitaph in trunk\ndied(sanna, 150).
@claims almanac_page in trunk\nattended(tolly, lighting).\n",
    );
    assert_eq!(submit(&w, &f, "agent:ilse").code, 0);
    let a = lp(&["accounts", &w, "--json"]).json();
    let ds = a["disputes"].as_array().unwrap();
    assert_eq!(ds.len(), 2, "{a}");
    let fams: Vec<Vec<String>> = ds
        .iter()
        .flat_map(|d| d["families"].as_array().unwrap().iter())
        .map(|f| f.as_array().unwrap().iter().map(|x| x.as_str().unwrap().to_string()).collect())
        .collect();
    assert_eq!(fams.len(), 5, "{fams:?}");
    assert!(fams.contains(&vec!["ring_a".into()]) && fams.contains(&vec!["ring_b".into()]), "{fams:?}");
    assert!(fams.iter().all(|f| !(f.contains(&"ring_a".to_string()) && f.contains(&"note".to_string()))), "{fams:?}");
    assert_eq!(a["compatible_with_all"], serde_json::json!(["almanac_page"]), "{a}");
    let t = lp(&["accounts", &w]);
    assert!(t.has("depends on how the sources were divided into claim sets"), "{}", t.stdout);
}

#[test]
fn an_account_untenable_for_every_candidate_is_checked_with_every_line() {
    let (d, w) = harrow("fx_cases");
    let f = contribution(&d, "quarrel", "agent:ilse", "@claims quarrel in trunk\nnot kept(ferry, odo).\nnot kept(ferry, sanna).\n");
    assert_eq!(submit(&w, &f, "agent:ilse").code, 0);
    let a = lp(&["accounts", &w, "--json"]).json();
    let q = a["singles"].as_array().unwrap().iter().find(|s| s["claim_sets"][0] == "quarrel").unwrap();
    assert_eq!(q["status"], "untenable", "{q}");
    assert_eq!(q["assurance"], "checked under the hypothesis", "{q}");
    let lines: Vec<&str> = q["lines"].as_array().unwrap().iter().map(|l| l["text"].as_str().unwrap()).collect();
    assert_eq!(lines, ["not kept(ferry,odo)", "not kept(ferry,sanna)"], "{q}");
    assert!(q["note"].as_str().unwrap().contains("every combination of candidates of ?keeper (2)"), "{q}");
}

#[test]
fn reads_take_any_name_and_show_the_first_declared() {
    let (d, w) = harrow("fx_names");
    // `a_veil` is bytewise smaller than `mira`, so the kernel reads both as `a_veil`; mira was declared first.
    let f = contribution(&d, "veil", "agent:ilse", "@in trunk\nentity a_veil : person.\nsame a_veil = mira.\n");
    assert_eq!(submit(&w, &f, "agent:ilse").code, 3);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:juno", "approve"]).code, 0);
    let q = lp(&["query", &w, "attended(P, bell)", "--json"]).json();
    let ps: Vec<&str> = q["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["P"].as_str().unwrap()).collect();
    assert!(ps.contains(&"mira") && !ps.contains(&"a_veil"), "{q}");
    for atom in ["attended(mira, bell)", "attended(a_veil, bell)", "active(mira, 130)"] {
        assert_eq!(lp(&["explain", &w, atom]).code, 0, "explain {atom}");
        assert_eq!(lp(&["prove", &w, atom]).code, 0, "prove {atom}");
    }
    let e = lp(&["explain", &w, "attended(mira, bell)"]);
    assert!(e.has("mira (also known as a_veil)"), "{}", e.stdout);
    let b = lp(&["brief", &w, "mira"]);
    assert!(b.has("also known as a_veil") && b.has("active(mira,T)  T: 130"), "{}", b.stdout);
}

#[test]
fn query_brief_and_explain_agree_on_offset_dates_and_count_distinct_answers() {
    let (_, w) = harrow("fx_reads");
    // Corra was at the bell (130) and at the wedding (?lamp + 20): both hold in every completion.
    let q = lp(&["query", &w, "active(corra, T)", "--json"]).json();
    let ts: Vec<&str> = q["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["T"].as_str().unwrap()).collect();
    assert_eq!(ts, ["130", "?lamp+20"], "{q}");
    assert_eq!(q["left_out"]["count"], 0, "{q}");
    let b = lp(&["brief", &w, "corra", "--json"]).json();
    let derived: Vec<&str> = b["derived"].as_array().unwrap().iter().map(|x| x["fact"].as_str().unwrap()).collect();
    assert!(derived.contains(&"active(corra,T)") && derived.contains(&"active(corra,?lamp+20)"), "{b}");
    assert!(b["left_out"].as_array().unwrap().is_empty(), "{b}");
    for atom in ["active(corra, 130)", "active(corra, ?lamp+20)"] {
        assert_eq!(lp(&["explain", &w, atom]).code, 0, "explain {atom}");
    }
    // One possible answer, however many years it may fall on.
    let q = lp(&["query", &w, "happened(fair, T), T <= 115", "--json"]).json();
    assert_eq!((q["answers"].as_array().unwrap().len(), &q["left_out"]["count"]), (0, &Value::from(1)), "{q}");
    // None: no start puts the lighting after 200.
    let q = lp(&["query", &w, "happened(lighting, T), T > 200", "--json"]).json();
    assert_eq!(q["left_out"]["count"], 0, "{q}");
    // Which events may precede which: orders within a reckoning, and across it by the before fact, are proved; the
    // bell of 130 may come before or after each of the lighting, the almanac, the fair and the wedding, and nothing
    // else is uncertain.
    let q = lp(&["query", &w, "earlier(E, F)", "--json"]).json();
    assert_eq!(q["left_out"]["count"], 8, "{q}");
}

#[test]
fn offset_dates_keep_their_verdicts() {
    let (d, w) = harrow("fx_offsets");
    // Same reckoning: ?lamp + 30 < ?lamp + 20 never; dead in ?lamp + 30, at the wedding in ?lamp + 20 is fine, but at
    // the moot (?tide + 2, after ?lamp + 150 by a before fact) is a contradiction for every start: proved.
    let o = submit(&w, &contribution(&d, "moot", "agent:ilse", "@in trunk\nattended(tolly, moot).\n"), "agent:ilse");
    assert_eq!(o.code, 1, "{}", o.stdout);
    let v = &o.json()["violations"][0];
    assert_eq!((v["constraint"].as_str(), v["assurance"].as_str()), (Some("dead_actor"), Some("proved")), "{v}");
    let o = submit(
        &w,
        &contribution(&d, "late", "agent:ilse", "@in trunk\nhappened(fair, ?lamp + 40).\nattended(tolly, fair).\n"),
        "agent:ilse",
    );
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert_eq!(o.json()["violations"][0]["assurance"], "proved");
    // A book of year 5 that tells of the fair of year 12 holds for every start, but rests on an open absence: it is
    // missing and checked, and does not hang on the witness.
    let o = submit(&w, &contribution(&d, "book", "agent:ilse", "@in trunk\ntells(almanac, fair).\n"), "agent:ilse");
    assert_eq!(o.code, 1, "{}", o.stdout);
    let v = &o.json()["violations"][0];
    assert_eq!(
        (v["kind"].as_str(), v["assurance"].as_str(), v["witness_dependent"].as_bool()),
        (Some("missing"), Some("checked"), Some(false)),
        "{v}"
    );
}

/// Two strands that each record who blew the horn, merged into one history.
const HORN: &str = "@contribution
title: The horn
author: owner
base: 0
summary: A horn blown in two strands.

@in trunk
sort person.
sort thing.
pred used(person, thing).
pred sole(thing).
pred owns(person, thing).
entity horn : thing.
";

const STRANDS: &str = "@in trunk
entity ash : person.
entity bel : person.
entity cade : person.
sole(horn).
@continuity a from trunk
@in a
used(ash, horn).
@continuity b from trunk
@in b
used(bel, horn).
";

#[test]
fn a_retired_strand_keeps_what_was_carried_and_names_must_agree() {
    let (d, w) = tiny("fx_retire", HORN);
    assert_eq!(submit(&w, &contribution(&d, "strands", "owner", STRANDS), "owner").code, 0);
    let merge = "@continuity m from trunk merges a, b\n@in m\n@carry a\nused(ash, horn).\n";
    assert_eq!(submit(&w, &contribution(&d, "merge", "owner", merge), "owner").code, 0);
    // A fact whose names b joins and m does not cannot be carried.
    assert_eq!(submit(&w, &contribution(&d, "join", "owner", "@in b\nsame bel = cade.\n"), "owner").code, 0);
    let o = submit(&w, &contribution(&d, "carry_bel", "owner", "@in m\n@carry b\nused(bel, horn).\n"), "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("same bel = cade."), "{}", o.stdout);
    // Retiring the strand keeps the carrier.
    let o = submit(&w, &contribution(&d, "retire", "owner", "@retire a\n"), "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(status_of(&w, 3), "active");
    let q = lp(&["query", &w, "used(P, horn)", "--in", "m", "--json"]).json();
    assert_eq!(q["answers"][0]["bindings"]["P"], "ash", "{q}");
}

#[test]
fn a_revision_whose_own_carried_facts_break_its_rule_reports_the_violations() {
    let (d, w) = tiny("fx_revision_carries", HORN);
    assert_eq!(submit(&w, &contribution(&d, "strands", "owner", STRANDS), "owner").code, 0);
    assert_eq!(submit(&w, &contribution(&d, "merge", "owner", "@continuity m from trunk merges a, b\n"), "owner").code, 0);
    // The rule and the two carried facts that break it, in one owner's revision. The loop may try quarantining the
    // entry that declares ash and bel; the carried facts need those declarations, so that is undone and the
    // violation itself is reported.
    let rev = "@in trunk
constraint two_users(T, X, Y) :- used(X, T), used(Y, T), sole(T), X != Y.
@in m
@carry a
used(ash, horn).
@carry b
used(bel, horn).
";
    let o = check(&w, &contribution(&d, "rev", "owner", rev));
    assert_eq!(o.code, 1, "{}", o.stdout);
    let j = o.json();
    assert!(j["problems"].as_array().is_none_or(|p| p.is_empty()), "{j}");
    let v = j["violations"].as_array().unwrap();
    assert!(v.iter().any(|v| v["constraint"] == "two_users" && v["assurance"] == "proved"), "{j}");
    assert!(!o.stdout.contains("does not declare"), "{}", o.stdout);
}
