//! Universal choices (system spec 5, item 5; kernel spec 3.5): one stored witness serves every choice assignment, the
//! gate never searches for a value of a choice, and every read shows only what holds under every assignment.
mod common;
use common::*;
use serde_json::Value;

/// A hall closed on day 3, and a guest.
const HALL: &str = "@contribution
title: Hall
author: owner
base: 0
summary: A hall that is closed on day 3.

@in trunk
sort person.
pred visit(person, time).
pred closed_on(time).
pred guest(person).
pred lamp(time).
%! {P} visits on day {T}, when the hall is closed.
constraint closed_visit(P, T) :- visit(P, T), closed_on(T).
%! The lamp is lit at {L}, less than two days after a visit at {T}.
constraint lamp_late(L, T) :- lamp(L), visit(_, T), L < T + 2.
guest(P) :- visit(P, _).
entity ann : person.
entity bob : person.
closed_on(3).
";

fn hall(name: &str) -> (std::path::PathBuf, String) {
    tiny(name, HALL)
}

fn facts_of<'a>(j: &'a Value, set: &str) -> &'a Vec<Value> {
    j["claims"].as_array().unwrap().iter().find(|c| c["claim_set"] == set).unwrap()["facts"].as_array().unwrap()
}

#[test]
fn a_fact_violated_for_one_value_of_a_choice_is_rejected_naming_it_and_with_an_unknown_accepted() {
    let (s, w) = hall("choice_one_value");
    let c = contribution(&s, "choice", "agent:mira", "@in trunk\nchoice ?day : time in [1, 5].\nvisit(ann, ?day).\n");
    let o = check(&w, &c);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let v = &o.json()["violations"][0];
    assert_eq!(v["constraint"], "closed_visit");
    assert_eq!(v["choices"]["?day"], "3", "{v}");
    assert_eq!(v["choice_dependent"], true);
    assert_eq!(v["witness_dependent"], false);
    let t = lp(&["check", &w, &c]);
    assert!(t.has("under the choices ?day=3   choice_dependent: yes"), "{}", t.stdout);
    // The same fact with an unknown: the witness search picks a day that is not 3.
    let u = contribution(&s, "unknown", "agent:mira", "@in trunk\nunknown ?day : time in [1, 5].\nvisit(ann, ?day).\n");
    let o = submit(&w, &u, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_ne!(state(&w)["witness"]["trunk"]["?day"], "3");
}

#[test]
fn one_witness_serves_every_choice_and_no_choice_gets_a_value() {
    let (s, w) = hall("choice_witness");
    // The lamp must be lit at least two days after the visit, whatever day is chosen: ?l >= 5 + 2.
    let c = contribution(
        &s,
        "lamp",
        "agent:mira",
        "@in trunk\nchoice ?day : time in [1, 5].\nunknown ?l : time in [0, 20].\nvisit(bob, ?day).\nlamp(?l).\n\n@expect trunk\nguest(bob).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    // ?day = 3 is a closed day: rejected under that assignment however ?l is chosen, and that is what is reported.
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert_eq!(o.json()["violations"][0]["choices"]["?day"], "3", "{}", o.stdout);
    assert_eq!(o.json()["violations"][0]["constraint"], "closed_visit");
    let c = contribution(
        &s,
        "lamp2",
        "agent:mira",
        "@in trunk\nchoice ?day : time in [4, 6].\nunknown ?l : time in [0, 20].\nvisit(bob, ?day).\nlamp(?l).\nbefore(1, ?day, 0).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let wit = &state(&w)["witness"]["trunk"];
    assert!(wit["?day"].is_null(), "a choice has no witness value: {wit}");
    let l: i64 = wit["?l"].as_str().unwrap().parse().unwrap();
    assert!(l >= 8, "the witness must serve ?day = 6 too: ?l = {l}");
    // The value is never shown.
    let u = lp(&["unknowns", &w, "--json"]);
    assert!(!u.stdout.contains(&format!("\"{l}\"")) || l == 20, "{}", u.stdout);
    assert_eq!(u.json()["choices"][0]["choice"], "?day");
    assert_eq!(u.json()["choices"][0]["domain"], "[4, 6]");
    assert!(lp(&["unknowns", &w]).has("choices in trunk"));
    let r = lp(&["replay", &w]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    assert!(r.has("state.json reproduced byte for byte"), "{}", r.stdout);
    // A witness value proposed for a choice is a problem.
    let p = contribution(&s, "propose", "agent:mira", "@in trunk\nchoice ?x : time in [1, 2].\nlamp(?x).\n\n@witness trunk\n?x = 2.\n");
    let o = check(&w, &p);
    assert_eq!(o.code, 1);
    assert!(o.has("which is a choice"), "{}", o.stdout);
}

#[test]
fn a_violation_no_witness_repairs_is_reported_with_its_assignment() {
    let (s, w) = hall("choice_unrepairable");
    let c = contribution(
        &s,
        "late",
        "agent:mira",
        "@in trunk\nchoice ?day : time in [4, 9].\nunknown ?l : time in [0, 8].\nvisit(bob, ?day).\nlamp(?l).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let v = &o.json()["violations"][0];
    assert_eq!(v["constraint"], "lamp_late");
    assert_eq!(v["choice_dependent"], true);
    assert!(v["choices"]["?day"].is_string(), "{v}");
}

#[test]
fn expectations_must_hold_for_every_choice() {
    let (s, w) = hall("choice_expectation");
    let c = contribution(
        &s,
        "exp",
        "agent:mira",
        "@in trunk\nchoice ?day : time in [4, 6].\nvisit(ann, ?day).\n\n@expect trunk\nvisit(ann, 4).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let v = &o.json()["violations"][0];
    assert!(v["expectation"].is_string(), "{v}");
    assert_eq!(v["choices"]["?day"], "5");
    // An expectation that holds for every value is accepted, and it is proved: a choice is opaque in a proof.
    let c = contribution(
        &s,
        "exp2",
        "agent:mira",
        "@in trunk\nchoice ?day : time in [4, 6].\nvisit(ann, ?day).\n\n@expect trunk\nguest(ann).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["expectations"][0]["assurance"], "proved");
}

#[test]
fn reads_show_only_what_holds_for_every_choice() {
    let (s, w) = hall("choice_reads");
    let c = contribution(&s, "c", "agent:mira", "@in trunk\nchoice ?day : time in [4, 6].\nvisit(ann, ?day).\nvisit(bob, 5).\n");
    assert_eq!(submit(&w, &c, "agent:mira").code, 0);
    // guest(ann) holds whatever day is chosen: proved, a choice being an opaque symbol in the certificate.
    let q = lp(&["query", &w, "guest(P)", "--json"]).json();
    let shown: Vec<&str> = q["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["P"].as_str().unwrap()).collect();
    assert_eq!(shown, ["ann", "bob"], "{q}");
    // visit(ann, D): D = ?day for every value, shown as written; no single day is shown.
    let q = lp(&["query", &w, "visit(ann, D)", "--json"]).json();
    for a in q["answers"].as_array().unwrap() {
        assert_eq!(a["bindings"]["D"], "?day", "{q}");
    }
    let q = lp(&["query", &w, "visit(P, 5)"]);
    assert!(q.has("P = bob"), "{}", q.stdout);
    assert!(q.has("hang on ?day, a choice"), "{}", q.stdout);
    let e = lp(&["explain", &w, "visit(ann, 5)"]);
    assert!(e.has("left out") && e.has("?day, a choice"), "{}", e.stdout);
    let b = lp(&["brief", &w, "ann"]);
    assert!(b.has("guest(ann)"), "{}", b.stdout);
}

#[test]
fn claim_lines_and_proposals_hold_for_every_choice() {
    let (s, w) = hall("choice_claims");
    let c = contribution(&s, "c", "agent:mira", "@in trunk\nchoice ?day : time in [4, 6].\nvisit(ann, ?day).\n");
    assert_eq!(submit(&w, &c, "agent:mira").code, 0);
    let body = "@claims diary in trunk
visit(ann, 5).
guest(ann) or guest(bob).
closed_on(5).
not visit(bob, 3).
guest(bob) if visit(bob, 3).

@proposed trunk
closed_on(5).
";
    let p = contribution(&s, "diary", "agent:tobi", body);
    let t = lp(&["check", &w, &p]);
    assert!(t.has("entailed (vacuously)") && t.has("hangs on ?day, a choice"), "{}", t.stdout);
    let o = submit(&w, &p, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    let f = facts_of(&j, "diary");
    // Holds under one value only: open, hanging on the choice.
    assert_eq!(f[0]["status"], "open", "{}", f[0]);
    assert_eq!(f[0]["choices"][0], "?day");
    assert_eq!(f[1]["status"], "entailed", "{}", f[1]);
    // Conflicts under ?day = 5 only: open, not refuted.
    assert_eq!(f[2]["status"], "open", "{}", f[2]);
    assert_eq!(f[2]["hangs_on"][0], "?day");
    // `not visit(bob, 3)`: visit(bob, 3) would be refuted (the hall is closed on day 3), so the negation is entailed.
    assert_eq!(f[3]["status"], "entailed", "{}", f[3]);
    // A conditional whose condition is refuted and whose conclusion is not entailed: entailed (vacuously).
    assert_eq!((f[4]["status"].as_str(), f[4]["vacuously"].as_bool()), (Some("entailed"), Some(true)), "{}", f[4]);
    // Adopting closed_on(5) would fail the universal check under ?day = 5.
    assert_eq!(j["proposals"][0]["status"], "conflicts", "{j}");
    let ok = contribution(&s, "ok", "agent:tobi", "@proposed trunk\nclosed_on(9).\n");
    assert_eq!(submit(&w, &ok, "agent:tobi").json()["proposals"][0]["status"], "adoptable");
}

#[test]
fn the_same_report_whatever_the_witness_in_a_world_with_choices() {
    let mut seen: Option<String> = None;
    for l in ["9", "14"] {
        let g = format!("{HALL}choice ?day : time in [4, 6].\nunknown ?l : time in [0, 20].\nvisit(ann, ?day).\nlamp(?l).\n\n@witness trunk\n?l = {l}.\n");
        let (s, w) = tiny(&format!("choice_same_report_{l}"), &g);
        assert_eq!(state(&w)["witness"]["trunk"]["?l"], l);
        let c = contribution(&s, "r", "agent:mira", "@claims r in trunk\nlamp(9).\nvisit(ann, 5).\nnot lamp(9).\n");
        let o = submit(&w, &c, "agent:mira");
        assert_eq!(o.code, 0, "{}", o.stdout);
        let facts = o.json()["claims"][0]["facts"].to_string();
        let q = lp(&["query", &w, "lamp(L)", "--json"]).stdout + &lp(&["brief", &w, "ann", "--json"]).stdout;
        assert!(!q.contains(&format!("\"{l}\"")), "{q}");
        match &seen {
            None => seen = Some(facts + &q),
            Some(f) => assert_eq!(f, &(facts + &q), "the report differs when ?l = {l}"),
        }
    }
    // Two worlds from the same log are byte-identical, choices and all.
    let a = scratch("choice_same_bytes");
    let g = a.join("genesis.lore");
    std::fs::write(&g, format!("{HALL}choice ?day : time in [4, 6].\nvisit(ann, ?day).\n")).unwrap();
    for x in ["w1", "w2"] {
        assert_eq!(lp(&["init", a.join(x).to_str().unwrap(), g.to_str().unwrap()]).code, 0);
    }
    for f in ["state.json", "log/000001/verdict.json"] {
        assert_eq!(std::fs::read(a.join("w1").join(f)).unwrap(), std::fs::read(a.join("w2").join(f)).unwrap(), "{f}");
    }
}

#[test]
fn an_over_large_choice_domain_says_the_limit_and_what_to_do() {
    let (s, w) = hall("choice_too_many");
    let c = contribution(&s, "big", "agent:mira", "@in trunk\nchoice ?a : int in [1, 1000].\nchoice ?b : int in [1, 1001].\n");
    let o = lp(&["check", &w, &c]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("1000000") && o.has("continuities"), "{}", o.stdout);
}
