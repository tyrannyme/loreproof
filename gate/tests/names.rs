//! Kernel 1.5 in the gate: one thing under several names (`same`), dates relative to an unknown (offset terms), and a
//! fact that may match a fact about a marked unknown in the same contribution (system spec 5.4, 7.2).
mod common;
use common::*;

/// Eras whose start is unknown, and a king under two names.
const ERAS: &str = "@contribution
title: Eras
author: owner
base: 0
summary: Dates within an era of unknown start.

@in trunk
sort person.
sort event.
pred happened(event, time).
pred died(person, time).
pred attended(person, event).
pred active(person, time).
pred before_coronation(event).
active(P, T) :- attended(P, E), happened(E, T).
before_coronation(E) :- happened(E, T), happened(coronation, C), T < C.
%! {P} acts in {T}, after dying in {D}.
constraint dead_actor(P, T, D) :- active(P, T), died(P, D), D < T.
%! {P} dies twice, in {A} and in {B}.
constraint two_deaths(P, A, B) :- died(P, A), died(P, B), A < B.
entity hale : person.
entity verran : person.
entity the_old_king : person.
entity coronation : event.
entity flood : event.
unknown ?first_era : time in [100, 300].
before(?first_era, 220, 0).
happened(flood, ?first_era + 668).
happened(coronation, 900).
died(hale, 1000).
died(the_old_king, 850).
";

#[test]
fn a_same_statement_is_class_b_and_one_that_breaks_canon_names_the_joined_names() {
    let (s, w) = tiny("same_reject", ERAS);
    let join = contribution(&s, "join", "agent:mira", "@in trunk\nsame hale = the_old_king.\n");
    let o = lp(&["check", &w, &join]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    // The violation names the joined names, the statement that joins them, and each fact as it was written.
    assert!(o.has("two_deaths(hale,850,1000)"), "{}", o.stdout);
    assert!(o.has("names joined: hale and the_old_king are one: same hale = the_old_king (this contribution, line 8)"), "{}", o.stdout);
    assert!(o.has("written died(the_old_king,850)"), "{}", o.stdout);
    // A harmless one needs a steward.
    let ok = contribution(&s, "ok", "agent:mira", "@in trunk\nentity old_verran : person.\nsame verran = old_verran.\n");
    let o = submit(&w, &ok, "agent:mira");
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert_eq!(o.json()["class"], "B");
    assert!(o.stdout.contains("same statement: verran and old_verran become one thing"), "{}", o.stdout);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:juno", "approve"]).code, 0);
    // Every read shows the other names, and shows the thing under the name it was first declared with (verran, in the
    // genesis), not the kernel's representative (old_verran, bytewise smaller) (spec 13.2).
    let f = contribution(&s, "f", "agent:mira", "@in trunk\nattended(old_verran, coronation).\n");
    assert_eq!(submit(&w, &f, "agent:mira").code, 0);
    let b = lp(&["brief", &w, "old_verran"]);
    assert!(b.has("also known as verran") && b.has("attended(verran,coronation)") && b.has("active(verran,T)  T: 900"), "{}", b.stdout);
    let b = lp(&["brief", &w, "verran"]);
    assert!(b.has("also known as old_verran") && b.has("active(verran,T)  T: 900"), "{}", b.stdout);
    let q = lp(&["query", &w, "attended(P, coronation)", "--json"]).json();
    assert_eq!(q["answers"][0]["bindings"]["P"], "verran", "{q}");
    let e = lp(&["explain", &w, "active(old_verran, 900)"]);
    assert!(e.code == 0 && e.has("old_verran (also known as verran)"), "{}", e.stdout);
    let v = lp(&["vocab", &w]);
    assert!(v.has("old_verran, also known as verran") || v.has("verran, also known as old_verran"), "{}", v.stdout);
    let h = lp(&["history", &w, "old_verran"]);
    assert!(
        h.has("old_verran is also known as verran") && h.has("same verran = old_verran") && h.has("attended(old_verran,coronation)"),
        "{}",
        h.stdout
    );
    let r = lp(&["replay", &w]);
    assert!(r.code == 0 && r.has("state.json reproduced byte for byte"), "{}", r.stdout);
}

#[test]
fn offset_terms_hang_on_their_unknown_and_follow_from_its_bounds() {
    let (s, w) = tiny("offsets", ERAS);
    // The flood is year 668 of an era that began by 220: before the coronation in 900, in every completion.
    let q = lp(&["query", &w, "before_coronation(E)"]);
    assert!(q.has("E = flood    [proved]"), "{}", q.stdout);
    let q = lp(&["query", &w, "happened(flood, T)"]);
    assert!(q.has("T = ?first_era+668    [proved]"), "{}", q.stdout);
    let p = lp(&["prove", &w, "before_coronation(flood)"]);
    assert!(p.code == 0 && p.has("using before(?first_era,220,0)"), "{}", p.stdout);
    // An expectation relying on it is proved.
    let e = contribution(&s, "e", "agent:mira", "@expect trunk\nbefore_coronation(flood).\nhappened(flood, ?first_era + 668).\n");
    let o = submit(&w, &e, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.json()["expectations"].as_array().unwrap().iter().all(|e| e["assurance"] == "proved"), "{}", o.stdout);
    // Dying in 700 and attending the flood (at the earliest 768) is a contradiction in every completion.
    let dead = contribution(&s, "dead", "agent:mira", "@in trunk\ndied(verran, 700).\nattended(verran, flood).\n");
    let o = lp(&["check", &w, &dead]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("kind: contradiction   assurance: proved"), "{}", o.stdout);
    // Dying in 790 may or may not be after the flood: the witness search places the era so that it is not.
    let late = contribution(&s, "late", "agent:mira", "@in trunk\ndied(verran, 790).\nattended(verran, flood).\n");
    assert_eq!(lp(&["check", &w, &late]).code, 0);
    // An expectation that hangs on someone else's unknown through an offset term is rejected, naming it.
    let x = contribution(&s, "x", "agent:tobi", "@expect trunk\nactive(hale, 800).\n");
    let o = lp(&["check", &w, &x]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    // An offset term in a `before` fact orders relative dates.
    let b = contribution(
        &s,
        "b",
        "agent:tobi",
        "@in trunk\nentity siege : event.\nhappened(siege, ?first_era + 700).\nbefore(?first_era + 668, ?first_era + 700, 30).\n",
    );
    assert_eq!(submit(&w, &b, "agent:tobi").code, 0);
}

#[test]
fn reads_with_offset_terms_are_the_same_whichever_witness_is_stored() {
    let mut outs: Vec<String> = vec![];
    for (k, v) in ["100", "160", "220"].iter().enumerate() {
        let (_, w) = tiny(&format!("offset_witness_{k}"), &format!("{ERAS}\n@witness trunk\n?first_era = {v}.\n"));
        assert_eq!(state(&w)["witness"]["trunk"]["?first_era"], *v);
        let mut all = String::new();
        for args in [
            vec!["query", &w, "happened(E, T)"],
            vec!["query", &w, "active(P, T)", "--prove"],
            vec!["query", &w, "before_coronation(E)", "--json"],
            vec!["explain", &w, "happened(flood, ?first_era + 668)"],
            vec!["why-not", &w, "happened(flood, 800)"],
            vec!["brief", &w, "flood"],
            vec!["unknowns", &w],
            vec!["accounts", &w],
        ] {
            let o = lp(&args);
            all += &format!("$ {}\n{}{}", args[0], o.stdout.replace(&w, "W"), o.stderr.replace(&w, "W"));
        }
        outs.push(all);
    }
    assert_eq!(outs[0], outs[1]);
    assert_eq!(outs[1], outs[2]);
}

const SEALED: &str = "@contribution
title: Sealed
author: owner
base: 0
summary: A mystery and a later one.

@in trunk
sort person.
sort event.
pred culprit(event, person).
pred happened(event, time).
entity ann : person.
entity bob : person.
entity theft : event.
entity fire : event.
happened(theft, 10).
happened(fire, 20).
";

#[test]
fn a_fact_that_may_match_a_marked_fact_of_the_same_contribution_settles_it() {
    let (s, w) = tiny("same_contribution_settling", SEALED);
    // A new sealed mystery, answered in the same breath: class C, as if the fact about the unknown had come first.
    let c = contribution(
        &s,
        "c",
        "agent:mira",
        "@in trunk\nunknown ?arsonist : person in {ann, bob} sealed.\nculprit(fire, ?arsonist).\nculprit(fire, bob).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.json()["class"], "C", "{}", o.stdout);
    let t = lp(&["check", &w, &c]);
    assert!(t.has("may match culprit(fire,?arsonist)") && t.has("answers or pre-empts the mystery"), "{}", t.stdout);
    // The order of the statements does not matter.
    let c2 = contribution(
        &s,
        "c2",
        "agent:mira",
        "@in trunk\nculprit(fire, bob).\nunknown ?arsonist : person in {ann, bob} sealed.\nculprit(fire, ?arsonist).\n",
    );
    assert_eq!(check(&w, &c2).json()["class"], "C");
    // Unknowable: rejected at every class, the owner's included.
    let u = contribution(
        &s,
        "u",
        "owner",
        "@in trunk\nunknown ?arsonist : person in {ann, bob} unknowable.\nculprit(fire, ?arsonist).\nculprit(fire, ann).\n",
    );
    let o = lp(&["check", &w, &u]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("?arsonist is unknowable"), "{}", o.stdout);
    // A fact that cannot match (another event, a candidate outside the domain, another offset) does not settle.
    let ok = contribution(
        &s,
        "ok",
        "agent:mira",
        "@in trunk\nunknown ?arsonist : person in {ann, bob} sealed.\nculprit(fire, ?arsonist).\nculprit(theft, bob).\n",
    );
    assert_eq!(check(&w, &ok).json()["class"], "B");
    // Offsets: `?y + 5` and 12 can match only if ?y may be 7.
    let off = |name: &str, fact: &str| {
        contribution(&s, name, "agent:mira", &format!("@in trunk\nunknown ?y : time in [1, 6] sealed.\nhappened(fire, ?y + 5).\n{fact}\n"))
    };
    assert_eq!(check(&w, &off("o1", "happened(fire, 12).")).json()["class"], "B");
    assert_eq!(check(&w, &off("o2", "happened(fire, 11).")).json()["class"], "C");
}
