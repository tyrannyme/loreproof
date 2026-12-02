//! What a contribution takes out of force by its effect, whatever its syntax (system spec 7.2, 10.1): statements that
//! leave a view with a quarantined entry, choice combinations that become unreachable, choices that use up the
//! combinations a check may enumerate.
mod common;
use common::*;

const VOCAB: &str = "@contribution
title: Hold
author: owner
base: 0
summary: A hold with a watch.

@in trunk
sort person.
pred watch(person).
pred asleep(person).
pred ghost(person).
pred knows(person, person).
pred blocked(act).
pred do(person, act).
pred dead(person).
pred age(person, int).
sort act.
entity ann : person.
entity bob : person.
entity go : act.
entity stay : act.
";

/// A world whose entry 2, the owner's, mixes `extra` with a fact that entry 3 (a steward's revision, parked as `p1`)
/// contradicts by retracting what it rests on.
fn mixed(name: &str, extra: &str) -> (std::path::PathBuf, String) {
    let g = format!("{VOCAB}constraint sleeping_watch(P) :- watch(P), asleep(P).\nwatch(bob).\n");
    let (s, w) = tiny(name, &g);
    let f = contribution(&s, "mixed", "owner", &format!("@in trunk\n{extra}watch(ann).\n"));
    let o = lp(&["submit", &w, &f, "--as", "owner"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    let f = contribution(&s, "rev", "steward:mal", "@retract trunk\nwatch(bob).\n@in trunk\nasleep(ann).\n");
    let o = submit(&w, &f, "steward:mal");
    assert_eq!(o.code, if o.has("unknowable") && o.code == 1 { 1 } else { 3 }, "{}{}", o.stdout, o.stderr);
    (s, w)
}

/// The steward's approval does not release it, the packet lists what would leave, and the owner's does.
fn owners_only(w: &str, leaves: &str, why: &str) {
    let p = lp(&["review-packet", w, "p1"]);
    assert!(p.has("class C now"), "{}", p.stdout);
    assert!(p.has("would quarantine entry 2") && p.has(&format!("would leave: {leaves}")) && p.has(why), "{}", p.stdout);
    assert!(p.has("would leave: watch(ann).    [in trunk]"), "every statement is listed\n{}", p.stdout);
    let j = lp(&["review-packet", w, "p1", "--json"]).json();
    assert!(j["outcome"]["leaving"].as_array().unwrap().iter().any(|l| l["statement"] == leaves.split("    [").next().unwrap()), "{j}");
    let o = lp(&["review", w, "p1", "--as", "steward:zed", "approve"]);
    assert_eq!(o.code, 3, "{}", o.stdout);
    let o = lp(&["review", w, "p1", "--as", "owner", "approve"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(o.has(&format!("left: {leaves}")), "{}", o.stdout);
    assert_eq!(status_of(w, 2), "quarantined");
    assert_eq!(lp(&["replay", w]).code, 0);
}

#[test]
fn a_constraint_lost_to_quarantine_is_the_owners_to_lose() {
    let (_, w) = mixed("quarantine_constraint", "constraint haunted(P) :- ghost(P), watch(P).\n");
    owners_only(
        &w,
        "constraint haunted(P) :- ghost(P), watch(P).    [in trunk]",
        "quarantine of entry 2 retracts a constraint (a relaxation)",
    );
}

#[test]
fn an_unreachable_statement_lost_to_quarantine_is_the_owners_to_lose() {
    let (_, w) = mixed("quarantine_unreachable", "choice ?c : act in {go, stay}.\ndo(bob, ?c).\nunreachable u() :- do(bob, go).\n");
    owners_only(&w, "unreachable u() :- do(bob,go).    [in trunk]", "retracts an unreachable statement");
}

#[test]
fn a_sealed_marking_lost_to_quarantine_is_the_owners_to_lose() {
    let (_, w) = mixed("quarantine_sealed", "unknown ?foe : person in {ann, bob} sealed.\nknows(bob, ?foe).\n");
    owners_only(&w, "knows(bob,?foe).    [in trunk]", "resolves a sealed unknown");
}

#[test]
fn an_unknowable_marking_is_not_lost_to_quarantine_at_any_class() {
    let (s, w) = mixed("quarantine_unknowable", "unknown ?foe : person in {ann, bob} unknowable.\nknows(bob, ?foe).\n");
    let f = contribution(&s, "rev2", "owner", "@retract trunk\nwatch(bob).\n@in trunk\nasleep(ann).\n");
    let o = lp(&["check", &w, &f, "--as", "owner"]);
    assert_eq!(o.code, 1, "{}{}", o.stdout, o.stderr);
    assert!(o.has("quarantine of entry 2 retracts") && o.has("?foe is unknowable"), "{}", o.stdout);
}

#[test]
fn a_telling_rule_lost_to_quarantine_is_the_owners_to_lose() {
    let (s, w) = mixed("quarantine_telling", "");
    // Entry 2 has only the fact, so the steward suffices: what leaves is a fact.
    let p = lp(&["review-packet", &w, "p1"]);
    assert!(p.has("class B now"), "{}", p.stdout);
    let g = format!("{VOCAB}constraint sleeping_watch(P) :- watch(P), asleep(P).\nwatch(bob).\n");
    let (s2, w2) = tiny("quarantine_telling2", &g);
    let f = contribution(&s2, "mixed", "owner", "@in trunk\nwatch(ann).\n@telling hush\ntext: Nobody says it.\nforbid: banshee\n");
    assert_eq!(lp(&["submit", &w2, &f, "--as", "owner"]).code, 0);
    let f = contribution(&s2, "rev", "steward:mal", "@retract trunk\nwatch(bob).\n@in trunk\nasleep(ann).\n");
    let o = lp(&["check", &w2, &f]);
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert!(o.has("class C") && o.has("removes the telling rule hush"), "{}", o.stdout);
    let _ = s;
}

#[test]
fn a_statement_that_another_entry_also_states_does_not_leave() {
    let g = format!("{VOCAB}constraint sleeping_watch(P) :- watch(P), asleep(P).\nwatch(bob).\n");
    let (s, w) = tiny("quarantine_restated", &g);
    for (n, b) in [("one", "@in trunk\nwatch(ann).\nknows(ann, bob).\n"), ("two", "@in trunk\nknows(ann, bob).\n")] {
        let f = contribution(&s, n, "agent:a", b);
        assert_eq!(lp(&["submit", &w, &f, "--as", "agent:a"]).code, 0);
    }
    let f = contribution(&s, "rev", "steward:mal", "@retract trunk\nwatch(bob).\n@in trunk\nasleep(ann).\n");
    let j = check(&w, &f).json();
    let left: Vec<&str> = j["leaving"].as_array().unwrap().iter().map(|l| l["statement"].as_str().unwrap()).collect();
    assert_eq!(left, ["watch(ann)."]);
}

/// Two choices' worth of combinations, one `unreachable` statement over `blocked`, and a constraint on the dead acting.
fn story(extra: &str) -> String {
    format!(
        "{VOCAB}choice ?c : act in {{go, stay}}.\ndo(ann, ?c).\nconstraint no_dead(P) :- dead(P), do(P, go).\n\
         unreachable u(A) :- do(ann, A), blocked(A).\n{extra}"
    )
}

#[test]
fn a_fact_that_makes_a_reachable_combination_unreachable_is_the_owners() {
    let (s, w) = tiny("lost_combination", &story(""));
    // The violation it hides, alone, is rejected.
    let bad = contribution(&s, "bad", "agent:m", "@in trunk\ndead(ann).\n");
    assert_eq!(check(&w, &bad).code, 1);
    let mal = contribution(&s, "mal", "agent:m", "@in trunk\nblocked(go).\ndead(ann).\n");
    let o = lp(&["submit", &w, &mal, "--as", "agent:m"]);
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert!(o.has("class C") && o.has("blocked(go).") && o.has("?c=go"), "{}", o.stdout);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:zed", "approve"]).code, 3);
    assert_eq!(lp(&["review", &w, "p1", "--as", "owner", "approve"]).code, 0);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_fact_that_leaves_every_combination_reachable_is_not_raised() {
    let (s, w) = tiny("kept_combinations", &story(""));
    for (n, b) in [("other", "@in trunk\nentity rest : act.\nblocked(rest).\n"), ("plain", "@in trunk\nknows(ann, bob).\n")] {
        let f = contribution(&s, n, "agent:m", b);
        let o = lp(&["submit", &w, &f, "--as", "agent:m"]);
        assert_eq!(o.code, 0, "{n}: {}", o.stdout);
    }
}

#[test]
fn every_route_to_a_lost_combination_is_the_owners() {
    // Through a derived predicate, by retracting a fact the statement reads negatively, and by joining names.
    let derived = "pred shut(act).\npred closed_by(act, person).\nshut(A) :- closed_by(A, _).\nunreachable v(A) :- do(ann, A), shut(A).\n";
    let (s, w) = tiny("lost_derived", &story(derived));
    let f = contribution(&s, "m", "agent:m", "@in trunk\nclosed_by(go, bob).\n");
    assert!(check(&w, &f).json()["class"] == "C");
    let neg = "pred open(act).\nopen(go).\nopen(stay).\nunreachable v(A) :- do(ann, A), not open(A).\n";
    let (s, w) = tiny("lost_negative", &story(neg));
    let f = contribution(&s, "m", "steward:m", "@retract trunk\nopen(go).\n");
    assert!(check(&w, &f).json()["class"] == "C");
    let (s, w) = tiny("lost_same", &story("entity wall : act.\nblocked(wall).\n"));
    let f = contribution(&s, "m", "steward:m", "@in trunk\nsame wall = go.\n");
    assert!(check(&w, &f).json()["class"] == "C");
    // A fact about an unknown: which combinations it rules out depends on the unknown's value.
    let (s, w) = tiny("lost_unknown", &story(""));
    let f = contribution(&s, "m", "agent:m", "@in trunk\nunknown ?x : act in {go, stay}.\nblocked(?x).\n");
    assert!(check(&w, &f).json()["class"] == "C");
    // A new choice inherits the reachability of the combinations it extends.
    let (s, w) = tiny("lost_new_choice", &story(""));
    let f = contribution(&s, "m", "agent:m", "@in trunk\nentity rest : act.\nchoice ?d : act in {go, rest}.\nblocked(?d).\n");
    assert!(check(&w, &f).json()["class"] == "C");
    // A choice declared again with fewer values.
    let (s, w) = tiny("lost_value", &story(""));
    let f = contribution(
        &s,
        "m",
        "steward:m",
        "@retract trunk\nchoice ?c : act in {go, stay}.\n@in trunk\nchoice ?c : act in {stay}.\ndead(ann).\n",
    );
    assert!(check(&w, &f).json()["class"] == "C", "{}", check(&w, &f).stdout);
}

#[test]
fn coverage_lists_what_unreachable_statements_read() {
    let (_, w) = tiny("coverage_unreachable", &story(""));
    let o = lp(&["coverage", &w]);
    assert!(o.has("read by an unreachable statement"), "{}", o.stdout);
    assert!(o.has("  blocked: read by u"), "{}", o.stdout);
    let j = lp(&["coverage", &w, "--json"]).json();
    assert_eq!(j["read_by_unreachable"]["blocked"], serde_json::json!(["u"]));
}

#[test]
fn a_choice_that_uses_up_the_combinations_needs_a_steward() {
    let (s, w) = tiny("large_choice", VOCAB);
    let f = contribution(&s, "big", "agent:m", "@in trunk\nchoice ?z : int in [1, 1000000].\n");
    let j = check(&w, &f).json();
    assert_eq!(j["class"], "B", "{j}");
    let f = contribution(&s, "small", "agent:m", "@in trunk\nchoice ?z : int in [1, 4096].\n");
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m"]).code, 0);
    // The combinations of the view count, not one choice's domain.
    let f = contribution(&s, "next", "agent:m", "@in trunk\nchoice ?y : int in [1, 2].\n");
    assert_eq!(check(&w, &f).json()["class"], "B");
}
