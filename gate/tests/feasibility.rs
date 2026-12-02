//! Feasible candidates of a sealed entity-valued unknown (system spec 5.4): a candidate is ruled out when, with the
//! unknown fixed to it, a world violation of either kind is shown to occur under every witness, and is `not decided`
//! when neither that nor a witness was found. A `missing` violation is a world violation: one that no completion can
//! remove rules its candidate out as surely as a contradiction does.
mod common;
use common::*;
use serde_json::Value;

/// A secret that whoever tells it must have learned by then; `?who` (sealed) told it in year 5. `a` and `b` learned it
/// in year 1, `c` in a year given by `learned_c`. `?t` dates another secret entirely: an unknown beneath `knew`, so that
/// the explainer's coarse flag calls every absence of `knew` witness-dependent. `extra` is added to the genesis.
fn world(learned_c: &str, extra: &str) -> String {
    format!(
        "@contribution
title: Secrets
author: owner
base: 0
summary: Who could have told the secret.

@in trunk
sort person.
sort secret.
entity a : person.
entity b : person.
entity c : person.
entity d : person.
entity vault : secret.
entity map : secret.
pred learned_at(person, secret, time).
pred told(person, person, secret, time).
pred learned(person, secret, time).
pred knew(person, secret, time).
learned(P, S, T) :- learned_at(P, S, T).
learned(P, S, T) :- told(_, P, S, T).
knew(P, S, T) :- told(P, _, S, T), learned(P, S, L), L <= T.
%! {{P}} told {{S}} in year {{T}} without having learned it by then.
constraint unexplained(P, S, T) :- told(P, _, S, T), not knew(P, S, T).
unknown ?t : time in [10, 20].
told(a, d, map, ?t).
learned_at(a, map, 1).
learned_at(a, vault, 1).
learned_at(b, vault, 1).
learned_at(c, vault, {learned_c}).
unknown ?who : person in {{a, b, c}} sealed.
told(?who, d, vault, 5).
{extra}"
    )
}

fn names(v: &Value) -> Vec<String> {
    v.as_array().into_iter().flatten().map(|x| x.as_str().unwrap().to_string()).collect()
}

/// The candidates of `?who` reported feasible (not decided ones included) and those not decided.
fn feasibility(w: &str) -> (Vec<String>, Vec<String>) {
    let st = state(w);
    (names(&st["feasible"]["trunk"]["?who"]), names(&st["undecided"]["trunk"]["?who"]))
}

#[test]
fn a_missing_violation_that_no_witness_removes_rules_the_candidate_out() {
    // `c` learned the secret only in year 9, so `c` cannot have told it in year 5: with `?who` read as `c`, the
    // violation `unexplained(c, vault, 5)` is `missing` (nothing closes `knew`), and its flag hangs on `?t` through the
    // coarse test, but no completion of `?t` can give `c` the secret by year 5.
    let (_s, w) = tiny("feasibility_missing_rules_out", &world("9", ""));
    assert_eq!(feasibility(&w), (vec!["a".to_string(), "b".to_string()], vec![]));
    let o = lp(&["unknowns", &w, "--json"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(!o.has("not decided"), "{}", o.stdout);
}

#[test]
fn a_missing_violation_that_another_unknown_can_remove_leaves_the_candidate_feasible() {
    // `c` learned it in a year `?l` nobody recorded: a value of `?l` up to 5 removes the violation, so `c` is feasible.
    let (_s, w) = tiny("feasibility_missing_hangs", &world("?l", "unknown ?l : time in [1, 9].\n"));
    let (feasible, open) = feasibility(&w);
    assert_eq!(feasible, ["a", "b", "c"]);
    assert!(open.is_empty(), "{open:?}");
}

#[test]
fn a_missing_violation_the_search_cannot_settle_is_not_decided() {
    // As above, but a constraint forbids `?l` before 6: no witness has `?who` = `c` (each value of `?l` violates one
    // constraint or the other), and nothing shows that the `missing` violation occurs under every witness, so `c` is
    // not decided, and counted as feasible.
    let extra = "unknown ?l : time in [1, 9].\n%! {P} cannot have learned {S} as early as {T}.\nconstraint too_early(P, S, T) :- learned_at(P, S, T), P = c, T < 6.\n";
    let (_s, w) = tiny("feasibility_missing_open", &world("?l", extra));
    let (feasible, open) = feasibility(&w);
    assert_eq!(feasible, ["a", "b", "c"]);
    assert_eq!(open, ["c"]);
}
