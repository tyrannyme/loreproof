//! Why an unknown is unknown (system spec 5, item 4; spec 7): `undecided`, `sealed` and `unknowable`, and turning
//! an unknown into a choice.
mod common;
use common::*;

const FATE: &str = "@contribution
title: The ferryman
author: owner
base: 0
summary: Whether the ferryman survives is never said.

@in trunk
sort person.
pred survivor(person).
pred arrival(person, time).
pred seen(person, person).
%! {P} is seen by {P}.
constraint self_seen(P) :- seen(P, P).
entity ferryman : person.
entity mira : person.
entity tobi : person.
unknown ?fate : person in {ferryman, mira} unknowable.
survivor(?fate).
unknown ?d : time in [1, 9] undecided.
arrival(tobi, ?d).
";

fn class(o: &Out) -> String {
    o.json()["class"].as_str().unwrap_or("").to_string()
}

#[test]
fn an_unknowable_unknown_is_settled_only_after_its_marking_is_retracted_on_its_own() {
    let (s, w) = tiny("unknowable_flow", FATE);
    // The owner tries to settle it: rejected, whatever the class.
    let settle = contribution(&s, "settle", "owner", "@in trunk\nsurvivor(ferryman).\n");
    let o = submit(&w, &settle, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("?fate is unknowable") && o.has("The only way out is to retract the marking first"), "{}", o.stdout);
    let retract_fact = contribution(&s, "rf", "owner", "@retract trunk\nsurvivor(?fate).\n");
    assert_eq!(submit(&w, &retract_fact, "owner").code, 1);
    let retract_decl =
        contribution(&s, "rd", "owner", "@retract trunk\nunknown ?fate : person in {ferryman, mira} unknowable.\nsurvivor(?fate).\n");
    assert_eq!(submit(&w, &retract_decl, "owner").code, 1);
    // Retracting the marking and settling in one contribution: rejected.
    let both = contribution(
        &s,
        "both",
        "owner",
        "@retract trunk\nunknown ?fate : person in {ferryman, mira} unknowable.\n\n@in trunk\nunknown ?fate : person in {ferryman, mira}.\nsurvivor(ferryman).\n",
    );
    let o = submit(&w, &both, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("also retracts its unknowable marking"), "{}", o.stdout);
    // Retracting the marking alone is class C: a steward cannot release it, the owner can.
    let unmark = contribution(
        &s,
        "unmark",
        "agent:mira",
        "@retract trunk\nunknown ?fate : person in {ferryman, mira} unknowable.\n\n@in trunk\nunknown ?fate : person in {ferryman, mira}.\n",
    );
    let o = check(&w, &unmark);
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    assert_eq!(class(&o), "C");
    assert!(o.json()["class_reasons"].to_string().contains("the unknowable marking of ?fate"), "{}", o.stdout);
    let unmark = std::fs::read_to_string(&unmark).unwrap().replace("author: agent:mira", "author: owner");
    let unmark_owner = s.join("unmark_owner.lore");
    std::fs::write(&unmark_owner, unmark).unwrap();
    let o = submit(&w, unmark_owner.to_str().unwrap(), "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    // Now it is an unmarked unknown, and settling it is an ordinary fact.
    let settle = contribution(&s, "settle_now", "agent:tobi", "@in trunk\nsurvivor(ferryman).\n");
    let o = submit(&w, &settle, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(class(&o), "A");
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn declaring_a_marking_is_class_b_and_mentioning_an_unknowable_is_class_b() {
    let (s, w) = tiny("marking_classes", FATE);
    for m in ["undecided", "sealed", "unknowable"] {
        let c = contribution(&s, m, "agent:mira", &format!("@in trunk\nunknown ?x_{m} : time in [1, 2] {m}.\n"));
        let o = check(&w, &c);
        assert_eq!(class(&o), "B", "{m}: {}", o.stdout);
        assert!(o.json()["class_reasons"].to_string().contains(&format!("{m} unknown ?x_{m}")), "{}", o.stdout);
    }
    let c = contribution(&s, "choice", "agent:mira", "@in trunk\nchoice ?c : time in [1, 2].\narrival(mira, ?c).\n");
    assert_eq!(class(&check(&w, &c)), "A");
    let c = contribution(&s, "mention", "agent:mira", "@in trunk\nseen(tobi, ?fate).\n");
    let o = check(&w, &c);
    assert_eq!(class(&o), "B", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("mentions unknowable ?fate"), "{}", o.stdout);
    // The candidates of an unknowable unknown are tracked like a sealed one's.
    let u = lp(&["unknowns", &w, "--json"]).json();
    let fate = u["unknowns"].as_array().unwrap().iter().find(|x| x["unknown"] == "?fate").unwrap().clone();
    assert_eq!(fate["marking"], "unknowable");
    assert_eq!(fate["feasible"], serde_json::json!(["ferryman", "mira"]));
    // An expectation that hangs on someone else's unknowable unknown is rejected, with the same wording for every candidate.
    let mut seen: Option<String> = None;
    for who in ["ferryman", "mira"] {
        let (s, w) = tiny(&format!("unknowable_expect_{who}"), &format!("{FATE}\n@witness trunk\n?fate = {who}.\n"));
        let c = contribution(&s, "rely", "agent:tobi", "@expect trunk\nsurvivor(ferryman).\n");
        let o = check(&w, &c);
        assert_eq!(o.code, 1, "{}", o.stdout);
        let p = o.json()["problems"].to_string();
        assert!(p.contains("?fate"), "{p}");
        match &seen {
            None => seen = Some(p),
            Some(x) => assert_eq!(x, &p),
        }
    }
}

#[test]
fn settling_an_undecided_unknown_is_class_b() {
    let (s, w) = tiny("undecided_settle", FATE);
    let c = contribution(&s, "arrive", "agent:mira", "@in trunk\narrival(tobi, 4).\n");
    let o = check(&w, &c);
    assert_eq!(class(&o), "B", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("settles undecided ?d"), "{}", o.stdout);
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    let r = contribution(&s, "retract", "agent:mira", "@retract trunk\narrival(tobi, ?d).\n");
    assert_eq!(class(&check(&w, &r)), "B");
    // Mentioning an undecided unknown is class A: it is an invitation, not a mystery.
    let m = contribution(&s, "mention", "agent:mira", "@in trunk\narrival(mira, ?d).\n");
    assert_eq!(class(&check(&w, &m)), "A");
}

#[test]
fn turning_an_unknown_into_a_choice_is_class_b() {
    let (s, w) = tiny("unknown_to_choice", "@contribution\ntitle: T\nauthor: owner\nbase: 0\nsummary: s\n\n@in trunk\nsort person.\npred arrival(person, time).\nentity tobi : person.\nunknown ?d : time in [1, 9].\narrival(tobi, ?d).\n");
    let c = contribution(&s, "turn", "owner", "@retract trunk\nunknown ?d : time in [1, 9].\n\n@in trunk\nchoice ?d : time in [1, 9].\n");
    let o = check(&w, &c);
    assert_eq!(class(&o), "B", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("turns ?d from an unknown into a choice"), "{}", o.stdout);
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(state(&w)["witness"]["trunk"]["?d"].is_null());
    let back =
        contribution(&s, "back", "agent:mira", "@retract trunk\nchoice ?d : time in [1, 9].\n\n@in trunk\nunknown ?d : time in [1, 9].\n");
    let o = check(&w, &back);
    assert_eq!(class(&o), "B", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("turns ?d from a choice into an unknown"), "{}", o.stdout);
}
