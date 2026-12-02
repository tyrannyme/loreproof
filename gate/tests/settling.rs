//! What settles an unknown (system spec 5.4; spec 7.2; spec 8): an expectation that hangs on a sealed or unknowable
//! unknown, even the contribution's own; narrowing; changing only the marking. Also the owner's own submission
//! (spec 7.2) and the system's `in_continuity` facts (spec 4.2).
mod common;
use common::*;

const WORLD: &str = "@contribution
title: Settling
author: owner
base: 0
summary: Mysteries of several kinds.

@in trunk
sort person.
sort event.
pred happened(event, time).
pred culprit(event, person).
pred alibi(person, event).
pred present(person, event).
pred away(person, event).
pred early(event).
early(E) :- happened(E, T), T < 5.
%! {P} has an alibi for {E}.
constraint alibied(P, E) :- culprit(E, P), alibi(P, E).
%! {P} was away from {E}.
constraint was_away(P, E) :- present(P, E), away(P, E).
entity ann : person.
entity bob : person.
entity cy : person.
entity theft : event.
entity wake : event.
entity feast : event.
happened(theft, 10).
happened(wake, 12).
happened(feast, 14).
unknown ?thief : person in {ann, bob, cy} sealed.
culprit(theft, ?thief).
unknown ?ghost : person in {ann, bob, cy} unknowable.
present(?ghost, wake).
";

fn class(o: &Out) -> String {
    o.json()["class"].as_str().unwrap_or("").to_string()
}

fn problems(o: &Out) -> String {
    o.json()["problems"].to_string()
}

/// An expectation on the contribution's own sealed or unknowable unknown is rejected, with the same words whichever
/// value the witness is given.
#[test]
fn an_expectation_on_an_own_sealed_or_unknowable_unknown_is_settling() {
    let (s, w) = tiny("settle_own_expect", WORLD);
    for m in ["sealed", "unknowable"] {
        let mut seen: Option<String> = None;
        for who in ["ann", "bob"] {
            let c = contribution(
                &s,
                &format!("own_{m}_{who}"),
                "owner",
                &format!(
                    "@in trunk\nentity dance : event.\nhappened(dance, 20).\nunknown ?k : person in {{ann, bob}} {m}.\npresent(?k, dance).\n\n@expect trunk\npresent(ann, dance).\n\n@witness trunk\n?k = {who}.\n"
                ),
            );
            let o = submit(&w, &c, "owner");
            assert_eq!(o.code, 1, "{m} {who}: {}", o.stdout);
            let p = problems(&o);
            assert!(p.contains(&format!("{m} ?k")) && p.contains("would settle it"), "{p}");
            match &seen {
                None => seen = Some(p),
                Some(x) => assert_eq!(x, &p),
            }
        }
    }
    // A numeric sealed unknown: the bounded demonstration finds a value under which the expectation fails.
    let c = contribution(
        &s,
        "own_numeric",
        "owner",
        "@in trunk\nentity dance : event.\nunknown ?t : time in [1, 20] sealed.\nhappened(dance, ?t).\n\n@expect trunk\nearly(dance).\n",
    );
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(problems(&o).contains("sealed ?t"), "{}", o.stdout);
}

/// An expectation on the contribution's own unmarked unknown is still allowed, and constrains the witness.
#[test]
fn an_expectation_on_an_own_unmarked_unknown_constrains_the_witness() {
    let (s, w) = tiny("settle_own_unmarked", WORLD);
    let c = contribution(
        &s,
        "own_plain",
        "agent:tobi",
        "@in trunk\nentity dance : event.\nhappened(dance, 20).\nunknown ?k : person in {ann, bob}.\npresent(?k, dance).\n\n@expect trunk\npresent(ann, dance).\n\n@witness trunk\n?k = bob.\n",
    );
    let o = submit(&w, &c, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(class(&o), "A");
    assert_eq!(state(&w)["witness"]["trunk"]["?k"], "ann");
}

#[test]
fn narrowing_a_sealed_unknown_is_class_b_and_to_one_candidate_class_c() {
    let (s, w) = tiny("settle_narrow_sealed", WORLD);
    let c = contribution(&s, "bob_alibi", "agent:mira", "@in trunk\nalibi(bob, theft).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    assert_eq!(class(&o), "B", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("narrows sealed ?thief"), "{}", o.stdout);
    let id = o.json()["pending_id"].as_str().unwrap().to_string();
    let r = lp(&["review", &w, &id, "--as", "steward:sela", "approve", "--json"]);
    assert_eq!(r.code, 0, "{}{}", r.stdout, r.stderr);
    // From two candidates to one: settling, which needs the owner.
    let c = contribution(&s, "cy_alibi", "agent:mira", "@in trunk\nalibi(cy, theft).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    assert_eq!(class(&o), "C", "{}", o.stdout);
    let reasons = o.json()["class_reasons"].to_string();
    assert!(reasons.contains("narrows sealed ?thief") && reasons.contains("settles it"), "{reasons}");
    assert_eq!(o.json()["narrowing"][0]["after"], serde_json::json!(["ann"]));
}

#[test]
fn narrowing_an_unknowable_unknown_is_rejected_at_every_class() {
    let (s, w) = tiny("settle_narrow_unknowable", WORLD);
    let c = contribution(&s, "bob_away", "owner", "@in trunk\naway(bob, wake).\n");
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    let p = problems(&o);
    assert!(p.contains("?ghost is unknowable") && p.contains("rejected at every class"), "{p}");
    assert!(p.contains("retract the marking first") && p.contains("class C"), "{p}");
    assert_eq!(o.json()["narrowing"][0]["unknown"], "?ghost");
    assert_eq!(class(&o), "C", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("narrows unknowable ?ghost"), "{}", o.stdout);
    // An agent's narrowing is rejected the same way.
    let agent = contribution(&s, "bob_away_agent", "agent:mira", "@in trunk\naway(bob, wake).\n");
    assert_eq!(submit(&w, &agent, "agent:mira").code, 1);
    // Once the marking is retracted on its own (class C), the same fact is ordinary narrowing of nothing marked.
    let unmark = contribution(
        &s,
        "unmark",
        "owner",
        "@retract trunk\nunknown ?ghost : person in {ann, bob, cy} unknowable.\n\n@in trunk\nunknown ?ghost : person in {ann, bob, cy}.\n",
    );
    let o = submit(&w, &unmark, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(class(&o), "C");
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
}

/// Retracting the declaration and declaring it again with another marking is a change of marking only when the
/// contribution does nothing else to the unknown.
#[test]
fn changing_the_marking_with_anything_else_that_mentions_the_unknown_is_settling() {
    let (s, w) = tiny("settle_remark", WORLD);
    let decl =
        "@retract trunk\nunknown ?ghost : person in {ann, bob, cy} unknowable.\n\n@in trunk\nunknown ?ghost : person in {ann, bob, cy}.\n";
    let alone = contribution(&s, "alone", "agent:mira", decl);
    let o = check(&w, &alone);
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    assert_eq!(class(&o), "C");
    for (name, extra) in [
        ("fact", "present(?ghost, feast).\n"),
        ("expect", "@expect trunk\npresent(?ghost, wake).\n"),
        ("retract", "@retract trunk\npresent(?ghost, wake).\n"),
    ] {
        let c = contribution(&s, name, "owner", &format!("{decl}{extra}"));
        let o = submit(&w, &c, "owner");
        assert_eq!(o.code, 1, "{name}: {}", o.stdout);
        let p = problems(&o);
        assert!(p.contains("does not change the marking alone") || p.contains("also retracts its unknowable marking"), "{name}: {p}");
    }
    // The same for a sealed unknown: settling it, class C, not merely a relaxation.
    let c = contribution(
        &s,
        "sealed_plus",
        "agent:mira",
        "@retract trunk\nunknown ?thief : person in {ann, bob, cy} sealed.\n\n@in trunk\nunknown ?thief : person in {ann, bob, cy}.\nalibi(?thief, wake).\n",
    );
    let o = check(&w, &c);
    assert_eq!(class(&o), "C", "{}", o.stdout);
    assert!(o.json()["class_reasons"].to_string().contains("resolves a sealed unknown"), "{}", o.stdout);
}

#[test]
fn the_owners_own_submission_is_its_own_approval_unless_it_would_quarantine() {
    let (s, w) = tiny("settle_owner_own", WORLD);
    let rule = contribution(&s, "rule", "owner", "@telling no_epilogue\ntext: No story ends with an epilogue.\n");
    let o = submit(&w, &rule, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(class(&o), "C");
    assert!(o.json()["notes"].to_string().contains("the owner's own submission is its own approval"), "{}", o.stdout);
    // An agent's fact, then the owner's constraint that it violates: parked, and the reply says why.
    let f = contribution(&s, "late", "agent:tobi", "@in trunk\nhappened(feast, 30).\n");
    assert_eq!(submit(&w, &f, "agent:tobi").code, 0);
    let c = contribution(
        &s,
        "once",
        "owner",
        "@in trunk\n%! {E} happened twice.\nconstraint twice(E) :- happened(E, T), happened(E, U), T < U.\n",
    );
    let o = submit(&w, &c, "owner");
    assert_eq!(o.json()["decision"], "pending", "{}", o.stdout);
    let notes = o.json()["notes"].to_string();
    assert!(notes.contains("would quarantine") && notes.contains("except a revision that would quarantine"), "{notes}");
}

#[test]
fn in_continuity_facts_belong_to_the_system() {
    let (s, w) = tiny("settle_in_continuity", WORLD);
    let add = contribution(&s, "add", "owner", "@in trunk\nin_continuity(trunk).\n");
    let o = submit(&w, &add, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(problems(&o).contains("in_continuity facts are the system's"), "{}", o.stdout);
    let retract = contribution(&s, "retract", "owner", "@retract trunk\nin_continuity(trunk).\n");
    let o = submit(&w, &retract, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(problems(&o).contains("in_continuity"), "{}", o.stdout);
}
