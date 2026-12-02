//! Stage 3: authority (system spec 7.2).
mod common;
use common::*;

fn class_of(w: &str, file: &str) -> (String, Vec<String>) {
    let o = check(w, file);
    let j = o.json();
    let mut reasons: Vec<String> = j["class_reasons"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["class"] != "A")
        .map(|r| r["reason"].as_str().unwrap().to_string())
        .collect();
    reasons.sort();
    (j["class"].as_str().unwrap().to_string(), reasons)
}

#[test]
fn a_new_predicate_is_parked_until_a_steward_who_is_not_the_author_approves() {
    let (s, w) = ondermere("steward");
    let c = contribution(
        &s,
        "guild",
        "agent:mira",
        "@in trunk\npred tide_reader(person).\ntide_reader(oriel_morrow).\nclosed tide_reader(_).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 3, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["class"], "B");
    assert_eq!(j["pending_id"], "p1");
    assert_eq!(state(&w)["head"], 1, "nothing takes effect while pending");
    let p = lp(&["pending", &w]);
    assert!(p.has("p1  class B  by agent:mira") && p.has("new predicate tide_reader") && p.has("closure of tide_reader"));
    // A steward cannot approve their own contribution; agents cannot review.
    let own = contribution(&s, "own", "steward:sam", "@in trunk\npred tide_keeper(person).\n");
    assert_eq!(submit(&w, &own, "steward:sam").code, 3);
    assert_eq!(lp(&["review", &w, "p2", "--as", "steward:sam", "approve"]).code, 2);
    assert_eq!(lp(&["review", &w, "p1", "--as", "agent:bo", "approve"]).code, 2);
    let r = lp(&["review", &w, "p1", "--as", "steward:ada", "approve", "--note", "a reasonable guild", "--json"]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(format!("{w}/log/000002/verdict.json")).unwrap()).unwrap();
    assert_eq!(v["approvals"][0]["by"], "steward:ada");
    assert_eq!(v["approvals"][0]["assurance"], "attested");
    assert_eq!(v["class"], "B");
    assert_eq!(lp(&["replay", &w]).code, 0);
    // A rejected review closes it.
    assert_eq!(lp(&["review", &w, "p2", "--as", "steward:ada", "reject", "--note", "no"]).code, 1);
    assert!(lp(&["pending", &w]).has("no pending contributions"));
}

#[test]
fn a_foundational_constraint_needs_the_owner() {
    let (s, w) = ondermere("owner");
    let c = contribution(&s, "law", "agent:mira", "@in trunk\nconstraint saro_unbound() :- bell(bell_saro), unbound(bell_saro).\n");
    assert_eq!(submit(&w, &c, "agent:mira").code, 3);
    let r = lp(&["review", &w, "p1", "--as", "steward:ada", "approve"]);
    assert_eq!(r.code, 3, "a steward's approval is not enough for class C: {}", r.stdout);
    let r = lp(&["review", &w, "p1", "--as", "owner", "approve"]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn the_class_comes_from_the_content_and_cannot_be_lowered_by_ordering_or_phrasing() {
    let (s, w) = ondermere("phrasing");
    // A rule for a new predicate is class B whether it comes before or after the declaration.
    let before = contribution(&s, "before", "agent:mira", "@in trunk\nteller(P) :- told(P, _, _, _).\npred teller(person).\n");
    let after = contribution(&s, "after", "agent:mira", "@in trunk\npred teller(person).\nteller(P) :- told(P, _, _, _).\n");
    assert_eq!(class_of(&w, &before), class_of(&w, &after));
    assert_eq!(class_of(&w, &before).0, "B");
    // Declaring something new alongside does not lower a foundational rule.
    let mixed = contribution(&s, "mixed", "agent:mira", "@in trunk\npred extra(person).\nmoment(T) :- born(_, T).\n");
    let (c, r) = class_of(&w, &mixed);
    assert_eq!(c, "C");
    assert!(r.iter().any(|x| x.contains("foundational rule")));
    // Spacing and comments do not hide a guarded predicate.
    let spaced = contribution(&s, "spaced", "agent:mira", "@in trunk\nbell_born (   lys_vane ) . % just a fact\n");
    assert_eq!(class_of(&w, &spaced).0, "B");
    // An unknown does not hide a fact that matches a closure.
    let hidden = contribution(
        &s,
        "hidden",
        "agent:mira",
        "@in trunk\nunknown ?who : person in {wren_vane, aurel_astel}.\nrang(?who, bell_ommer, ev_vigil).\n",
    );
    let (c, r) = class_of(&w, &hidden);
    assert_eq!(c, "B");
    assert!(r.iter().any(|x| x.contains("matches the closure closed rang(_,bell_ommer,_)")), "{r:?}");
    // Retracting a rule and adding it back is still a change to a rule.
    let replace =
        contribution(&s, "replace", "agent:mira", "@retract trunk\nmoment(T) :- active(_, T).\n\n@in trunk\nmoment(T) :- active(_, T).\n");
    assert_eq!(class_of(&w, &replace).0, "C");
    // A constraint over existing predicates is foundational even if it also mentions a new one... only when it does not.
    let over_new = contribution(
        &s,
        "over_new",
        "agent:mira",
        "@in trunk\npred banned(person).\nconstraint no_banned(P) :- banned(P), attended(P, _).\n",
    );
    assert_eq!(class_of(&w, &over_new).0, "B");
    let over_old =
        contribution(&s, "over_old", "agent:mira", "@in trunk\nconstraint no_vigil(P) :- attended(P, ev_vigil), exiled(P, _, _).\n");
    assert_eq!(class_of(&w, &over_old).0, "C");
    // Plain facts, entities, unsealed unknowns, before facts, claims and expectations stay class A.
    let plain = contribution(
        &s,
        "plain",
        "agent:mira",
        "@in trunk\nentity ev_moot : event.\nunknown ?t_moot : time in [400, 410].\nhappened(ev_moot, saltgate, ?t_moot).\nbefore(?t_moot, 412, 1).\n\n@claims gossip in trunk\nattended(ezra_holm, ev_masque).\n\n@expect trunk\nhappened(ev_moot, saltgate, ?t_moot).\n",
    );
    assert_eq!(class_of(&w, &plain), ("A".to_string(), vec![]));
}

#[test]
fn a_pending_contribution_is_verified_again_against_the_head_when_approved() {
    let (s, w) = ondermere("reverify");
    let p = contribution(&s, "exile", "agent:p", "@in trunk\npred tide_reader(person).\nexiled(gil_reed, isle_orm, 280).\n");
    assert_eq!(submit(&w, &p, "agent:p").code, 3);
    let q = contribution(&s, "trial", "agent:q", "@in trunk\nattended(gil_reed, ev_trial_of_dace).\n");
    assert_eq!(submit(&w, &q, "agent:q").code, 0);
    let r = lp(&["review", &w, "p1", "--as", "steward:ada", "approve", "--json"]);
    assert_eq!(r.code, 1, "{}", r.stdout);
    assert_eq!(r.json()["violations"][0]["constraint"], "exile_breach");
}

#[test]
fn the_review_packet_shows_similar_predicates_touched_facts_and_frozen_facts() {
    let (s, w) = ondermere("packet");
    let c = contribution(
        &s,
        "guild",
        "agent:mira",
        "@in trunk\npred knew_of(person, secret, time).\npred tide_reader(person).\ntide_reader(oriel_morrow).\nclosed tide_reader(_).\nconstraint lone_reader(P) :- tide_reader(P), read(P, _, _), exiled(P, _, _).\n",
    );
    assert_eq!(submit(&w, &c, "agent:mira").code, 3);
    let o = lp(&["review-packet", &w, "p1"]);
    assert_eq!(o.code, 0);
    assert!(o.has("new predicate knew_of(person,secret,time)") && o.has("knew (constrained)"), "{}", o.stdout);
    assert!(o.has("new constraint lone_reader") && o.has("current facts of those predicates"));
    assert!(o.has("would freeze 1 fact(s)") && o.has("tide_reader(oriel_morrow)"), "{}", o.stdout);
    let j = lp(&["review-packet", &w, "p1", "--json"]).json();
    assert_eq!(j["closures"][0]["frozen"][0], "tide_reader(oriel_morrow)");
}

#[test]
fn the_same_name_under_another_role_is_the_same_party() {
    let (s, w) = ondermere("same_party");
    let c = contribution(&s, "guild", "agent:juno", "@in trunk\npred tide_reader(person).\ntide_reader(oriel_morrow).\n");
    assert_eq!(submit(&w, &c, "agent:juno").code, 3);
    let r = lp(&["review", &w, "p1", "--as", "steward:juno", "approve"]);
    assert_eq!(r.code, 2, "steward:juno is agent:juno: {}{}", r.stdout, r.stderr);
    assert!(r.has("same party"));
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:brann", "approve"]).code, 0);
    // Superseding one's own entry under another role is still one's own (class A when nothing depends on it).
    let fact = contribution(&s, "fact", "agent:juno", "@in trunk\nattended(oriel_morrow, ev_masque).\n");
    assert_eq!(submit(&w, &fact, "agent:juno").code, 0);
    let undo = contribution(&s, "undo", "steward:juno", "@supersedes 3\n");
    let o = submit(&w, &undo, "steward:juno");
    assert_eq!((o.code, o.json()["class"].as_str()), (0, Some("A")), "{}", o.stdout);
}

#[test]
fn a_constraint_is_class_b_only_when_anchored_on_new_vocabulary() {
    let (s, w) = ondermere("anchored");
    let cases = [
        // A zero-argument switch shares no variable with the body: it anchors nothing.
        ("switch", "pred reed_custom().\nreed_custom().\nconstraint brisk_outsider(P, E) :- reed_custom(), rang(P, bell_brisk, E), not joined(P, reed_league, _).\n", "C"),
        // A new derived predicate that only renames an existing one anchors nothing either.
        ("rename", "pred sounded(person, object, event).\nsounded(P, B, E) :- rang(P, B, E).\nconstraint quiet_vigil(P) :- sounded(P, _, ev_vigil), exiled(P, _, _).\n", "C"),
        // A new base predicate that shares a variable with the rest of the body anchors the constraint...
        ("base", "pred barred_from(person, place).\nconstraint barred(P, L) :- barred_from(P, L), attended(P, E), happened(E, L, _).\n", "B"),
        // ... and so does a new derived predicate every rule of which rests on it.
        ("derived", "pred oath(person).\npred sworn(person).\nsworn(P) :- oath(P), born(P, _).\nconstraint sworn_exile(P) :- sworn(P), exiled(P, _, _).\n", "B"),
        // A new base predicate that shares no variable does not.
        ("unshared", "pred curfew(time).\nconstraint late(P) :- curfew(_), attended(P, ev_vigil).\n", "C"),
    ];
    for (name, body, want) in cases {
        let f = contribution(&s, name, "agent:mira", &format!("@in trunk\n{body}"));
        let (c, r) = class_of(&w, &f);
        assert_eq!(c, want, "{name}: {r:?}");
        if want == "C" {
            assert!(r.iter().any(|x| x.contains("not anchored on new vocabulary")), "{name}: {r:?}");
        }
    }
}

#[test]
fn a_fact_that_may_answer_a_sealed_unknown_needs_the_owner() {
    let (s, w) = ondermere("sealed_answer");
    // culprit(ev_burning, ?burner) is in canon; naming a candidate outright answers the mystery.
    let named = contribution(&s, "named", "agent:renna", "@in trunk\nculprit(ev_burning, corin_vell).\n");
    let (c, r) = class_of(&w, &named);
    assert_eq!(c, "C");
    assert!(r.iter().any(|x| x.contains("culprit(ev_burning,?burner)")), "{r:?}");
    // A person outside the domain cannot match: the column separates them.
    let outside = contribution(&s, "outside", "agent:renna", "@in trunk\nculprit(ev_burning, gil_reed).\n");
    assert_eq!(class_of(&w, &outside).0, "A");
    // A fact in a branch whose view inherits the trunk's fact that mentions ?burner is caught as well...
    let branch = contribution(
        &s,
        "branch",
        "agent:renna",
        "@continuity ember from trunk\n@in ember\npassed(clapper_of_ommer, anselm_crane, ilse_crane, 301).\n",
    );
    assert_eq!(class_of(&w, &branch).0, "C");
    // ... but not in unburnt, which excludes every fact that mentions ?burner: no view that would contain the new fact
    // says anything about ?burner, so nothing is settled (spec 5.4 asks only about the views that contain the fact).
    let unburnt = contribution(&s, "unburnt", "agent:renna", "@in unburnt\npassed(clapper_of_ommer, anselm_crane, ilse_crane, 301).\n");
    assert_eq!(class_of(&w, &unburnt).0, "A");
}
