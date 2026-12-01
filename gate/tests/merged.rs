//! Merged continuities (system spec 17): several exclusive branches held to have happened, and one history after
//! them. What comes after lives in the merged continuity, which inherits its base and holds only the facts carried
//! from its strands; carried facts stay the strand's, a marking keeps protecting its unknown, and every command that
//! walks the continuities handles the new shape.
mod common;
use common::*;
use serde_json::Value;

/// A traveller at a crossroads takes one of three roads; each road is a branch of trunk.
const WORLD: &str = "@contribution
title: Crossroads
author: owner
base: 0
summary: A traveller at a crossroads.

@in trunk
sort person.
sort road.
sort thing.
pred took(person, road).
pred exiled(person).
pred home(person, time).
pred met(person, person).
pred holds(person, thing).
pred scarred(person).
pred dead(person).
pred lost(person, thing).
%! {P} took both {R} and {S}.
constraint one_road(P, R, S) :- took(P, R), took(P, S), R != S.
%! {P} is home in {T} but was exiled.
constraint exile_kept(P, T) :- home(P, T), exiled(P).
%! {P} met {Q}, who is dead.
constraint met_dead(P, Q) :- met(P, Q), dead(Q).
%! {P} holds {X} and lost it.
constraint kept_lost(P, X) :- holds(P, X), lost(P, X).
entity wren : person.
entity hermit : person.
entity north : road.
entity east : road.
entity west : road.
entity lamp : thing.

@continuity n from trunk
@in n
took(wren, north).
exiled(wren).

@continuity e from trunk
@in e
took(wren, east).
exiled(wren).
holds(wren, lamp).

@continuity w from trunk
@in w
took(wren, west).
scarred(wren).
";

/// The merged continuity `after`, created by the owner, with a later event and one consequence carried from e and w.
const MERGE: &str = "@continuity after from trunk merges n, e, w
@in after
home(wren, 40).
@carry e
holds(wren, lamp).
@carry w
scarred(wren).
";

fn world(name: &str) -> (std::path::PathBuf, String) {
    tiny(name, WORLD)
}

fn ok(w: &str, dir: &std::path::Path, name: &str, who: &str, body: &str) -> Value {
    let o = submit(w, &contribution(dir, name, who, body), who);
    assert_eq!(o.code, 0, "{name}: {}{}", o.stdout, o.stderr);
    o.json()
}

fn rejected(w: &str, dir: &std::path::Path, name: &str, who: &str, body: &str) -> Out {
    let o = submit(w, &contribution(dir, name, who, body), who);
    assert_eq!(o.code, 1, "{name} should be rejected: {}{}", o.stdout, o.stderr);
    o
}

fn replays(w: &str) {
    let before = std::fs::read(std::path::Path::new(w).join("state.json")).unwrap();
    let o = lp(&["replay", w]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert_eq!(
        std::fs::read(std::path::Path::new(w).join("state.json")).unwrap(),
        before,
        "replay must reproduce state.json byte for byte"
    );
}

#[test]
fn a_later_event_contradicting_two_branches_lives_in_the_merged_continuity() {
    let (d, w) = world("merged_motivating");
    // In the base, every branch inherits it, and it contradicts the two in which the traveller was exiled.
    let o = rejected(&w, &d, "home_in_trunk", "owner", "@in trunk\nhome(wren, 40).\n");
    let vs: Vec<String> =
        o.json()["violations"].as_array().unwrap().iter().map(|v| v["continuity"].as_str().unwrap().to_string()).collect();
    assert!(vs.contains(&"n".into()) && vs.contains(&"e".into()) && !vs.contains(&"w".into()), "{vs:?}");
    // In the merged continuity it is accepted: what is not carried stays in its strand.
    let j = ok(&w, &d, "merge", "owner", MERGE);
    assert_eq!(j["class"], "C", "{j}");
    let st = state(&w);
    let after = st["continuities"].as_array().unwrap().iter().find(|c| c["name"] == "after").unwrap().clone();
    assert_eq!(after["merges"], serde_json::json!(["n", "e", "w"]));
    // All three strands are still consistent, each under its own witness, and the merged one too.
    for c in ["trunk", "n", "e", "w", "after"] {
        assert!(st["witness"].get(c).is_some(), "{c} has no stored witness");
    }
    let o = lp(&["status", &w]);
    assert!(o.stdout.contains("after (from trunk, merging n, e, w): "), "{}", o.stdout);
    // The strands are as they were: none of them has the later event.
    let o = lp(&["strands", &w, "after", "home(wren, T)"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let row = o.stdout.lines().find(|l| l.trim_start().starts_with("T = 40")).unwrap_or_else(|| panic!("{}", o.stdout));
    assert_eq!(row.split_whitespace().collect::<Vec<_>>(), ["T", "=", "40", "checked", "-", "-", "-"], "{}", o.stdout);
    let o = lp(&["strands", &w, "after", "took(wren, R)", "--json"]);
    let rs = o.json()["results"].as_array().unwrap().clone();
    assert_eq!(rs[0]["continuity"], "after");
    assert_eq!(rs[0]["query"]["answers"].as_array().unwrap().len(), 0, "after took no single road: nothing was carried about it");
    assert_eq!(rs[1]["query"]["answers"][0]["bindings"]["R"], "north");
    assert_eq!(rs[2]["query"]["answers"][0]["bindings"]["R"], "east");
    assert_eq!(rs[3]["query"]["answers"][0]["bindings"]["R"], "west");
    // `strands` answers only a merged continuity.
    assert_eq!(lp(&["strands", &w, "n", "took(wren, R)"]).code, 2);
    // A change to the base can break the merged continuity; a change to a strand cannot, except through what it carried.
    let o = rejected(&w, &d, "exile_trunk", "owner", "@in trunk\nexiled(wren).\n");
    let vs: Vec<String> =
        o.json()["violations"].as_array().unwrap().iter().map(|v| v["continuity"].as_str().unwrap().to_string()).collect();
    assert_eq!(vs, ["after"], "{}", o.stdout);
    ok(&w, &d, "exile_w", "owner", "@in w\nexiled(wren).\n");
    // The system's facts: `merges(M, E)` for each strand, and `in_continuity` through the base, not the strands.
    let q = lp(&["query", &w, "merges(M, E)", "--in", "after", "--json"]).json();
    assert_eq!(q["answers"].as_array().unwrap().len(), 3, "{q}");
    let q = lp(&["query", &w, "in_continuity(C)", "--in", "after", "--json"]).json();
    let cs: Vec<&str> = q["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["C"].as_str().unwrap()).collect();
    assert_eq!(cs, ["after", "trunk"]);
    assert_eq!(lp(&["query", &w, "merges(M, E)", "--in", "n", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    // diff: what it adds to its base and what it carries from each strand.
    let j = lp(&["diff", &w, "after", "--json"]).json();
    assert_eq!(j["adds"][0]["statement"], "home(wren,40).");
    assert_eq!(j["carries"][1]["from"], "e");
    assert_eq!(j["carries"][1]["facts"][0]["statement"], "holds(wren,lamp).");
    assert_eq!(j["carries"][0]["facts"].as_array().unwrap().len(), 0);
    let o = lp(&["history", &w, "holds(wren, lamp)"]);
    assert!(o.stdout.contains("carried from e into the merged continuity after"), "{}", o.stdout);
    assert_eq!(lp(&["coverage", &w]).code, 0);
    replays(&w);
}

#[test]
fn carrying_is_checked() {
    let (d, w) = world("merged_carrying");
    ok(&w, &d, "merge", "owner", MERGE);
    // Two facts the strands hold apart cannot be held together: rejected, both strands named.
    let o = rejected(&w, &d, "two_roads", "owner", "@in after\n@carry n\ntook(wren, north).\n@carry e\ntook(wren, east).\n");
    assert!(o.has("one_road") && o.has("carried from n") && o.has("carried from e"), "{}", o.stdout);
    // A fact that is not in the strand's view.
    let o = rejected(&w, &d, "not_there", "owner", "@in after\n@carry w\nexiled(wren).\n");
    assert!(o.has("exiled(wren). is not in the view of w: it is not stated there"), "{}", o.stdout);
    // A strand that the continuity does not merge, and a continuity that merges nothing.
    ok(&w, &d, "side", "owner", "@continuity side from trunk\n@in side\nscarred(wren).\n");
    let o = rejected(&w, &d, "not_merged", "owner", "@in after\n@carry side\nscarred(wren).\n");
    assert!(o.has("side is not one of the continuities after merges (n, e, w)"), "{}", o.stdout);
    let o = rejected(&w, &d, "into_branch", "owner", "@in n\n@carry e\nholds(wren, lamp).\n");
    assert!(o.has("n is not a merged continuity"), "{}", o.stdout);
    // `@carry` belongs to an `@in` section and lists facts only (malformed: exit 2).
    let o = submit(&w, &contribution(&d, "loose", "owner", "@carry e\nholds(wren, lamp).\n"), "owner");
    assert!(o.code == 2 && o.has("@carry must follow"), "{}{}", o.stdout, o.stderr);
    let o = submit(&w, &contribution(&d, "decl", "owner", "@in after\n@carry e\nentity cup : thing.\n"), "owner");
    assert!(o.code == 2 && o.has("@carry lists facts only"), "{}{}", o.stdout, o.stderr);
    // Carrying a fact the merged continuity already has adds nothing, and says so.
    let o = lp(&["check", &w, &contribution(&d, "again", "owner", "@in after\n@carry e\nholds(wren, lamp).\n")]);
    assert!(o.stdout.contains("already in the view of after"), "{}", o.stdout);
    // Authority: carrying needs a steward, creating a merged continuity the owner.
    let o = submit(&w, &contribution(&d, "carry_agent", "agent:ash", "@in after\n@carry n\nexiled(wren).\n"), "agent:ash");
    assert_eq!(o.code, 1, "exiled(wren) contradicts home(wren, 40) in after: {}", o.stdout);
    let o = submit(&w, &contribution(&d, "carry_agent2", "agent:ash", "@in after\n@carry n\ntook(wren, north).\n"), "agent:ash");
    assert_eq!((o.code, o.json()["class"].as_str().unwrap()), (3, "B"), "{}", o.stdout);
    let o = submit(&w, &contribution(&d, "merge_agent", "agent:ash", "@continuity again from trunk merges n, w\n"), "agent:ash");
    assert_eq!((o.code, o.json()["class"].as_str().unwrap()), (3, "C"), "{}", o.stdout);
    // Other contributions to a merged continuity are classed as for any continuity.
    let o = submit(&w, &contribution(&d, "plain", "agent:ash", "@in after\nmet(wren, hermit).\n"), "agent:ash");
    assert_eq!((o.code, o.json()["class"].as_str().unwrap()), (0, "A"), "{}", o.stdout);
    // The system's `merges` facts are not a contribution's to assert or retract.
    let o = rejected(&w, &d, "assert_merges", "owner", "@in after\nmerges(after, side).\n");
    assert!(o.has("merges facts are the system's"), "{}", o.stdout);
    let o = rejected(&w, &d, "retract_merges", "owner", "@retract after\nmerges(after, n).\n");
    assert!(o.has("merges facts belong to the system"), "{}", o.stdout);
    replays(&w);
}

#[test]
fn the_shapes_stay_well_founded() {
    let (d, w) = world("merged_shapes");
    ok(&w, &d, "deep", "owner", "@continuity n2 from n\n@in n2\nmet(wren, hermit).\n");
    for (name, body, says) in [
        ("self", "@continuity m from trunk merges m, n\n", "m cannot merge itself"),
        ("missing", "@continuity m from trunk merges n, nowhere\n", "nowhere does not exist"),
        ("later", "@continuity m from trunk merges n, later\n@continuity later from trunk\n", "later does not exist"),
        ("base", "@continuity m from n merges e, w\n", "n is not an ancestor of e"),
        ("one", "@continuity m from trunk merges n\n", "merges only n"),
        ("twice", "@continuity m from trunk merges n, n\n", "n is listed twice"),
        ("exists", "@continuity w from trunk merges n, e\n", "continuity w already exists"),
    ] {
        let o = rejected(&w, &d, name, "owner", body);
        assert!(o.has(says), "{name}: {}", o.stdout);
    }
    // A base that is itself one of the strands, and a base below trunk.
    ok(&w, &d, "deep_merge", "owner", "@continuity m from n merges n, n2\n");
    let o = lp(&["query", &w, "met(wren, X)", "--in", "m", "--json"]).json();
    assert_eq!(o["answers"].as_array().unwrap().len(), 0, "n2's fact is not carried: {o}");
    // A merged continuity as a strand of another, as a base, and with an ordinary child.
    ok(&w, &d, "merge", "owner", MERGE);
    ok(
        &w,
        &d,
        "outer",
        "owner",
        "@continuity outer from trunk merges after, w\n@in outer\n@carry after\nhome(wren, 40).\nholds(wren, lamp).\n",
    );
    ok(&w, &d, "child", "owner", "@continuity coda from after\n@in coda\nmet(wren, hermit).\n");
    let q = lp(&["query", &w, "holds(wren, X)", "--in", "coda", "--json"]).json();
    assert_eq!(q["answers"][0]["bindings"]["X"], "lamp", "a child inherits what its merged parent carried: {q}");
    let q = lp(&["query", &w, "in_continuity(C)", "--in", "coda", "--json"]).json();
    assert_eq!(q["answers"].as_array().unwrap().len(), 3, "coda, after, trunk: {q}");
    ok(&w, &d, "on_after", "owner", "@continuity late from after merges after, coda\n@in late\n@carry coda\nmet(wren, hermit).\n");
    // A retired strand cannot be merged.
    ok(&w, &d, "retire_n2", "owner", "@retire n2\n");
    let o = rejected(&w, &d, "retired", "owner", "@continuity r from trunk merges n, n2\n");
    assert!(o.has("n2 is retired"), "{}", o.stdout);
    replays(&w);
}

/// A revision in a strand quarantines an entry there, which removes a fact carried into the merged continuity, which
/// quarantines the entry that carried it, which makes a later entry there stale; and a continuity that merges the
/// merged one loses its carrier in turn.
#[test]
fn a_carried_fact_that_leaves_its_strand_takes_its_carrier_with_it() {
    let (d, w) = world("merged_chain");
    ok(&w, &d, "met", "agent:ash", "@in n\nmet(wren, hermit).\n"); // 2
    ok(&w, &d, "merge", "owner", "@continuity after from trunk merges n, e, w\n"); // 3
    ok(&w, &d, "carry", "owner", "@in after\n@carry n\nmet(wren, hermit).\n"); // 4
    ok(&w, &d, "relies", "agent:bo", "@expect after\nmet(wren, hermit).\n"); // 5
    ok(&w, &d, "outer", "owner", "@continuity outer from trunk merges after, w\n@in outer\n@carry after\nmet(wren, hermit).\n"); // 6
                                                                                                                                 // The revision: the hermit died in n, which contradicts entry 2's meeting there.
    let o = submit(&w, &contribution(&d, "revise", "owner", "@retract n\nexiled(wren).\n@in n\ndead(hermit).\n"), "owner");
    assert_eq!(o.code, 3, "a revision that quarantines others is parked: {}", o.stdout);
    let o = lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    let q: Vec<u64> = j["quarantined"].as_array().unwrap().iter().map(|a| a["entry"].as_u64().unwrap()).collect();
    assert_eq!(q, [2, 4, 6], "{j}");
    let why4 = j["quarantined"][1]["reason"].as_str().unwrap();
    assert!(why4.contains("met(wren,hermit). is not in the view of n: entry 2 that states it there is quarantined"), "{why4}");
    assert_eq!(j["quarantined"][1]["continuity"], "after");
    let stale: Vec<u64> = j["stale"].as_array().unwrap().iter().map(|a| a["entry"].as_u64().unwrap()).collect();
    assert_eq!(stale, [5], "{j}");
    for (e, s) in [(2, "quarantined"), (4, "quarantined"), (5, "stale"), (6, "quarantined")] {
        assert_eq!(status_of(&w, e), s, "entry {e}");
    }
    let o = lp(&["repair-plan", &w, "4"]);
    assert!(o.stdout.contains("in after, line 9: met(wren,hermit). is not in the view of n"), "{}", o.stdout);
    replays(&w);
}

#[test]
fn retiring_a_strand_the_merged_continuity_or_its_base() {
    let (d, w) = world("merged_retire");
    ok(
        &w,
        &d,
        "base",
        "owner",
        "@continuity b from trunk\n@continuity b1 from b\n@in b1\nmet(wren, hermit).\n@continuity b2 from b\n@in b2\nholds(wren, lamp).\n",
    );
    ok(&w, &d, "merge", "owner", "@continuity m from b merges b1, b2\n");
    ok(&w, &d, "carry1", "owner", "@in m\n@carry b1\nmet(wren, hermit).\n"); // 4
    ok(&w, &d, "carry2", "owner", "@in m\n@carry b2\nholds(wren, lamp).\n"); // 5
                                                                             // Retiring a strand: what was carried from it is no longer the strand's.
    let o = submit(&w, &contribution(&d, "retire_b1", "owner", "@retire b1\n"), "owner");
    assert_eq!(o.code, 3, "{}", o.stdout);
    let o = lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.json()["quarantined"][0]["reason"].as_str().unwrap().contains("b1 was retired by entry 6"), "{}", o.stdout);
    assert_eq!(status_of(&w, 4), "quarantined");
    assert_eq!(status_of(&w, 5), "active");
    // Retiring the merged continuity retires what was only in it; retiring the base retires its whole subtree.
    ok(&w, &d, "retire_m", "owner", "@retire m\n");
    assert_eq!(status_of(&w, 5), "retired");
    ok(&w, &d, "retire_b", "owner", "@retire b\n");
    let st = state(&w);
    assert!(st["continuities"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["name"] != "trunk" && c["name"].as_str().unwrap().starts_with(['b', 'm']))
        .all(|c| c.get("retired_by").is_some()));
    replays(&w);
}

/// Carrying a fact about a strand's unknown: the merged continuity must declare it exactly as the strand does, marking
/// included, so the marking keeps protecting it (spec 5, item 4).
#[test]
fn a_carried_fact_cannot_shed_a_marking() {
    let (d, w) = world("merged_marking");
    ok(&w, &d, "mystery", "owner", "@in n\nentity theft : thing.\nunknown ?who : person in {wren, hermit} sealed.\nlost(?who, lamp).\nentity cup : thing.\nholds(hermit, cup).\n");
    ok(&w, &d, "merge", "owner", "@continuity after from trunk merges n, e, w\n@in after\nentity theft : thing.\n");
    let o = rejected(&w, &d, "undeclared", "owner", "@in after\n@carry n\nlost(?who, lamp).\n");
    assert!(o.has("it mentions ?who, which the view of after does not declare; declare it there exactly as n does (unknown ?who : person in {wren,hermit} sealed.)"), "{}", o.stdout);
    let o = rejected(&w, &d, "unmarked", "owner", "@in after\nunknown ?who : person in {wren, hermit}.\n@carry n\nlost(?who, lamp).\n");
    assert!(
        o.has("which after declares as unknown ?who : person in {wren,hermit}. and n as unknown ?who : person in {wren,hermit} sealed."),
        "{}",
        o.stdout
    );
    let o = rejected(&w, &d, "no_entity", "owner", "@in after\n@carry n\nholds(hermit, cup).\n");
    assert!(o.has("it names cup, which the view of after does not declare"), "{}", o.stdout);
    // Declared the same, it is carried (a steward's), and the marking protects it in the merged continuity: a fact that
    // may answer the mystery there is the owner's, and narrowing it there is reported.
    let o = submit(
        &w,
        &contribution(
            &d,
            "sealed",
            "agent:ash",
            "@in after\nunknown ?who : person in {wren, hermit} sealed.\n@carry n\nlost(?who, lamp).\n",
        ),
        "agent:ash",
    );
    assert_eq!((o.code, o.json()["class"].as_str().unwrap()), (3, "B"), "{}", o.stdout);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:sam", "approve"]).code, 0);
    let o = submit(&w, &contribution(&d, "answer", "agent:ash", "@in after\nlost(wren, lamp).\n"), "agent:ash");
    assert_eq!((o.code, o.json()["class"].as_str().unwrap()), (3, "C"), "{}", o.stdout);
    let o = submit(&w, &contribution(&d, "narrow", "agent:ash", "@in after\n@carry e\nholds(wren, lamp).\n"), "agent:ash");
    let j = o.json();
    assert_eq!(j["narrowing"][0]["continuity"], "after", "holds(wren, lamp) rules wren out as the one who lost it: {}", o.stdout);
    // The same for an unknowable unknown: carrying the fact is allowed, answering it in the merged continuity never.
    ok(&w, &d, "ghost", "owner", "@in e\nunknown ?ghost : person in {wren, hermit} unknowable.\nmet(?ghost, hermit).\n");
    ok(
        &w,
        &d,
        "carry_ghost",
        "owner",
        "@in after\nunknown ?ghost : person in {wren, hermit} unknowable.\n@carry e\nmet(?ghost, hermit).\n",
    );
    let o = rejected(&w, &d, "say_ghost", "owner", "@in after\nmet(wren, hermit).\n");
    assert!(o.has("unknowable"), "{}", o.stdout);
    // Relaxing the marking in the merged continuity alone leaves the carried fact meaning something else: its carrier
    // is quarantined (the owner sees that before it takes effect).
    let o = submit(
        &w,
        &contribution(
            &d,
            "relax",
            "owner",
            "@retract after\nunknown ?who : person in {wren,hermit} sealed.\n@in after\nunknown ?who : person in {wren, hermit}.\n",
        ),
        "owner",
    );
    assert_eq!(o.code, 3, "{}", o.stdout);
    let j = lp(&["review", &w, "p4", "--as", "owner", "approve", "--json"]).json();
    assert!(j["quarantined"].as_array().unwrap().iter().any(|q| q["reason"].as_str().unwrap().contains("which after declares as")), "{j}");
    replays(&w);
}

#[test]
fn claim_sets_proposals_and_hypotheses_follow_the_base() {
    let (d, w) = world("merged_claims");
    ok(&w, &d, "sets", "owner", "@claims tale in trunk\nmet(wren, hermit).\n@claims rumour in e\nlost(wren, lamp).\n");
    ok(&w, &d, "merge", "owner", MERGE);
    // A claim set declared in the base is inherited; one declared in a strand is not.
    let o = lp(&["accounts", &w, "--in", "after"]);
    assert!(o.stdout.contains("tale") && !o.stdout.contains("rumour"), "{}", o.stdout);
    let o = lp(&["suppose", &w, "tale", "--in", "after", "--query", "met(wren, X)"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("hermit"), "{}", o.stdout);
    assert_eq!(lp(&["suppose", &w, "rumour", "--in", "after"]).code, 2);
    let st = state(&w);
    let reps: Vec<(&str, &str)> =
        st["claims"].as_array().unwrap().iter().map(|r| (r["claim_set"].as_str().unwrap(), r["continuity"].as_str().unwrap())).collect();
    assert!(reps.contains(&("tale", "after")) && !reps.contains(&("rumour", "after")), "{reps:?}");
    // Proposal content never enters a view; one for the merged continuity is judged there.
    ok(&w, &d, "offer", "agent:ash", "@proposed after\nmet(wren, hermit).\n");
    let o = lp(&["proposals", &w, "--json"]).json();
    assert_eq!(o["proposals"][0]["status"], "adoptable", "{o}");
    assert_eq!(lp(&["query", &w, "met(wren, X)", "--in", "after", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    // Proposing to remove a carried fact from its strand: adopting it would quarantine the carrier.
    ok(&w, &d, "unoffer", "agent:ash", "@proposed-retract e\nholds(wren,lamp).\n");
    let o = lp(&["proposals", &w, "--json"]).json();
    let p = o["proposals"].as_array().unwrap().iter().find(|p| p["entry"] == 5).unwrap().clone();
    assert_eq!(p["status"], "conflicts", "{o}");
    assert!(p["conflicts"][0].as_str().unwrap().contains("adopting it would quarantine entry 3"), "{o}");
    replays(&w);
}
