//! A marking follows its unknown into every continuity that inherits it (system spec 4; spec 5, item 4; spec 7):
//! a `sealed` unknown is settled only by the owner and an `unknowable` one by nobody, in a branch created by the same
//! contribution as in one created earlier. Each route to settling is tried: a fact that may match one that mentions
//! the unknown, excluding such a fact (as good as retracting it), retracting one held in the branch, narrowing, an
//! expectation that hangs on the unknown, and declaring it again as a choice.
mod common;
use common::*;

const WORLD: &str = "@contribution
title: Inherited mysteries
author: owner
base: 0
summary: A sealed and an unknowable unknown in trunk.

@in trunk
sort person.
sort event.
pred happened(event, time).
pred culprit(event, person).
pred alibi(person, event).
pred present(person, event).
pred away(person, event).
%! {P} has an alibi for {E}.
constraint alibied(P, E) :- culprit(E, P), alibi(P, E).
%! {P} was away from {E}.
constraint was_away(P, E) :- present(P, E), away(P, E).
entity ann : person.
entity bob : person.
entity cy : person.
entity theft : event.
entity heist : event.
entity wake : event.
entity feast : event.
happened(theft, 10).
happened(heist, 11).
happened(wake, 12).
happened(feast, 14).
unknown ?thief : person in {ann, bob, cy} sealed.
culprit(theft, ?thief).
unknown ?ghost : person in {ann, bob, cy} unknowable.
present(?ghost, wake).
";

/// Which branch the attempt is made in.
#[derive(Clone, Copy, Debug)]
enum Branch {
    /// `b`, created by the attempt itself.
    New,
    /// `later`, created by an earlier contribution after the unknowns were declared.
    Later,
}

/// A fresh world with the branch `later` already created.
fn world(name: &str) -> (std::path::PathBuf, String) {
    let (s, w) = tiny(name, WORLD);
    let c = contribution(&s, "later", "owner", "@continuity later from trunk\n");
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    (s, w)
}

/// The body of an attempt: `@in` the branch (creating it first when new), the statements, then any further sections.
fn body(b: Branch, stmts: &str, rest: &str) -> String {
    match b {
        Branch::New => format!("@continuity b from trunk\n@in b\n{stmts}\n{rest}"),
        Branch::Later => format!("@in later\n{stmts}\n{rest}"),
    }
}

fn cont(b: Branch) -> &'static str {
    match b {
        Branch::New => "b",
        Branch::Later => "later",
    }
}

/// The routes to settling an unknown in a branch, for the sealed `?thief` and the unknowable `?ghost`.
fn routes(b: Branch, marking: &str) -> Vec<(&'static str, String)> {
    let c = cont(b);
    let (fact, inherited, narrow, expect) = match marking {
        "sealed" => ("culprit(theft, ann).", "culprit(theft, ?thief).", "alibi(bob, theft).\nalibi(cy, theft).", "culprit(theft, ann)."),
        _ => ("present(ann, wake).", "present(?ghost, wake).", "away(bob, wake).", "present(ann, wake)."),
    };
    let u = if marking == "sealed" { "?thief" } else { "?ghost" };
    vec![
        ("fact", body(b, fact, "")),
        ("exclude", body(b, &format!("entity dance : event.\n@exclude\n{inherited}"), "")),
        ("exclude and restate", body(b, &format!("{fact}\n@exclude\n{inherited}"), "")),
        ("narrow", body(b, narrow, "")),
        ("expect", body(b, "entity dance : event.", &format!("@expect {c}\n{expect}\n"))),
        ("choice", body(b, &format!("choice {u} : person in {{ann, bob, cy}}."), "")),
    ]
}

fn problems(o: &Out) -> String {
    o.json()["problems"].to_string()
}

fn reasons(o: &Out) -> String {
    o.json()["class_reasons"].to_string()
}

fn pending_id(o: &Out) -> String {
    o.json()["pending_id"].as_str().unwrap_or_else(|| panic!("not pending: {}", o.stdout)).to_string()
}

/// What the rejection of each route says.
fn rejected_for(route: &str, o: &Out, u: &str, marking: &str) {
    let p = problems(o);
    match route {
        "expect" => assert!(p.contains(u) && p.contains("cannot rely on it"), "{route}: {p}"),
        "choice" => assert!(p.contains(&format!("conflicting declaration of {u}")), "{route}: {p}"),
        _ if marking == "unknowable" => {
            assert!(p.contains(&format!("{u} is unknowable")) && p.contains("the owner's included"), "{route}: {p}")
        }
        _ => panic!("{route}: a sealed unknown is settled with the owner's approval, not rejected: {p}"),
    }
}

#[test]
fn an_unknowable_unknown_is_settled_in_no_branch_by_anyone() {
    for b in [Branch::New, Branch::Later] {
        let (s, w) = world(&format!("inherited_unknowable_{b:?}"));
        for (route, text) in routes(b, "unknowable") {
            for who in ["agent:mira", "steward:sela", "owner"] {
                let c = contribution(&s, &format!("{route}_{b:?}_{}", who.replace(':', "_")).replace(' ', "_"), who, &text);
                let o = submit(&w, &c, who);
                assert_eq!(o.code, 1, "{b:?} {route} by {who}: {}", o.stdout);
                rejected_for(route, &o, "?ghost", "unknowable");
            }
        }
        // Nothing was stored, and in the branch canon still says nothing about who it was.
        assert_eq!(state(&w)["head"], 2);
    }
}

#[test]
fn a_sealed_unknown_is_settled_in_a_branch_only_with_the_owners_approval() {
    for b in [Branch::New, Branch::Later] {
        for (route, text) in routes(b, "sealed") {
            let tag = format!("{route}_{b:?}").replace(' ', "_");
            let (s, w) = world(&format!("inherited_sealed_{tag}"));
            let agent = contribution(&s, &format!("{tag}_agent"), "agent:mira", &text);
            let steward = contribution(&s, &format!("{tag}_steward"), "steward:sela", &text);
            if matches!(route, "expect" | "choice") {
                let owner = contribution(&s, &format!("{tag}_owner"), "owner", &text);
                for (c, who) in [(&agent, "agent:mira"), (&steward, "steward:sela"), (&owner, "owner")] {
                    let o = submit(&w, c, who);
                    assert_eq!(o.code, 1, "{tag} by {who}: {}", o.stdout);
                    rejected_for(route, &o, "?thief", "sealed");
                }
                continue;
            }
            // An agent's attempt is class C; a steward's approval is recorded and does not release it.
            let o = submit(&w, &agent, "agent:mira");
            assert_eq!(o.json()["decision"], "pending", "{tag}: {}", o.stdout);
            assert_eq!(o.json()["class"], "C", "{tag}: {}", o.stdout);
            let r = reasons(&o);
            let why = match route {
                "narrow" => format!("narrows sealed ?thief in {}", cont(b)),
                "fact" => "which mentions a sealed unknown".into(),
                _ => format!("excludes from {} a fact that mentions sealed ?thief", cont(b)),
            };
            assert!(r.contains(&why), "{tag}: {r}");
            let id = pending_id(&o);
            let st = lp(&["review", &w, &id, "--as", "steward:sela", "approve", "--json"]);
            assert!(st.has("owner"), "{tag}: {}{}", st.stdout, st.stderr);
            assert_eq!(state(&w)["head"], 2, "{tag}: a steward's approval does not release it");
            // A steward's own attempt is the same.
            let o = submit(&w, &steward, "steward:sela");
            assert_eq!(o.json()["decision"], "pending", "{tag}: {}", o.stdout);
            assert_eq!(o.json()["class"], "C", "{tag}: {}", o.stdout);
            // The owner's approval releases the agent's.
            let ow = lp(&["review", &w, &id, "--as", "owner", "approve", "--json"]);
            assert_eq!(ow.code, 0, "{tag}: {}{}", ow.stdout, ow.stderr);
            assert_eq!(state(&w)["head"], 3, "{tag}");
            // And the owner's own submission is its own approval.
            let (s2, w2) = world(&format!("inherited_sealed_{tag}_owner"));
            let owner2 = contribution(&s2, &format!("{tag}_owner"), "owner", &text);
            let o = submit(&w2, &owner2, "owner");
            assert_eq!(o.code, 0, "{tag}: {}", o.stdout);
            assert_eq!(o.json()["class"], "C", "{tag}: {}", o.stdout);
        }
    }
}

/// Retracting a fact that mentions the unknown, held in a branch. A branch created by the retracting contribution holds
/// nothing yet, so both branches here are created before; one in the same contribution as the fact.
#[test]
fn retracting_a_fact_that_mentions_the_unknown_in_a_branch_is_settling() {
    for (marking, fact) in [("unknowable", "present(?ghost, feast)."), ("sealed", "culprit(heist, ?thief).")] {
        for (how, setup) in [("same", format!("@continuity b from trunk\n@in b\n{fact}\n")), ("later", format!("@in later\n{fact}\n"))] {
            let tag = format!("{marking}_{how}");
            let (s, w) = world(&format!("inherited_retract_{tag}"));
            let c = contribution(&s, &format!("{tag}_setup"), "owner", &setup);
            let o = submit(&w, &c, "owner");
            assert_eq!(o.code, 0, "{tag}: {}", o.stdout);
            let branch = if how == "same" { "b" } else { "later" };
            let text = format!("@retract {branch}\n{fact}\n");
            for who in ["agent:mira", "steward:sela", "owner"] {
                let c = contribution(&s, &format!("{tag}_{}", who.replace(':', "_")), who, &text);
                let o = lp(&["check", &w, &c, "--as", who, "--json"]);
                if marking == "unknowable" {
                    assert_eq!(o.code, 1, "{tag} by {who}: {}", o.stdout);
                    assert!(problems(&o).contains("?ghost is unknowable"), "{tag}: {}", o.stdout);
                } else {
                    assert_eq!(o.json()["class"], "C", "{tag} by {who}: {}", o.stdout);
                    assert!(reasons(&o).contains("resolves a sealed unknown"), "{tag}: {}", o.stdout);
                }
            }
        }
    }
}

/// Two continuities may declare unknowns of the same name; each keeps its own marking.
#[test]
fn a_marking_is_the_one_in_the_view_that_holds_the_unknown() {
    let (s, w) = world("inherited_same_name");
    let c = contribution(
        &s,
        "two",
        "owner",
        "@in later\nunknown ?k : person in {ann, bob, cy} unknowable.\npresent(?k, feast).\n\n@continuity other from trunk\n@in other\nunknown ?k : person in {ann, bob}.\npresent(?k, heist).\n",
    );
    assert_eq!(submit(&w, &c, "owner").code, 0);
    let settle = contribution(&s, "settle", "agent:mira", "@in later\npresent(ann, feast).\n");
    let o = submit(&w, &settle, "agent:mira");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(problems(&o).contains("?k is unknowable"), "{}", o.stdout);
    // In the other continuity, ?k is unmarked: stating it there is an ordinary fact.
    let plain = contribution(&s, "plain", "agent:mira", "@in other\npresent(ann, heist).\n");
    let o = submit(&w, &plain, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["class"], "A", "{}", o.stdout);
}

/// An expectation in a new branch on an unknowable unknown the same contribution declares in trunk.
#[test]
fn an_expectation_in_a_new_branch_on_the_contributions_own_unknowable_unknown_is_settling() {
    let (s, w) = world("inherited_own_expect");
    let c = contribution(
        &s,
        "own",
        "owner",
        "@in trunk\nentity dance : event.\nunknown ?k : person in {ann, bob} unknowable.\npresent(?k, dance).\n\n@continuity b from trunk\n@in b\nentity ball : event.\n\n@expect b\npresent(ann, dance).\n",
    );
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(problems(&o).contains("unknowable ?k") && problems(&o).contains("would settle it"), "{}", o.stdout);
}
