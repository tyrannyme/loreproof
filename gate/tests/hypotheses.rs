//! Hypothesis views (system spec 6.4): supposing claim sets true, `accounts` and `suppose`.
mod common;
use common::*;
use std::collections::BTreeMap;
use std::path::Path;

/// A world of conflicting accounts of where people were.
const PLACES: &str = "@contribution
title: Where they were
author: owner
base: 0
summary: Accounts of a market day.

@in trunk
sort person.
sort place.
pred at(person, place, time).
pred died(person, time).
pred seen_by(person, person).
pred busy(place, time).
busy(L, T) :- at(P, L, T).
%! {P} is at {A} and {B} in {T}.
constraint two_places(P, A, B, T) :- at(P, A, T), at(P, B, T), A != B.
%! {P} is somewhere in {T} after dying in {D}.
constraint dead_at(P, T, D) :- at(P, L, T), died(P, D), D < T.
%! Three people at the mill in {T}.
constraint crowd(T) :- at(X, mill, T), at(Y, mill, T), at(Z, mill, T), X < Y, Y < Z.
entity ines : person.
entity oswin : person.
entity pa : person.
entity pb : person.
entity pc : person.
entity harbor : place.
entity mill : place.
entity quay : place.
unknown ?d : time in [30, 70].
died(oswin, ?d).

@claims a_harbor in trunk
at(ines, harbor, 50).

@claims b_mill in trunk
at(ines, mill, 50).

@claims c_oswin in trunk
at(oswin, mill, 50).

@claims d_not in trunk
not at(oswin, mill, 50).

@claims e_pa in trunk
at(pa, mill, 60).

@claims f_pb in trunk
at(pb, mill, 60).

@claims g_pc in trunk
at(pc, mill, 60).
";

fn names(v: &serde_json::Value) -> Vec<String> {
    v.as_array().unwrap().iter().map(|x| x.as_str().unwrap().to_string()).collect()
}

#[test]
fn accounts_reports_singles_clashing_pairs_and_exact_families() {
    let (_, w) = tiny("hyp_families", PLACES);
    let o = lp(&["accounts", &w, "--json"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    let j = o.json();
    assert!(j["singles"].as_array().unwrap().iter().all(|t| t["status"] == "tenable"), "{}", o.stdout);
    let pairs: Vec<Vec<String>> = j["pairs"].as_array().unwrap().iter().map(|p| names(&p["claim_sets"])).collect();
    assert_eq!(pairs, [vec!["a_harbor", "b_mill"], vec!["c_oswin", "d_not"]], "{}", o.stdout);
    // The clashing lines, one from each claim set, and the assurance said to be under the hypothesis.
    let ab = &j["pairs"][0];
    assert_eq!(ab["assurance"], "proved under the hypothesis", "{}", o.stdout);
    let lines: Vec<String> = ab["lines"].as_array().unwrap().iter().map(|l| l["claim_set"].as_str().unwrap().to_string()).collect();
    assert_eq!(lines, ["a_harbor", "b_mill"]);
    // Only the lines of the contradictions reported: not those of a contradiction a witness search removes.
    let texts: Vec<&str> = j["pairs"][1]["lines"].as_array().unwrap().iter().map(|l| l["text"].as_str().unwrap()).collect();
    assert_eq!(texts, ["at(oswin,mill,50)", "not at(oswin,mill,50)"], "{}", o.stdout);
    // The requirement of a `not` line is what c_oswin violates.
    assert!(j["pairs"][1]["contradictions"][0].as_str().unwrap().contains("`not at(oswin,mill,50)`"), "{}", o.stdout);
    // Families per dispute (spec 6.4): a and b clash, c and d clash, and e, f and g are pairwise compatible but not
    // all three, a clash of three. Each dispute's families are listed on their own, never multiplied across disputes.
    let ds = j["disputes"].as_array().unwrap();
    let got: Vec<(Vec<String>, Vec<Vec<String>>)> =
        ds.iter().map(|d| (names(&d["claim_sets"]), d["families"].as_array().unwrap().iter().map(names).collect())).collect();
    let v = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<String>>();
    assert_eq!(
        got,
        [
            (v(&["a_harbor", "b_mill"]), vec![v(&["a_harbor"]), v(&["b_mill"])]),
            (v(&["c_oswin", "d_not"]), vec![v(&["c_oswin"]), v(&["d_not"])]),
            (v(&["e_pa", "f_pb", "g_pc"]), vec![v(&["e_pa", "f_pb"]), v(&["e_pa", "g_pc"]), v(&["f_pb", "g_pc"])]),
        ],
        "{}",
        o.stdout
    );
    assert!(ds.iter().all(|d| d["exact"] == true) && j["compatible_with_all"] == serde_json::json!([]), "{}", o.stdout);
    let t = lp(&["accounts", &w]);
    assert!(t.has("families computed exactly (every dispute has at most 16 claim sets)"), "{}", t.stdout);
    assert!(t.has("a_harbor + b_mill: untenable (proved under the hypothesis)"), "{}", t.stdout);
}

#[test]
fn a_hypothesis_never_enters_canon_and_the_commands_change_nothing_on_disk() {
    let (s, w) = tiny("hyp_canon", PLACES);
    let before = snapshot(Path::new(&w));
    for args in [
        vec!["accounts", &w],
        vec!["accounts", &w, "--json"],
        vec!["suppose", &w, "a_harbor", "b_mill"],
        vec!["suppose", &w, "a_harbor", "--query", "at(P, L, T)"],
        vec!["suppose", &w, "e_pa", "f_pb", "--query", "busy(L, T)", "--prove", "--json"],
    ] {
        assert_eq!(lp(&args).code, 0);
    }
    assert_eq!(snapshot(Path::new(&w)), before, "a read command changed the world on disk");
    let r = lp(&["replay", &w]);
    assert!(r.code == 0 && r.has("state.json reproduced byte for byte"), "{}", r.stdout);
    // No accepted contribution observes a hypothesis: what a_harbor says is still not in canon.
    let exp = contribution(&s, "exp", "agent:mira", "@expect trunk\nnot at(ines, harbor, 50).\n");
    let o = submit(&w, &exp, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let exp2 = contribution(&s, "exp2", "agent:mira", "@expect trunk\nat(ines, harbor, 50).\n");
    assert_eq!(submit(&w, &exp2, "agent:mira").code, 1);
    let q = lp(&["query", &w, "at(P, L, T)"]);
    assert!(q.has("0 answer(s)"), "{}", q.stdout);
}

/// Every file under a directory with its contents.
fn snapshot(d: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut todo = vec![d.to_path_buf()];
    while let Some(p) = todo.pop() {
        for e in std::fs::read_dir(&p).unwrap() {
            let e = e.unwrap().path();
            if e.is_dir() {
                todo.push(e);
            } else if e.file_name().is_some_and(|n| n != ".lock") {
                out.insert(e.display().to_string(), std::fs::read(&e).unwrap());
            }
        }
    }
    out
}

#[test]
fn suppose_marks_every_line_as_holding_under_the_hypothesis() {
    let (_, w) = tiny("hyp_suppose", PLACES);
    let o = lp(&["suppose", &w, "e_pa", "f_pb", "--query", "at(P, mill, T)", "--prove"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    for l in o.stdout.lines() {
        assert!(l.starts_with("under the hypothesis e_pa, f_pb: "), "{l}");
        // No assurance word that could be read as a statement about canon.
        assert!(!l.contains("[proved") && !l.contains("[checked"), "{l}");
    }
    assert!(
        o.has("P = pa, T = 60    [holds under the hypothesis: a certificate accepted by the kernel against the hypothesis view]"),
        "{}",
        o.stdout
    );
    let j = lp(&["suppose", &w, "e_pa", "f_pb", "--query", "at(P, mill, T)", "--json"]).json();
    assert_eq!(names(&j["supposed"]), ["e_pa", "f_pb"]);
    assert!(j["answers"].as_array().unwrap().iter().all(|a| a["holds"] == "under the hypothesis" && a.get("assurance").is_none()));
    // An untenable hypothesis answers nothing.
    let o = lp(&["suppose", &w, "e_pa", "f_pb", "g_pc", "--query", "at(P, mill, T)"]);
    assert!(o.has("untenable (proved under the hypothesis)") && o.has("no answers"), "{}", o.stdout);
    // A claim set that does not exist.
    assert_eq!(lp(&["suppose", &w, "nobody"]).code, 2);
}

/// Accounts with `or`, `if`, derived-predicate and identity lines.
const LINES: &str = "@contribution
title: Lines
author: owner
base: 0
summary: Each kind of claim line under a hypothesis.

@in trunk
sort person.
sort place.
pred at(person, place, time).
pred died(person, time).
pred busy(place, time).
busy(L, T) :- at(P, L, T).
%! {P} is at {A} and {B} in {T}.
constraint two_places(P, A, B, T) :- at(P, A, T), at(P, B, T), A != B.
%! {P} is somewhere in {T} after dying in {D}.
constraint dead_at(P, T, D) :- at(P, L, T), died(P, D), D < T.
entity ines : person.
entity oswin : person.
entity harbor : place.
entity mill : place.
entity quay : place.
at(ines, harbor, 50).
died(oswin, 40).

@claims either in trunk
at(ines, mill, 50) or at(ines, harbor, 50).

@claims neither in trunk
at(ines, mill, 50) or at(ines, quay, 50).

@claims cond in trunk
at(oswin, quay, 60) if at(ines, harbor, 50).

@claims cond_vacuous in trunk
at(oswin, quay, 60) if at(ines, mill, 50).

@claims derived in trunk
busy(quay, 50).

@claims stranger in trunk
at(a_stranger, quay, 50).

@claims same_one in trunk
entity the_drowned : person.
same oswin = the_drowned.
at(the_drowned, harbor, 45).
";

#[test]
fn or_if_derived_and_identity_lines_under_a_hypothesis() {
    let (_, w) = tiny("hyp_lines", LINES);
    let j = lp(&["accounts", &w, "--json"]).json();
    let st: BTreeMap<String, (String, String)> = j["singles"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["claim_sets"][0].as_str().unwrap().to_string(),
                (t["status"].as_str().unwrap().to_string(), t["assurance"].as_str().unwrap_or("").to_string()),
            )
        })
        .collect();
    // One case of `either` fits canon; neither case of `neither` does.
    assert_eq!(st["either"].0, "tenable", "{j}");
    assert_eq!(st["neither"], ("untenable".to_string(), "proved under the hypothesis".to_string()), "{j}");
    // A conditional whose condition holds needs its conclusion, which canon contradicts; one whose condition fails
    // holds vacuously.
    assert_eq!(st["cond"].0, "untenable", "{j}");
    assert_eq!(st["cond_vacuous"].0, "tenable", "{j}");
    // A name canon does not have and the claim set does not declare is alleged under the hypothesis too.
    assert_eq!(st["stranger"].0, "tenable", "{j}");
    // A derived line nothing derives is unsupported (missing), not a contradiction.
    assert_eq!(st["derived"].0, "tenable", "{j}");
    let d = j["singles"].as_array().unwrap().iter().find(|t| t["claim_sets"][0] == "derived").unwrap();
    assert!(d["unsupported"][0].as_str().unwrap().contains("busy(quay,50)"), "{d}");
    // The identity line takes effect: the drowned man is oswin, who died in 40, so being at the harbor in 45 clashes.
    assert_eq!(st["same_one"].0, "untenable", "{j}");
    let s = j["singles"].as_array().unwrap().iter().find(|t| t["claim_sets"][0] == "same_one").unwrap();
    let lines: Vec<&str> = s["lines"].as_array().unwrap().iter().map(|l| l["text"].as_str().unwrap()).collect();
    assert!(lines.contains(&"same oswin = the_drowned") && lines.contains(&"at(the_drowned,harbor,45)"), "{s}");
    // Without the identity line the same claim would be tenable: its status alone is `identity`, not a verdict.
    let c = lp(&["status", &w, "--json"]);
    assert_eq!(c.code, 0);
    let st = state(&w);
    let rep = st["claims"].as_array().unwrap().iter().find(|r| r["claim_set"] == "same_one").unwrap();
    assert_eq!(rep["facts"][0]["status"], "identity", "{rep}");
    // Identity lines make families non-monotone: every subset of a dispute is tried.
    assert!(j["disputes"].as_array().unwrap().iter().all(|d| d["exact"] == true), "{j}");
}

/// A claim set none of whose lines canon refutes, but which cannot be true as a whole.
const MISTAKEN: &str = "@contribution
title: Mistaken as a whole
author: owner
base: 0
summary: Two lines each fine alone.

@in trunk
sort person.
sort place.
pred at(person, place, time).
%! {P} is at {A} and {B} in {T}.
constraint two_places(P, A, B, T) :- at(P, A, T), at(P, B, T), A != B.
entity ines : person.
entity harbor : place.
entity mill : place.
";

#[test]
fn mistaken_standing_is_supported_by_a_claim_set_untenable_with_a_certificate() {
    let (s, w) = tiny("hyp_mistaken", MISTAKEN);
    let bad = contribution(&s, "bad", "agent:mira", "@claims tale in trunk standing mistaken\nat(ines, harbor, 5).\nat(ines, mill, 5).\n");
    let o = lp(&["submit", &w, &bad, "--as", "agent:mira"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.has("untenable as a whole (proved under the hypothesis)"), "{}", o.stdout);
    let good = contribution(&s, "good", "agent:mira", "@claims fine in trunk standing mistaken\nat(ines, harbor, 7).\n");
    let o = lp(&["submit", &w, &good, "--as", "agent:mira"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("declared mistaken in trunk, but its computed statuses do not support that"), "{}", o.stdout);
    let r = lp(&["replay", &w]);
    assert!(r.code == 0 && r.has("state.json reproduced byte for byte"), "{}", r.stdout);
}

/// Choices: tenable means under every reachable combination.
const CHOSEN: &str = "@contribution
title: Chosen
author: owner
base: 0
summary: A visit whose hour the reader chooses.

@in trunk
sort person.
sort place.
pred at(person, place, time).
pred visits(person).
%! {P} is at {A} and {B} in {T}.
constraint two_places(P, A, B, T) :- at(P, A, T), at(P, B, T), A != B.
entity ines : person.
entity harbor : place.
entity mill : place.
choice ?h : time in [1, 2].
at(ines, harbor, ?h).

@claims at_one in trunk
at(ines, mill, 1).

@claims at_three in trunk
at(ines, mill, 3).
";

#[test]
fn with_choices_tenable_means_under_every_reachable_combination() {
    let (s, w) = tiny("hyp_choices", CHOSEN);
    let j = lp(&["accounts", &w, "--json"]).json();
    let one = &j["singles"][0];
    assert_eq!(one["status"], "untenable", "{one}");
    assert!(one["assurance"].as_str().unwrap().starts_with("proved under the hypothesis"), "{one}");
    assert!(one["contradictions"][0].as_str().unwrap().contains("under ?h=1"), "{one}");
    assert_eq!(j["singles"][1]["status"], "tenable");
    // Ruling ?h = 1 out makes at_one tenable.
    let u = contribution(&s, "u", "owner", "@in trunk\nunreachable no_one() :- at(ines, harbor, 1).\n");
    assert_eq!(lp(&["submit", &w, &u, "--as", "owner"]).code, 0);
    let j = lp(&["accounts", &w, "--json"]).json();
    assert_eq!(j["singles"][0]["status"], "tenable", "{j}");
}

#[test]
fn accounts_and_suppose_are_the_same_whichever_witness_is_stored() {
    let mut outs: Vec<String> = vec![];
    for (k, d) in ["31", "45", "70"].iter().enumerate() {
        let (_, w) = tiny(&format!("hyp_witness_{k}"), &format!("{PLACES}\n@witness trunk\n?d = {d}.\n"));
        assert_eq!(state(&w)["witness"]["trunk"]["?d"], *d, "the stored witness differs");
        let mut all = String::new();
        for args in [
            vec!["accounts", &w],
            vec!["accounts", &w, "--json"],
            vec!["suppose", &w, "c_oswin"],
            vec!["suppose", &w, "c_oswin", "d_not", "--json"],
            vec!["suppose", &w, "a_harbor", "--query", "at(P, L, T)"],
            vec!["suppose", &w, "c_oswin", "--query", "busy(L, T)", "--prove", "--json"],
        ] {
            let o = lp(&args);
            all += &format!("{}{}", o.stdout.replace(&w, "W"), o.stderr.replace(&w, "W"));
        }
        assert!(!all.contains("\"witness\""));
        outs.push(all);
    }
    assert_eq!(outs[0], outs[1]);
    assert_eq!(outs[1], outs[2]);
}

#[test]
fn a_dispute_of_more_than_sixteen_claim_sets_reports_singles_and_pairs_only() {
    // Seventeen claim sets that put Ines somewhere in 100, each somewhere else: one dispute of seventeen.
    let mut g = String::from(MISTAKEN);
    for i in 0..17 {
        g += &format!("\n@claims s{i:02} in trunk\nentity place{i:02} : place.\nat(ines, place{i:02}, 100).\n");
    }
    // Seventeen more that clash with nothing are no dispute at all.
    for i in 0..17 {
        g += &format!("\n@claims t{i:02} in trunk\nat(ines, harbor, {}).\n", 200 + i);
    }
    let (_, w) = tiny("hyp_seventeen", &g);
    let j = lp(&["accounts", &w, "--json"]).json();
    assert_eq!(j["singles"].as_array().unwrap().len(), 34);
    let ds = j["disputes"].as_array().unwrap();
    assert_eq!(ds.len(), 1, "{j}");
    assert!(ds[0].get("families").is_none() && ds[0]["exact"] == false, "{j}");
    assert_eq!(j["compatible_with_all"].as_array().unwrap().len(), 17, "{j}");
    assert!(j["notes"].as_array().unwrap().iter().any(|n| n.as_str().unwrap().contains("at most 16 claim sets")), "{j}");
}
