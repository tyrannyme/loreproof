//! Fixes before the first milestone: certificates from justifications, bounded explain output, a witness search that
//! learns from every violation of a check, attest reporting, the gate's budgets as options, and states written by
//! another gate version.
mod common;
use common::*;

/// A world with a parent chain of `n` steps and the ancestor rules.
fn chain(name: &str, n: usize) -> (std::path::PathBuf, String) {
    let mut g = String::from("@contribution\ntitle: Chain\nauthor: owner\nbase: 0\nsummary: A long line.\n\n@in trunk\nsort person.\npred parent(person, person).\npred ancestor(person, person).\nancestor(A, D) :- parent(A, D).\nancestor(A, D) :- parent(A, X), ancestor(X, D).\n");
    for i in 0..=n {
        g += &format!("entity c{i} : person.\n");
    }
    for i in 0..n {
        g += &format!("parent(c{i}, c{}).\n", i + 1);
    }
    tiny(name, &g)
}

#[test]
fn prove_finds_certificates_for_long_derivations_from_the_justification() {
    let (_, w) = chain("long_chain", 400);
    for goal in ["ancestor(c0, c50)", "ancestor(c0, c400)"] {
        let o = lp(&["prove", &w, goal]);
        assert_eq!(o.code, 0, "{goal}: {}{}", o.stdout, o.stderr);
        assert!(o.has("holds in trunk (proved)") && o.has("qed."), "{}", o.stdout);
    }
}

#[test]
fn explain_is_bounded_by_default_and_the_limit_can_be_lifted() {
    let (_, w) = chain("explain_chain", 400);
    let o = lp(&["explain", &w, "ancestor(c0, c400)"]);
    assert_eq!(o.code, 0);
    assert!(o.has("truncated, ") && o.has("more node(s)"), "{}", o.stdout);
    assert!(o.stdout.len() < 40_000, "{} bytes", o.stdout.len());
    // Depth beyond the indentation cap is written, not indented.
    assert!(o.has("[depth 30]"), "{}", o.stdout);
    let j = lp(&["explain", &w, "ancestor(c0, c400)", "--json"]).json();
    assert_eq!(j["justification"]["nodes"].as_array().unwrap().len(), 200);
    assert!(j["justification"]["truncated"].as_u64().unwrap() > 0);
    let all = lp(&["explain", &w, "ancestor(c0, c400)", "--limit", "0", "--json"]).json();
    let nodes = all["justification"]["nodes"].as_array().unwrap();
    assert!(all["justification"]["truncated"].is_null());
    assert_eq!(nodes.len(), 2 * 400);
    // Flat: every node names its children by id, so the size is linear in the derivation.
    assert_eq!(nodes[0]["body"], serde_json::json!([1, 2]));
}

#[test]
fn the_witness_search_repairs_every_violation_a_check_reports_and_its_budget_is_an_option() {
    let n = 70;
    let mut g = String::from("@contribution\ntitle: Many\nauthor: owner\nbase: 0\nsummary: Many dates.\n\n@in trunk\nsort thing.\npred at(thing, time).\n%! {X} is too early.\nconstraint early(X) :- at(X, T), T < 50.\n");
    for i in 0..n {
        g += &format!("entity t{i} : thing.\nunknown ?t{i} : time in [0, 100].\nat(t{i}, ?t{i}).\n");
    }
    g += "\n@witness trunk\n";
    for i in 0..n {
        g += &format!("?t{i} = 0.\n");
    }
    let s = scratch("many_repairs");
    std::fs::write(s.join("g.lore"), &g).unwrap();
    let gp = s.join("g.lore");
    let w = s.join("w1");
    let o = lp(&["init", w.to_str().unwrap(), gp.to_str().unwrap()]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let wit = &state(w.to_str().unwrap())["witness"]["trunk"];
    for i in 0..n {
        assert!(wit[format!("?t{i}")].as_str().unwrap().parse::<i64>().unwrap() >= 50);
    }
    // With a budget of one kernel check the same search stops before it can confirm a witness.
    let body = g.split_once("@in trunk\n").unwrap().1;
    let w2 = s.join("w2");
    let empty = format!("{}@in trunk\nsort unused_sort.\n", g.split_once("@in trunk\n").unwrap().0);
    std::fs::write(s.join("empty.lore"), empty).unwrap();
    assert_eq!(lp(&["init", w2.to_str().unwrap(), s.join("empty.lore").to_str().unwrap()]).code, 0);
    let o = lp(&["check", w2.to_str().unwrap(), &contribution(&s, "same", "owner", &format!("@in trunk\n{body}")), "--search-budget", "1"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("no witness found within 1 kernel checks"), "{}", o.stdout);
}

#[test]
fn attest_says_where_each_extracted_fact_comes_from() {
    let (s, w) = ondermere("attest_sources");
    let dir = s.join("c");
    std::fs::create_dir_all(dir.join("artifacts")).unwrap();
    std::fs::write(dir.join("artifacts/story.md"), "Mira at the Vigil.\n").unwrap();
    let c = contribution(&dir, "mira", "agent:mira", "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\nattended(mira_quell, ev_vigil).\n\n@artifact story.md stance narration\n");
    assert_eq!(submit(&w, &c, "agent:mira").code, 0);
    let facts = s.join("facts.lore");
    std::fs::write(&facts, "attended(mira_quell, ev_vigil).\ndied(anselm_crane, 301).\nknew(wren_vane, s_deep_chord, 412).\nattended(anselm_crane, ev_masque).\nattended(nobody_at_all, ev_vigil).\n").unwrap();
    let o = lp(&["attest", &w, "2", "--artifact", "story.md", "--claims", facts.to_str().unwrap(), "--as", "reviewer:ines", "--json"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    let r = o.json()["results"].as_array().unwrap().clone();
    let get = |f: &str| r.iter().find(|x| x["fact"] == f).unwrap_or_else(|| panic!("{f}: {r:?}")).clone();
    let a = get("attended(mira_quell,ev_vigil).");
    assert_eq!((a["result"].as_str(), a["asserted_by_contribution"].as_bool()), (Some("covered"), Some(true)));
    let d = get("died(anselm_crane,301).");
    assert_eq!(d["in_canon_before"], serde_json::json!([1]));
    assert_eq!(d["result"], "covered");
    // A derived fact that canon holds is covered as derivable, with its assurance word.
    let k = get("knew(wren_vane,s_deep_chord,412).");
    assert_eq!(k["result"], "covered", "{k}");
    assert!(matches!(k["derivable"].as_str(), Some("proved" | "checked")), "{k}");
    assert_eq!(get("attended(anselm_crane,ev_masque).")["result"], "conflicting");
    let none = get("attended(nobody_at_all,ev_vigil).");
    assert_eq!((none["result"].as_str(), none["basis"][0].as_str()), (Some("uncovered"), Some("none of these")));
}

#[test]
fn a_change_to_a_world_whose_state_another_gate_version_wrote_rebuilds_it_first() {
    let (s, w) = ondermere("other_version");
    let c = contribution(&s, "mira", "agent:mira", "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\n");
    assert_eq!(submit(&w, &c, "agent:mira").code, 0);
    // Pretend an earlier gate wrote the state and the log so far, with a different cached status.
    let sp = std::path::Path::new(&w).join("state.json");
    let mut st = state(&w);
    st["gate"] = "loreproof 0.0.1".into();
    st["entries"][1]["status"] = "stale".into();
    std::fs::write(&sp, serde_json::to_string_pretty(&st).unwrap()).unwrap();
    for n in [1, 2] {
        let vp = std::path::Path::new(&w).join(format!("log/{n:06}/verdict.json"));
        let mut v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&vp).unwrap()).unwrap();
        v["gate"] = "loreproof 0.0.1".into();
        std::fs::write(&vp, serde_json::to_string_pretty(&v).unwrap()).unwrap();
    }
    // The gate version is part of the decision record (spec 2): an earlier gate's log is sealed with it.
    reseal(&w);
    let d = contribution(&s, "nell", "agent:nell", "@in trunk\nentity nell_quell : person.\nborn(nell_quell, 381).\n");
    let o = check(&w, &d);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.json()["notes"].to_string().contains("rebuilt from the log"), "{}", o.stdout);
    let o = submit(&w, &d, "agent:nell");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.json()["notes"].to_string().contains("rebuilt from the log"), "{}", o.stdout);
    assert_eq!(status_of(&w, 2), "active");
    let r = lp(&["replay", &w]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    assert!(r.has("state.json reproduced byte for byte"), "{}", r.stdout);
}

#[test]
fn the_work_budget_and_the_lock_wait_are_options() {
    let (s, w) = ondermere("options");
    let c = contribution(&s, "mira", "agent:mira", "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\n");
    let o = lp(&["check", &w, &c, "--max-work", "1000", "--json"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.json()["problems"].to_string().contains("too expensive to check"), "{}", o.stdout);
    assert_eq!(lp(&["check", &w, &c, "--max-work", "lots"]).code, 2);
    assert_eq!(lp(&["submit", &w, &c, "--as", "agent:mira", "--lock-wait", "5"]).code, 0);
}
