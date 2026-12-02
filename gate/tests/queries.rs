//! Stage 5: queries (system spec 14), and stage 7: sealed unknowns (spec 5.4).
mod common;
use common::*;

#[test]
fn query_leaves_out_answers_that_hang_on_unknowns_and_shows_facts_as_written() {
    let (_, w) = ondermere("query_flags");
    // The answer holds in every completion with B bound to the unknown itself: shown as written, with a certificate.
    let j = lp(&["query", &w, "born(ysolde_vane, B)", "--json"]).json();
    assert_eq!(j["answers"].as_array().unwrap().len(), 1);
    assert_eq!(j["answers"][0]["bindings"]["B"], "?b_ysolde");
    assert_eq!(j["answers"][0]["assurance"], "proved");
    assert_eq!(j["left_out"]["count"], 0);
    assert_eq!(j["recorded_with_unknowns"][0], "born(ysolde_vane,?b_ysolde)");
    // A sealed candidate is never an answer; the mystery is, as written.
    let j = lp(&["query", &w, "culprit(ev_burning, P)", "--json"]).json();
    let ps: Vec<&str> = j["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["P"].as_str().unwrap()).collect();
    assert_eq!(ps, ["?burner"]);
    // What hangs on an unknown and has no certificate is left out, named by the unknowns.
    // (Left out when it was shown to vary, `not decided` otherwise: either way it is not shown.)
    let j = lp(&["query", &w, "in_office(O, P, 300)", "--json"]).json();
    let n = j["left_out"]["count"].as_u64().unwrap() + j["left_out"]["not_decided"].as_u64().unwrap_or(0);
    assert!(n > 0 && j["left_out"]["hangs_on"].to_string().contains("?d_ysolde"), "{j}");
    let j = lp(&["query", &w, "took(sluicewarden, P, T), T > 370", "--json"]).json();
    let ps: Vec<&str> = j["answers"].as_array().unwrap().iter().map(|a| a["bindings"]["P"].as_str().unwrap()).collect();
    assert_eq!(ps, ["halcyon_vane", "wren_vane"]);
    assert!(j["answers"].as_array().unwrap().iter().all(|a| a["assurance"] == "checked"));
    // A state that persists is shown when it holds under every dating, although the kernel's coarse flag is set.
    let j = lp(&["query", &w, "in_office(O, P, 300)", "--json"]).json();
    assert_eq!(j["answers"].as_array().unwrap().len(), 4);
    // A year no fact mentions is explained.
    let o = lp(&["query", &w, "in_office(O, P, 305)"]);
    assert!(o.has("a state is evaluated only at years some fact mentions") && o.has("are 303 and 309"), "{}", o.stdout);
    // A derived answer that rests on an absence says so, when a justification is asked for (spec 13.3: a read builds one
    // only then).
    let j = lp(&["query", &w, "in_office(archcantor, P, 412)", "--prove", "--json"]).json();
    assert_eq!(j["answers"][0]["bindings"]["P"], "aurel_astel");
    assert_eq!(j["answers"][0]["relies_on_absence"][0], "left_by(archcantor,aurel_astel,412)");
}

#[test]
fn query_prove_returns_kernel_verified_certificates() {
    let (_, w) = ondermere("query_prove");
    let j = lp(&["query", &w, "ancestor(ysolde_vane, wren_vane)", "--prove", "--json"]).json();
    assert_eq!(j["answers"][0]["assurance"], "proved");
    assert!(j["answers"][0]["certificate"].as_str().unwrap().contains("derive violation lp_query_answer()"));
    // An answer that needs an open absence stays checked.
    let j = lp(&["query", &w, "in_office(archcantor, aurel_astel, 412)", "--prove", "--json"]).json();
    assert_eq!(j["answers"][0]["assurance"], "checked");
}

#[test]
fn explain_gives_the_tree_without_witness_values() {
    let (_, w) = ondermere("explain");
    let o = lp(&["explain", &w, "knew(wren_vane, s_deep_chord, 412)"]);
    assert_eq!(o.code, 0);
    assert!(o.has("told(aurel_astel,wren_vane,s_deep_chord,399)    [fact: entry 1 line 913, attributed to owner on "), "{}", o.stdout);
    // Corvin took office when Ysolde died, in [28, 40], and left in 63: he held it in 41 whatever the year, which the
    // 0.9.0 build left out as hanging on ?d_ysolde. The justification shows the year as the unknown, never a value.
    let o = lp(&["explain", &w, "in_office(sluicewarden, corvin_vane, 41)"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.has("holds in trunk") && o.has("took(sluicewarden,corvin_vane,?d_ysolde)"), "{}", o.stdout);
    assert!(!o.has("34"), "the stored witness value must not appear: {}", o.stdout);
    let o = lp(&["explain", &w, "in_office(sluicewarden, corvin_vane, 30)"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!((o.has("left out") || o.has("not decided")) && o.has("?d_ysolde"), "{}", o.stdout);
    let o = lp(&["explain", &w, "active(corin_vell, 301)"]);
    assert!(o.has("left out") && o.has("hangs on ?burner"), "{}", o.stdout);
    let o = lp(&["explain", &w, "knew(sabeth_morrow, s_deep_chord, 301)"]);
    assert_eq!(o.code, 1);
    assert!(o.has("does not hold"));
}

#[test]
fn why_not_names_the_first_failing_literal_of_each_rule() {
    let (_, w) = ondermere("why_not");
    let o = lp(&["why-not", &w, "knew(sabeth_morrow, s_deep_chord, 301)"]);
    assert!(o.has("rule at entry 1 line 149: fails at `learned(sabeth_morrow,s_deep_chord,L)`"), "{}", o.stdout);
    let o = lp(&["why-not", &w, "may_ring(dace_marrow, 270)"]);
    assert!(o.has("rule at entry 1 line 134: fails at `A <= 270` (after `attuned_by(dace_marrow,_,A), moment(270)` held)"), "{}", o.stdout);
    assert!(o.has("rule at entry 1 line 135: fails at `bell_born(dace_marrow)`"), "{}", o.stdout);
    let o = lp(&["why-not", &w, "bell(bell_ninth)"]);
    assert!(o.has("bell_ninth is not an entity"), "{}", o.stdout);
    let o = lp(&["why-not", &w, "rang(aurel_astel, bell_ommer, ev_vigil)"]);
    assert!(o.has("closed rang(_,bell_ommer,_)") && o.has("absence is knowledge"), "{}", o.stdout);
    let o = lp(&["why-not", &w, "parent(tamas_reed, wren_vane)"]);
    assert!(o.has("left out") && o.has("?wren_parent"), "{}", o.stdout);
    let o = lp(&["why-not", &w, "learned(nobody, s_sluice_flaw, 100)"]);
    assert_eq!(o.code, 0);
    assert!(o.has("nobody is not an entity of trunk"), "{}", o.stdout);
}

#[test]
fn prove_prints_a_certificate_or_says_why_not() {
    let (_, w) = ondermere("prove");
    let o = lp(&["prove", &w, "ancestor(ysolde_vane, wren_vane)"]);
    assert_eq!(o.code, 0);
    assert!(o.has("holds in trunk (proved)") && o.has("proof goal: ancestor(ysolde_vane,wren_vane).") && o.has("qed."));
    let o = lp(&["prove", &w, "in_office(sluicewarden, piers_vane, 301)"]);
    assert_eq!(o.code, 1);
    assert!(o.has("absence of left_by(sluicewarden,piers_vane,301), a derived fact"), "{}", o.stdout);
    // Unknowns are allowed in the goal; the certificate holds for every completion.
    let o = lp(&["prove", &w, "active(corvin_vane, ?d_ysolde)"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let o = lp(&["prove", &w, "may_ring(wren_vane, 412)", "--json"]);
    assert_eq!(o.json()["assurance"], "proved");
}

#[test]
fn brief_collects_recorded_and_derived_facts() {
    let (_, w) = ondermere("brief");
    let j = lp(&["brief", &w, "wren_vane", "--json"]).json();
    assert_eq!(j["sort"], "person");
    let rec = j["recorded"].to_string();
    assert!(rec.contains("born(wren_vane,372)") && rec.contains("parent(?wren_parent,wren_vane)"));
    let der = j["derived"].to_string();
    assert!(der.contains("in_office(sluicewarden,wren_vane,T)") && der.contains("knew(wren_vane,s_deep_chord,T)"), "{der}");
    let j = lp(&["brief", &w, "wren_vane", "--at", "412", "--json"]).json();
    let der: Vec<&str> = j["derived"].as_array().unwrap().iter().map(|d| d["fact"].as_str().unwrap()).collect();
    assert!(der.contains(&"in_office(sluicewarden,wren_vane,412)") && der.iter().all(|d| !d.contains(",T)")), "{der:?}");
    let j = lp(&["brief", &w, "sabeth_morrow", "--json"]).json();
    assert_eq!(j["candidate_of"][0]["unknown"], "?burner");
    assert_eq!(j["candidate_of"][0]["sealed"], true);
    let j = lp(&["brief", &w, "bell_ninth", "--json"]).json();
    assert!(j["note"].as_str().unwrap().contains("alleged"));
}

#[test]
fn queries_run_in_any_continuity() {
    let (_, w) = ondermere("query_branch");
    let j = lp(&["query", &w, "died(anselm_crane, D)", "--in", "unburnt", "--json"]).json();
    assert_eq!(j["recorded_with_unknowns"][0], "died(anselm_crane,?d_anselm_unburnt)");
    assert_eq!(j["answers"][0]["bindings"]["D"], "?d_anselm_unburnt");
    let j = lp(&["query", &w, "died(anselm_crane, D)", "--json"]).json();
    assert_eq!(j["answers"][0]["bindings"]["D"], "301");
    assert_eq!(lp(&["query", &w, "died(X, 1)", "--in", "nowhere"]).code, 2);
}

// ---------------------------------------------------------------- sealed unknowns (stage 7)

#[test]
fn eliminating_a_sealed_candidate_narrows_the_mystery_and_needs_a_steward() {
    let (s, w) = tiny("narrow", TINY);
    assert_eq!(state(&w)["feasible"]["trunk"]["?thief"], serde_json::json!(["ann", "bob", "cy"]));
    let c = contribution(&s, "alibi", "agent:mira", "@in trunk\nalibi(ann, theft).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 3, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["narrowing"][0]["unknown"], "?thief");
    assert_eq!(j["narrowing"][0]["after"], serde_json::json!(["bob", "cy"]));
    assert!(j["class_reasons"].to_string().contains("narrows sealed ?thief"));
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:ada", "approve"]).code, 0);
    assert_eq!(state(&w)["feasible"]["trunk"]["?thief"], serde_json::json!(["bob", "cy"]));
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn eliminating_every_sealed_candidate_is_rejected() {
    let (s, w) = tiny("eliminate_all", TINY);
    let c = contribution(&s, "alibis", "owner", "@in trunk\nalibi(ann, theft).\nalibi(bob, theft).\nalibi(cy, theft).\n");
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 1, "{}", o.stdout);
}

#[test]
fn touching_a_sealed_unknown_needs_a_steward_and_resolving_it_needs_the_owner() {
    let (s, w) = tiny("sealed_class", TINY);
    let c = contribution(&s, "present", "agent:mira", "@in trunk\npresent(?thief, theft).\n");
    let j = check(&w, &c).json();
    assert_eq!(j["class"], "B");
    assert!(j["class_reasons"].to_string().contains("mentions sealed ?thief"));
    let r = contribution(&s, "resolve", "agent:mira", "@retract trunk\nculprit(theft, ?thief).\n\n@in trunk\nculprit(theft, bob).\n");
    let j = check(&w, &r).json();
    assert_eq!(j["class"], "C");
    assert!(j["class_reasons"].to_string().contains("resolves a sealed unknown"));
}

#[test]
fn a_rumour_naming_one_candidate_is_open_whatever_the_witness() {
    let (s, w) = tiny("rumour", TINY);
    assert_eq!(state(&w)["witness"]["trunk"]["?thief"], "ann");
    let c = contribution(&s, "rumour", "agent:mira", "@claims rumour in trunk\nculprit(theft, ann).\nculprit(theft, bob).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    for f in o.json()["claims"][0]["facts"].as_array().unwrap() {
        assert_eq!(f["status"], "open", "{f}");
        assert_eq!(f["hangs_on"][0], "?thief");
    }
}
