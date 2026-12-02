//! Stages 1 and 2: the store, replay, and the verification pipeline with its diagnostics (system spec 2 to 5, 13.5).
mod common;
use common::*;

#[test]
fn genesis_inits_with_both_continuities_and_replays() {
    let (_, w) = ondermere("genesis_replays");
    let st = state(&w);
    assert_eq!(st["head"], 1);
    let conts: Vec<&str> = st["continuities"].as_array().unwrap().iter().map(|c| c["name"].as_str().unwrap()).collect();
    assert_eq!(conts, ["trunk", "unburnt"]);
    assert!(st["witness"]["unburnt"]["?d_anselm_unburnt"].is_string());
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.has("state.json reproduced byte for byte"));
    let s = lp(&["status", &w]);
    assert!(s.has("unburnt (from trunk)") && s.has("1 active"));
}

#[test]
fn same_log_gives_same_bytes() {
    let a = scratch("same_bytes");
    let g = root().join("worlds/ondermere/genesis.lore");
    for w in ["w1", "w2"] {
        assert_eq!(lp(&["init", a.join(w).to_str().unwrap(), g.to_str().unwrap()]).code, 0);
    }
    for f in ["state.json", "log/000001/verdict.json"] {
        assert_eq!(std::fs::read(a.join("w1").join(f)).unwrap(), std::fs::read(a.join("w2").join(f)).unwrap(), "{f}");
    }
    let c = contribution(
        &a,
        "mira",
        "agent:mira",
        "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\nattended(mira_quell, ev_vigil).\n",
    );
    for w in ["w1", "w2"] {
        assert_eq!(submit(a.join(w).to_str().unwrap(), &c, "agent:mira").code, 0);
    }
    for f in ["state.json", "log/000002/verdict.json"] {
        assert_eq!(std::fs::read(a.join("w1").join(f)).unwrap(), std::fs::read(a.join("w2").join(f)).unwrap(), "{f}");
    }
}

#[test]
fn replay_detects_a_tampered_log() {
    let (_, w) = ondermere("replay_tamper");
    let p = std::path::Path::new(&w).join("log/000001/contribution.lore");
    let mut b = std::fs::read(&p).unwrap();
    b.extend_from_slice(b"\n% tampered\n");
    std::fs::write(&p, b).unwrap();
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 1);
    assert!(o.has("SHA-256 does not match"), "{}", o.stdout);
}

#[test]
fn replay_detects_a_forged_witness() {
    let (_, w) = ondermere("replay_witness");
    let p = std::path::Path::new(&w).join("log/000001/verdict.json");
    let v = std::fs::read_to_string(&p).unwrap().replace("\"?t_warned\": \"113\"", "\"?t_warned\": \"120\"");
    std::fs::write(&p, v).unwrap();
    // The witness is part of the decision record, which the chain covers (spec 2)...
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("hash chain is broken"), "{}{}", o.stdout, o.stderr);
    // ... and with the chain recomputed, the kernel's check under the forged witness fails.
    reseal(&w);
    let o = lp(&["replay", &w]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.has("leaves world violations") || o.has("does not re-establish"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn a_valid_class_a_contribution_is_accepted_with_proved_expectations() {
    let (s, w) = ondermere("class_a");
    let c = contribution(
        &s,
        "mira",
        "agent:mira",
        "@in trunk\nentity mira_quell : person.\nborn(mira_quell, 380).\nattended(mira_quell, ev_vigil).\n\n@expect trunk\nattended(mira_quell, ev_vigil).\nknew(wren_vane, s_deep_chord, 412).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["decision"], "accepted");
    assert_eq!(j["class"], "A");
    assert_eq!(j["expectations"][0]["assurance"], "proved");
    assert_eq!(j["expectations"][1]["assurance"], "proved");
    assert_eq!(state(&w)["head"], 2);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_contradiction_is_reported_with_its_justification_split_and_certificate() {
    let (s, w) = ondermere("contradiction");
    let c = contribution(&s, "anselm", "agent:mira", "@in trunk\nattended(anselm_crane, ev_masque).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1);
    let v = &o.json()["violations"][0];
    assert_eq!(v["constraint"], "dead_actor");
    assert_eq!(v["violation"], "dead_actor(anselm_crane,371)");
    assert_eq!(v["message"], "anselm_crane is recorded doing something in year 371, after they died.");
    assert_eq!(v["kind"], "contradiction");
    assert_eq!(v["assurance"], "proved");
    assert_eq!(v["witness_dependent"], false);
    assert_eq!(v["yours"][0]["fact"], "attended(anselm_crane,ev_masque)");
    assert_eq!(v["yours"][0]["stated"][0], "this contribution, line 8");
    let canon: Vec<&str> = v["canon"].as_array().unwrap().iter().map(|f| f["fact"].as_str().unwrap()).collect();
    assert!(canon.contains(&"died(anselm_crane,301)"));
    assert!(v["certificate"].as_str().unwrap().contains("derive violation dead_actor(anselm_crane,371)"));
    assert_eq!(v["justification"]["nodes"][0]["kind"], "constraint");
    // Nothing was stored.
    assert_eq!(state(&w)["head"], 1);
    // The text form carries the same content.
    let t = lp(&["check", &w, &c]);
    assert!(t.has("kind: contradiction   assurance: proved") && t.has("your facts:") && t.has("canon facts:"));
}

#[test]
fn a_violation_resting_on_an_open_absence_is_missing() {
    let (s, w) = ondermere("missing");
    let c =
        contribution(&s, "ilse", "agent:mira", "@in trunk\ntook(harbor_reeve, ilse_crane, 310).\nleft(harbor_reeve, ilse_crane, 318).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1);
    let v = &o.json()["violations"][0];
    assert_eq!(v["constraint"], "unsworn_officer");
    assert_eq!(v["kind"], "missing");
    assert_eq!(v["assurance"], "checked");
    assert_eq!(v["open_absences"][0], "member_at(ilse_crane,salt_compact,310)");
}

#[test]
fn a_numeric_bound_is_given_for_the_contributions_own_value() {
    let (s, w) = ondermere("bound");
    let c = contribution(
        &s,
        "fair",
        "agent:mira",
        "@in trunk\nentity ev_fair : event.\nhappened(ev_fair, saltgate, 115).\nattended(bram_astel, ev_fair).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.code, 1);
    let b = o.json()["violations"][0]["bounds"][0].as_str().unwrap().to_string();
    assert!(b.contains("the value 115") && b.contains("would need to be <= 110"), "{b}");
}

#[test]
fn the_witness_search_moves_an_imprecise_date_and_never_shows_it_as_fact() {
    let (s, w) = ondermere("search");
    let c = contribution(
        &s,
        "weir",
        "agent:mira",
        "@in trunk\nentity ev_weir : event.\nhappened(ev_weir, the_sluice, 39).\nattended(ysolde_vane, ev_weir).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let d: i64 = state(&w)["witness"]["trunk"]["?d_ysolde"].as_str().unwrap().parse().unwrap();
    assert!((39..=40).contains(&d));
    // Outputs show the unknown, never its stored value.
    let q = lp(&["query", &w, "died(ysolde_vane, D)", "--json"]).json();
    assert_eq!(q["recorded_with_unknowns"][0], "died(ysolde_vane,?d_ysolde)");
    assert!(!q.to_string().contains(&format!("\"{d}\"")), "{q}");
    let b = lp(&["brief", &w, "ysolde_vane"]);
    assert!(b.has("died(ysolde_vane,?d_ysolde)") && !b.has(&format!("died(ysolde_vane,{d})")), "{}", b.stdout);
}

#[test]
fn an_exhausted_witness_search_is_checked_unresolved_not_a_contradiction() {
    let (s, w) = tiny("unresolved", TINY);
    let c = contribution(
        &s,
        "colours",
        "agent:mira",
        "@in trunk\nunknown ?a : person in {ann, bob}.\nunknown ?b : person in {ann, bob}.\nunknown ?c : person in {ann, bob}.\ncolour(?a, ?b).\ncolour(?b, ?c).\ncolour(?a, ?c).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1, "{}", o.stdout);
    let j = o.json();
    let v = &j["violations"][0];
    assert_eq!(v["unresolved"], true);
    assert_eq!(v["assurance"], "checked");
    assert_eq!(v["witness_dependent"], true);
    assert!(j["notes"].as_array().unwrap().iter().any(|n| n.as_str().unwrap().contains("not a proof of inconsistency")));
}

#[test]
fn a_negative_cycle_of_before_facts_is_a_proved_contradiction() {
    let (s, w) = ondermere("cycle");
    let c = contribution(
        &s,
        "cycle",
        "agent:mira",
        "@in trunk\nunknown ?p : time in [0, 10].\nunknown ?q : time in [0, 10].\nbefore(?p, ?q, 5).\nbefore(?q, ?p, 5).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1);
    let j = o.json();
    let notes = j["notes"].to_string();
    assert!(notes.contains("negative cycle") && notes.contains("before(?p,?q,5)"), "{notes}");
    let v = j["violations"].as_array().unwrap().iter().find(|v| v["constraint"] == "before_violated").expect("before_violated reported");
    assert_eq!(v["assurance"], "proved", "{v}");
}

#[test]
fn witness_proposals_are_only_for_the_contributions_own_unknowns() {
    let (s, w) = ondermere("proposals");
    let ok = contribution(&s, "ok", "agent:mira", "@in trunk\nunknown ?t_feast : time in [300, 320].\n\n@witness trunk\n?t_feast = 310.\n");
    assert_eq!(submit(&w, &ok, "agent:mira").code, 0);
    assert_eq!(state(&w)["witness"]["trunk"]["?t_feast"], "310");
    let bad = contribution(&s, "bad", "agent:mira", "@in trunk\nentity x_y : person.\n\n@witness trunk\n?t_flood = 120.\n");
    let o = submit(&w, &bad, "agent:mira");
    assert_eq!(o.code, 1);
    assert!(o.has("does not declare"));
}

/// Two contributions written against the same base, each valid alone and contradictory together.
#[test]
fn the_second_of_two_contributions_is_verified_against_the_head_in_both_orders() {
    for (name, first, second) in [("order_pq", 0, 1), ("order_qp", 1, 0)] {
        let (s, w) = ondermere(name);
        let files = [
            contribution(&s, "exile", "agent:p", "@in trunk\nexiled(gil_reed, isle_orm, 280).\n"),
            contribution(&s, "trial", "agent:q", "@in trunk\nattended(gil_reed, ev_trial_of_dace).\n"),
        ];
        let who = ["agent:p", "agent:q"];
        assert_eq!(check(&w, &files[0]).code, 0);
        assert_eq!(check(&w, &files[1]).code, 0);
        assert_eq!(submit(&w, &files[first], who[first]).code, 0);
        let o = submit(&w, &files[second], who[second]);
        assert_eq!(o.code, 1, "{name}: {}", o.stdout);
        assert_eq!(o.json()["violations"][0]["constraint"], "exile_breach");
        assert_eq!(o.json()["head"], 2);
    }
}

#[test]
fn exit_statuses_for_usage_and_malformed_input() {
    let (s, w) = ondermere("exits");
    assert_eq!(lp(&["frobnicate"]).code, 2);
    assert_eq!(lp(&["submit", &w]).code, 2);
    let c = contribution(&s, "ok", "agent:mira", "@in trunk\nentity x_y : person.\n");
    assert_eq!(lp(&["submit", &w, &c]).code, 2, "submit needs --as");
    assert_eq!(lp(&["submit", &w, &c, "--as", "agent:other"]).code, 2, "author must match");
    assert_eq!(lp(&["submit", &w, &c, "--as", "king"]).code, 2, "not an identity");
    let bad = s.join("bad.lore");
    std::fs::write(&bad, "@contribution\ntitle: t\nauthor: agent:mira\nbase: 1\n@in trunk\nborn(x\n").unwrap();
    assert_eq!(lp(&["submit", &w, bad.to_str().unwrap(), "--as", "agent:mira"]).code, 2);
    std::fs::write(&bad, "@contribution\ntitle: t\nauthor: agent:mira\nbase: 1\nclass: A\n").unwrap();
    assert_eq!(lp(&["submit", &w, bad.to_str().unwrap(), "--as", "agent:mira"]).code, 2, "the class cannot be declared");
    let art = contribution(&s, "art", "agent:mira", "@artifact missing.md stance narration\n");
    assert_eq!(lp(&["submit", &w, &art, "--as", "agent:mira"]).code, 2, "missing artifact");
    assert_eq!(lp(&["status", s.join("nowhere").to_str().unwrap()]).code, 4, "no world");
}

#[test]
fn kernel_static_errors_are_rejections_with_contribution_lines() {
    let (s, w) = ondermere("static");
    let c = contribution(&s, "undeclared", "agent:mira", "@in trunk\nattended(nobody_at_all, ev_vigil).\n");
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1);
    assert!(o.has("this contribution, line 8") && o.has("undeclared entity nobody_at_all"), "{}", o.stdout);
}

#[test]
fn a_contradiction_from_bounds_and_order_alone_is_proved_with_a_certificate_the_gate_finds() {
    let (s, w) = ondermere("bounds_proof");
    // ?b_oswin is in [-35, -20]: Oswin was too young at a birth in -22 for every completion.
    let c = contribution(
        &s,
        "ilka",
        "agent:oskar",
        "@in trunk\nentity ilka_astel : person.\nborn(ilka_astel, -22).\nparent(oswin_astel, ilka_astel).\n",
    );
    let o = submit(&w, &c, "agent:oskar");
    assert_eq!(o.code, 1);
    let j = o.json();
    let v = &j["violations"][0];
    assert_eq!(
        (v["violation"].as_str(), v["kind"].as_str(), v["assurance"].as_str()),
        (Some("parent_too_young(oswin_astel,ilka_astel)"), Some("contradiction"), Some("proved"))
    );
    assert!(v["certificate"].as_str().unwrap().contains("fact born(oswin_astel,?b_oswin)"), "{v}");
    // Through a `before` fact: the certificate lists the view's before facts in `using`.
    let t = contribution(
        &s,
        "conclave",
        "agent:renna",
        "@in trunk\nentity ev_lc : event.\nunknown ?t_lc : time in [296, 310].\nhappened(ev_lc, lantern_cellars, ?t_lc).\nattended(dace_marrow, ev_lc).\nbefore(299, ?t_lc, 1).\n",
    );
    let j = submit(&w, &t, "agent:renna").json();
    let v = j["violations"].as_array().unwrap().iter().find(|v| v["constraint"] == "exile_breach").expect("exile_breach");
    assert_eq!(v["assurance"], "proved", "{v}");
    assert!(v["certificate"].as_str().unwrap().contains("using") && v["certificate"].as_str().unwrap().contains("before(299,?t_lc,1)"));
    // The terms are shown as written: no witness value of ?t_lc in the binding.
    // (or the justification found under the witness is withheld, since it would reveal it; the certificate stands).
    assert!(v["withheld"] == true || v["justification"]["nodes"][0]["binding"]["T"] == "?t_lc", "{v}");
}

#[test]
fn every_world_violation_and_failed_expectation_is_reported_together() {
    let (s, w) = ondermere("all_reported");
    let c = contribution(
        &s,
        "talia",
        "agent:quill",
        "@in trunk\ntold(talia_morrow, oriel_morrow, s_stair, 394).\nattended(gil_reed, ev_trial_of_dace).\n\n@expect trunk\nknew(talia_morrow, s_stair, 394).\n",
    );
    let o = submit(&w, &c, "agent:quill");
    assert_eq!(o.code, 1);
    let j = o.json();
    let names: Vec<&str> = j["violations"].as_array().unwrap().iter().map(|v| v["constraint"].as_str().unwrap()).collect();
    assert!(names.contains(&"unexplained_teller") && names.iter().any(|n| n.starts_with("expect_")), "{names:?}");
    let e = j["violations"].as_array().unwrap().iter().find(|v| v["expectation"].is_string()).unwrap();
    assert_eq!(e["expectation"], "knew(talia_morrow,s_stair,394).");
}

#[test]
fn the_witness_search_varies_the_unknowns_behind_an_absence() {
    let (s, w) = ondermere("absence_search");
    // Under the stored ?t_survey = 112, Aldric does not yet know the flaw in 109; any ?t_survey <= 109 does.
    let c = contribution(&s, "warns", "agent:tobi", "@in trunk\ntold(aldric_vane, tiber_crane, s_sluice_flaw, 109).\n");
    let o = submit(&w, &c, "agent:tobi");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let t: i64 = state(&w)["witness"]["trunk"]["?t_survey"].as_str().unwrap().parse().unwrap();
    assert!(t <= 109, "{t}");
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_check_that_runs_out_of_work_rejects_the_contribution() {
    let (s, w) = ondermere("resource");
    let facts: String = (0..60).map(|i| format!("n({i}).\n")).collect();
    let body = format!("@in trunk\npred n(int).\n{facts}constraint wide() :- n(A), n(B), n(C), n(D), n(E), A + B + C + D + E < 0.\n");
    // The work budget is an option; the default is the kernel's own.
    let o = lp(&["check", &w, &contribution(&s, "wide", "owner", &body), "--max-work", "20000000", "--json"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let p = o.json()["problems"].to_string();
    assert!(p.contains("too expensive to check") && p.contains("this contribution, line 69"), "{p}");
}

#[test]
fn a_check_that_would_hold_too_much_rejects_the_contribution() {
    let (s, w) = ondermere("held");
    let facts: String = (0..100).map(|i| format!("n({i}).\n")).collect();
    // A million rows fit the work budget given but not the memory bound derived from it (kernel spec 5.2).
    let rules = [
        ("rule", "pred r(int, int, int).\nr(A, B, C) :- n(A), n(B), n(C).\n", 110),
        ("con", "constraint c(A, B, C) :- n(A), n(B), n(C).\n", 109),
    ];
    for (name, rule, line) in rules {
        let body = format!("@in trunk\npred n(int).\n{facts}{rule}");
        let o = lp(&["check", &w, &contribution(&s, name, "owner", &body), "--max-work", "3000000", "--json"]);
        assert_eq!(o.code, 1, "{}", o.stdout);
        let p = o.json()["problems"].to_string();
        assert!(p.contains("too expensive to check") && p.contains(&format!("this contribution, line {line}")), "{p}");
    }
}

/// A world where every pair of people violates a constraint, and how many people a contribution adds to it.
fn crowd(name: &str, rules: &str, n: usize) -> (std::path::PathBuf, String, String) {
    let genesis = format!(
        "@contribution\ntitle: G\nauthor: owner\nbase: 0\n\n@in trunk\nsort person.\npred p(person).\n{rules}entity a0 : person.\n"
    );
    let (s, w) = tiny(name, &genesis);
    let people: String = (0..n).map(|i| format!("entity e{i} : person.\np(e{i}).\n")).collect();
    let c = contribution(&s, "crowd", "agent:m", &format!("@in trunk\n{people}"));
    (s, w, c)
}

#[test]
fn every_violation_is_counted_and_the_first_hundred_of_a_continuity_are_diagnosed() {
    let rules = "constraint alone(X) :- p(X).\nconstraint bad(X, Y) :- p(X), p(Y).\n";
    let (s, w, c) = crowd("counted", rules, 30);
    let o = check(&w, &c);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let j = o.json();
    let vs = j["violations"].as_array().unwrap();
    // In the order of their atoms: all 30 of `alone`, then 70 of the 900 of `bad`.
    assert_eq!(vs.len(), 100);
    assert!(vs.iter().all(|v| !v["justification"]["nodes"].as_array().unwrap().is_empty()));
    let atoms: Vec<&str> = vs.iter().map(|v| v["violation"].as_str().unwrap()).collect();
    assert!(atoms.is_sorted() && atoms[29] == "alone(e9)" && atoms[30] == "bad(e0,e0)", "{atoms:?}");
    assert_eq!(j["undiagnosed"], serde_json::json!([{"continuity": "trunk", "constraint": "bad", "count": 830}]));
    let t = lp(&["check", &w, &c]);
    assert!(
        t.has("830 more violations of constraint bad in trunk, counted and not diagnosed (the first 100 in trunk are)"),
        "{}",
        t.stdout
    );
    // Each continuity has its own hundred.
    let f = contribution(&s, "fork", "owner", "@continuity side from trunk\n");
    assert_eq!(submit(&w, &f, "owner").code, 0);
    let j = check(&w, &c).json();
    assert_eq!(j["violations"].as_array().unwrap().len(), 200);
    assert_eq!(j["undiagnosed"].as_array().unwrap().len(), 2);
    // With choices, a violation counts once whatever the combinations it occurs under.
    let rules = "choice ?c : time in [1, 3].\npred at(time).\nat(?c).\nconstraint bad(X, Y) :- p(X), p(Y), at(T), T > 1.\n";
    let (_, w, c) = crowd("counted_choices", rules, 12);
    let j = check(&w, &c).json();
    assert_eq!(j["violations"].as_array().unwrap().len(), 100);
    assert_eq!(j["violations"][0]["occurs"]["count"], 2);
    assert_eq!(j["undiagnosed"], serde_json::json!([{"continuity": "trunk", "constraint": "bad", "count": 44}]));
    // At a hundred, nothing is left to count.
    let (_, w, c) = crowd("counted_all", "constraint bad(X, Y) :- p(X), p(Y).\n", 10);
    let j = check(&w, &c).json();
    assert_eq!((j["violations"].as_array().unwrap().len(), j.get("undiagnosed")), (100, None));
}

/// The gate holds one continuity's model at a time, not one for each (spec 5.6).
#[cfg(target_os = "linux")]
#[test]
fn the_models_of_many_continuities_are_not_held_at_once() {
    let (s, w, c) = crowd("held_at_once", "pred q(person, person, person).\nq(X, Y, Z) :- p(X), p(Y), p(Z).\n", 100);
    let f = contribution(&s, "forks", "owner", &(1..=6).map(|i| format!("@continuity b{i} from trunk\n\n")).collect::<String>());
    assert_eq!(submit(&w, &f, "owner").code, 0);
    let sh = |args: &str| {
        let run = format!("ulimit -v 300000; exec '{}' {args}", env!("CARGO_BIN_EXE_loreproof"));
        let o = std::process::Command::new("sh").args(["-c", &run]).output().unwrap();
        assert!(o.status.success(), "{args}: {} {}", o.status, String::from_utf8_lossy(&o.stderr));
    };
    sh(&format!("submit '{w}' '{c}' --as agent:m --threads 1"));
    sh(&format!("replay '{w}' --threads 1"));
}
