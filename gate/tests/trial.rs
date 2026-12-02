//! Changes after the live trial: no witness value in any output, expectations decided by demonstration, free
//! exemptions, owner-approved rule additions as revisions, replay across gate versions, the new read commands, and
//! a classification sweep kept as a fixture.
mod common;
use common::*;
use serde_json::Value;
use std::path::Path;

/// Ondermere worlds that differ only in the value the genesis witness gives the sealed `?burner`.
fn burner_worlds(name: &str) -> Vec<(String, String)> {
    let genesis = std::fs::read_to_string(root().join("worlds/ondermere/genesis.lore")).unwrap();
    assert!(genesis.contains("?burner = corin_vell."));
    let s = scratch(name);
    let mut out = vec![];
    for c in ["corin_vell", "sabeth_morrow", "ilse_crane"] {
        let g = s.join(format!("genesis-{c}.lore"));
        std::fs::write(&g, genesis.replace("?burner = corin_vell.", &format!("?burner = {c}."))).unwrap();
        let w = s.join(format!("w-{c}"));
        assert_eq!(lp(&["init", w.to_str().unwrap(), g.to_str().unwrap()]).code, 0);
        let v: Value = serde_json::from_str(&std::fs::read_to_string(w.join("log/000001/verdict.json")).unwrap()).unwrap();
        assert_eq!(v["continuities"][0]["witness"]["?burner"], c, "the stores must really differ in the witness");
        out.push((c.to_string(), w.to_str().unwrap().to_string()));
    }
    out
}

/// Every hash is replaced: the genesis files differ in their witness line, so their hashes do.
fn normalize(text: &str, world: &str) -> String {
    let mut out = text.replace(world, "WORLD");
    let mut i = 0;
    let b: Vec<char> = out.chars().collect();
    let mut s = String::new();
    while i < b.len() {
        let run = b[i..].iter().take_while(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()).count();
        if run >= 16 {
            s.push_str("HASH");
            i += run;
        } else {
            s.push(b[i]);
            i += 1;
        }
    }
    out = s;
    out
}

#[test]
fn every_read_is_the_same_whichever_candidate_the_witness_holds() {
    let worlds = burner_worlds("same_reads");
    let s = scratch("same_reads_files");
    // A pending contribution (class B), for `pending` and `review-packet`.
    let p = contribution(&s, "closure", "agent:mira", "@in trunk\nclosed culprit(ev_burning, _).\n");
    let probes = [
        contribution(&s, "expect_corin", "agent:tobi", "@expect trunk\nculprit(ev_burning, corin_vell).\n"),
        contribution(&s, "expect_sabeth", "agent:tobi", "@expect trunk\nculprit(ev_burning, sabeth_morrow).\n"),
        contribution(&s, "expect_not", "agent:tobi", "@expect trunk\nnot culprit(ev_burning, ilse_crane).\nactive(corin_vell, 301).\n"),
        contribution(&s, "rumours", "agent:tobi", "@claims r in trunk\nculprit(ev_burning, corin_vell).\nculprit(ev_burning, sabeth_morrow).\nholder(clapper_of_ommer, corin_vell, 303).\n"),
        contribution(&s, "rumour_accurate", "agent:tobi", "@claims r2 in trunk standing accurate\nculprit(ev_burning, ilse_crane).\n"),
        contribution(&s, "lines", "agent:tobi", "@claims r3 in trunk\nnot culprit(ev_burning, ilse_crane).\nculprit(ev_burning, corin_vell) or culprit(ev_burning, ilse_crane).\nactive(corin_vell, 301) if culprit(ev_burning, corin_vell).\n"),
        contribution(&s, "proposal", "agent:tobi", "@proposed trunk\nattended(corin_vell, ev_burning).\n"),
    ];
    let mut cmds: Vec<Vec<String>> = vec![];
    let v = |x: &[&str]| x.iter().map(|y| y.to_string()).collect::<Vec<String>>();
    for j in [false, true] {
        let mut add = |mut c: Vec<String>| {
            if j {
                c.push("--json".into());
            }
            cmds.push(c);
        };
        add(v(&["status", "W"]));
        add(v(&["pending", "W"]));
        add(v(&["review-packet", "W", "p1"]));
        add(v(&["vocab", "W"]));
        add(v(&["vocab", "W", "culprit"]));
        add(v(&["unknowns", "W"]));
        add(v(&["unknowns", "W", "--in", "unburnt"]));
        add(v(&["diff", "W", "unburnt"]));
        add(v(&["coverage", "W"]));
        add(v(&["proposals", "W"]));
        add(v(&["telling", "W"]));
        add(v(&["history", "W", "corin_vell"]));
        add(v(&["history", "W", "culprit(ev_burning, P)"]));
        for e in ["corin_vell", "sabeth_morrow", "ilse_crane", "ev_burning", "clapper_of_ommer", "orla_hythe"] {
            add(v(&["brief", "W", e]));
            add(v(&["brief", "W", e, "--claims"]));
            add(v(&["brief", "W", e, "--at", "303"]));
        }
        for q in [
            "culprit(ev_burning, P)",
            "active(P, 301)",
            "holder(clapper_of_ommer, P, T)",
            "acquired(O, P, 301)",
            "knew(P, s_stair, 301)",
            "in_continuity(C)",
        ] {
            add(v(&["query", "W", q]));
            add(v(&["query", "W", q, "--prove"]));
        }
        for a in [
            "active(corin_vell,301)",
            "active(sabeth_morrow,301)",
            "culprit(ev_burning,ilse_crane)",
            "holder(clapper_of_ommer,sabeth_morrow,303)",
            "acquired(clapper_of_ommer,corin_vell,301)",
        ] {
            for c in ["explain", "why-not", "prove"] {
                add(v(&[c, "W", a]));
            }
        }
        for p in &probes {
            add(vec!["check".into(), "W".into(), p.clone()]);
        }
    }
    let mut first: Option<Vec<String>> = None;
    for (c, w) in &worlds {
        assert_eq!(lp(&["submit", w, &p, "--as", "agent:mira"]).code, 3);
        let outs: Vec<String> = cmds
            .iter()
            .map(|cmd| {
                let args: Vec<&str> = cmd.iter().map(|x| if x == "W" { w.as_str() } else { x.as_str() }).collect();
                let o = lp(&args);
                format!("$ {}\nexit {}\n{}{}", cmd.join(" "), o.code, normalize(&o.stdout, w), normalize(&o.stderr, w))
            })
            .collect();
        for (o, cmd) in outs.iter().zip(&cmds) {
            assert!(!o.contains("\"witness\""), "{cmd:?} prints a witness:\n{o}");
        }
        match &first {
            None => first = Some(outs),
            Some(f) => {
                for (a, b) in f.iter().zip(&outs) {
                    assert_eq!(a, b, "output differs when ?burner = {c}");
                }
            }
        }
    }
    // The rejections of the expectations are among them, and say the same thing.
    let f = first.unwrap();
    let corin = f.iter().find(|o| o.contains("expect_corin.lore\nexit")).unwrap();
    assert!(corin.contains("exit 1") && corin.contains("whether it holds depends on ?burner"), "{corin}");
    // Writes, too: a revision that every candidate violates, through the sealed culprit, quarantines an entry; its
    // reason, the dry runs, the review, the repair plan, the state and every stored verdict (but for the witness it
    // records) are the same whatever the stored witness holds.
    let vocab = contribution(&s, "ban_vocab", "agent:vera", "@in trunk\npred banned(person, time).\n");
    let bans = contribution(
        &s,
        "bans",
        "agent:tobi",
        "@in trunk\nbanned(corin_vell, 300).\nbanned(sabeth_morrow, 300).\nbanned(ilse_crane, 300).\n",
    );
    let rule = contribution(&s, "ban_rule", "agent:keeper", "@in trunk\n%! {P}, banned in {X}, is the culprit of {E} in {T}.\nconstraint banned_culprit(P, E, X, T) :- culprit(E, P), happened(E, _, T), banned(P, X), X < T.\n");
    let steps: Vec<Vec<String>> = vec![
        v(&["submit", "W", &vocab, "--as", "agent:vera"]),
        v(&["review", "W", "p2", "--as", "steward:sela", "approve"]),
        v(&["check", "W", &bans]),
        v(&["submit", "W", &bans, "--as", "agent:tobi", "--json"]),
        v(&["check", "W", &rule]),
        v(&["check", "W", &rule, "--json"]),
        v(&["submit", "W", &rule, "--as", "agent:keeper"]),
        v(&["review-packet", "W", "p3"]),
        v(&["review-packet", "W", "p3", "--json"]),
        v(&["review", "W", "p3", "--as", "owner", "approve", "--json"]),
        v(&["repair-plan", "W", "3"]),
        v(&["repair-plan", "W", "3", "--json"]),
        v(&["status", "W"]),
        v(&["status", "W", "--json"]),
    ];
    let mut first: Option<Vec<String>> = None;
    for (c, w) in &worlds {
        let mut outs: Vec<String> = steps
            .iter()
            .map(|cmd| {
                let args: Vec<&str> = cmd.iter().map(|x| if x == "W" { w.as_str() } else { x.as_str() }).collect();
                let o = lp(&args);
                assert!(!o.stdout.contains("\"witness\""), "{cmd:?} prints a witness:\n{}", o.stdout);
                format!("$ {}\nexit {}\n{}{}", cmd.join(" "), o.code, normalize(&o.stdout, w), normalize(&o.stderr, w))
            })
            .collect();
        let head = state(w)["head"].as_u64().unwrap();
        assert_eq!(head, 4, "{}", outs.join("\n"));
        assert_eq!(status_of(w, 3), "quarantined");
        for n in 1..=head {
            let mut v: Value =
                serde_json::from_str(&std::fs::read_to_string(Path::new(w).join(format!("log/{n:06}/verdict.json"))).unwrap()).unwrap();
            for c in v["continuities"].as_array_mut().unwrap() {
                c.as_object_mut().unwrap().remove("witness");
            }
            outs.push(format!("verdict {n}\n{}", normalize(&serde_json::to_string_pretty(&v).unwrap(), w)));
        }
        let quarantine = outs.iter().find(|o| o.contains("\"quarantined\"") && o.contains("review W p3")).unwrap();
        assert!(quarantine.contains("banned_culprit(?burner,ev_burning,_,301)") && quarantine.contains("withheld"), "{quarantine}");
        match &first {
            None => first = Some(outs),
            Some(f) => {
                for (a, b) in f.iter().zip(&outs) {
                    assert_eq!(a, b, "output differs when ?burner = {c}");
                }
            }
        }
    }
}

#[test]
fn an_expectation_hanging_on_another_contributions_unknown_is_rejected_and_its_own_are_allowed() {
    let (s, w) = ondermere("expect_hang");
    // Someone else's unknowns: the sealed culprit, and the survey's year.
    for (name, body) in [
        ("culprit", "@expect trunk\nculprit(ev_burning, corin_vell).\n"),
        ("not_culprit", "@expect trunk\nnot culprit(ev_burning, sabeth_morrow).\n"),
        ("survey", "@expect trunk\nhappened(ev_survey, the_sluice, 100).\n"),
    ] {
        let c = contribution(&s, name, "agent:tobi", body);
        let o = check(&w, &c);
        assert_eq!(o.code, 1, "{name}: {}", o.stdout);
        let probs = o.json()["problems"].to_string();
        assert!(probs.contains("which this contribution does not declare"), "{name}: {probs}");
    }
    // States that persist under every dating are not condemned by the coarse flag.
    let c = contribution(&s, "persisting", "agent:quill", "@expect trunk\nknew(wren_vane, s_deep_chord, 412).\nin_office(archcantor, aurel_astel, 412).\nholder(sluice_key, wren_vane, 412).\n");
    let o = check(&w, &c);
    assert_eq!(o.code, 0, "{}", o.stdout);
    // An expectation that hangs only on the contribution's own unknown is allowed and constrains it.
    let own = "@in trunk\nentity ev_peal : event.\nunknown ?t_peal : time in [300, 320].\nhappened(ev_peal, saltgate, ?t_peal).\nattended(anselm_crane, ev_peal).\n\n@expect trunk\nactive(anselm_crane, ?t_peal).\n";
    let c = contribution(&s, "own", "agent:quill", own);
    let o = submit(&w, &c, "agent:quill");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let wit: Value = serde_json::from_str(&std::fs::read_to_string(format!("{w}/log/000002/verdict.json")).unwrap()).unwrap();
    let t: i64 = wit["continuities"][0]["witness"]["?t_peal"].as_str().unwrap().parse().unwrap();
    assert!(t <= 301, "Anselm died in 301, so the search must date the peal by then: {t}");
}

#[test]
fn a_fact_of_a_free_exemption_predicate_needs_a_steward() {
    let (s, w) = ondermere("free_exemption");
    let c = contribution(&s, "cardo", "agent:oskar", "@in trunk\nunbound(bell_cardo).\n");
    let o = submit(&w, &c, "agent:oskar");
    assert_eq!(o.code, 3, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["class"], "B");
    assert!(j["class_reasons"].to_string().contains("free exemption"), "{j}");
    let cov = lp(&["coverage", &w, "--json"]).json();
    let free: Vec<&String> = cov["free_exemptions"].as_object().unwrap().keys().collect();
    assert_eq!(free, ["bell_born", "records", "unbound"]);
    // attended is checked by other constraints too: not a free exemption.
    let c = contribution(&s, "vigil", "agent:oskar", "@in trunk\nattended(wren_vane, ev_vigil).\n");
    assert_eq!(check(&w, &c).json()["class"], "A");
}

#[test]
fn a_rule_that_accepted_content_violates_is_rejected_at_b_and_quarantines_at_c_with_the_owner() {
    let (s, w) = ondermere("rule_revision");
    let a = contribution(
        &s,
        "gil",
        "agent:a",
        "@in trunk\nrang(gil_reed, bell_brisk, ev_gil_peal).\nentity ev_gil_peal : event.\nhappened(ev_gil_peal, saltgate, 260).\n",
    );
    assert_eq!(submit(&w, &a, "agent:a").code, 0);
    // Class B: an anchored constraint that accepted content violates is rejected.
    let b = contribution(&s, "b", "agent:b", "@in trunk\npred loud(object).\nloud(bell_brisk).\nconstraint early_loud(P, B) :- loud(B), rang(P, B, E), happened(E, _, T), T < 300.\n");
    let o = submit(&w, &b, "agent:b");
    assert_eq!(o.code, 1, "{}", o.stdout);
    // Class C: a foundational rule; a steward's approval is recorded and does not release it.
    let c = contribution(&s, "c", "agent:c", "@in trunk\nactive(P, T) :- rang(P, _, E), happened(E, _, T).\n");
    let o = submit(&w, &c, "agent:c");
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert_eq!(o.json()["quarantined"][0]["entry"], 2, "the dry run says what it would quarantine");
    let o = lp(&["review", &w, "p1", "--as", "steward:sela", "approve", "--json"]);
    assert_eq!(o.code, 3);
    assert!(o.json()["message"].as_str().unwrap().contains("owner's approval"), "{}", o.stdout);
    let o = lp(&["review", &w, "p1", "--as", "owner", "approve", "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["quarantined"][0]["entry"], 2);
    assert_eq!(status_of(&w, 2), "quarantined");
    // Submitted by the owner, a revision that quarantines still waits for an explicit approval.
    let d = contribution(&s, "d", "owner", "@in trunk\nentity old_bram : person.\nborn(old_bram, 200).\nentity ev_x : event.\nhappened(ev_x, saltgate, 250).\nrang(old_bram, bell_brisk, ev_x).\n");
    assert_eq!(submit(&w, &d, "owner").code, 0);
    let e = contribution(&s, "e", "owner", "@in trunk\nconstraint no_brisk_in_250(P, E) :- rang(P, bell_brisk, E), happened(E, _, 250).\n");
    let o = submit(&w, &e, "owner");
    assert_eq!(o.code, 3, "{}", o.stdout);
    assert_eq!(lp(&["review", &w, "p2", "--as", "owner", "approve"]).code, 0);
    assert_eq!(status_of(&w, 4), "quarantined");
    // A steward may reject a class C contribution.
    let f = contribution(&s, "f", "agent:c", "@in trunk\nconstraint no_late_ringing(P) :- rang(P, _, E), happened(E, _, T), T > 500.\n");
    assert_eq!(submit(&w, &f, "agent:c").code, 3);
    assert_eq!(lp(&["review", &w, "p3", "--as", "steward:sela", "reject"]).code, 1);
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn replay_lists_what_the_current_rules_would_decide_differently_without_changing_it() {
    let (s, w) = ondermere("replay_versions");
    let c = contribution(&s, "cardo", "agent:oskar", "@in trunk\nunbound(bell_cardo).\n");
    assert_eq!(submit(&w, &c, "agent:oskar").code, 3);
    assert_eq!(lp(&["review", &w, "p1", "--as", "steward:sela", "approve"]).code, 0);
    // Pretend an earlier gate accepted it automatically: no version, class A, no approval.
    let vp = format!("{w}/log/000002/verdict.json");
    let mut v: Value = serde_json::from_str(&std::fs::read_to_string(&vp).unwrap()).unwrap();
    v.as_object_mut().unwrap().remove("gate");
    v["class"] = "A".into();
    v["approvals"] = serde_json::json!([]);
    std::fs::write(&vp, serde_json::to_string_pretty(&v).unwrap()).unwrap();
    // The gate version, class and approvals are part of the decision record (spec 2): an earlier gate's log is sealed so.
    reseal(&w);
    let o = lp(&["replay", &w, "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let j = o.json();
    assert_eq!(j["would_differ"][0]["entry"], 2);
    assert!(j["would_differ"][0]["differences"].to_string().contains("class it B (recorded A)"), "{j}");
    assert_eq!(status_of(&w, 2), "active", "replay changes nothing");
    // The live trial's world (eval/trial), written by earlier gate versions.
    let trial = root().join("eval/trial/world");
    let d = scratch("replay_trial").join("world");
    copy(&trial, &d);
    let o = lp(&["replay", d.to_str().unwrap(), "--json"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let entries: Vec<u64> = o.json()["would_differ"].as_array().unwrap().iter().map(|x| x["entry"].as_u64().unwrap()).collect();
    for n in [4, 8, 22] {
        assert!(entries.contains(&n), "entry {n} missing from {entries:?}");
    }
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        if e.path().is_dir() {
            copy(&e.path(), &to.join(e.file_name()));
        } else {
            std::fs::copy(e.path(), to.join(e.file_name())).unwrap();
        }
    }
}

#[test]
fn new_read_commands_and_notices() {
    let (s, w) = ondermere("reads");
    let v = lp(&["vocab", &w, "unbound"]);
    assert!(v.has("unbound(object)") && v.has("free exemption") && v.has("constraint unlawful_ringing"), "{}", v.stdout);
    let u = lp(&["unknowns", &w, "--json"]).json();
    let burner = u["unknowns"].as_array().unwrap().iter().find(|x| x["unknown"] == "?burner").unwrap().clone();
    assert_eq!(burner["sealed"], true);
    assert_eq!(burner["feasible"], serde_json::json!(["sabeth_morrow", "ilse_crane", "corin_vell"]));
    assert!(burner["facts"].to_string().contains("culprit(ev_burning,?burner)"));
    let d = lp(&["diff", &w, "unburnt", "--json"]).json();
    assert!(d["excludes"].to_string().contains("happened(ev_burning,carillon_spire,301)"));
    assert!(d["adds"].to_string().contains("happened(ev_quenching,carillon_spire,301)"));
    assert_eq!(lp(&["diff", &w, "trunk"]).code, 2);
    // A fact already in canon is a notice.
    let c = contribution(&s, "again", "agent:mira", "@in trunk\ndied(anselm_crane, 301).\n");
    let o = check(&w, &c);
    assert_eq!(o.code, 0);
    assert!(o.json()["notes"].to_string().contains("already in canon (entry 1"), "{}", o.stdout);
    // A failed expectation about a state at a year no fact mentions says so.
    let c = contribution(&s, "moment", "agent:mira", "@expect trunk\nin_office(archcantor, aurel_astel, 413).\n");
    let o = check(&w, &c);
    assert_eq!(o.code, 1);
    assert!(o.stdout.contains("evaluated only at years some fact mentions") && o.stdout.contains("412"), "{}", o.stdout);
}

/// One fresh, well-typed fact of every base predicate of Ondermere, checked; the class and its reason are kept
/// in `tests/fixtures/classification.txt`, so that any change in classification shows up as a diff
/// (`UPDATE_FIXTURES=1 cargo test` rewrites it).
#[test]
fn classification_sweep() {
    let (s, w) = ondermere("sweep");
    let vocab = lp(&["vocab", &w, "--json"]).json();
    let mut table = String::from("# predicate | fact checked | class | decision | reasons above A (or the class A reason)\n");
    for p in vocab["predicates"].as_array().unwrap().iter().filter(|p| p["derived"] == false) {
        let name = p["predicate"].as_str().unwrap();
        let cols: Vec<&str> = p["columns"].as_array().unwrap().iter().map(|c| c.as_str().unwrap()).collect();
        let mut decls = String::new();
        let args: Vec<String> = cols
            .iter()
            .enumerate()
            .map(|(k, c)| match *c {
                "time" => format!("{}", 200 + k),
                "int" => "1".into(),
                sort => {
                    let e = format!("sweep_{sort}_{k}");
                    decls += &format!("entity {e} : {sort}.\n");
                    e
                }
            })
            .collect();
        let fact = format!("{name}({}).", args.join(", "));
        let c = contribution(&s, &format!("sweep_{name}"), "agent:sweep", &format!("@in trunk\n{decls}{fact}\n"));
        let o = check(&w, &c);
        let j = o.json();
        let decision = match o.code {
            0 => "valid",
            1 => "rejected",
            3 => "pending",
            _ => "error",
        };
        let reasons: Vec<String> = j["class_reasons"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["statement"].as_str().unwrap().starts_with(&format!("{name}(")))
            .map(|r| r["reason"].as_str().unwrap().to_string())
            .collect();
        table += &format!("{name} | {fact} | {} | {decision} | {}\n", j["class"].as_str().unwrap_or("?"), reasons.join("; "));
    }
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/classification.txt");
    if std::env::var("UPDATE_FIXTURES").is_ok() || !fixture.exists() {
        std::fs::create_dir_all(fixture.parent().unwrap()).unwrap();
        std::fs::write(&fixture, &table).unwrap();
    }
    assert_eq!(std::fs::read_to_string(&fixture).unwrap(), table, "the classification changed; review and rerun with UPDATE_FIXTURES=1");
}
