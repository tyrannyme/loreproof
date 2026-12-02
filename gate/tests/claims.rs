//! Stage 4: subjective claim sets (system spec 6.2).
mod common;
use common::*;
use serde_json::Value;

fn claim<'a>(st: &'a Value, set: &str, cont: &str) -> &'a Value {
    st["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["claim_set"] == set && c["continuity"] == cont)
        .unwrap_or_else(|| panic!("{set} in {cont}"))
}

fn fact<'a>(c: &'a Value, f: &str) -> &'a Value {
    c["facts"].as_array().unwrap().iter().find(|x| x["fact"] == f).unwrap_or_else(|| panic!("{f}"))
}

#[test]
fn genesis_claim_statuses_are_computed_per_continuity() {
    let (_, w) = ondermere("claim_statuses");
    let st = state(&w);
    let chron = claim(&st, "chronicle_of_aumery", "trunk");
    let f = fact(chron, "attended(anselm_crane,ev_installation_of_rosamund)");
    assert_eq!((f["status"].as_str(), f["assurance"].as_str()), (Some("refuted"), Some("proved")));
    assert_eq!(fact(chron, "attended(ilse_crane,ev_trial_of_dace)")["status"], "open");
    assert_eq!(fact(chron, "took(sluicewarden,rosamund_vane,309)")["status"], "entailed");
    let whisper = claim(&st, "lantern_whisper", "trunk");
    let f = fact(whisper, "culprit(ev_burning,sabeth_morrow)");
    assert_eq!(f["status"], "open");
    assert_eq!(f["hangs_on"][0], "?burner");
    let song = claim(&st, "song_of_the_ninth_bell", "trunk");
    assert!(song["facts"].as_array().unwrap().iter().all(|f| f["status"] == "alleged"));
    // Inheritance: the testimony is entailed in trunk and open in the branch where the Burning never happened.
    assert_eq!(fact(claim(&st, "testimony_of_vey", "trunk"), "died(anselm_crane,301)")["status"], "entailed");
    assert_eq!(fact(claim(&st, "testimony_of_vey", "unburnt"), "died(anselm_crane,301)")["status"], "open");
    assert_eq!(fact(claim(&st, "testimony_of_vey", "unburnt"), "happened(ev_burning,carillon_spire,301)")["status"], "open");
    // Standing is enforced where declared: accurate holds in trunk.
    assert_eq!(claim(&st, "testimony_of_vey", "trunk")["standing_holds"], true);
}

/// Claim-set content cannot satisfy a constraint or discharge an expectation, in any code path.
#[test]
fn claim_set_content_never_enters_a_view() {
    let (s, w) = ondermere("non_interference");
    // A claim that Ilse joined the Salt Compact does not make her a lawful Harbor Reeve.
    let c = contribution(
        &s,
        "reeve",
        "agent:mira",
        "@in trunk\ntook(harbor_reeve, ilse_crane, 310).\nleft(harbor_reeve, ilse_crane, 318).\n\n@claims ilse_papers in trunk\njoined(ilse_crane, salt_compact, 300).\n",
    );
    let o = check(&w, &c);
    assert_eq!(o.code, 1);
    assert_eq!(o.json()["violations"][0]["constraint"], "unsworn_officer");
    assert_eq!(submit(&w, &c, "agent:mira").code, 1);
    // A claim cannot discharge an expectation.
    let e = contribution(
        &s,
        "masque",
        "agent:mira",
        "@claims gossip in trunk\nattended(oriel_morrow, ev_masque).\n\n@expect trunk\nattended(oriel_morrow, ev_masque).\n",
    );
    let o = submit(&w, &e, "agent:mira");
    assert_eq!(o.code, 1);
    assert!(o.json()["violations"][0]["expectation"].is_string());
    // Once accepted, a claim set's content is still not in canon, in queries or after replay.
    let g = contribution(&s, "gossip", "agent:mira", "@claims gossip in trunk\nattended(oriel_morrow, ev_masque).\n");
    assert_eq!(submit(&w, &g, "agent:mira").code, 0);
    assert_eq!(lp(&["query", &w, "attended(oriel_morrow, ev_masque)", "--json"]).json()["answers"].as_array().unwrap().len(), 0);
    assert_eq!(lp(&["replay", &w]).code, 0);
    let answers = lp(&["query", &w, "attended(oriel_morrow, E)", "--json"]).json()["answers"].clone();
    assert_eq!(answers.as_array().unwrap().len(), 1);
    assert_eq!(answers[0]["bindings"]["E"], "ev_vigil");
}

#[test]
fn an_entity_declared_in_a_claim_set_is_a_name_error_in_canon() {
    let (s, w) = ondermere("alleged_name");
    let c = contribution(
        &s,
        "dragon",
        "agent:mira",
        "@claims legend in trunk\nentity dragon : person.\nattended(dragon, ev_vigil).\n\n@in trunk\nattended(dragon, ev_vigil).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 1);
    assert!(o.has("undeclared entity dragon"), "{}", o.stdout);
    let ok = contribution(&s, "legend", "agent:mira", "@claims legend in trunk\nentity dragon : person.\nattended(dragon, ev_vigil).\n");
    let o = submit(&w, &ok, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(o.json()["claims"][0]["facts"][0]["status"], "alleged");
}

#[test]
fn a_declared_standing_must_match_the_computed_statuses() {
    let (s, w) = ondermere("standing");
    let acc = contribution(&s, "acc", "agent:mira", "@claims rumour in trunk standing accurate\nculprit(ev_burning, sabeth_morrow).\n");
    let o = submit(&w, &acc, "agent:mira");
    assert_eq!(o.code, 1);
    assert!(o.has("declared accurate"));
    let mis = contribution(&s, "mis", "agent:mira", "@claims rumour in trunk standing mistaken\nattended(ilse_crane, ev_trial_of_dace).\n");
    assert_eq!(submit(&w, &mis, "agent:mira").code, 1);
    let ok = contribution(&s, "ok", "agent:mira", "@claims rumour in trunk standing mistaken\nattended(anselm_crane, ev_masque).\n");
    let o = submit(&w, &ok, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let f = &o.json()["claims"][0]["facts"][0];
    assert_eq!((f["status"].as_str(), f["assurance"].as_str()), (Some("refuted"), Some("proved")));
}

#[test]
fn a_later_change_that_breaks_a_declared_standing_makes_it_stale() {
    let (s, w) = ondermere("standing_stale");
    let feast = contribution(
        &s,
        "feast",
        "agent:a",
        "@in trunk\nentity ev_feast : event.\nhappened(ev_feast, reedmarch, 320).\nattended(gil_reed, ev_feast).\n",
    );
    assert_eq!(submit(&w, &feast, "agent:a").code, 0);
    let memoir = contribution(&s, "memoir", "agent:b", "@claims memoir in trunk standing accurate\nattended(gil_reed, ev_feast).\n");
    assert_eq!(submit(&w, &memoir, "agent:b").code, 0);
    // The feast's author withdraws it; the memoir depends on it, so this is no longer class A.
    let undo = contribution(&s, "undo", "agent:a", "@supersedes 2\n");
    let o = submit(&w, &undo, "agent:a");
    assert_eq!(o.code, 3, "{}", o.stdout);
    let r = lp(&["review", &w, "p1", "--as", "steward:ada", "approve", "--json"]);
    assert_eq!(r.code, 0, "{}", r.stdout);
    let j = r.json();
    assert_eq!(j["stale"][0]["entry"], 3);
    assert!(j["stale"][0]["reason"].as_str().unwrap().contains("memoir"));
    assert_eq!(status_of(&w, 3), "stale");
    assert_eq!(status_of(&w, 2), "superseded");
    assert_eq!(lp(&["replay", &w]).code, 0);
}

#[test]
fn a_branch_that_excludes_a_claim_set_does_not_inherit_it() {
    let (s, w) = ondermere("exclude_claimset");
    let c = contribution(
        &s,
        "silent",
        "owner",
        "@continuity silent from trunk\n\n@in silent\n@exclude\nclaimset(testimony_of_vey).\nwrote(vey_hythe, testimony_of_vey, 303).\ntestifies_to(testimony_of_vey, ev_burning).\n",
    );
    let o = submit(&w, &c, "owner");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let st = state(&w);
    assert!(st["claims"].as_array().unwrap().iter().any(|c| c["claim_set"] == "testimony_of_vey" && c["continuity"] == "trunk"));
    assert!(!st["claims"].as_array().unwrap().iter().any(|c| c["claim_set"] == "testimony_of_vey" && c["continuity"] == "silent"));
    assert!(st["claims"].as_array().unwrap().iter().any(|c| c["claim_set"] == "lantern_whisper" && c["continuity"] == "silent"));
}

#[test]
fn generated_output_shows_claim_content_only_when_asked_and_attributed() {
    let (_, w) = ondermere("brief_claims");
    let b = lp(&["brief", &w, "sabeth_morrow", "--json"]).json();
    let cs = &b["claim_sets"][0];
    assert_eq!(cs["claim_set"], "lantern_whisper");
    assert_eq!(cs["content"], "not shown; use --claims");
    assert!(!b["recorded"].to_string().contains("culprit(ev_burning,sabeth_morrow)"));
    let b = lp(&["brief", &w, "sabeth_morrow", "--claims", "--json"]).json();
    let content = &b["claim_sets"][0]["content"][0];
    assert_eq!(content["fact"], "culprit(ev_burning,sabeth_morrow)");
    assert_eq!(content["status"], "open");
}

#[test]
fn an_in_world_artifact_must_name_an_existing_claim_set() {
    let (s, w) = ondermere("in_world");
    std::fs::create_dir_all(s.join("artifacts")).unwrap();
    std::fs::write(s.join("artifacts/letter.md"), "A letter.").unwrap();
    let bad = contribution(&s, "bad", "agent:mira", "@artifact letter.md stance in-world no_such_set\n");
    assert_eq!(submit(&w, &bad, "agent:mira").code, 1);
    let ok = contribution(
        &s,
        "ok",
        "agent:mira",
        "@claims letter in trunk\nattended(ezra_holm, ev_masque).\n\n@artifact letter.md stance in-world letter\n",
    );
    let o = submit(&w, &ok, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(std::path::Path::new(&w).join("log/000002/artifacts/letter.md").exists());
}

#[test]
fn claim_statuses_never_hang_on_a_witness_value_and_standing_is_enforced_where_declared() {
    let (s, w) = ondermere("claim_rules");
    // Gideon died in 170 and the founding is in [195, 215]: refuted for every completion, with a certificate.
    let ballad = contribution(
        &s,
        "ballad",
        "agent:oskar",
        "@claims ballad in trunk standing mistaken\nattended(gideon_morrow, ev_lantern_founding).\nattended(nell_vell, ev_lantern_founding).\n",
    );
    let o = submit(&w, &ballad, "agent:oskar");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let st = state(&w);
    let f = fact(claim(&st, "ballad", "trunk"), "attended(gideon_morrow,ev_lantern_founding)");
    assert_eq!((f["status"].as_str(), f["assurance"].as_str()), (Some("refuted"), Some("proved")));
    // Inherited by the branch, where the status is computed again; the standing is enforced only in trunk.
    assert!(claim(&st, "ballad", "unburnt")["facts"].is_array());
    // A fact that holds only through an unknown is open, never entailed, whatever the witness says.
    let rumour = contribution(&s, "rumour", "agent:oskar", "@claims rumour in trunk standing accurate\nculprit(ev_burning, ilse_crane).\n");
    let o = submit(&w, &rumour, "agent:oskar");
    assert_eq!(o.code, 1, "accurate needs every fact entailed: {}", o.stdout);
    assert_eq!(o.json()["claims"][0]["facts"][0]["status"], "open");
    assert_eq!(o.json()["claims"][0]["facts"][0]["hangs_on"][0], "?burner");
}

#[test]
fn a_plain_line_may_name_a_derived_predicate_entailed_or_open_never_refuted() {
    let (s, w) = ondermere("claim_derived");
    let c = contribution(
        &s,
        "kin",
        "agent:mira",
        "@claims family_lore in trunk standing accurate\nancestor(ysolde_vane, aldric_vane).\n\n@claims family_doubt in trunk\nancestor(aldric_vane, ysolde_vane).\n",
    );
    let o = submit(&w, &c, "agent:mira");
    assert_eq!(o.code, 0, "{}", o.stdout);
    let st = state(&w);
    // Derived in every completion: entailed, so the accurate standing holds.
    let f = fact(claim(&st, "family_lore", "trunk"), "ancestor(ysolde_vane,aldric_vane)");
    assert_eq!(f["status"], "entailed", "{f}");
    assert!(f.get("ill_formed").is_none(), "{f}");
    // Not derived: open, never refuted, since a derived fact cannot be added to canon.
    let f = fact(claim(&st, "family_doubt", "trunk"), "ancestor(aldric_vane,ysolde_vane)");
    assert_eq!(f["status"], "open", "{f}");
    // A constraint is still not something a line may claim.
    let bad = contribution(&s, "bad", "agent:mira", "@claims odd in trunk\ndead_actor(ysolde_vane, 3).\n");
    assert_eq!(check(&w, &bad).code, 1);
}
