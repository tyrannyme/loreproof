//! `attest` (system spec 11): a blind review of one artifact. The reviewer's extraction is a judgement; only
//! the comparison with what the contribution declared is mechanical.
use crate::canon::ClaimSet;
use crate::contrib::{Section, Src, Stance, Standing};
use crate::just;
use crate::pipeline::{check_view, open_view, World};
use crate::prover::Certifier;
use crate::store::{self, Store};
use loreproof_kernel::syntax::{self, Stmt, Term};
use serde_json::{json, Value};
use std::path::Path;

pub fn attest(
    st: &Store,
    world: &World,
    n: u32,
    artifact: &str,
    file: &Path,
    who: &str,
    cont: Option<&str>,
) -> Result<(String, Value), String> {
    if !who.starts_with("reviewer:") && !who.starts_with("steward:") && who != "owner" {
        return Err("attest is recorded for reviewer:NAME (or a steward or the owner)".into());
    }
    if n == 0 || n > world.canon.head() {
        return Err(format!("entry {n} does not exist"));
    }
    let (_, verdict) = st.read_entry(n)?;
    let art = verdict.artifacts.iter().find(|a| a.path == artifact).ok_or(format!("entry {n} has no artifact {artifact}"))?;
    let c = &world.canon.entry(n).contrib;
    let stance = c.sections.iter().find_map(|s| match s {
        Section::Artifact { path, stance, .. } if path == artifact => Some(stance.clone()),
        _ => None,
    });
    let bytes = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let stmts = syntax::parse_view(&file.display().to_string(), &bytes).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let mut facts = vec![];
    for l in stmts {
        match &l.stmt {
            Stmt::Fact(a) if a.args.iter().all(|t| matches!(t, Term::Ent(_) | Term::Int(_))) => {
                facts.push(Src { text: l.stmt.to_string(), line: l.at.line, stmt: l.stmt.clone() })
            }
            _ => return Err(format!("{}: the extracted claims are ground facts only", l.at)),
        }
    }
    // What the contribution declared, and where.
    let (asserted, cont): (Vec<String>, String) = match &stance {
        Some(Stance::InWorld(set)) => {
            let cs = world.canon.claimsets.iter().find(|x| &x.name == set).ok_or(format!("claim set {set} not found"))?;
            (cs.facts.iter().map(|f| f.text.clone()).collect(), cs.cont.clone())
        }
        _ => {
            let mut a = vec![];
            let mut first = None;
            for s in &c.sections {
                match s {
                    Section::In { cont, stmts, .. } => {
                        first.get_or_insert(cont.clone());
                        a.extend(stmts.iter().filter(|x| matches!(x.stmt, Stmt::Fact(_))).map(|x| x.text.clone()));
                    }
                    Section::Expect { cont, items, .. } => {
                        first.get_or_insert(cont.clone());
                        a.extend(items.iter().filter(|i| !i.neg).map(|i| format!("{}.", i.atom)));
                    }
                    _ => {}
                }
            }
            (a, cont.map(str::to_string).or(first).unwrap_or_else(|| "trunk".into()))
        }
    };
    let (built, view, witness) = open_view(world, &cont, false)?;
    let (model, _) = check_view(world, &built, &view, &witness)?;
    let cert = Certifier::new(&view);
    // Base facts: their status as claim-set content would have it (entailed, refuted, open or alleged).
    let base: Vec<Src> = facts
        .iter()
        .filter(|f| matches!(&f.stmt, Stmt::Fact(a) if view.pred(&a.pred).is_some_and(|p| !view.preds[p].derived)))
        .cloned()
        .collect();
    let probe = ClaimSet {
        owner: n,
        name: "attestation".into(),
        cont: cont.clone(),
        standing: Standing::Unsettled,
        entities: vec![],
        facts: base.clone(),
    };
    let statuses =
        crate::claims::statuses(&cert, &model, &witness, &probe, &mut None).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let mut results = vec![];
    let mut s = format!(
        "attestation of entry {n}, artifact {artifact} ({}), by {who}, against {cont} at head {}\n",
        art.stance,
        world.canon.head()
    );
    for f in &facts {
        let Stmt::Fact(a) = &f.stmt else { continue };
        let atom = a.to_string();
        // 1. Asserted by this contribution.
        let by_it = asserted.contains(&f.text);
        // 2. Already in canon before it: stated, as written, by an earlier entry in this continuity's view.
        let mut before: Vec<u32> = world.canon.owners(&built, &atom).into_iter().filter(|&o| o < n).collect();
        before.dedup();
        // 3. Derivable: in the model of the current canon, not hanging on a witness value; proved with a certificate.
        let st = base.iter().position(|b| b.text == f.text).map(|k| &statuses[k]);
        let (derivable, note): (Option<&str>, String) = match st {
            Some(st) => match (st.status.as_str(), st.assurance.as_deref()) {
                ("entailed", Some(x)) => (Some(if x == "proved" { "proved" } else { "checked" }), st.note.clone()),
                _ => (None, st.note.clone()),
            },
            None => derived_status(&cert, &model, a),
        };
        let conflicting = st.is_some_and(|st| st.status == "refuted");
        let verdict = if conflicting {
            "conflicting"
        } else if by_it || !before.is_empty() || derivable.is_some() {
            "covered"
        } else {
            "uncovered"
        };
        let mut basis: Vec<String> = vec![];
        if by_it {
            basis.push("asserted by this contribution".into());
        }
        if !before.is_empty() {
            basis.push(format!("in canon before it (entry {})", before.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(", ")));
        }
        if let Some(x) = derivable {
            basis.push(format!("derivable ({x})"));
        }
        if basis.is_empty() {
            basis.push("none of these".into());
        }
        s += &format!("  {}  {verdict}: {}    [{note}]\n", f.text, basis.join("; "));
        results.push(json!({
            "fact": f.text, "result": verdict, "asserted_by_contribution": by_it, "in_canon_before": before,
            "derivable": derivable, "basis": basis, "status_in_canon": st.map(|x| x.status.clone()), "note": note
        }));
    }
    s += "assurance: attested. The extraction is the reviewer's judgement; only this comparison is mechanical.\n";
    let rec = json!({
        "entry": n, "artifact": artifact, "artifact_sha256": art.sha256, "reviewer": who, "assurance": "attested",
        "continuity": cont, "head": world.canon.head(), "results": results,
        "note": "The extraction is a judgement by the reviewer; only the comparison is mechanical."
    });
    let dir = st.dir.join("log").join(format!("{n:06}")).join("attestations");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let k =
        std::fs::read_dir(&dir).map_err(|e| e.to_string())?.flatten().filter(|e| !e.file_name().to_string_lossy().starts_with('.')).count()
            + 1;
    store::write_atomic(&dir.join(format!("{k:03}.json")), store::to_json(&rec).as_bytes())?;
    Ok((s, rec))
}

/// Whether a fact of a derived predicate is derivable in the current canon: `proved` with a certificate, `checked`
/// when it holds and does not hang on a witness value, otherwise not (and the note says why).
fn derived_status(cert: &Certifier, model: &loreproof_kernel::Model, a: &syntax::Atom) -> (Option<&'static str>, String) {
    let view = cert.view;
    let Some(goal) = just::resolve(view, a) else { return (None, format!("{a} does not fit the vocabulary")) };
    let args: Vec<String> = a.args.iter().map(|t| t.to_string()).collect();
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    match model.lookup(&a.pred, &refs) {
        Some((p, row)) => {
            let j = just::justify(model, p, row);
            if cert.for_just(&j, &goal, false, "attested").or_else(|| cert.search(&goal, false, "attested")).is_some() {
                (Some("proved"), "derived in canon, with a certificate".into())
            } else if !j.flags.witness_dependent {
                (Some("checked"), "derived in canon".into())
            } else {
                (None, "may hold or not depending on values canon leaves open".into())
            }
        }
        None => (None, "not derived in canon".into()),
    }
}
