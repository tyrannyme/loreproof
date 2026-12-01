//! Computed status of claim-set content (system spec 6). Claim-set content is never part of a view: each
//! status that needs a hypothetical addition is computed on a throwaway view that is checked and discarded.
use crate::canon::ClaimSet;
use crate::contrib::Standing;
use crate::just::{self, Sym};
use crate::prover::Certifier;
use crate::report;
use crate::search::Search;
use loreproof_kernel::check::{Dom, RAtom, Ty, View, T};
use loreproof_kernel::syntax::{Atom, Stmt, Term};
use loreproof_kernel::{Error, Model, Violation};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactStatus {
    pub fact: String,
    /// `alleged`, `entailed`, `refuted` or `open`.
    pub status: String,
    /// `proved` or `checked` for entailed and refuted facts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assurance: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hangs_on: Vec<String>,
    pub note: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub ill_formed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimReport {
    pub claim_set: String,
    pub entry: u32,
    pub continuity: String,
    pub declared_in: String,
    pub standing: Standing,
    /// Whether the declared standing holds here (enforced only where it was declared).
    pub standing_holds: bool,
    pub facts: Vec<FactStatus>,
}

/// The one wording for a fact that some completion of the unknowns may make true and another not.
const OPEN_NOTE: &str = "may hold or not depending on values canon leaves open";

fn status(fact: &str, s: &str, assurance: Option<&str>, hangs: Vec<String>, note: impl Into<String>) -> FactStatus {
    FactStatus {
        fact: fact.into(),
        status: s.into(),
        assurance: assurance.map(str::to_string),
        hangs_on: hangs,
        note: note.into(),
        ill_formed: false,
    }
}

/// A ground fact over a base predicate of the view, resolved: the kernel's static rules for a fact (kernel spec 2.6,
/// items 2 to 4: declared names, arity, column types, base predicate), checked here for one fact so that it can be
/// added to an already checked view.
pub fn base_fact(view: &View, a: &Atom) -> Option<RAtom> {
    let p = view.pred(&a.pred)?;
    let pred = &view.preds[p];
    if pred.derived || pred.constraint || pred.cols.len() != a.args.len() {
        return None;
    }
    let args = a.args.iter().zip(&pred.cols).map(|(t, ty)| match (t, ty) {
        (Term::Ent(e), Ty::Sort(k)) => view.ent(e).filter(|&x| view.ents[x].1 == *k).map(|x| T::Const(x as i64)),
        (Term::Int(n), ty) if ty.numeric() => Some(T::Const(*n)),
        _ => None,
    });
    Some(RAtom { pred: p, args: args.collect::<Option<_>>()? })
}

/// Statuses of a claim set's content in a continuity whose view (through its certifier), model and witness are given.
/// `hyp` is a copy of the view kept for hypothetical additions: each fact is added to it, checked, and removed, so
/// the view is never parsed or resolved again (and claim-set content never stays in a view).
pub fn statuses(
    cert: &Certifier,
    model: &Model,
    witness: &BTreeMap<String, String>,
    cs: &ClaimSet,
    hyp: &mut Option<View>,
) -> Result<Vec<FactStatus>, Error> {
    let view = cert.view;
    let mut out = vec![];
    for src in &cs.facts {
        let Stmt::Fact(a) = &src.stmt else { continue };
        let atom = src.text.trim_end_matches('.').to_string();
        // Alleged: names an entity this continuity's canon does not have.
        let missing: Vec<&str> =
            a.args.iter().filter_map(|t| if let Term::Ent(e) = t { view.ent(e).is_none().then_some(e.as_str()) } else { None }).collect();
        if !missing.is_empty() {
            let inside = missing.iter().all(|m| cs.entities.iter().any(|e| e.0 == *m));
            let what = if inside {
                "declared only inside the claim set: canon has no such thing"
            } else {
                "which this continuity's canon does not have"
            };
            let mut st = status(&atom, "alleged", None, vec![], format!("names {}, {what}", missing.join(", ")));
            // An alleged fact must still fit the vocabulary.
            if view.pred(&a.pred).is_none_or(|p| view.preds[p].derived || view.preds[p].cols.len() != a.args.len()) {
                st.ill_formed = true;
                st.note = format!("{}/{} is not a base predicate of the vocabulary", a.pred, a.args.len());
            }
            out.push(st);
            continue;
        }
        let Some(ra) = base_fact(view, a) else {
            let mut st = status(&atom, "open", None, vec![], format!("{} does not fit the vocabulary as a base fact", src.text));
            st.ill_formed = true;
            out.push(st);
            continue;
        };
        let args: Vec<String> = a.args.iter().map(|t| t.to_string()).collect();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        // The unknowns of facts that may match it, read from the view, not the witness: a fact one of whose
        // completions it is gets the same report whatever value the stored witness holds (spec 5, item 3).
        let maybe = unknowns_matching(view, &ra);
        let open_on = |hangs: Vec<String>| status(&atom, "open", None, hangs, OPEN_NOTE);
        out.push(match model.lookup(&a.pred, &refs) {
            Some((p, row)) => {
                let j = just::justify(model, p, row);
                if j.flags.witness_dependent {
                    open_on(maybe)
                } else {
                    let proved = cert.for_just(&j, &ra, false, "entailed").or_else(|| cert.search(&ra, false, "entailed")).is_some();
                    status(&atom, "entailed", Some(if proved { "proved" } else { "checked" }), vec![], "stated in canon")
                }
            }
            None => {
                let hv = hyp.get_or_insert_with(|| view.clone());
                hv.facts.push(ra.clone());
                let h = hypothetical(cert, hv, witness, &atom, &ra);
                hv.facts.pop();
                let h = h?;
                if maybe.is_empty() || (h.status == "refuted" && h.assurance.as_deref() == Some("proved")) {
                    h
                } else {
                    open_on(maybe)
                }
            }
        });
    }
    Ok(out)
}

/// The unknowns of the facts of the view that may match a ground atom, sorted.
fn unknowns_matching(view: &View, ra: &RAtom) -> Vec<String> {
    let mut out: Vec<String> = view
        .facts
        .iter()
        .filter(|f| just::has_unknown(f) && view.may_match(f, ra))
        .flat_map(|f| f.args.iter().filter_map(|t| if let T::Unk(u) = t { Some(view.unks[*u].name.clone()) } else { None }))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// Status of a fact not in the model, given `hv`: the view with the fact added (spec 6, `refuted`).
fn hypothetical(base: &Certifier, hv: &View, witness: &BTreeMap<String, String>, atom: &str, ra: &RAtom) -> Result<FactStatus, Error> {
    // The unknowns of facts that may match it: under another witness it might hold.
    let mut hangs = unknowns_matching(base.view, ra);
    let cert = Certifier::sharing(hv, base);
    let (model, vs) = just::check(hv, witness)?;
    let mut contradictions = vec![];
    for v in vs.iter().filter(|v| just::is_world(v)) {
        let j = just::justify(&model, v.pred, v.row);
        if j.open_absences(hv).is_empty() {
            let Sym::Atom(goal) = &j.sym[0] else { continue };
            if cert.for_just(&j, goal, true, "refutation").or_else(|| cert.search(goal, true, "refutation")).is_some() {
                return Ok(status(atom, "refuted", Some("proved"), vec![], format!("adding it violates {}", j.root(hv))));
            }
            contradictions.push(j);
        }
    }
    if let Some(j) = contradictions.iter().find(|j| !j.flags.witness_dependent) {
        return Ok(status(atom, "refuted", Some("checked"), vec![], format!("adding it violates {}", j.root(hv))));
    }
    if contradictions.is_empty() {
        let note = if vs.is_empty() {
            "neither stated nor contradicted by canon"
        } else {
            "conflicts only with something canon has not recorded (missing)"
        };
        return Ok(status(atom, "open", None, hangs, note));
    }
    // Every contradiction hangs on the witness: search for one under which the fact fits.
    for j in &contradictions {
        hangs.extend(j.hangs_on(hv));
    }
    hangs.sort();
    hangs.dedup();
    let none = |_: &Violation| false;
    let f = Search { view: hv, start: witness, fixed: &BTreeMap::new(), hard: &just::is_world, soft: &none, budget: 16 }.run()?;
    if f.found {
        return Ok(status(
            atom,
            "open",
            None,
            hangs,
            "conflicts under some values of the unknowns and not others; another completion admits it",
        ));
    }
    let (model, vs) = just::check(hv, &f.witness)?;
    let persists =
        vs.iter().filter(|v| just::is_world(v)).map(|v| just::justify(&model, v.pred, v.row)).find(|j| j.open_absences(hv).is_empty());
    Ok(match persists {
        Some(j) => {
            let shown = report::shown_root(hv, &j, &report::Taint::of(&cert, &j));
            status(atom, "refuted", Some("checked"), vec![], format!("adding it violates {shown}, and no witness search removed it"))
        }
        None => status(atom, "open", None, hangs, "conflicts only with something canon has not recorded (missing)"),
    })
}

/// Whether the statuses satisfy a declared standing.
pub fn standing_holds(s: Standing, facts: &[FactStatus]) -> bool {
    match s {
        Standing::Accurate => facts.iter().all(|f| f.status == "entailed"),
        Standing::Mistaken => facts.iter().any(|f| f.status == "refuted"),
        Standing::Unsettled => true,
    }
}

/// Whether a sealed unknown's domain includes an entity (for `brief`).
pub fn candidate_of(view: &View, entity: &str) -> Vec<(String, bool)> {
    let Some(id) = view.ent(entity) else { return vec![] };
    view.unks.iter().filter(|u| matches!(&u.dom, Dom::Set(s) if s.contains(&(id as i64)))).map(|u| (u.name.clone(), u.sealed)).collect()
}
