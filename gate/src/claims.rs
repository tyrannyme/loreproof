//! Computed status of claim-set content (system spec 6.2). Claim-set content is never part of a view: each
//! status that needs a hypothetical addition is computed on a throwaway view that is checked and discarded.
use crate::canon::ClaimSet;
use crate::contrib::{Claim, Standing};
use crate::just::{self, Sym};
use crate::prover::Certifier;
use crate::report;
use crate::search::Search;
use crate::text::Text;
use loreproof_kernel::syntax::{self, Atom, Term};
use loreproof_kernel::{Dom, RAtom, View, T};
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
    /// Those of `hangs_on` that are choices (spec 5.5).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub choices: Vec<String>,
    pub note: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub ill_formed: bool,
    /// A conditional that is `entailed` only because a condition is refuted: reported `entailed (vacuously)` (spec 6.2).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub vacuously: bool,
    /// The certificates behind `proved`, each accepted by the kernel: against the view (an entailed atom), the view
    /// with the line's atom added (a refutation), or the view with a wrapper constraint `lp_guard` or `lp_absent` (an
    /// order, an identity, an absence).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub certificates: Vec<String>,
}

impl FactStatus {
    /// What it hangs on, in words, choices said to be choices.
    pub fn hangs_text(&self) -> String {
        crate::open::hangs_words(&self.hangs_on, &|n| self.choices.iter().any(|c| c == n))
    }
    /// The status as reported: `entailed (vacuously)` for a conditional entailed only through a refuted condition.
    pub fn word(&self) -> String {
        if self.vacuously {
            format!("{} (vacuously)", self.status)
        } else {
            self.status.clone()
        }
    }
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
    /// The facts `claim_from(S, T)` and `claim_until(S, T)` of the continuity, as written (spec 6.1).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub held: Vec<String>,
    /// Computed only for a claim set declared `mistaken` none of whose lines is refuted: whether the claim set as a
    /// whole is untenable with a certificate (spec 6.3, 6.4), which supports that standing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub untenable: Option<String>,
}

/// The wording for a fact whose addition leaves no choice combination reachable under the stored witness.
const NO_REACH: &str = "adding it leaves no choice combination reachable under the values found for the unknowns; that is not a contradiction, and under other values some may be";

/// The one wording for a fact that some completion of the unknowns, or some choice assignment, may make true and another
/// not.
const OPEN_NOTE: &str = "may hold or not depending on values canon leaves open";

fn status(fact: &str, s: &str, assurance: Option<&str>, hangs: Vec<String>, note: impl Into<String>) -> FactStatus {
    FactStatus {
        fact: fact.into(),
        status: s.into(),
        assurance: assurance.map(str::to_string),
        hangs_on: hangs,
        choices: vec![],
        note: note.into(),
        ill_formed: false,
        vacuously: false,
        certificates: vec![],
    }
}

/// A status with the certificates behind it.
fn certified(mut st: FactStatus, certs: impl IntoIterator<Item = String>) -> FactStatus {
    st.certificates.extend(certs);
    st.certificates.sort();
    st.certificates.dedup();
    st
}

/// Whether a justification of a ground row holds whatever the witness and the choice assignment (kernel spec 3.4,
/// 3.5): by the kernel's flags, or because it holds as written for every completion (`Certifier::everywhere`) and
/// its root, as written, is that ground row (a fact with an unknown that the witness maps to it is not).
fn fixed(cert: &Certifier, j: &just::Just) -> bool {
    let ground = matches!(&j.sym[0], Sym::Atom(a) if !just::has_sym(a));
    jointly(cert, j, ground)
}

/// Whether a violation's justification holds whatever the witness and the choice assignment: by the kernel's flags, or
/// as written for every completion (its atom may name unknowns: it is a violation for every value).
fn violated_everywhere(cert: &Certifier, j: &just::Just) -> bool {
    jointly(cert, j, true)
}

/// Whether a justification holds under every witness and every choice assignment together. The kernel's two flags are
/// each about one of them: a fact stated both as `mark(?c)` and as `mark(?u)` holds under every assignment for this
/// witness, and under every witness for this assignment, but not under every pair. So with choices each fact must hold
/// by a source with no symbol, or by one with no choice whose form as written holds for every completion
/// (`Certifier::everywhere`); `as_written` says whether that form may be relied on (the root, as written, is the row).
fn jointly(cert: &Certifier, j: &just::Just, as_written: bool) -> bool {
    if j.flags.choice_dependent {
        return false;
    }
    let view = cert.view;
    if view.choices().is_empty() {
        return !j.flags.witness_dependent || (as_written && cert.everywhere(j));
    }
    let choice = |a: &RAtom| a.args.iter().any(|t| matches!(t, T::Sym(k, _) if crate::open::is_choice(view, *k)));
    let (mut literal, mut solid) = (true, true);
    for (i, n) in j.tree.nodes.iter().enumerate() {
        if let loreproof_explain::Node::Fact { sources, .. } = n {
            let lit = sources.iter().any(|s| !just::has_sym(s));
            literal &= lit;
            solid &= lit || matches!(&j.sym[i], Sym::Atom(a) if !choice(a));
        }
    }
    solid && ((!j.flags.witness_dependent && literal) || (as_written && cert.everywhere(j)))
}

/// A fact over a base predicate of the view, resolved: the kernel's static rules for a fact (kernel spec 2.7, items 2
/// to 4: declared names, arity, column types, base predicate), checked here for one fact so that it can be added to an
/// already checked view. Its terms may be unknowns and choices the view declares, with offsets (spec 6.2).
pub fn base_fact(view: &View, a: &Atom) -> Option<RAtom> {
    let ra = just::resolve(view, a)?;
    let pred = &view.preds()[ra.pred];
    (!pred.derived && !pred.constraint).then_some(ra)
}

/// The unknowns and choices a claim atom mentions, by name, sorted.
fn syms_of(a: &Atom) -> Vec<String> {
    let mut out: Vec<String> =
        a.args.iter().filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u.clone()) } else { None }).collect();
    out.sort();
    out.dedup();
    out
}

/// The unknowns and choices a claim atom mentions that the view does not declare: a claim set declares none of its own
/// (spec 3.2, 6.2).
fn undeclared(view: &View, a: &Atom) -> Vec<String> {
    syms_of(a).into_iter().filter(|u| view.sym(u).is_none()).collect()
}

/// What hypothetical additions share in one continuity (spec 6.2): a copy of the view that each fact is added to,
/// checked with and taken out of, and the facts known to be addable without any world violation (`prescreen`).
#[derive(Default)]
pub struct Hyp {
    clean: std::collections::BTreeSet<String>,
}

/// A claim line's base fact as a statement to add to a view hypothetically (`View::with` checks it statically).
fn claim_fact(a: &Atom) -> loreproof_kernel::syntax::Located {
    let at = loreproof_kernel::syntax::Pos { file: std::sync::Arc::from("claim"), line: 1 };
    loreproof_kernel::syntax::Located { stmt: loreproof_kernel::syntax::Stmt::Fact(a.clone()), at }
}

/// The base atoms of a claim line.
fn atoms_of(c: &Claim) -> Vec<&Atom> {
    match c {
        Claim::Atom(a) | Claim::Not(a) => vec![a],
        Claim::Or(xs) => xs.iter().collect(),
        Claim::If(c, conds) => std::iter::once(c).chain(conds.iter().map(|x| &x.1)).collect(),
        Claim::Same(..) | Claim::NotSame(..) => vec![],
    }
}

/// Checks together every fact that the claim lines of `sets` would add hypothetically, when one check says as much as
/// one per fact: no world constraint depends on any of their predicates through an odd number of negations, and no
/// `unreachable` statement depends on them at all. Then each world constraint can only gain violations as facts are
/// added, under every assignment, so if all of them together violate none, none alone does; they are recorded in
/// `hyp` as needing no check of their own. Otherwise nothing is recorded, and each is checked alone.
pub fn prescreen(view: &View, model: &Model, witness: &BTreeMap<String, String>, sets: &[&ClaimSet], hyp: &mut Hyp) -> Result<(), Error> {
    let mut add: BTreeMap<String, (RAtom, &Atom)> = BTreeMap::new();
    for cs in sets {
        for l in &cs.lines {
            for a in atoms_of(&l.claim) {
                let Some(ra) = base_fact(view, a).filter(|ra| !just::has_sym(ra)) else { continue };
                let args: Vec<String> = a.args.iter().map(|t| t.text()).collect();
                let refs: Vec<&str> = args.iter().map(String::as_str).collect();
                if loreproof_explain::text::lookup(model, &a.pred, &refs).is_none() {
                    add.insert(a.text(), (ra, a));
                }
            }
        }
    }
    if add.len() < 2 {
        return Ok(());
    }
    let polarity = crate::authority::polarities(view.statements().iter().map(|l| &l.stmt));
    let unreachable: Vec<usize> = (0..view.preds().len()).filter(|&p| view.preds()[p].unreachable).collect();
    for (ra, _) in add.values() {
        let name = &view.preds()[ra.pred].name;
        if polarity.get(name).is_some_and(|(_, neg)| !neg.is_empty())
            || unreachable.iter().any(|&u| just::base_deps(view, u).contains(&ra.pred))
        {
            return Ok(());
        }
    }
    let hv = view.with(add.values().map(|(_, a)| claim_fact(a)))?;
    let u = just::check_hard(&hv, witness, &just::is_world)?;
    if !u.violations.iter().any(just::is_world) {
        hyp.clean = add.into_keys().collect();
    }
    Ok(())
}

/// Statuses of a claim set's lines in a continuity whose view (through its certifier), model and witness are given
/// (spec 6.2, 6.3). Standing is computed over lines. `hyp` holds a copy of the view kept for hypothetical additions: each fact is
/// added to it, checked, and removed, so the view is never parsed or resolved again (and claim-set content never stays
/// in a view). Every status is read from the view, never from the value the stored witness gives an unknown, so the
/// wording is the same for every candidate.
pub fn statuses(
    cert: &Certifier,
    model: &Model,
    witness: &BTreeMap<String, String>,
    cs: &ClaimSet,
    hyp: &mut Hyp,
) -> Result<Vec<FactStatus>, Error> {
    let mut out = vec![];
    for l in &cs.lines {
        let st = match &l.claim {
            Claim::Atom(a) => {
                let st = atom_status(cert, model, witness, cs, a, hyp)?;
                // A plain claim is a base fact, or an atom of a derived predicate, which is entailed or open, never
                // refuted (spec 6.2).
                let derived = cert.view.pred(&a.pred).is_some_and(|p| cert.view.preds()[p].derived && !cert.view.preds()[p].constraint);
                if st.status != "alleged" && !derived && base_fact(cert.view, a).is_none() {
                    let mut st = status("", "open", None, vec![], format!("{a}. does not fit the vocabulary as a base fact", a = a.text()));
                    st.ill_formed = true;
                    st
                } else {
                    st
                }
            }
            Claim::Not(a) => not_status(cert, model, witness, cs, a, hyp)?,
            // An identity line has no status of its own: it takes effect when the claim set is supposed (spec 6.2, 6.4).
            Claim::Same(..) => status(
                "",
                "identity",
                None,
                vec![],
                "no status of its own: it takes effect when the claim set is supposed true (loreproof suppose)",
            ),
            Claim::NotSame(x, y) => not_same_status(cert.view, x, y),
            Claim::Or(xs) => {
                let mut parts = vec![];
                for a in xs {
                    parts.push(atom_status(cert, model, witness, cs, a, hyp)?);
                }
                let shown: Vec<String> = xs.iter().map(|a| a.text()).collect();
                or_status(&parts, &shown)
            }
            Claim::If(c, conds) => {
                let concl = atom_status(cert, model, witness, cs, c, hyp)?;
                let mut parts = vec![];
                for (neg, a) in conds {
                    parts.push(if *neg {
                        not_status(cert, model, witness, cs, a, hyp)?
                    } else {
                        atom_status(cert, model, witness, cs, a, hyp)?
                    });
                }
                let shown: Vec<String> = conds.iter().map(|(n, a)| format!("{}{a}", if *n { "not " } else { "" }, a = a.text())).collect();
                if_status(&concl, &c.text(), &parts, &shown)
            }
        };
        let choices =
            st.hangs_on.iter().filter(|n| cert.view.sym(n).is_some_and(|k| crate::open::is_choice(cert.view, k))).cloned().collect();
        out.push(FactStatus { fact: l.text.clone(), choices, ..st });
    }
    Ok(out)
}

fn proved_if(all: bool) -> Option<&'static str> {
    Some(if all { "proved" } else { "checked" })
}

fn union_hangs(parts: &[&FactStatus]) -> Vec<String> {
    let mut h: Vec<String> = parts.iter().flat_map(|p| p.hangs_on.iter().cloned()).collect();
    h.sort();
    h.dedup();
    h
}

/// `atom or atom`: entailed when any disjunct is, refuted when all are, otherwise open.
fn or_status(parts: &[FactStatus], shown: &[String]) -> FactStatus {
    if parts.iter().all(|p| p.status == "alleged") {
        return status("", "alleged", None, vec![], "every disjunct names something declared only inside the claim set");
    }
    let mut ill = status("", "open", None, vec![], "");
    if let Some(p) = parts.iter().find(|p| p.ill_formed) {
        ill.note.clone_from(&p.note);
        ill.ill_formed = true;
        return ill;
    }
    if let Some(k) = (0..parts.len()).find(|&k| parts[k].status == "entailed" && parts[k].assurance.as_deref() == Some("proved")) {
        let st = status("", "entailed", Some("proved"), vec![], format!("its disjunct {} is entailed", shown[k]));
        return certified(st, parts[k].certificates.clone());
    }
    if let Some(k) = (0..parts.len()).find(|&k| parts[k].status == "entailed") {
        return status("", "entailed", Some("checked"), vec![], format!("its disjunct {} is entailed", shown[k]));
    }
    if parts.iter().all(|p| p.status == "refuted") {
        let all = parts.iter().all(|p| p.assurance.as_deref() == Some("proved"));
        let certs: Vec<String> = if all { parts.iter().flat_map(|p| p.certificates.clone()).collect() } else { vec![] };
        return certified(status("", "refuted", proved_if(all), vec![], "every disjunct is refuted"), certs);
    }
    let open: Vec<&FactStatus> = parts.iter().filter(|p| p.status != "refuted").collect();
    let hangs = union_hangs(&open);
    let note = if hangs.is_empty() { "no disjunct is entailed, and not every one is refuted" } else { OPEN_NOTE };
    status("", "open", None, hangs, note)
}

/// `atom if conditions`, read as material implication: entailed when the conclusion is entailed, and entailed
/// (vacuously) when it is not but some condition is refuted; refuted when every condition is entailed and the conclusion
/// is refuted; otherwise open (spec 6.2).
fn if_status(concl: &FactStatus, concl_text: &str, conds: &[FactStatus], shown: &[String]) -> FactStatus {
    let all: Vec<&FactStatus> = std::iter::once(concl).chain(conds).collect();
    if all.iter().all(|p| p.status == "alleged") {
        return status("", "alleged", None, vec![], "every atom names something declared only inside the claim set");
    }
    if let Some(p) = all.iter().find(|p| p.ill_formed) {
        let mut st = status("", "open", None, vec![], p.note.clone());
        st.ill_formed = true;
        return st;
    }
    let proved = |p: &FactStatus| p.assurance.as_deref() == Some("proved");
    let refuted_cond = (0..conds.len()).filter(|&k| conds[k].status == "refuted");
    let best_cond = refuted_cond.clone().find(|&k| proved(&conds[k])).or(refuted_cond.clone().next());
    if concl.status == "entailed" {
        let st = status("", "entailed", proved_if(proved(concl)), vec![], format!("its conclusion {concl_text} is entailed"));
        return certified(st, concl.certificates.clone());
    }
    if let Some(k) = best_cond {
        let mut st = status(
            "",
            "entailed",
            proved_if(proved(&conds[k])),
            vec![],
            format!(
                "entailed (vacuously): its condition {} is refuted, so the conditional holds only in that thin sense; its conclusion is not entailed",
                shown[k]
            ),
        );
        st.vacuously = true;
        return certified(st, conds[k].certificates.clone());
    }
    if conds.iter().all(|c| c.status == "entailed") && concl.status == "refuted" {
        let all_p = proved(concl) && conds.iter().all(proved);
        let st = status(
            "",
            "refuted",
            proved_if(all_p),
            vec![],
            format!("every condition is entailed and its conclusion {concl_text} is refuted"),
        );
        let certs: Vec<String> =
            if all_p { std::iter::once(concl).chain(conds).flat_map(|p| p.certificates.clone()).collect() } else { vec![] };
        return certified(st, certs);
    }
    let open: Vec<&FactStatus> = all.into_iter().filter(|p| p.status == "open").collect();
    let hangs = union_hangs(&open);
    let note = if hangs.is_empty() {
        "neither its conclusion is entailed nor a condition refuted, and not every condition holds"
    } else {
        OPEN_NOTE
    };
    status("", "open", None, hangs, note)
}

/// `not same e1 = e2` (spec 6.2): `refuted` when canon states the identity, with the kernel-verified certificate of the
/// guard `e1 = e2` (each name read as its representative); otherwise no status of its own.
fn not_same_status(view: &View, x: &str, y: &str) -> FactStatus {
    let joined = matches!((view.ent(x), view.ent(y)), (Some(a), Some(b)) if a == b);
    if !joined {
        return status(
            "",
            "identity",
            None,
            vec![],
            "no status of its own: canon does not state that the two names are one; it takes effect when the claim set is supposed true (loreproof suppose)",
        );
    }
    let c = wrapper_certificate(view, &format!("{x} = {y}"));
    certified(status("", "refuted", proved_if(c.is_some()), vec![], format!("canon states that {x} and {y} are one (same)")), c)
}

/// A certificate that a guard holds for every admissible completion: a proof of the wrapper constraint
/// `constraint lp_guard() :- GUARD.` over the view with it added, found by the certificate search and verified by the
/// kernel (constraints change nothing else).
fn wrapper_certificate(view: &View, guard: &str) -> Option<String> {
    let extra = syntax::parse_view("guard", format!("constraint lp_guard() :- {guard}.").as_bytes()).ok()?;
    let v = view.with(extra).ok()?;
    let goal = RAtom { pred: v.pred("lp_guard")?, args: vec![] };
    Certifier::new(&v).search(&goal, true, "order")
}

/// The guard that a `before(A, B, G)` line states, `A + G <= B`, with offset terms written as sums (a guard has no
/// offset terms, kernel spec 2.3); `None` when the gap is not an integer.
fn before_guard(a: &Atom) -> Option<String> {
    let t = |x: &Term| match x {
        Term::Off(u, n) if *n < 0 => format!("{u} - {}", n.unsigned_abs()),
        Term::Off(u, n) => format!("{u} + {n}"),
        other => other.text(),
    };
    let Term::Int(g) = a.args.get(2)? else { return None };
    let gap = if *g < 0 { format!(" - {}", g.unsigned_abs()) } else { format!(" + {g}") };
    Some(format!("{}{gap} <= {}", t(&a.args[0]), t(&a.args[1])))
}

/// The entities an atom names that this continuity's canon does not have, and whether all are declared in the claim set.
fn alleged(view: &View, cs: &ClaimSet, a: &Atom) -> Option<FactStatus> {
    let missing: Vec<&str> =
        a.args.iter().filter_map(|t| if let Term::Ent(e) = t { view.ent(e).is_none().then_some(e.as_str()) } else { None }).collect();
    if missing.is_empty() {
        return None;
    }
    let inside = missing.iter().all(|m| cs.entities.iter().any(|e| e.0 == *m));
    let what =
        if inside { "declared only inside the claim set: canon has no such thing" } else { "which this continuity's canon does not have" };
    let mut st = status("", "alleged", None, vec![], format!("names {}, {what}", missing.join(", ")));
    // An alleged atom must still fit the vocabulary.
    if view.pred(&a.pred).is_none_or(|p| view.preds()[p].constraint || view.preds()[p].cols.len() != a.args.len()) {
        st.ill_formed = true;
        st.note = format!("{}/{} is not a predicate of the vocabulary", a.pred, a.args.len());
    }
    Some(st)
}

/// The unknowns of the unknown-bearing facts of the base predicates a derived predicate depends on, sorted: what its
/// truth may hang on, read from the view.
fn derived_unknowns(view: &View, pred: usize) -> Vec<String> {
    let deps = just::base_deps(view, pred);
    let mut out: Vec<String> = view
        .facts()
        .iter()
        .filter(|f| deps.contains(&f.pred) && just::has_sym(f))
        .flat_map(|f| f.args.iter().filter_map(|t| if let T::Sym(u, _) = t { Some(view.syms()[*u].name.clone()) } else { None }))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// Status of one positive atom (spec 6.2): `alleged`, `entailed`, `refuted` or `open`.
fn atom_status(
    cert: &Certifier,
    model: &Model,
    witness: &BTreeMap<String, String>,
    cs: &ClaimSet,
    a: &Atom,
    hyp: &mut Hyp,
) -> Result<FactStatus, Error> {
    let view = cert.view;
    let atom = a.text();
    if let Some(st) = alleged(view, cs, a) {
        return Ok(st);
    }
    let missing = undeclared(view, a);
    if !missing.is_empty() {
        let mut st = status(
            &atom,
            "open",
            None,
            vec![],
            format!(
                "{atom} mentions {}, which this continuity's view does not declare: a claim line may mention only unknowns and choices canon declares, and a claim set declares none of its own",
                missing.join(", ")
            ),
        );
        st.ill_formed = true;
        return Ok(st);
    }
    if !syms_of(a).is_empty() {
        return dated_status(cert, witness, a);
    }
    let args: Vec<String> = a.args.iter().map(|t| t.text()).collect();
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let Some(ra) = base_fact(view, a) else {
        // A derived atom: entailed when canon derives it in every completion; it cannot be added, so not refuted.
        let Some(goal) = just::resolve(view, a).filter(|g| !view.preds()[g.pred].constraint) else {
            let mut st = status(&atom, "open", None, vec![], format!("{atom} does not fit the vocabulary"));
            st.ill_formed = true;
            return Ok(st);
        };
        let hangs = derived_unknowns(view, goal.pred);
        if let Some((p, row)) = loreproof_explain::text::lookup(model, &a.pred, &refs) {
            let j = just::justify(model, p, row);
            let c = cert.for_just(&j, &goal, false, "entailed").or_else(|| cert.search(&goal, false, "entailed"));
            if c.is_some() || fixed(cert, &j) {
                return Ok(certified(status(&atom, "entailed", proved_if(c.is_some()), vec![], "derived in canon"), c));
            }
        }
        return Ok(if hangs.is_empty() {
            status(&atom, "open", None, vec![], "not derived in canon, which is open: a later fact could derive it")
        } else {
            status(&atom, "open", None, hangs, OPEN_NOTE)
        });
    };
    // The unknowns of facts that may match it, read from the view, not the witness: a fact one of whose
    // completions it is gets the same report whatever value the stored witness holds (spec 13.1).
    let maybe = unknowns_matching(view, &ra);
    let open_on = |hangs: Vec<String>| status(&atom, "open", None, hangs, OPEN_NOTE);
    Ok(match loreproof_explain::text::lookup(model, &a.pred, &refs) {
        Some((p, row)) => {
            let j = just::justify(model, p, row);
            if !fixed(cert, &j) {
                open_on(maybe)
            } else {
                let c = cert.for_just(&j, &ra, false, "entailed").or_else(|| cert.search(&ra, false, "entailed"));
                certified(status(&atom, "entailed", proved_if(c.is_some()), vec![], "stated in canon"), c)
            }
        }
        None => {
            let h = if hyp.clean.contains(&atom) {
                status(&atom, "open", None, unknowns_matching(view, &ra), "neither stated nor contradicted by canon")
            } else {
                // The view with the fact added, through the kernel's static checks; claim-set content never stays in a view.
                let hv = view.with([claim_fact(a)])?;
                hypothetical(cert, &hv, witness, &atom, &ra)?
            };
            if maybe.is_empty() || (h.status == "refuted" && h.assurance.as_deref() == Some("proved")) {
                h
            } else {
                open_on(maybe)
            }
        }
    })
}

/// Status of an atom that mentions canon's unknowns or choices, with offsets (spec 6.2):
/// `entailed` or `refuted` only when that holds for every admissible value (a certificate, or a justification that does
/// not hang on them); otherwise `open`, naming the unknowns. A `before` line is entailed when the order it states
/// follows from the domains and `before` facts. The atom is added only to a throwaway view, so it constrains nothing.
fn dated_status(cert: &Certifier, witness: &BTreeMap<String, String>, a: &Atom) -> Result<FactStatus, Error> {
    let view = cert.view;
    let atom = a.text();
    let mine = syms_of(a);
    let open = |mut hangs: Vec<String>, note: &str| {
        hangs.extend(mine.iter().cloned());
        hangs.sort();
        hangs.dedup();
        status(&atom, "open", None, hangs, note)
    };
    let Some(ra) = just::resolve(view, a).filter(|g| !view.preds()[g.pred].constraint) else {
        let mut st = status(&atom, "open", None, vec![], format!("{atom} does not fit the vocabulary"));
        st.ill_formed = true;
        return Ok(st);
    };
    // Stated as written, or derived by a certificate: it holds for every admissible value.
    if let Some(c) = cert.search(&ra, false, "entailed") {
        let how = if view.preds()[ra.pred].derived { "derived in canon for every admissible value" } else { "stated in canon" };
        return Ok(certified(status(&atom, "entailed", Some("proved"), vec![], how), [c]));
    }
    if view.preds()[ra.pred].derived {
        return Ok(open(derived_unknowns(view, ra.pred), OPEN_NOTE));
    }
    if view.preds()[ra.pred].name == "before" {
        if let Some(g) = before_guard(a) {
            if let Some(c) = wrapper_certificate(view, &g) {
                let st = status(&atom, "entailed", Some("proved"), vec![], "the order follows from the domains and before facts");
                return Ok(certified(st, [c]));
            }
        }
    }
    // Refuted only by a contradiction for every admissible value: a certificate, or one that hangs on no unknown.
    let extra = syntax::parse_view("claim", format!("{a}.", a = a.text()).as_bytes()).map_err(|e| Error::new(e.code, e.msg))?;
    let hv = view.with(extra)?;
    let hcert = if view.preds()[ra.pred].name == "before" { Certifier::new(&hv) } else { Certifier::sharing(&hv, cert) };
    let u = match just::check_hard(&hv, witness, &just::is_world) {
        Err(e) if e.code == "unreachable" => return Ok(open(vec![], NO_REACH)),
        r => r?,
    };
    let mut hangs = vec![];
    let mut contradiction = false;
    for v in u.violations.iter().filter(|v| just::is_world(v)) {
        let j = just::justify(&u.model, v.pred, v.row);
        if !j.open_absences(&hv).is_empty() {
            continue;
        }
        contradiction = true;
        let Sym::Atom(goal) = &j.sym[0] else { continue };
        if let Some(c) = hcert.for_just(&j, goal, true, "refutation").or_else(|| hcert.search(goal, true, "refutation")) {
            let st =
                status(&atom, "refuted", Some("proved"), vec![], format!("adding it violates {} for every admissible value", j.root(&hv)));
            return Ok(certified(st, [c]));
        }
        if violated_everywhere(&hcert, &j) {
            return Ok(status(&atom, "refuted", Some("checked"), vec![], format!("adding it violates {}", j.root(&hv))));
        }
        hangs.extend(j.hangs_on(&hv));
    }
    if !contradiction {
        return Ok(open(unknowns_matching(view, &ra), "neither stated nor contradicted by canon"));
    }
    Ok(open(hangs, "conflicts with canon under some values of the unknowns; not for every admissible value, as far as a certificate shows"))
}

/// Status of `not atom` (spec 6.2): entailed when the atom taken as a claim line would be refuted (canon contradicts it)
/// or when its absence is certain, refuted when the atom is entailed, otherwise open.
fn not_status(
    cert: &Certifier,
    model: &Model,
    witness: &BTreeMap<String, String>,
    cs: &ClaimSet,
    a: &Atom,
    hyp: &mut Hyp,
) -> Result<FactStatus, Error> {
    let view = cert.view;
    let pos = atom_status(cert, model, witness, cs, a, hyp)?;
    match pos.status.as_str() {
        "alleged" => return Ok(pos),
        "entailed" => {
            return Ok(certified(
                status("", "refuted", pos.assurance.as_deref(), vec![], format!("{a} is entailed", a = a.text())),
                pos.certificates,
            ))
        }
        "refuted" => {
            let st = status(
                "",
                "entailed",
                pos.assurance.as_deref(),
                vec![],
                format!("{a} is refuted: canon contradicts it ({})", pos.note, a = a.text()),
            );
            return Ok(certified(st, pos.certificates));
        }
        _ if pos.ill_formed => return Ok(pos),
        // A dated line that is neither entailed nor refuted is open for its negation too.
        _ if !syms_of(a).is_empty() => return Ok(status("", "open", None, pos.hangs_on, OPEN_NOTE)),
        _ => {}
    }
    let Some(ra) = just::resolve(view, a) else { return Ok(pos) };
    if view.preds()[ra.pred].derived {
        let hangs = derived_unknowns(view, ra.pred);
        let deps = just::base_deps(view, ra.pred);
        let all_closed = deps.iter().all(|&p| view.closures().iter().any(|c| c.pred == p && c.args.iter().all(|t| *t == T::Any)));
        let args: Vec<String> = a.args.iter().map(|t| t.text()).collect();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        return Ok(if hangs.is_empty() && all_closed && loreproof_explain::text::lookup(model, &a.pred, &refs).is_none() {
            status(
                "",
                "entailed",
                Some("checked"),
                vec![],
                format!("{a} is not derived, and everything it depends on is closed and free of unknowns", a = a.text()),
            )
        } else if !hangs.is_empty() {
            status("", "open", None, hangs, OPEN_NOTE)
        } else {
            status(
                "",
                "open",
                None,
                vec![],
                format!("{a} is not derived now, but what it depends on is open: a later fact could derive it", a = a.text()),
            )
        });
    }
    let maybe = unknowns_matching(view, &ra);
    let covered = view.closures().iter().find(|c| View::covers(c, &ra));
    Ok(match covered {
        Some(c) if maybe.is_empty() && !view.facts().iter().any(|f| view.may_match(f, &ra)) => {
            let note = format!("closed {} covers it and no fact may match it", view.atom(c));
            let c = absence_certificate(view, a);
            certified(status("", "entailed", proved_if(c.is_some()), vec![], note), c)
        }
        _ if !maybe.is_empty() => status("", "open", None, maybe, OPEN_NOTE),
        _ => status(
            "",
            "open",
            None,
            vec![],
            format!("canon does not record {a}, and no closure covers it: silence is not knowledge", a = a.text()),
        ),
    })
}

/// A certificate that a base atom is absent: a proof of a wrapper constraint `constraint lp_absent() :- not A.` over the
/// view with that constraint added (constraints do not affect absence), verified by the kernel.
pub fn absence_certificate(view: &View, a: &Atom) -> Option<String> {
    let extra = syntax::parse_view("absence", format!("constraint lp_absent() :- not {a}.", a = a.text()).as_bytes()).ok()?;
    let v = view.with(extra).ok()?;
    let proof =
        format!("proof absence: violation lp_absent().\n  1: absent {a}.\n  2: derive violation lp_absent() from 1.\nqed.\n", a = a.text());
    crate::prover::verify(&v, &proof).ok().map(|_| proof)
}

/// The unknowns of the facts of the view that may match a ground atom, sorted.
fn unknowns_matching(view: &View, ra: &RAtom) -> Vec<String> {
    let mut out: Vec<String> = view
        .facts()
        .iter()
        .filter(|f| just::has_sym(f) && view.may_match(f, ra))
        .flat_map(|f| f.args.iter().filter_map(|t| if let T::Sym(u, _) = t { Some(view.syms()[*u].name.clone()) } else { None }))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// What adding a ground fact of predicate `pred` can change (spec 6.2, `refuted`): whether some world constraint or
/// `unreachable` statement depends on `pred` at all (otherwise the addition violates nothing), and whether one
/// assignment of the choices says as much as all of them (no constraint that depends on it is affected by a choice,
/// and no `unreachable` statement depends on it).
fn reach_of(view: &View, pred: usize) -> (bool, bool) {
    let (mut any, mut one) = (false, true);
    for (c, p) in view.preds().iter().enumerate().filter(|(_, p)| p.constraint && !p.name.starts_with("expect_")) {
        if just::base_deps(view, c).contains(&pred) {
            any = true;
            one &= !p.unreachable && view.depends(c) & loreproof_kernel::ON_CHOICE == 0;
        }
    }
    (any, one)
}

/// Status of a fact not in the model, given `hv`: the view with the fact added (spec 6.2, `refuted`). The addition is
/// checked only as far as it can matter: not at all when no world constraint depends on its predicate, under one
/// choice assignment when no choice can change what those constraints say, otherwise under every assignment.
fn hypothetical(base: &Certifier, hv: &View, witness: &BTreeMap<String, String>, atom: &str, ra: &RAtom) -> Result<FactStatus, Error> {
    // The unknowns of facts that may match it: under another witness it might hold.
    let mut hangs = unknowns_matching(base.view, ra);
    let neither = "neither stated nor contradicted by canon";
    let (any, one) = reach_of(hv, ra.pred);
    if !any {
        return Ok(status(atom, "open", None, hangs, neither));
    }
    let cert = Certifier::sharing(hv, base);
    let (model, vs) = if one && !hv.choices().is_empty() && !just::has_unreachable(hv) {
        let a: just::Assignment = hv
            .choices()
            .iter()
            .map(|&c| (hv.syms()[c].name.clone(), hv.val(hv.syms()[c].ty, hv.syms()[c].dom.values().next().unwrap_or_default())))
            .collect();
        just::check_under(hv, witness, &a)?
    } else {
        match just::check_hard(hv, witness, &just::is_world) {
            Ok(u) => (u.model, u.violations),
            // Adding it leaves no choice combination reachable under this witness: not a contradiction, and under
            // another witness some may be (kernel spec 3.5).
            Err(e) if e.code == "unreachable" => return Ok(status(atom, "open", None, hangs, NO_REACH)),
            Err(e) => return Err(e),
        }
    };
    let mut contradictions = vec![];
    for v in vs.iter().filter(|v| just::is_world(v)) {
        let j = just::justify(&model, v.pred, v.row);
        if j.open_absences(hv).is_empty() {
            let Sym::Atom(goal) = &j.sym[0] else { continue };
            if let Some(c) = cert.for_just(&j, goal, true, "refutation").or_else(|| cert.search(goal, true, "refutation")) {
                return Ok(certified(status(atom, "refuted", Some("proved"), vec![], format!("adding it violates {}", j.root(hv))), [c]));
            }
            contradictions.push(j);
        }
    }
    if let Some(j) = contradictions.iter().find(|j| violated_everywhere(&cert, j)) {
        return Ok(status(atom, "refuted", Some("checked"), vec![], format!("adding it violates {}", j.root(hv))));
    }
    if contradictions.is_empty() {
        let world = vs.iter().any(just::is_world);
        let note = if world { "conflicts only with something canon has not recorded (missing)" } else { neither };
        return Ok(status(atom, "open", None, hangs, note));
    }
    // Every contradiction hangs on the witness: search for one under which the fact fits.
    for j in &contradictions {
        hangs.extend(j.hangs_on(hv));
    }
    hangs.sort();
    hangs.dedup();
    let none = |_: &Violation| false;
    // Only contradictions count: a missing violation that no witness removes says nothing about whether the line conflicts.
    let f = Search { view: hv, start: witness, fixed: &BTreeMap::new(), hard: &just::contradiction, soft: &none, budget: 16 }.run()?;
    if f.found {
        return Ok(status(
            atom,
            "open",
            None,
            hangs,
            "conflicts under some values of the unknowns and not others; another completion admits it",
        ));
    }
    let just::Universal { model, violations: vs, .. } = match f.universal {
        Some(u) => u,
        None => just::check_hard(hv, &f.witness, &just::is_world)?,
    };
    let left: Vec<just::Just> = vs
        .iter()
        .filter(|v| just::is_world(v))
        .map(|v| just::justify(&model, v.pred, v.row))
        .filter(|j| j.open_absences(hv).is_empty())
        .collect();
    // A contradiction that persists counts only if it holds under every choice assignment (spec 6.2). With choices, that
    // no witness serves every assignment does not make the line conflict under each one: under another witness it
    // may conflict under some assignments only, and for the others the belief may be true. So a persisting
    // contradiction counts only in a view without choices.
    let persists = hv.choices().is_empty();
    Ok(match left.iter().find(|j| !j.flags.choice_dependent && persists) {
        Some(j) => {
            let shown = report::shown_root(hv, j, &report::Taint::of(&cert, j));
            status(atom, "refuted", Some("checked"), vec![], format!("adding it violates {shown}, and no witness search removed it"))
        }
        None if !left.is_empty() => status(atom, "open", None, hangs, "conflicts under some choice assignments and not others"),
        None => status(atom, "open", None, hangs, "conflicts only with something canon has not recorded (missing)"),
    })
}

/// The facts saying when a claim set began and ceased to be held, as written (spec 4.2, 6.1).
pub fn held(view: &View, set: &str) -> Vec<String> {
    let Some(e) = view.ent(set) else { return vec![] };
    let ps: Vec<usize> = ["claim_from", "claim_until"].iter().filter_map(|p| view.pred(p)).collect();
    view.facts().iter().filter(|f| ps.contains(&f.pred) && f.args[0] == T::Const(e as i64)).map(|f| view.atom(f)).collect()
}

/// Whether the statuses satisfy a declared standing.
pub fn standing_holds(s: Standing, facts: &[FactStatus]) -> bool {
    match s {
        // An identity line has no status, so it neither supports nor breaks a standing (spec 6.3).
        Standing::Accurate => facts.iter().all(|f| f.status == "entailed" || f.status == "identity"),
        Standing::Mistaken => facts.iter().any(|f| f.status == "refuted"),
        Standing::Unsettled => true,
    }
}

/// Whether a sealed unknown's domain includes an entity (for `brief`).
pub fn candidate_of(view: &View, entity: &str) -> Vec<(String, bool)> {
    let Some(id) = view.ent(entity) else { return vec![] };
    view.syms()
        .iter()
        .filter(|u| matches!(&u.dom, Dom::Set(s) if s.contains(&(id as i64))))
        .map(|u| (u.name.clone(), crate::open::Marking::of(u).protected()))
        .collect()
}
