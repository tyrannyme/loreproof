//! Computed status of claim-set content (system spec 6.2). Claim-set content is never part of a view: each
//! status that needs a hypothetical addition is computed on a throwaway view that is checked and discarded.
use crate::bounds::Bounds;
use crate::canon::ClaimSet;
use crate::contrib::{Claim, Standing};
use crate::every::{Every, Holds};
use crate::just;
use crate::prover::Certifier;
use crate::text::Text;
use loreproof_kernel::syntax::{self, Atom, Term};
use loreproof_kernel::{Dom, RAtom, View, T};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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

/// The one wording for a line that holds under some values of the unknowns (or some choice assignments) and not
/// others, as evaluations under witnesses found from nothing showed.
const VARIES: &str = "holds under some values canon leaves open and not others";

/// The wording for an `or` or `if` line that canon does not settle.
const OPEN_NOTE: &str = "not settled by canon for every completion of the unknowns";

/// The wording for a line of which it was not decided whether it holds for every completion.
const NOT_DECIDED: &str = "not decided whether it holds for every completion of the unknowns";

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

/// The base atoms of a claim line.
fn atoms_of(c: &Claim) -> Vec<&Atom> {
    match c {
        Claim::Atom(a) | Claim::Not(a) => vec![a],
        Claim::Or(xs) => xs.iter().collect(),
        Claim::If(c, conds) => std::iter::once(c).chain(conds.iter().map(|x| &x.1)).collect(),
        Claim::Same(..) | Claim::NotSame(..) => vec![],
    }
}

/// What claim statuses read in one continuity: where each atom stands (`every.rs`, never under the stored witness),
/// and the hypotheses of single facts (`hypo::Space`, from a witness found from nothing), which decide `refuted`.
pub struct Ctx<'r, 'v, 's, 'c> {
    pub every: &'r Every<'v>,
    pub space: Option<&'s crate::hypo::Space<'c>>,
    /// The facts known to be addable together with no world violation under the space's witness (`prescreen`).
    clean: BTreeSet<String>,
}

/// Runs `f` with the decision context of a view for the atoms of some claim sets: the view with each of their atoms
/// written into it as a constraint (so that their values are among the bounds' points; constraints change no model),
/// its certifier and its bounds.
pub fn with_view<T>(view: &View, sets: &[&ClaimSet], f: &mut dyn FnMut(&Every) -> T) -> Result<T, String> {
    let names: BTreeSet<&str> = view.preds().iter().map(|p| p.name.as_str()).collect();
    let mut prefix = "lp_claim_".to_string();
    while names.iter().any(|n| n.starts_with(&prefix)) {
        prefix.insert(3, 'c');
    }
    let mut extra = String::new();
    let mut preds: BTreeSet<String> = BTreeSet::new();
    // The rows the claims ask about (any, for an atom with an unknown or a choice): only those need reading exactly.
    let mut rows: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut any = false;
    for (k, a) in sets.iter().flat_map(|cs| cs.lines.iter().flat_map(|l| atoms_of(&l.claim))).enumerate() {
        if let Some(g) = just::resolve(view, a).filter(|g| !view.preds()[g.pred].constraint) {
            extra += &format!("constraint {prefix}{k}() :- {}.\n", a.text());
            preds.insert(a.pred.clone());
            any |= just::has_sym(&g);
            rows.insert(g.args.iter().zip(&view.preds()[g.pred].cols).map(|(t, ty)| view.term(*ty, *t)).collect());
        }
    }
    let more = syntax::parse_view("claims", extra.as_bytes()).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let v = view.with(more).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let read: Vec<&str> = preds.iter().map(String::as_str).collect();
    let b = just::timed("claim bounds", || Bounds::build(&v, &|_| false, &|p| preds.contains(p), &read, &|row| any || rows.contains(row)))?;
    let r = just::timed("claim bounds", || b.read(&read))?;
    // The constraints added only put the atoms' values among the bounds' points. Without choices they change no model
    // and no certificate (a constraint derives no atom), so the view itself serves from here and the copy is dropped;
    // with choices the copy stays, since which combination a check reports first depends on what is violated.
    let v = if view.choices().is_empty() {
        drop(v);
        None
    } else {
        Some(v)
    };
    let v = v.as_ref().unwrap_or(view);
    let cert = Certifier::new(v);
    let e = Every::new(v, &cert, &b, &r);
    Ok(f(&e))
}

impl<'r, 'v, 's, 'c> Ctx<'r, 'v, 's, 'c> {
    pub fn new(every: &'r Every<'v>, space: Option<&'s crate::hypo::Space<'c>>) -> Self {
        Ctx { every, space, clean: BTreeSet::new() }
    }

    /// Records as needing no hypothesis of their own the facts of `sets` that can be added together with no world
    /// violation, when one check says as much as one per fact: no world constraint depends on any of their predicates
    /// through an odd number of negations, and no `unreachable` statement depends on them. Then each constraint can only
    /// gain violations as facts are added, so if all of them together violate nothing under the space's witness (found
    /// from nothing), none alone does, and each alone is tenable with nothing unsupported, as its hypothesis would find.
    pub fn prescreen(&mut self, sets: &[&ClaimSet]) {
        let Some(sp) = self.space else { return };
        let view = self.every.view;
        let mut add: BTreeMap<String, RAtom> = BTreeMap::new();
        for cs in sets {
            for l in &cs.lines {
                for a in atoms_of(&l.claim) {
                    if let Some(ra) = base_fact(view, a).filter(|ra| !just::has_sym(ra)) {
                        add.insert(a.text(), ra);
                    }
                }
            }
        }
        if add.len() < 2 {
            return;
        }
        let polarity = crate::authority::polarities(view.statements().iter().map(|l| &l.stmt));
        let unreachable: Vec<usize> = (0..view.preds().len()).filter(|&p| view.preds()[p].unreachable).collect();
        for ra in add.values() {
            let name = &view.preds()[ra.pred].name;
            if polarity.get(name).is_some_and(|(_, neg)| !neg.is_empty())
                || unreachable.iter().any(|&u| just::base_deps(view, u).contains(&ra.pred))
            {
                return;
            }
        }
        let text: Vec<String> = add.keys().map(|a| format!("{a}.")).collect();
        if sp.clean_together(&text) {
            self.clean = add.into_keys().collect();
        }
    }

    /// The hypothesis of a fact alone (spec 6.2 `refuted`): `None` when no space was given.
    fn hypothesis(&self, a: &Atom) -> Option<crate::hypo::Tenability> {
        let sp = self.space?;
        if self.clean.contains(&a.text()) {
            return None;
        }
        // A fact of a predicate that no world constraint and no `unreachable` statement depends on adds no violation:
        // the hypothesis is the view's own, which is consistent.
        let view = self.every.view;
        let p = view.pred(&a.pred)?;
        let reaches = view.preds().iter().enumerate().any(|(c, q)| {
            (q.unreachable || (q.constraint && crate::just::is_world_name(&q.name))) && just::base_deps(view, c).contains(&p)
        });
        if !reaches {
            return None;
        }
        Some(just::timed("claim hypotheses", || sp.judge_text(&format!("{}.", a.text()))))
    }
}

/// Statuses of a claim set's lines (spec 6.2, 6.3). Every status is read from the view and from witnesses found from
/// nothing, never from the stored witness, so the wording is the same for every candidate value of an unknown.
pub fn statuses(ctx: &Ctx, cs: &ClaimSet) -> Vec<FactStatus> {
    let view = ctx.every.view;
    let mut out = vec![];
    for l in &cs.lines {
        let st = match &l.claim {
            Claim::Atom(a) => atom_status(ctx, cs, a),
            Claim::Not(a) => not_status(ctx, cs, a),
            // An identity line has no status of its own: it takes effect when the claim set is supposed (spec 6.2, 6.4).
            Claim::Same(..) => status(
                "",
                "identity",
                None,
                vec![],
                "no status of its own: it takes effect when the claim set is supposed true (loreproof suppose)",
            ),
            Claim::NotSame(x, y) => not_same_status(view, x, y),
            Claim::Or(xs) => {
                let parts: Vec<FactStatus> = xs.iter().map(|a| atom_status(ctx, cs, a)).collect();
                let shown: Vec<String> = xs.iter().map(|a| a.text()).collect();
                or_status(&parts, &shown)
            }
            Claim::If(c, conds) => {
                let concl = atom_status(ctx, cs, c);
                let parts: Vec<FactStatus> =
                    conds.iter().map(|(neg, a)| if *neg { not_status(ctx, cs, a) } else { atom_status(ctx, cs, a) }).collect();
                let shown: Vec<String> = conds.iter().map(|(n, a)| format!("{}{a}", if *n { "not " } else { "" }, a = a.text())).collect();
                if_status(&concl, &c.text(), &parts, &shown)
            }
        };
        let choices = st.hangs_on.iter().filter(|n| view.sym(n).is_some_and(|k| crate::open::is_choice(view, k))).cloned().collect();
        out.push(FactStatus { fact: l.text.clone(), choices, ..st });
    }
    out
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

/// The unknowns and choices a claim atom mentions that the view does not declare: a claim set declares none of its own
/// (spec 3.2, 6.2).
fn undeclared(view: &View, a: &Atom) -> Vec<String> {
    syms_of(a).into_iter().filter(|u| view.sym(u).is_none()).collect()
}

/// The open status of an atom that is neither entailed nor refuted, with what it hangs on and why.
fn open_status(atom: &str, h: &Holds, hyp: Option<&crate::hypo::Tenability>) -> FactStatus {
    let conflict = hyp.filter(|t| t.status == "untenable");
    let note = match (h, conflict) {
        (_, Some(t)) if t.assurance.as_deref() == Some("unresolved") => {
            "adding it conflicts with canon under every witness the search tried; that is not a proof (unresolved)".to_string()
        }
        (_, Some(_)) => "adding it conflicts with canon under every witness, but it was not shown to conflict under every choice assignment, and under the others the belief may be true".to_string(),
        (_, None) if hyp.is_some_and(|t| t.status == "not evaluated") => {
            format!("whether it conflicts with canon was not evaluated: {}", hyp.map(|t| t.note.clone()).unwrap_or_default())
        }
        (Holds::Varies(_), _) => VARIES.to_string(),
        (Holds::No, _) => "neither stated nor contradicted by canon".to_string(),
        _ => NOT_DECIDED.to_string(),
    };
    let mut hangs = h.hangs();
    if let Some(t) = conflict {
        hangs.extend(t.hangs.iter().cloned());
        hangs.sort();
        hangs.dedup();
    }
    status(atom, "open", None, hangs, note)
}

/// Status of one positive atom (spec 6.2): `alleged`, `entailed`, `refuted` or `open`.
fn atom_status(ctx: &Ctx, cs: &ClaimSet, a: &Atom) -> FactStatus {
    let view = ctx.every.view;
    let atom = a.text();
    if let Some(st) = alleged(view, cs, a) {
        return st;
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
        return st;
    }
    let Some(goal) = just::resolve(view, a).filter(|g| !view.preds()[g.pred].constraint) else {
        let mut st = status(&atom, "open", None, vec![], format!("{atom}. does not fit the vocabulary as a base fact"));
        st.ill_formed = true;
        return st;
    };
    let derived = view.preds()[goal.pred].derived;
    // A `before` line states an order: entailed when it follows from the domains and `before` facts.
    if view.preds()[goal.pred].name == "before" {
        if let Some(c) = before_guard(a).and_then(|g| wrapper_certificate(view, &g)) {
            return certified(
                status(&atom, "entailed", Some("proved"), vec![], "the order follows from the domains and before facts"),
                [c],
            );
        }
    }
    let h = ctx.every.holds(&goal, true);
    if let Holds::Every(c) = &h {
        let how = if view.facts().contains(&goal) { "stated in canon" } else { "holds in every completion of the unknowns" };
        return certified(status(&atom, "entailed", Some(if c.is_some() { "proved" } else { "checked" }), vec![], how), c.clone());
    }
    // A derived atom cannot be added, so it is never refuted (spec 6.2).
    if derived {
        return open_status(&atom, &h, None);
    }
    let t = ctx.hypothesis(a);
    if let Some(t) = t.as_ref().filter(|t| t.status == "untenable" && t.decided()) {
        let choices = !view.choices().is_empty();
        if !choices || t.every_combination {
            let proved = !t.certificates.is_empty();
            let why = t.contradictions.first().and_then(|c| c.split(": ").next()).unwrap_or_default().to_string();
            let note = if why.is_empty() { t.note.clone() } else { format!("adding it violates {why}") };
            return certified(
                status(&atom, "refuted", Some(if proved { "proved" } else { "checked" }), vec![], note),
                t.certificates.clone(),
            );
        }
    }
    open_status(&atom, &h, t.as_ref())
}

/// Status of `not atom` (spec 6.2): entailed when the atom taken as a claim line would be refuted (canon contradicts it)
/// or when its absence is certain, refuted when the atom is entailed, otherwise open.
fn not_status(ctx: &Ctx, cs: &ClaimSet, a: &Atom) -> FactStatus {
    let view = ctx.every.view;
    let pos = atom_status(ctx, cs, a);
    match pos.status.as_str() {
        "alleged" => return pos,
        "entailed" => {
            return certified(
                status("", "refuted", pos.assurance.as_deref(), vec![], format!("{a} is entailed", a = a.text())),
                pos.certificates,
            )
        }
        "refuted" => {
            let note = format!("{a} is refuted: canon contradicts it ({})", pos.note, a = a.text());
            return certified(status("", "entailed", pos.assurance.as_deref(), vec![], note), pos.certificates);
        }
        _ if pos.ill_formed => return pos,
        _ => {}
    }
    let open = |note: String| status("", "open", None, pos.hangs_on.clone(), note);
    let Some(ra) = just::resolve(view, a) else { return pos };
    if just::has_sym(&ra) {
        return open(pos.note.clone());
    }
    if view.preds()[ra.pred].derived {
        // Certain absence of a derived atom: nothing beneath it has an unknown or a choice, everything beneath it is
        // closed, and it holds for no completion.
        let deps = just::base_deps(view, ra.pred);
        let all_closed = deps.iter().all(|&p| view.closures().iter().any(|c| c.pred == p && c.args.iter().all(|t| *t == T::Any)));
        let free = crate::every::derived_symbols(view, ra.pred).is_empty();
        return if free && all_closed && ctx.every.holds(&ra, false) == Holds::No {
            status(
                "",
                "entailed",
                Some("checked"),
                vec![],
                format!("{a} is not derived, and everything it depends on is closed and free of unknowns", a = a.text()),
            )
        } else {
            open(format!(
                "{a} is not derived for every completion, but what it depends on is open: a later fact could derive it",
                a = a.text()
            ))
        };
    }
    let covered = view.closures().iter().find(|c| View::covers(c, &ra));
    match covered {
        Some(c) if !view.facts().iter().any(|f| view.may_match(f, &ra)) => {
            let note = format!("closed {} covers it and no fact may match it", view.atom(c));
            let c = absence_certificate(view, a);
            certified(status("", "entailed", Some(if c.is_some() { "proved" } else { "checked" }), vec![], note), c)
        }
        _ if !pos.hangs_on.is_empty() => open(pos.note.clone()),
        _ => open(format!("canon does not record {a}, and no closure covers it: silence is not knowledge", a = a.text())),
    }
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
