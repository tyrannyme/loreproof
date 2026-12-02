//! What holds for every completion (system spec 6.2, 13.1, 13.3), decided in one place for claim statuses and read
//! commands alike, so that they agree by construction.
//!
//! An atom (ground, or naming unknowns and choices as written) **holds for every completion** when one of these shows
//! it, and only then:
//! 1. it is a row of the bounds' certain copy under every reachable combination of choices (`bounds.rs`);
//! 2. the kernel accepts a certificate of it (spec 5.7), which then makes it `proved`;
//! 3. a justification of it, taken under a witness found from nothing (`search::canonical`), holds as written for every
//!    admissible completion and every choice assignment (`everywhere`): every fact as written, no unknown joined to a
//!    constant, every guard certain from the domains and `before` facts, and every absence one that no fact with an
//!    unknown or a choice could fill.
//!
//! Nothing here is ever computed under the stored witness. An atom outside the bounds' possible copy holds for none.
//! Otherwise the atom is evaluated under a few witnesses found from nothing (the lowest and highest values the domains
//! and `before` facts allow, and each candidate of each entity-valued unknown), each under every reachable combination:
//! when it holds under one of those pairs and fails under another, it is established that it holds for some
//! completions and not others; when not, that is `not decided`.
use crate::bounds::{Bounds, Reading};
use crate::just::{self, settings, Just, Sym};
use crate::prover::Certifier;
use loreproof_explain::Node;
use loreproof_kernel::{Dom, Model, RAtom, RLit, View, T};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

/// Where an atom stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Holds {
    /// For every admissible completion and every reachable combination of choices; with the certificate the kernel
    /// accepted when there is one (`proved`), otherwise `checked`.
    Every(Option<String>),
    /// For some completions (or combinations) and not others, as two evaluations showed; what it hangs on.
    Varies(Vec<String>),
    /// For no admissible completion.
    No,
    /// Not decided; what it may hang on.
    Open(Vec<String>),
}

impl Holds {
    /// What it hangs on (empty when it holds for every completion or for none).
    pub fn hangs(&self) -> Vec<String> {
        match self {
            Holds::Varies(h) | Holds::Open(h) => h.clone(),
            _ => vec![],
        }
    }
}

/// The most witnesses found from nothing that an atom is evaluated under.
fn max_witnesses() -> usize {
    settings::limit(8, 3)
}

/// One evaluation: a witness found from nothing and a reachable choice assignment, with its model.
struct Eval<'v> {
    witness: BTreeMap<String, String>,
    choices: just::Assignment,
    model: Model<'v>,
}

/// The context of the decision for one view: its certifier, its bounds read for the predicates asked about, and the
/// evaluations under witnesses found from nothing (made when first needed).
pub struct Every<'a> {
    pub view: &'a View,
    pub cert: &'a Certifier<'a>,
    pub bounds: &'a Bounds,
    pub reading: &'a Reading<'a>,
    /// The witnesses found from nothing, and the evaluations under each, made when first needed.
    witnesses: OnceCell<Vec<BTreeMap<String, String>>>,
    evals: OnceCell<Vec<OnceCell<Vec<Eval<'a>>>>>,
    /// Readings of the bounds for other predicates (the absences a justification relies on), made when first needed.
    others: std::cell::RefCell<std::collections::HashMap<usize, Option<Reading<'a>>>>,
}

impl<'a> Every<'a> {
    pub fn new(view: &'a View, cert: &'a Certifier<'a>, bounds: &'a Bounds, reading: &'a Reading<'a>) -> Every<'a> {
        Every { view, cert, bounds, reading, witnesses: OnceCell::new(), evals: OnceCell::new(), others: Default::default() }
    }

    /// Whether the reading is approximate (more than `just::exact()` combinations of choices): then variation is never
    /// established, and every read says that its report is approximate.
    pub fn approximate(&self) -> bool {
        self.bounds.approximate
    }

    /// The witnesses found from nothing that atoms are evaluated under: the lowest and highest values the domains and
    /// `before` facts allow, and each candidate of each entity-valued unknown with the others at their lowest.
    fn witnesses(&self) -> &[BTreeMap<String, String>] {
        self.witnesses.get_or_init(|| {
            let view = self.view;
            let mut ws: Vec<BTreeMap<String, String>> = vec![];
            let lo = crate::search::canonical(view, false);
            for w in [lo.clone(), crate::search::canonical(view, true)].into_iter().flatten() {
                if !ws.contains(&w) {
                    ws.push(w);
                }
            }
            if let Some(lo) = &lo {
                let mut ents: Vec<&loreproof_kernel::Symbol> =
                    view.syms().iter().filter(|u| !crate::open::Marking::of(u).is_choice() && matches!(u.dom, Dom::Set(_))).collect();
                ents.sort_by(|a, b| a.name.cmp(&b.name));
                for u in ents {
                    for v in u.dom.values() {
                        let mut w = lo.clone();
                        w.insert(u.name.clone(), view.val(u.ty, v));
                        if !ws.contains(&w) {
                            ws.push(w);
                        }
                    }
                }
            }
            ws.truncate(max_witnesses());
            ws
        })
    }

    /// The evaluations under the `k`th witness, made when first needed.
    fn evals_of(&self, k: usize) -> &[Eval<'a>] {
        let cells = self.evals.get_or_init(|| self.witnesses().iter().map(|_| OnceCell::new()).collect());
        cells[k].get_or_init(|| just::timed("shared evaluations", || self.evaluate(self.witnesses()[k].clone())))
    }

    /// Every evaluation under the shared witnesses, witness by witness.
    fn evals(&self) -> impl Iterator<Item = &Eval<'a>> + '_ {
        (0..self.witnesses().len()).flat_map(move |k| self.evals_of(k).iter())
    }

    /// The evaluations under one witness: under every reachable combination (one check when approximate).
    fn evaluate(&self, w: BTreeMap<String, String>) -> Vec<Eval<'a>> {
        let view = self.view;
        if self.approximate() {
            return just::check(view, &w).map(|(model, _)| vec![Eval { choices: model.choices(), witness: w, model }]).unwrap_or_default();
        }
        let mut got: Vec<Eval> = vec![];
        let ok = just::each(view, &w, &mut |a, model, reachable| {
            if reachable {
                got.push(Eval { witness: w.clone(), choices: a.clone(), model });
            }
            Ok(())
        });
        if ok.is_ok() {
            got
        } else {
            vec![]
        }
    }

    /// Where `goal` stands (see the module comment). With `prove`, a certificate is looked for even when the bounds
    /// already show it (read commands look only with `--prove`; claim statuses always do, spec 5.7).
    pub fn holds(&self, goal: &RAtom, prove: bool) -> Holds {
        let view = self.view;
        let args: Vec<String> = goal.args.iter().zip(&view.preds()[goal.pred].cols).map(|(t, ty)| view.term(*ty, *t)).collect();
        self.holds_row(goal, prove, (!just::has_sym(goal)).then_some(&args[..]))
    }

    /// `holds`, with the row of the bounds' possible copy the goal comes from (a marker standing for each term), when
    /// there is one.
    pub fn holds_row(&self, goal: &RAtom, prove: bool, row: Option<&[String]>) -> Holds {
        let view = self.view;
        let p = &view.preds()[goal.pred].name;
        let symbolic = just::has_sym(goal);
        // A constraint's row (a query's answer) is certified as a violation.
        let violation = view.preds()[goal.pred].constraint;
        let args: Vec<String> = goal.args.iter().zip(&view.preds()[goal.pred].cols).map(|(t, ty)| view.term(*ty, *t)).collect();
        if !symbolic {
            if self.reading.certain(p, &args) {
                return Holds::Every(if prove { self.certificate(goal, &args) } else { None });
            }
            if !self.reading.possible(p, &args) {
                return Holds::No;
            }
        }
        if let Some(c) = self.cert.search(goal, violation, "goal") {
            return Holds::Every(Some(c));
        }
        let hangs = || -> Vec<String> {
            let h: BTreeSet<String> = if symbolic {
                let mut h: BTreeSet<String> =
                    goal.args.iter().filter_map(|t| if let T::Sym(k, _) = t { Some(view.syms()[*k].name.clone()) } else { None }).collect();
                h.extend(derived_symbols(view, goal.pred));
                h
            } else {
                self.bounds.hangs(self.reading, p, &args)
            };
            h.into_iter().collect()
        };
        let (mut yes, mut no) = (false, false);
        // One evaluation: whether the row holds there; at the first that has it, whether its justification holds as
        // written for every completion.
        let look = |e: &Eval, first: bool| -> Result<Option<bool>, Holds> {
            let Some(row) = concrete(view, goal, &e.witness, &e.choices) else { return Ok(None) };
            let refs: Vec<&str> = row.iter().map(String::as_str).collect();
            let Some((pi, r)) = loreproof_explain::text::lookup(&e.model, p, &refs) else { return Ok(Some(false)) };
            if first {
                let j = just::justify(&e.model, pi, r);
                if matches!(&j.sym[0], Sym::Atom(a) if a == goal) && self.everywhere(&j) {
                    return Err(Holds::Every(if prove { self.cert.for_just(&j, goal, violation, "goal") } else { None }));
                }
            }
            Ok(Some(true))
        };
        for e in self.evals() {
            match look(e, !yes) {
                Err(h) => return h,
                Ok(Some(true)) => yes = true,
                Ok(Some(false)) => no = true,
                Ok(None) => {}
            }
            if yes && no {
                break;
            }
        }
        // Unless that settled it, a few more witnesses: one near the values the bounds' derivation of the row gives the
        // unknowns, where it may be seen to hold, and, for the unknowns it hangs on, witnesses that put each at either end
        // of its range, where it may be seen to fail; each tried until both were seen.
        let mut targets: Vec<BTreeMap<String, String>> =
            row.and_then(|row| self.bounds.taken_values(self.reading, p, row)).into_iter().collect();
        for u in hangs().iter().take(2) {
            let Some(k) = view.sym(u).filter(|&k| !crate::open::is_choice(view, k)) else { continue };
            if let (Dom::Range(..), Some((lo, hi))) = (&view.syms()[k].dom, crate::search::range(view, k)) {
                targets.extend([lo, hi].map(|v| BTreeMap::from([(u.clone(), v.to_string())])));
            }
        }
        let mut tried: Vec<BTreeMap<String, String>> = self.witnesses().to_vec();
        for prefs in targets {
            if yes && no {
                break;
            }
            let Some(w) = crate::search::near(view, &prefs).filter(|w| !tried.contains(w)) else { continue };
            tried.push(w.clone());
            for e in self.evaluate(w) {
                match look(&e, !yes) {
                    Err(h) => return h,
                    Ok(Some(true)) => yes = true,
                    Ok(Some(false)) => no = true,
                    Ok(None) => {}
                }
            }
        }
        if yes && no && !self.approximate() {
            Holds::Varies(hangs())
        } else {
            Holds::Open(hangs())
        }
    }

    /// Whether an absent pattern of this view is absent in every admissible completion and every combination: no fact
    /// with an unknown or a choice could fill it (`absence_fixed`), or no row of the bounds' possible copy matches it.
    fn absent_everywhere(&self, p: &RAtom) -> bool {
        let view = self.view;
        if absence_fixed(view, p) {
            return true;
        }
        if just::has_sym(p) {
            return false;
        }
        let name = &view.preds()[p.pred].name;
        let want: Vec<String> = p
            .args
            .iter()
            .zip(&view.preds()[p.pred].cols)
            .map(|(t, ty)| if *t == T::Any { "_".into() } else { view.term(*ty, *t) })
            .collect();
        let none = |r: &crate::bounds::Reading| r.rows_where(name, &|row| crate::bounds::matches(row, &want)).1.is_empty();
        // The reading already made has the rows of a predicate it covers: another reading of it would find the same.
        if self.reading.covers(name) {
            return none(self.reading);
        }
        let mut others = self.others.borrow_mut();
        let r = others.entry(p.pred).or_insert_with(|| self.bounds.read(&[name]).ok());
        r.as_ref().is_some_and(none)
    }

    /// `everywhere` with the absences this context can show (`absent_everywhere`).
    fn everywhere(&self, j: &Just) -> bool {
        everywhere_with(self.cert, j, &|p| self.absent_everywhere(p))
    }

    /// A certificate of a ground row the bounds show certain: from its justification in their certain copy, else by the
    /// search.
    fn certificate(&self, goal: &RAtom, args: &[String]) -> Option<String> {
        let p = &self.view.preds()[goal.pred].name;
        let violation = self.view.preds()[goal.pred].constraint;
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let m = &self.reading.model;
        let from = loreproof_explain::text::lookup(m, p, &refs).and_then(|(pi, r)| {
            let j = just::justify(m, pi, r);
            let plain = |t: String| self.bounds.plain(&t);
            self.cert.for_foreign(&self.bounds.view, &j, &plain, &self.view.atom(goal), violation, "goal")
        });
        from.or_else(|| self.cert.search(goal, violation, "goal"))
    }

    /// The justification that shows a ground row the bounds show certain, in their certain copy (for `explain`).
    pub fn certain_just(&self, goal: &RAtom) -> Option<Just> {
        let view = self.view;
        let p = &view.preds()[goal.pred].name;
        let args: Vec<String> = goal.args.iter().zip(&view.preds()[goal.pred].cols).map(|(t, ty)| view.term(*ty, *t)).collect();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let m = &self.reading.model;
        if !self.reading.certain(p, &args) {
            return None;
        }
        loreproof_explain::text::lookup(m, p, &refs).map(|(pi, r)| just::justify(m, pi, r))
    }

    /// The justification behind `Holds::Every` shown by item 3 of the module comment (for `explain`), as written.
    pub fn everywhere_just(&self, goal: &RAtom) -> Option<Just> {
        let view = self.view;
        let p = &view.preds()[goal.pred].name;
        for e in self.evals() {
            let row = concrete(view, goal, &e.witness, &e.choices)?;
            let refs: Vec<&str> = row.iter().map(String::as_str).collect();
            if let Some((pi, r)) = loreproof_explain::text::lookup(&e.model, p, &refs) {
                let j = just::justify(&e.model, pi, r);
                return (matches!(&j.sym[0], Sym::Atom(a) if a == goal) && self.everywhere(&j)).then_some(j);
            }
        }
        None
    }
}

/// The argument texts of an atom as written under a witness and a choice assignment; `None` when a value is missing.
fn concrete(view: &View, a: &RAtom, w: &BTreeMap<String, String>, ch: &just::Assignment) -> Option<Vec<String>> {
    a.args
        .iter()
        .zip(&view.preds()[a.pred].cols)
        .map(|(t, ty)| match t {
            T::Sym(k, n) => {
                let name = &view.syms()[*k].name;
                let v = w.get(name).or_else(|| ch.iter().find(|(c, _)| c == name).map(|x| &x.1))?;
                match v.parse::<i64>() {
                    Ok(x) => Some(x.checked_add(*n)?.to_string()),
                    Err(_) => Some(view.ent(v).map_or_else(|| v.clone(), |e| view.entities()[e].0.clone())),
                }
            }
            t => Some(view.term(*ty, *t)),
        })
        .collect()
}

/// The unknowns and choices of the facts of the base predicates a predicate depends on, by name: what its truth may
/// hang on, read from the view.
pub fn derived_symbols(view: &View, pred: usize) -> BTreeSet<String> {
    if !view.preds()[pred].derived {
        return BTreeSet::new();
    }
    let deps = just::base_deps(view, pred);
    view.facts()
        .iter()
        .filter(|f| deps.contains(&f.pred))
        .flat_map(|f| f.args.iter().filter_map(|t| if let T::Sym(u, _) = t { Some(view.syms()[*u].name.clone()) } else { None }))
        .collect()
}

/// Whether an absent pattern, as written, is absent under every witness and every choice assignment once it is absent
/// under one: no fact with an unknown or a choice may fill it (for a base pattern, may match it, or the pattern itself
/// names one; for a derived pattern, nothing beneath it has an unknown or a choice, and a pattern that names one cannot
/// hold for any value).
pub fn absence_fixed(view: &View, p: &RAtom) -> bool {
    let has = just::has_sym;
    if view.preds()[p.pred].derived {
        let deps = just::base_deps(view, p.pred);
        let beneath = view.facts().iter().filter(|f| deps.contains(&f.pred));
        if beneath.clone().any(has) {
            return false;
        }
        !has(p) || (beneath.count() == 0 && !groundless(view, p.pred))
    } else {
        !view.facts().iter().any(|f| (has(p) || has(f)) && view.may_match(f, p))
    }
}

/// Whether some rule that `pred` depends on (its own included) has no positive atom, so that it may hold without any
/// fact.
fn groundless(view: &View, pred: usize) -> bool {
    let (mut seen, mut todo) = (BTreeSet::from([pred]), vec![pred]);
    while let Some(p) = todo.pop() {
        for r in view.rules().iter().filter(|r| r.head.pred == p) {
            if !r.body.iter().any(|l| matches!(l, RLit::Pos(_))) {
                return true;
            }
            for l in &r.body {
                if let RLit::Pos(a) | RLit::Neg(a) = l {
                    if view.preds()[a.pred].derived && seen.insert(a.pred) {
                        todo.push(a.pred);
                    }
                }
            }
        }
    }
    false
}

/// Whether a justification holds, as written, for every admissible completion of the unknowns and every choice
/// assignment (item 3 of the module comment). Its root, as written, is then in the model of every such pair.
pub fn everywhere(cert: &Certifier, j: &Just) -> bool {
    everywhere_with(cert, j, &|p| absence_fixed(cert.view, p))
}

/// `everywhere`, with `absent` deciding which absences hold in every completion.
fn everywhere_with(cert: &Certifier, j: &Just, absent: &dyn Fn(&RAtom) -> bool) -> bool {
    let view = cert.view;
    for (i, n) in j.tree.nodes.iter().enumerate() {
        match (n, &j.sym[i]) {
            (Node::Rule { rule, body, .. }, _) => {
                let r = &view.rules()[*rule];
                let env = &j.env[i];
                if env.iter().any(|t| matches!(t, T::Any | T::Var(_))) {
                    return false;
                }
                for (lit, &c) in r.body.iter().zip(body) {
                    match (lit, &j.sym[c]) {
                        (RLit::Pos(a), Sym::Atom(got)) => {
                            let want = just::subst(a, env);
                            if want.args.iter().zip(&got.args).any(|(w, g)| *w != T::Any && w != g) {
                                return false;
                            }
                        }
                        (RLit::Guard(..), Sym::Guard(g)) if !cert.certain(g) => return false,
                        (RLit::Neg(_), Sym::Absent(p)) if !absent(p) => return false,
                        _ => {}
                    }
                }
            }
            (Node::Absent { .. }, Sym::Absent(p)) if !absent(p) => return false,
            (Node::Seen { .. } | Node::Fact { .. } | Node::Guard { .. } | Node::Absent { .. }, _) => {}
        }
    }
    true
}
