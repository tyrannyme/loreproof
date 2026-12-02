//! What a submission cannot affect (system spec 5.6), so that open proposals, claim sets and sealed candidates are not
//! searched again because of a contribution that cannot change them.
//!
//! The test is simple and conservative. In each continuity, a submission *touches* the predicates of the facts that
//! leave or enter the view, and the unknowns declared, retracted or given another stored value (with the predicates of
//! the facts, rules and constraints that mention them). An item (a proposal, a claim set, a marked unknown) *reads*: the
//! predicates it mentions and those of the facts, rules and constraints that mention its unknowns; everything those are derived from, through rules; and every
//! predicate of every constraint or `unreachable` statement that reads one of them, directly or through derived
//! predicates, with everything those are derived from. It is affected when it reads a touched predicate or mentions a
//! touched unknown. A change to a sort, a predicate declaration, a rule, a constraint, an `unreachable` statement, a
//! closure or a `same` statement, and a continuity that is new, affect everything in that continuity.
//!
//! Why this suffices: what is evaluated about an item is its atoms in the model, which depend only on what they are
//! derived from, and whether adding or fixing something violates a constraint, which depends only on the constraints that
//! read it and what they read; the stored witness gives the same values to every unknown no touched one is.
use crate::canon::Canon;
use loreproof_kernel::syntax::{Atom, Lit, Stmt, Term};
use std::collections::{BTreeMap, BTreeSet};

/// The unknowns among an atom's terms.
fn unknowns(a: &Atom) -> impl Iterator<Item = &String> {
    a.args.iter().filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u) } else { None })
}

/// The predicates and unknowns an atom mentions.
pub fn atom_names(a: &Atom, out: &mut Vec<String>) {
    out.push(a.pred.clone());
    out.extend(unknowns(a).cloned());
}

/// The predicates and unknowns a fact, declaration, rule or constraint mentions; `None` for a statement that changes
/// what everything means.
pub fn stmt_names(s: &Stmt) -> Option<Vec<String>> {
    let mut out = vec![];
    match s {
        Stmt::Fact(a) => atom_names(a, &mut out),
        Stmt::Symbol(u, ..) => out.push(u.clone()),
        Stmt::Entity(..) => {}
        Stmt::Rule(h, b) => {
            atom_names(h, &mut out);
            body_names(b, &mut out);
        }
        Stmt::Constraint(_, _, b) | Stmt::Unreachable(_, _, b) => body_names(b, &mut out),
        Stmt::Sort(_) | Stmt::Pred(..) | Stmt::Closed(_) | Stmt::Same(..) => return None,
    }
    Some(out)
}

fn body_names(b: &[Lit], out: &mut Vec<String>) {
    for l in b {
        match l {
            Lit::Pos(a) | Lit::Neg(a) => atom_names(a, out),
            Lit::Guard(x, _, y) => {
                out.extend(x.iter().chain(y).filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = &t.1 { Some(u.clone()) } else { None }))
            }
        }
    }
}

/// The dependencies of one continuity's views, before and after: rules by head, rules and constraints by the predicates
/// their bodies read, and the predicates of the facts, rules and constraints that mention each unknown.
#[derive(Default)]
struct Deps {
    /// Each rule or constraint: its head predicate (a constraint has none) and the predicates its body reads.
    rules: Vec<(Option<String>, Vec<String>)>,
    defines: BTreeMap<String, Vec<usize>>,
    reads: BTreeMap<String, Vec<usize>>,
    facts_of: BTreeMap<String, BTreeSet<String>>,
}

impl Deps {
    fn add(&mut self, s: &Stmt) {
        let body = |b: &[Lit]| -> Vec<String> {
            b.iter().filter_map(|l| if let Lit::Pos(a) | Lit::Neg(a) = l { Some(a.pred.clone()) } else { None }).collect()
        };
        let (head, body) = match s {
            Stmt::Fact(a) => {
                for u in unknowns(a) {
                    self.facts_of.entry(u.clone()).or_default().insert(a.pred.clone());
                }
                return;
            }
            Stmt::Rule(h, b) => (Some(h.pred.clone()), body(b)),
            Stmt::Constraint(_, _, b) | Stmt::Unreachable(_, _, b) => (None, body(b)),
            _ => return,
        };
        // An unknown written in a rule or constraint is read with every predicate of it.
        for u in stmt_names(s).unwrap_or_default().into_iter().filter(|n| n.starts_with('?')) {
            self.facts_of.entry(u).or_default().extend(head.iter().chain(&body).cloned());
        }
        let k = self.rules.len();
        if let Some(h) = &head {
            self.defines.entry(h.clone()).or_default().push(k);
        }
        for p in &body {
            self.reads.entry(p.clone()).or_default().push(k);
        }
        self.rules.push((head, body));
    }

    /// The predicates of the facts, rules and constraints that mention an unknown.
    fn facts_mentioning(&self, u: &str) -> impl Iterator<Item = &String> {
        self.facts_of.get(u).into_iter().flatten()
    }

    /// The predicates an item that mentions `names` reads (see the module's documentation).
    fn read_by(&self, names: &[String]) -> BTreeSet<String> {
        let mut seed: BTreeSet<String> = names.iter().filter(|n| !n.starts_with('?')).cloned().collect();
        for u in names.iter().filter(|n| n.starts_with('?')) {
            seed.extend(self.facts_mentioning(u).cloned());
        }
        // Downstream: every rule head derived from the seed, and every constraint that reads either, with its body.
        let (mut down, mut todo): (BTreeSet<String>, Vec<String>) = (seed.clone(), seed.iter().cloned().collect());
        let mut out = seed;
        while let Some(p) = todo.pop() {
            for &k in self.reads.get(&p).into_iter().flatten() {
                match &self.rules[k].0 {
                    Some(h) => {
                        if down.insert(h.clone()) {
                            todo.push(h.clone());
                        }
                    }
                    None => out.extend(self.rules[k].1.iter().cloned()),
                }
            }
        }
        // Upstream: everything those are derived from.
        let mut todo: Vec<String> = out.iter().cloned().collect();
        while let Some(p) = todo.pop() {
            for &k in self.defines.get(&p).into_iter().flatten() {
                for q in &self.rules[k].1 {
                    if out.insert(q.clone()) {
                        todo.push(q.clone());
                    }
                }
            }
        }
        out
    }
}

enum Change {
    All,
    Some { preds: BTreeSet<String>, unknowns: BTreeSet<String>, deps: Deps },
}

/// What a submission changed, by continuity of the canon after it.
pub struct Changes {
    per: BTreeMap<String, Change>,
}

impl Changes {
    /// The changes from `before` to `after`, whose stored witnesses are `witness`.
    pub fn new(before: &Canon, after: &Canon, witness: &BTreeMap<String, BTreeMap<String, String>>) -> Changes {
        let mut per = BTreeMap::new();
        let old: BTreeSet<String> = before.cont_names().into_iter().collect();
        for c in after.cont_names() {
            if !old.contains(&c) {
                per.insert(c, Change::All);
                continue;
            }
            let (b, a): (BTreeSet<usize>, BTreeSet<usize>) =
                (before.stmts_in(&c).into_iter().collect(), after.stmts_in(&c).into_iter().collect());
            let mut deps = Deps::default();
            for &i in b.union(&a) {
                deps.add(&after.stmts[i].src.stmt);
            }
            let (mut preds, mut unknowns, mut all) = (BTreeSet::new(), BTreeSet::new(), false);
            for &i in b.symmetric_difference(&a) {
                match &after.stmts[i].src.stmt {
                    Stmt::Fact(f) => {
                        preds.insert(f.pred.clone());
                        unknowns.extend(self::unknowns(f).cloned());
                    }
                    Stmt::Symbol(u, ..) => _ = unknowns.insert(u.clone()),
                    Stmt::Entity(..) => {}
                    _ => all = true,
                }
            }
            let sets = |k: &Canon| -> BTreeSet<String> { k.claimsets_in(&c).into_iter().map(|i| k.claimsets[i].name.clone()).collect() };
            if sets(before) != sets(after) {
                preds.insert("claimset".into());
            }
            let (wb, wa) = (before.witness.get(&c), witness.get(&c));
            let keys: BTreeSet<&String> = wb.into_iter().chain(wa).flat_map(|w| w.keys()).collect();
            unknowns.extend(keys.into_iter().filter(|k| wb.and_then(|w| w.get(*k)) != wa.and_then(|w| w.get(*k))).cloned());
            for u in &unknowns {
                preds.extend(deps.facts_mentioning(u).cloned());
            }
            per.insert(c, if all { Change::All } else { Change::Some { preds, unknowns, deps } });
        }
        Changes { per }
    }

    /// Whether the submission may affect, in continuity `cont`, an item that mentions `names` (`None`: one that reads
    /// everything).
    pub fn affects(&self, cont: &str, names: Option<&[String]>) -> bool {
        match (self.per.get(cont), names) {
            (None | Some(Change::All), _) | (_, None) => true,
            (Some(Change::Some { preds, unknowns, deps }), Some(ns)) => {
                (!preds.is_empty() || !unknowns.is_empty())
                    && (ns.iter().any(|n| unknowns.contains(n)) || deps.read_by(ns).iter().any(|p| preds.contains(p)))
            }
        }
    }
}
