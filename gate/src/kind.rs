//! The kind of a violation decided over every derivation (system spec 5.1, 6.4 "Kind by cases"). A violation is a
//! `contradiction` when some derivation of it relies on no open absence: every negated atom it uses is of a base
//! predicate and covered by a closure (explain specification 2: the absence of a derived fact is always open). Which
//! justification the explainer happens to report never decides it.
//!
//! The *kind view* of a view makes that a kernel check: its statements are the view's, except that every constraint is
//! replaced by a copy that can be derived only without an open absence, through copies of the derived predicates
//! (named with a prefix of its own): in a copy, a positive atom of a derived predicate becomes its copy, a negated atom
//! of a base predicate is kept and joined, once for each closure of that predicate, by the guards that make the closure
//! cover it, and a rule with a negated atom of a derived predicate has no copy. So, under every witness and every
//! choice assignment, a violation of a copy is exactly a violation of the original that is a contradiction, and a check
//! of the kind view with no violation shows that no reachable combination has a contradiction. Everything else
//! (unknowns, choices, facts, closures, `same`, `unreachable` statements) is kept as it is, in place, so that the two
//! views number their unknowns alike.
use loreproof_kernel::syntax::{Atom, Lit, Located, Op, Pos, Stmt, Sum, Term};
use loreproof_kernel::{Error, View};
use std::collections::{BTreeMap, BTreeSet};

/// The most copies of one rule or constraint (one per choice of a covering closure for each negated atom). Beyond it the
/// kind view is not exact, and nothing may be called tenable on its strength.
const MAX_COPIES: usize = 64;

/// A view's kind view.
pub struct Kinds {
    pub view: View,
    /// The prefix of the copies' names.
    pub prefix: String,
    /// Whether every rule and constraint was copied in full (see `MAX_COPIES`).
    pub exact: bool,
}

impl Kinds {
    /// The original constraint of a copy's name.
    pub fn original<'a>(&self, name: &'a str) -> &'a str {
        name.strip_prefix(&self.prefix).unwrap_or(name)
    }
    /// Text with the copies' names replaced by the originals'.
    pub fn plain(&self, s: &str) -> String {
        s.replace(&self.prefix, "")
    }
}

/// A term as a guard addend: an offset term is written as a sum (a guard has no offset terms, kernel spec 2.3).
fn addend(t: &Term) -> Sum {
    match t {
        Term::Off(u, n) if *n < 0 => vec![(1, Term::Sym(u.clone())), (-1, Term::Int(n.saturating_neg()))],
        Term::Off(u, n) => vec![(1, Term::Sym(u.clone())), (1, Term::Int(*n))],
        other => vec![(1, other.clone())],
    }
}

/// Builds the kind view of a view's statements.
pub fn kinds(view: &View) -> Result<Kinds, Error> {
    kinds_where(view, &|_| true)
}

/// Builds the kind view of a view's statements for which `keep` holds (the view without its expectations, say), so that
/// the view without them need not be built first.
pub fn kinds_where(view: &View, keep: &dyn Fn(&Stmt) -> bool) -> Result<Kinds, Error> {
    let stmts: Vec<&Located> = view.statements().iter().filter(|l| keep(&l.stmt)).collect();
    let stmts = stmts.as_slice();
    let names: BTreeSet<&str> = stmts
        .iter()
        .filter_map(|l| match &l.stmt {
            Stmt::Pred(p, ..) | Stmt::Constraint(p, ..) | Stmt::Unreachable(p, ..) => Some(p.as_str()),
            _ => None,
        })
        .collect();
    let mut prefix = "lpk_".to_string();
    while names.iter().any(|n| n.starts_with(&prefix)) {
        prefix.insert(3, 'k');
    }
    let derived: BTreeSet<&str> =
        stmts.iter().filter_map(|l| if let Stmt::Rule(h, _) = &l.stmt { Some(h.pred.as_str()) } else { None }).collect();
    let mut closures: BTreeMap<&str, Vec<&Atom>> = BTreeMap::new();
    for l in stmts.iter() {
        if let Stmt::Closed(a) = &l.stmt {
            closures.entry(a.pred.as_str()).or_default().push(a);
        }
    }
    let copy = |p: &str| format!("{prefix}{p}");
    let mut exact = true;
    // The copies of one body: each alternative choice of covering closures for its negated atoms.
    let mut bodies = |body: &[Lit]| -> Vec<Vec<Lit>> {
        let mut out: Vec<Vec<Lit>> = vec![vec![]];
        for l in body {
            let alts: Vec<Vec<Lit>> = match l {
                Lit::Pos(a) if derived.contains(a.pred.as_str()) => {
                    vec![vec![Lit::Pos(Atom { pred: copy(&a.pred), args: a.args.clone() })]]
                }
                Lit::Neg(a) if derived.contains(a.pred.as_str()) => vec![],
                Lit::Neg(a) => closures
                    .get(a.pred.as_str())
                    .into_iter()
                    .flatten()
                    .filter_map(|c| {
                        let mut alt = vec![l.clone()];
                        for (t, k) in a.args.iter().zip(&c.args) {
                            match (t, k) {
                                (_, Term::Any) => {}
                                // A `_` in the pattern is covered only by `_` in the closure.
                                (Term::Any, _) => return None,
                                (t, k) => alt.push(Lit::Guard(addend(t), Op::Eq, vec![(1, k.clone())])),
                            }
                        }
                        Some(alt)
                    })
                    .collect(),
                other => vec![vec![other.clone()]],
            };
            out = out.iter().flat_map(|b| alts.iter().map(move |a| [b.clone(), a.clone()].concat())).collect();
            if out.len() > MAX_COPIES {
                exact = false;
                return vec![];
            }
        }
        out
    };
    let mut kept: Vec<Located> = vec![];
    let mut extra: Vec<Located> = vec![];
    for &l in stmts {
        let at = |pos: &Pos| Located { stmt: Stmt::Sort(String::new()), at: pos.clone() };
        match &l.stmt {
            Stmt::Pred(p, cols, _) if derived.contains(p.as_str()) => {
                kept.push(l.clone());
                extra.push(Located { stmt: Stmt::Pred(copy(p), cols.clone(), false), ..at(&l.at) });
            }
            Stmt::Rule(h, body) => {
                kept.push(l.clone());
                for b in bodies(body) {
                    extra.push(Located { stmt: Stmt::Rule(Atom { pred: copy(&h.pred), args: h.args.clone() }, b), ..at(&l.at) });
                }
            }
            Stmt::Constraint(n, vars, body) => {
                for b in bodies(body) {
                    extra.push(Located { stmt: Stmt::Constraint(copy(n), vars.clone(), b), ..at(&l.at) });
                }
            }
            _ => kept.push(l.clone()),
        }
    }
    // A constraint whose every copy was dropped still needs its name for nothing; a rule copy may be needed by a
    // predicate declared without rules in the copy: every copy predicate was declared above.
    kept.extend(extra);
    Ok(Kinds { view: View::new(kept)?, prefix, exact })
}
