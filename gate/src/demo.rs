//! Expectations and unknowns their owner does not declare (system spec 8), decided by demonstration. The kernel's
//! `witness_dependent` flag is coarse, so it decides nothing here. An expectation whose truth is the same in every
//! completion by the witness-free bounds, or that has a certificate, is settled. Otherwise the unknowns it hangs on are
//! read from the bounds; if they are all its owner's own and unmarked or undecided, the stored witness decides (those
//! are the owner's to choose). A sealed or unknowable unknown is never the owner's to choose, even when the owner
//! declares it: relying on one of its values would settle it (spec 5.4). Otherwise the gate looks for a second
//! witness, valid and free of world violations, with the owner's other unknowns kept, under which the expectation's
//! truth differs: for every sealed or unknowable entity-valued unknown, one per other candidate (exhaustive); for the
//! other unknowns it hangs on, the other candidates, or values across the feasible range, within a budget. Finding one means the expectation hangs on someone else's unknown, whichever
//! value is stored: at submission that rejects it, and for an accepted entry it is a failure (spec 13.1: no
//! status may reveal the witness). The unknowns named come from the bounds, which do not depend on the witness.
//!
//! Choices take no part here: the kernel's universal check already holds every expectation to every choice
//! assignment, so a choice is never something an expectation "hangs on" in this sense, and no value of one is tried.
//! An expectation's truth under a witness is its truth under every assignment.
use crate::bounds::{self, Bounds};
use crate::canon::Canon;
use crate::just;
use crate::pipeline::{ContEval, Searched};
use crate::search::{self, Search};
use crate::text::Text;
use loreproof_kernel::syntax::Term;
use loreproof_kernel::Dom;
use loreproof_kernel::Violation;
use std::collections::{BTreeMap, BTreeSet};

/// Kernel checks per alternative witness searched for.
const DEMO_BUDGET: usize = 12;

/// Alternative witnesses tried per group of expectations, beyond the exhaustive sealed candidates.
const MAX_ALTS: usize = 40;

/// What the demonstration finds about one expectation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Found {
    /// Its truth differs between admissible completions; the unknowns it hangs on that its owner does not declare.
    Hangs(Vec<String>),
    /// No differing completion was found among those tried; the unknowns other values of which were tried.
    Survived(Vec<String>),
}

/// Tests every expectation compiled into an evaluated continuity whose truth is not settled by the bounds;
/// `own(entry)` gives the unknowns an entry declares (sealed and unknowable ones are never counted as its own).
/// Returns the findings by index into `Canon::expects`.
/// `certified(i)` says whether expectation `i` has a certificate.
pub fn demonstrate(
    canon: &Canon,
    ev: &ContEval,
    searched: &Searched,
    certified: &dyn Fn(usize) -> bool,
    own: &dyn Fn(u32) -> BTreeSet<String>,
) -> Result<BTreeMap<usize, Found>, String> {
    let mut out = BTreeMap::new();
    if ev.built.expects.is_empty() {
        return Ok(out);
    }
    let view = &ev.view;
    let choice = |n: &str| view.sym(n).is_some_and(|k| crate::open::is_choice(view, k));
    let protected = |n: &str| view.sym(n).is_some_and(|k| crate::open::Marking::of(&view.syms()[k]).protected());
    let expect_preds: BTreeSet<&str> = ev.built.expects.iter().map(|&i| canon.expects[i].item.atom.pred.as_str()).collect();
    let read: Vec<&str> = expect_preds.iter().copied().collect();
    // Read with the choices as unknowns (no row counts as needing every combination): the kernel's check already
    // holds every expectation to every combination, and what this reading calls settled is settled under each.
    let b = Bounds::build(view, &|_| false, &|p| expect_preds.contains(p), &read, &|_| false)?;
    let r = b.read(&read)?;
    // Expectations to test, grouped by the owner's unknowns that must be kept.
    let mut groups: BTreeMap<BTreeSet<String>, Vec<(usize, BTreeSet<String>)>> = BTreeMap::new();
    for &i in &ev.built.expects {
        let e = &canon.expects[i];
        let a = &e.item.atom;
        let unks: BTreeSet<String> = a
            .args
            .iter()
            .filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u.clone()) } else { None })
            .filter(|u| !choice(u))
            .collect();
        let texts: Vec<String> =
            a.args.iter().map(|t| if matches!(t, Term::Sym(_) | Term::Off(..) | Term::Any) { "_".into() } else { t.text() }).collect();
        let (certain, possible) = r.rows(&a.pred);
        let any = |rows: &[Vec<String>]| rows.iter().any(|r| bounds::matches(r, &texts));
        // Settled: the same truth in every completion.
        let settled = !any(&possible) || (unks.is_empty() && any(&certain));
        if settled || (!e.item.neg && certified(i)) {
            continue;
        }
        let mut h = unks.clone();
        for row in possible.iter().filter(|x| bounds::matches(x, &texts)).take(8) {
            h.extend(b.hangs(&r, &a.pred, row).into_iter().filter(|u| !choice(u)));
        }
        let mine: BTreeSet<String> = own(e.owner).into_iter().filter(|u| !protected(u)).collect();
        if !h.is_empty() && h.is_subset(&mine) {
            continue;
        }
        let keep: BTreeSet<String> = mine.intersection(&h).cloned().collect();
        groups.entry(keep).or_default().push((i, h.into_iter().filter(|u| !mine.contains(u)).collect()));
    }
    if groups.is_empty() {
        return Ok(out);
    }
    let w = &searched.witness;
    // An expectation's truth under a witness: no choice assignment violates it. A check without world violations has
    // taken every other violated constraint out until no assignment violates anything, so it names them all.
    let failing = |u: &just::Universal| -> BTreeSet<String> {
        u.violations.iter().map(|v| v.constraint.clone()).chain(u.elsewhere.keys().cloned()).collect()
    };
    let stored = failing(&searched.u);
    let truth = |vs: &BTreeSet<String>, i: usize| !vs.contains(&canon.expects[i].name());
    let mut sealed: Vec<&str> = view
        .syms()
        .iter()
        .filter(|u| crate::open::Marking::of(u).protected() && matches!(u.dom, Dom::Set(_)))
        .map(|u| u.name.as_str())
        .collect();
    sealed.sort();
    // The values tried for an unknown: each other candidate of an entity-valued one; for a numeric one, the values that
    // can matter (the integers written in the expectation and in the facts and rules it depends on, each with its
    // neighbours, as the bounds' points are chosen) and the ends of its feasible range, inside that range. None of them
    // depends on the stored witness.
    let others_of = |name: &str, i: usize| -> Vec<String> {
        let Some(k) = view.sym(name) else { return vec![] };
        let cur = w.get(name);
        let vals: Vec<String> = match &view.syms()[k].dom {
            Dom::Set(c) => c.iter().map(|&e| view.entities()[e as usize].0.clone()).collect(),
            Dom::Range(..) => match search::range(view, k) {
                Some((lo, hi)) => {
                    let mut vs: BTreeSet<i64> = BTreeSet::from([lo, hi]);
                    for n in mattering(view, &canon.expects[i].item.atom) {
                        vs.extend([n.saturating_sub(1), n, n.saturating_add(1)]);
                        // A written integer may be compared with the unknown through an offset.
                        for off in offsets_of(view, k) {
                            vs.extend([
                                n.saturating_sub(off).saturating_sub(1),
                                n.saturating_sub(off),
                                n.saturating_sub(off).saturating_add(1),
                            ]);
                        }
                    }
                    vs.into_iter().filter(|v| (lo..=hi).contains(v)).map(|v| v.to_string()).collect()
                }
                None => vec![],
            },
        };
        let mut out: Vec<String> = vec![];
        for v in vals {
            if Some(&v) != cur && !out.contains(&v) {
                out.push(v);
            }
        }
        out
    };
    let none = |_: &Violation| false;
    for (keep, targets) in groups {
        let named: BTreeSet<&str> =
            targets.iter().flat_map(|t| t.1.iter()).map(String::as_str).filter(|n| !keep.contains(*n) && !sealed.contains(n)).collect();
        let mut alts: Vec<(String, String)> = vec![];
        let first = targets[0].0;
        for u in sealed.iter().filter(|u| !keep.contains(**u)) {
            alts.extend(others_of(u, first).into_iter().map(|v| (u.to_string(), v)));
        }
        let exhaustive = alts.len();
        for u in &named {
            let mut vals: Vec<String> = vec![];
            for (i, _) in &targets {
                for v in others_of(u, *i) {
                    if !vals.contains(&v) {
                        vals.push(v);
                    }
                }
            }
            alts.extend(vals.into_iter().map(|v| (u.to_string(), v)));
        }
        alts.truncate(exhaustive + MAX_ALTS);
        let tried: BTreeSet<&str> = alts.iter().map(|a| a.0.as_str()).collect();
        let pins: BTreeMap<String, String> = keep.iter().filter_map(|u| w.get(u).map(|v| (u.clone(), v.clone()))).collect();
        let mut differs: BTreeMap<usize, String> = BTreeMap::new();
        for (u, v) in &alts {
            if targets.iter().all(|t| differs.contains_key(&t.0)) {
                break;
            }
            let mut fixed = pins.clone();
            fixed.insert(u.clone(), v.clone());
            let Ok(f) = (Search { view, start: w, fixed: &fixed, hard: &just::is_world, soft: &none, budget: DEMO_BUDGET }).run() else {
                continue;
            };
            let Some(checked) = f.universal.as_ref().filter(|_| f.found) else { continue };
            let vs = failing(checked);
            for (i, _) in &targets {
                if !differs.contains_key(i) && truth(&vs, *i) != truth(&stored, *i) {
                    differs.insert(*i, u.clone());
                }
            }
        }
        for (i, h) in targets {
            out.insert(
                i,
                match differs.get(&i) {
                    Some(u) => Found::Hangs(if h.is_empty() { vec![u.clone()] } else { h.into_iter().collect() }),
                    None => {
                        Found::Survived(tried.iter().filter(|n| sealed.contains(n) || h.contains(**n)).map(|n| n.to_string()).collect())
                    }
                },
            );
        }
    }
    Ok(out)
}

/// The integers that can matter for an expectation's atom: those written in it, and those written in the facts, rules
/// and closures of what its predicate depends on.
fn mattering(view: &loreproof_kernel::View, a: &loreproof_kernel::syntax::Atom) -> BTreeSet<i64> {
    use loreproof_kernel::syntax::{Lit, Stmt};
    let mut out: BTreeSet<i64> = a.args.iter().filter_map(|t| if let Term::Int(n) = t { Some(*n) } else { None }).collect();
    let Some(p) = view.pred(&a.pred) else { return out };
    let mut preds: BTreeSet<String> = just::base_deps(view, p).into_iter().map(|q| view.preds()[q].name.clone()).collect();
    // The derived predicates in between, whose rules hold the guards.
    let mut todo = vec![a.pred.clone()];
    while let Some(q) = todo.pop() {
        for l in view.statements() {
            if let Stmt::Rule(h, b) = &l.stmt {
                if h.pred == q {
                    for x in b {
                        if let Lit::Pos(y) | Lit::Neg(y) = x {
                            if preds.insert(y.pred.clone()) {
                                todo.push(y.pred.clone());
                            }
                        }
                    }
                }
            }
        }
    }
    preds.insert(a.pred.clone());
    let ints =
        |args: &[Term], out: &mut BTreeSet<i64>| out.extend(args.iter().filter_map(|t| if let Term::Int(n) = t { Some(*n) } else { None }));
    for l in view.statements() {
        match &l.stmt {
            Stmt::Fact(f) | Stmt::Closed(f) if preds.contains(&f.pred) => ints(&f.args, &mut out),
            Stmt::Rule(h, b) if preds.contains(&h.pred) => {
                ints(&h.args, &mut out);
                for x in b {
                    match x {
                        Lit::Pos(y) | Lit::Neg(y) => ints(&y.args, &mut out),
                        Lit::Guard(l, _, r) => {
                            out.extend(l.iter().chain(r).filter_map(|t| if let Term::Int(n) = t.1 { Some(n) } else { None }))
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// The offsets with which an unknown is written in the facts of a view (`?u + n`).
fn offsets_of(view: &loreproof_kernel::View, k: usize) -> BTreeSet<i64> {
    view.facts()
        .iter()
        .flat_map(|f| f.args.iter())
        .filter_map(|t| if let loreproof_kernel::T::Sym(u, n) = t { (*u == k && *n != 0).then_some(*n) } else { None })
        .collect()
}
