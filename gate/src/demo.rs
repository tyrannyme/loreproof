//! Expectations and unknowns their owner does not declare (system spec 8), decided by demonstration. The kernel's
//! `witness_dependent` flag is coarse, so it decides nothing here. An expectation whose truth is the same in every
//! completion by the witness-free bounds, or that has a certificate, is settled. Otherwise the unknowns it hangs on are
//! read from the bounds; if they are all its owner's own, the stored witness decides (the owner's unknowns are the
//! owner's to choose). If not, the gate looks for a second witness, valid and free of world violations, with the
//! owner's unknowns kept, under which the expectation's truth differs: for every sealed entity-valued unknown, one per
//! other candidate (exhaustive); for the other unknowns it hangs on, the other candidates, or values across the
//! feasible range, within a budget. Finding one means the expectation hangs on someone else's unknown, whichever
//! value is stored: at submission that rejects it, and for an accepted entry it is a failure (spec 5, item 3: no
//! status may reveal the witness). The unknowns named come from the bounds, which do not depend on the witness.
use crate::bounds::{self, Bounds};
use crate::canon::Canon;
use crate::just::{self, is_world};
use crate::pipeline::{ContEval, SEALED_BUDGET};
use crate::search::{self, Search};
use loreproof_kernel::check::Dom;
use loreproof_kernel::syntax::Term;
use loreproof_kernel::Violation;
use std::collections::{BTreeMap, BTreeSet};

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
/// `own(entry)` gives the unknowns an entry declares. Returns the findings by index into `Canon::expects`.
/// `certified(i)` says whether expectation `i` has a certificate.
pub fn demonstrate(
    canon: &Canon,
    ev: &ContEval,
    certified: &dyn Fn(usize) -> bool,
    own: &dyn Fn(u32) -> BTreeSet<String>,
) -> Result<BTreeMap<usize, Found>, String> {
    let mut out = BTreeMap::new();
    if ev.built.expects.is_empty() {
        return Ok(out);
    }
    let view = &ev.view;
    let expect_preds: BTreeSet<&str> = ev.built.expects.iter().map(|&i| canon.expects[i].item.atom.pred.as_str()).collect();
    let b = Bounds::build(view, &|_| false, &|p| expect_preds.contains(p))?;
    let m = b.model()?;
    // Expectations to test, grouped by the owner's unknowns that must be kept.
    let mut groups: BTreeMap<BTreeSet<String>, Vec<(usize, BTreeSet<String>)>> = BTreeMap::new();
    for &i in &ev.built.expects {
        let e = &canon.expects[i];
        let a = &e.item.atom;
        let unks: BTreeSet<String> = a.args.iter().filter_map(|t| if let Term::Unk(u) = t { Some(u.clone()) } else { None }).collect();
        let texts: Vec<String> =
            a.args.iter().map(|t| if matches!(t, Term::Unk(_) | Term::Any) { "_".into() } else { t.to_string() }).collect();
        let (certain, possible) = b.rows(&m, &a.pred);
        let any = |rows: &[Vec<String>]| rows.iter().any(|r| bounds::matches(r, &texts));
        // Settled: the same truth in every completion.
        let settled = !any(&possible) || (unks.is_empty() && any(&certain));
        if settled || (!e.item.neg && certified(i)) {
            continue;
        }
        let mut h = unks.clone();
        for r in possible.iter().filter(|r| bounds::matches(r, &texts)).take(8) {
            h.extend(b.hangs(&m, &a.pred, r));
        }
        let mine = own(e.owner);
        if !h.is_empty() && h.is_subset(&mine) {
            continue;
        }
        let keep: BTreeSet<String> = mine.intersection(&h).cloned().collect();
        groups.entry(keep).or_default().push((i, h.into_iter().filter(|u| !mine.contains(u)).collect()));
    }
    if groups.is_empty() {
        return Ok(out);
    }
    let w = &ev.witness;
    let stored = just::check(view, w).map_err(|e| format!("{} error: {}", e.code, e.msg))?.1;
    let truth = |vs: &[Violation], i: usize| !vs.iter().any(|x| x.constraint == canon.expects[i].name());
    let mut sealed: Vec<&str> = view.unks.iter().filter(|u| u.sealed && matches!(u.dom, Dom::Set(_))).map(|u| u.name.as_str()).collect();
    sealed.sort();
    let others_of = |name: &str| -> Vec<String> {
        let Some(k) = view.unk(name) else { return vec![] };
        let cur = w.get(name);
        let vals: Vec<String> = match &view.unks[k].dom {
            Dom::Set(c) => c.iter().map(|&e| view.ents[e as usize].0.clone()).collect(),
            // The ends of the feasible range by domains and `before` facts; then, since other constraints may rule
            // the ends out, the neighbours of the current value and the midpoints towards each end.
            Dom::Range(..) => match (search::range(view, k), cur.and_then(|c| c.parse::<i64>().ok())) {
                (Some((lo, hi)), Some(c)) => {
                    let mid = |e: i64| c + (e - c) / 2;
                    [lo, hi, c - 1, c + 1, mid(lo), mid(hi)].into_iter().filter(|v| (lo..=hi).contains(v)).map(|v| v.to_string()).collect()
                }
                (Some((lo, hi)), None) => [lo, hi].iter().map(|v| v.to_string()).collect(),
                _ => vec![],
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
        for u in sealed.iter().filter(|u| !keep.contains(**u)) {
            alts.extend(others_of(u).into_iter().map(|v| (u.to_string(), v)));
        }
        let exhaustive = alts.len();
        for u in &named {
            alts.extend(others_of(u).into_iter().map(|v| (u.to_string(), v)));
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
            let Ok(f) = (Search { view, start: w, fixed: &fixed, hard: &is_world, soft: &none, budget: SEALED_BUDGET }).run() else {
                continue;
            };
            if !f.found {
                continue;
            }
            let Ok((_, vs)) = just::check(view, &f.witness) else { continue };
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
