//! Witness search (system spec 5): deterministic, bounded, and untrusted; only the kernel check of the result counts.
//! Numeric unknowns are solved as difference constraints (Bellman-Ford) from the domains, the `before` facts and
//! learned constraints; entity unknowns are tried candidate by candidate. A witness-dependent violation names what
//! to vary (`Just::responsible`): its guards over unknowns are negated and learned, entity unknowns try their other
//! candidates, and numeric unknowns reached through facts or absences are pushed to either end of their range.
//! States are explored best first: fewest hard, then soft, violations of the state they came from.
use crate::just::{self, justify, Sym};
use loreproof_kernel::check::{Dom, View, T};
use loreproof_kernel::syntax::Op;
use loreproof_kernel::{Error, Justifier, Violation};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// `x_a - x_b <= c`, where `None` is the zero point.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Diff {
    a: Option<usize>,
    b: Option<usize>,
    c: i128,
}

/// The difference graph: edges `(from, to, weight)` over node 0 (zero point) and `u + 1` (unknown `u`), and the
/// `before` fact behind each edge, if any.
struct Graph {
    n: usize,
    edges: Vec<(usize, usize, i128, Option<String>)>,
}

impl Graph {
    fn new(view: &View) -> Graph {
        let mut g = Graph { n: view.unks.len() + 1, edges: vec![] };
        for (u, k) in view.unks.iter().enumerate() {
            if let Dom::Range(lo, hi) = k.dom {
                g.edges.push((0, u + 1, hi as i128, None));
                g.edges.push((u + 1, 0, -(lo as i128), None));
            }
        }
        let bp = view.pred("before");
        for f in view.facts.iter().filter(|f| Some(f.pred) == bp) {
            let node = |t: T| {
                if let T::Unk(u) = t {
                    (u + 1, 0)
                } else if let T::Const(c) = t {
                    (0, c as i128)
                } else {
                    (0, 0)
                }
            };
            let T::Const(gap) = f.args[2] else { continue };
            let ((a, na), (b, nb)) = (node(f.args[0]), node(f.args[1]));
            if a != 0 || b != 0 {
                g.edges.push((b, a, nb - na - gap as i128, Some(view.atom(f))));
            }
        }
        g
    }
    /// Shortest distances from node 0 (on the reversed graph with `reverse`), or the `before` facts of a negative cycle.
    fn shortest(&self, reverse: bool, extra: &[Diff]) -> Result<Vec<i128>, Vec<String>> {
        let inf = i128::MAX / 4;
        let mut d = vec![inf; self.n];
        let mut pred: Vec<Option<(usize, usize)>> = vec![None; self.n];
        d[0] = 0;
        let node = |x: Option<usize>| x.map_or(0, |u| u + 1);
        let all: Vec<(usize, usize, i128)> =
            self.edges.iter().map(|e| (e.0, e.1, e.2)).chain(extra.iter().map(|x| (node(x.b), node(x.a), x.c))).collect();
        for round in 0..=self.n {
            let mut changed = None;
            for (k, &(a, b, w)) in all.iter().enumerate() {
                let (a, b) = if reverse { (b, a) } else { (a, b) };
                if d[a] < inf && d[a] + w < d[b] {
                    d[b] = d[a] + w;
                    pred[b] = Some((a, k));
                    changed = Some(b);
                }
            }
            let Some(mut v) = changed else { return Ok(d) };
            if round == self.n {
                (0..self.n).for_each(|_| v = pred[v].map_or(v, |p| p.0));
                let (start, mut facts) = (v, vec![]);
                while let Some((p, k)) = pred[v] {
                    if let Some(Some(f)) = self.edges.get(k).map(|e| &e.3) {
                        facts.push(f.clone());
                    }
                    v = p;
                    if v == start {
                        break;
                    }
                }
                facts.dedup();
                return Err(facts);
            }
        }
        Ok(d)
    }
    /// Numeric values closest to the preferences that satisfy the graph and the learned constraints.
    fn solve(&self, view: &View, learned: &[Diff], prefs: &BTreeMap<usize, i64>) -> Option<BTreeMap<usize, i64>> {
        let mut extra = learned.to_vec();
        let mut out = BTreeMap::new();
        for (u, k) in view.unks.iter().enumerate().filter(|(_, k)| k.ty.numeric()) {
            let hi = self.shortest(false, &extra).ok()?[u + 1];
            let lo = -self.shortest(true, &extra).ok()?[u + 1];
            let Dom::Range(dlo, _) = k.dom else { continue };
            let v = prefs.get(&u).map_or(dlo as i128, |&p| p as i128).clamp(lo, hi);
            extra.push(Diff { a: Some(u), b: None, c: v });
            extra.push(Diff { a: None, b: Some(u), c: -v });
            out.insert(u, i64::try_from(v).ok()?);
        }
        Some(out)
    }
}

/// The result of a search.
pub struct Found {
    /// The witness, if one without hard violations was found; otherwise the best assignment tried.
    pub witness: BTreeMap<String, String>,
    pub found: bool,
    /// The `before` facts of a negative cycle among domains and `before` facts: a contradiction.
    pub cycle: Option<Vec<String>>,
}

/// A search problem: preferred values, entity unknowns that must keep a value, and which violations count.
pub struct Search<'a> {
    pub view: &'a View,
    pub start: &'a BTreeMap<String, String>,
    pub fixed: &'a BTreeMap<String, String>,
    pub hard: &'a dyn Fn(&Violation) -> bool,
    pub soft: &'a dyn Fn(&Violation) -> bool,
    pub budget: usize,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    learned: Vec<Diff>,
    ents: BTreeMap<usize, i64>,
    /// Numeric unknowns pushed towards one end of their range.
    push: BTreeMap<usize, i64>,
}

/// The difference constraints for `sum(coef * u) + k  op  0`, if it is a difference requirement.
fn diffs(coef: &BTreeMap<usize, i128>, k: i128, op: Op) -> Option<Vec<Diff>> {
    let ones = |s: i128| coef.iter().filter(|c| *c.1 == s).map(|c| *c.0).collect::<Vec<_>>();
    let (x, y) = (ones(1), ones(-1));
    if coef.values().any(|c| c.abs() != 1) || x.len() > 1 || y.len() > 1 {
        return None;
    }
    let (x, y) = (x.first().copied(), y.first().copied());
    // E = x - y + k.  E <= c: x - y <= c - k.  E >= c: y - x <= k - c.
    let le = |c: i128| Diff { a: x, b: y, c: c - k };
    let ge = |c: i128| Diff { a: y, b: x, c: k - c };
    Some(match op {
        Op::Lt => vec![le(-1)],
        Op::Le => vec![le(0)],
        Op::Gt => vec![ge(1)],
        Op::Ge => vec![ge(0)],
        Op::Eq => vec![le(0), ge(0)],
        Op::Ne => return None,
    })
}

/// The learned constraints that make a guard over unknowns fail: one set per alternative.
fn learn(sym: &Sym) -> Option<Vec<Vec<Diff>>> {
    let Sym::Guard((l, op, r, false)) = sym else { return None };
    let (mut k, mut coef) = (0i128, BTreeMap::new());
    for (sg, t) in l.iter().map(|x| (x.0 as i128, x.1)).chain(r.iter().map(|x| (-(x.0 as i128), x.1))) {
        match t {
            T::Const(c) => k += sg * c as i128,
            T::Unk(u) => *coef.entry(u).or_insert(0) += sg,
            _ => {}
        }
    }
    coef.retain(|_, c| *c != 0);
    Some(negations(*op).iter().filter_map(|&nop| diffs(&coef, k, nop)).collect())
}

/// The alternatives that make a guard `E op 0` fail.
fn negations(op: Op) -> &'static [Op] {
    match op {
        Op::Lt => &[Op::Ge],
        Op::Le => &[Op::Gt],
        Op::Gt => &[Op::Le],
        Op::Ge => &[Op::Lt],
        Op::Eq => &[Op::Lt, Op::Gt],
        Op::Ne => &[Op::Eq],
    }
}

impl Search<'_> {
    /// Runs the search. An error is a kernel error (such as `resource`) of some check.
    pub fn run(&self) -> Result<Found, Error> {
        let view = self.view;
        let g = Graph::new(view);
        let (mut prefs, mut ents) = (BTreeMap::new(), BTreeMap::new());
        for (u, k) in view.unks.iter().enumerate() {
            let v = self.fixed.get(&k.name).or(self.start.get(&k.name));
            match &k.dom {
                Dom::Range(..) => {
                    if let Some(n) = v.and_then(|x| x.parse::<i64>().ok()) {
                        prefs.insert(u, n);
                    }
                }
                Dom::Set(c) => {
                    let id = v.and_then(|x| view.ent(x)).map(|e| e as i64).filter(|e| c.contains(e));
                    ents.insert(u, id.unwrap_or(c[0]));
                }
            }
        }
        let text = |s: &State, nums: &BTreeMap<usize, i64>| -> BTreeMap<String, String> {
            let mut w: BTreeMap<String, String> =
                s.ents.iter().map(|(&u, &e)| (view.unks[u].name.clone(), view.ents[e as usize].0.clone())).collect();
            w.extend(nums.iter().map(|(&u, v)| (view.unks[u].name.clone(), v.to_string())));
            w
        };
        if let Err(facts) = g.shortest(false, &[]) {
            // No completion exists; report the violations under the domain-clamped preferences.
            let nums = view.unks.iter().enumerate().filter_map(|(u, k)| match k.dom {
                Dom::Range(lo, hi) => Some((u, prefs.get(&u).copied().unwrap_or(lo).clamp(lo, hi))),
                _ => None,
            });
            let s = State { learned: vec![], ents, push: BTreeMap::new() };
            return Ok(Found { witness: text(&s, &nums.collect()), found: false, cycle: Some(facts) });
        }
        // A fixed numeric unknown is pinned to its value for the whole search.
        let mut pins = vec![];
        for (u, k) in view.unks.iter().enumerate() {
            if let (Dom::Range(..), Some(v)) = (&k.dom, self.fixed.get(&k.name).and_then(|x| x.parse::<i128>().ok())) {
                pins.push(Diff { a: Some(u), b: None, c: v });
                pins.push(Diff { a: None, b: Some(u), c: -v });
            }
        }
        pins.sort();
        let mut heap = BinaryHeap::from([Reverse((0usize, 0usize, 0usize, State { learned: pins, ents, push: BTreeMap::new() }))]);
        let (mut seen, mut checks, mut seq) = (BTreeSet::new(), 0, 0);
        let mut best: Option<((usize, usize), BTreeMap<String, String>)> = None;
        while let Some(Reverse((_, _, _, s))) = heap.pop() {
            if checks >= self.budget {
                break;
            }
            if !seen.insert(s.clone()) {
                continue;
            }
            let mut p = prefs.clone();
            p.extend(&s.push);
            let Some(nums) = g.solve(view, &s.learned, &p) else { continue };
            let w = text(&s, &nums);
            let (model, vs) = just::check(view, &w)?;
            checks += 1;
            let hard: Vec<&Violation> = vs.iter().filter(|v| (self.hard)(v)).collect();
            let soft: Vec<&Violation> = vs.iter().filter(|v| (self.soft)(v)).collect();
            let score = (hard.len(), soft.len());
            if best.as_ref().is_none_or(|b| score < b.0) {
                best = Some((score, w.clone()));
            }
            if score == (0, 0) {
                break;
            }
            // A violation that is not witness-dependent is reported under every witness: no search can remove it.
            let mut flags = Justifier::new(&model);
            if hard.iter().any(|v| !flags.flags(v.pred, v.row).witness_dependent) {
                break;
            }
            let Some(t) = hard.first().or(soft.first()) else { break };
            // Everything one check tells: every violation that a single negated guard repairs is learned at once, in
            // one successor tried first; the first violation's alternatives are branched on as well.
            let targets: &[&Violation] = if hard.is_empty() { &soft } else { &hard };
            let mut all = s.clone();
            let mut several = 0;
            for v in targets {
                let j = justify(&model, v.pred, v.row);
                if !j.flags.witness_dependent {
                    continue;
                }
                let (guards, unks) = j.responsible(view);
                // One guard, and every unknown it rests on is in that guard: learning its negation repairs it.
                let covered = |g: &usize| matches!(&j.sym[*g], Sym::Guard((l, _, r, _)) if unks.iter().all(|u| l.iter().chain(r).any(|x| x.1 == T::Unk(*u))));
                if let [g] = guards.as_slice().iter().filter(|g| covered(g)).collect::<Vec<_>>()[..] {
                    if guards.len() > 1 {
                        continue;
                    }
                    if let Some(ds) = learn(&j.sym[*g]).filter(|alts| alts.len() == 1).and_then(|mut alts| alts.pop()) {
                        all.learned.extend(ds);
                        several += 1;
                    }
                }
            }
            let mut next: Vec<State> = vec![];
            if several > 0 {
                all.learned.sort();
                all.learned.dedup();
                next.push(all);
            }
            let j = justify(&model, t.pred, t.row);
            let (guards, unks) = if j.flags.witness_dependent { j.responsible(view) } else { (vec![], vec![]) };
            for gi in guards {
                for ds in learn(&j.sym[gi]).unwrap_or_default() {
                    let mut t = s.clone();
                    t.learned.extend(ds);
                    t.learned.sort();
                    t.learned.dedup();
                    next.push(t);
                }
            }
            for u in unks {
                let k = &view.unks[u];
                match &k.dom {
                    Dom::Set(cands) if !self.fixed.contains_key(&k.name) => {
                        for &c in cands.iter().filter(|&&c| s.ents.get(&u) != Some(&c)) {
                            let mut t = s.clone();
                            t.ents.insert(u, c);
                            next.push(t);
                        }
                    }
                    Dom::Range(..) if !self.fixed.contains_key(&k.name) => {
                        let cur = nums.get(&u).copied().unwrap_or(0) as i128;
                        // To either end of the feasible range: at most cur - 1, or at least cur + 1, as far as it goes.
                        for (d, p) in
                            [(Diff { a: Some(u), b: None, c: cur - 1 }, i64::MIN), (Diff { a: None, b: Some(u), c: -(cur + 1) }, i64::MAX)]
                        {
                            let mut t = s.clone();
                            t.learned.push(d);
                            t.learned.sort();
                            t.push.insert(u, p);
                            next.push(t);
                        }
                    }
                    _ => {}
                }
            }
            for t in next {
                if !seen.contains(&t) && heap.len() < 4096 {
                    seq += 1;
                    heap.push(Reverse((score.0, score.1, seq, t)));
                }
            }
        }
        let (score, witness) = best.unwrap_or(((usize::MAX, 0), BTreeMap::new()));
        Ok(Found { found: score.0 == 0, witness, cycle: None })
    }
}

/// The feasible range of a numeric unknown given the domains and the `before` facts of the view, if they are
/// consistent: the ends a demonstration tries (spec 8).
pub fn range(view: &View, u: usize) -> Option<(i64, i64)> {
    let g = Graph::new(view);
    let hi = g.shortest(false, &[]).ok()?[u + 1];
    let lo = -g.shortest(true, &[]).ok()?[u + 1];
    Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?))
}

/// The feasible range of every numeric unknown (an entity-valued one gets `(0, 0)`), from one pair of shortest-path
/// computations; `None` when the domains and `before` facts are contradictory.
pub fn ranges(view: &View) -> Option<Vec<(i64, i64)>> {
    let g = Graph::new(view);
    let hi = g.shortest(false, &[]).ok()?;
    let lo = g.shortest(true, &[]).ok()?;
    let clamp = |x: i128| x.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
    Some((0..view.unks.len()).map(|u| (clamp(-lo[u + 1]), clamp(hi[u + 1]))).collect())
}
