//! Witness search (system spec 5.6): deterministic, bounded, and untrusted; only the kernel check of the result counts.
//! Numeric unknowns are solved as difference constraints (Bellman-Ford) from the domains, the `before` facts and
//! learned constraints; entity unknowns are tried candidate by candidate. A witness-dependent violation names what
//! to vary (`Just::responsible`): its guards over unknowns are negated and learned, entity unknowns try their other
//! candidates, and numeric unknowns reached through facts or absences are pushed to either end of their range.
//! States are explored best first: fewest hard, then soft, violations of the state they came from.
//!
//! Choices (kernel spec 3.5) are never given a value: every check is the kernel's universal one, and one witness must
//! serve every assignment. Where a choice meets the difference constraints (a `before` fact, a learned guard), it
//! stands for its worst value, so that what is solved for holds under every value of the choice.
use crate::just::{self, justify, Sym};
use loreproof_kernel::syntax::Op;
use loreproof_kernel::{Dom, View, T};
use loreproof_kernel::{Error, Violation};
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

/// The worst value of a numeric choice: its highest (`hi`) or lowest.
fn worst(view: &View, u: usize, hi: bool) -> Option<i128> {
    match view.syms()[u].dom {
        Dom::Range(lo, h) => Some(if hi { h } else { lo } as i128),
        Dom::Set(_) => None,
    }
}

/// A requirement `x_a - x_b <= c` over unknowns and choices made to hold for every value of its choices: a choice
/// stands for its worst value. `None` when it names an entity-valued choice.
fn universal(view: &View, d: Diff) -> Option<Diff> {
    let choice = |x: Option<usize>| x.filter(|&u| crate::open::is_choice(view, u));
    let mut d = d;
    if let Some(u) = choice(d.a) {
        d = Diff { a: None, b: d.b, c: d.c - worst(view, u, true)? };
    }
    if let Some(u) = choice(d.b) {
        d = Diff { a: d.a, b: None, c: d.c + worst(view, u, false)? };
    }
    Some(d)
}

impl Graph {
    /// The graph of domains and `before` facts. With `universal`, a choice is no node: in a `before` fact it stands
    /// for its worst value, so that a solution satisfies the fact under every assignment; otherwise choices are
    /// nodes like unknowns (what some assignment admits).
    fn new(view: &View, universal: bool) -> Graph {
        let mut g = Graph { n: view.syms().len() + 1, edges: vec![] };
        let fixed = |u: usize| universal && crate::open::is_choice(view, u);
        for (u, k) in view.syms().iter().enumerate().filter(|(u, _)| !fixed(*u)) {
            if let Dom::Range(lo, hi) = k.dom {
                g.edges.push((0, u + 1, hi as i128, None));
                g.edges.push((u + 1, 0, -(lo as i128), None));
            }
        }
        let bp = view.pred("before");
        for f in view.facts().iter().filter(|f| Some(f.pred) == bp) {
            // `a + gap <= b`: the worst value of a choice is the highest for `a` and the gap, the lowest for `b`.
            // An offset term `?u + n` is node `u` with offset `n` (a choice: its worst value plus `n`).
            let node = |t: T, hi: bool| match t {
                T::Sym(u, n) if fixed(u) => (0, worst(view, u, hi).unwrap_or(0) + n as i128),
                T::Sym(u, n) => (u + 1, n as i128),
                T::Const(c) => (0, c as i128),
                _ => (0, 0),
            };
            let gap = match f.args[2] {
                T::Const(c) => c as i128,
                T::Sym(u, n) if fixed(u) => worst(view, u, true).unwrap_or(0) + n as i128,
                _ => continue,
            };
            let ((a, na), (b, nb)) = (node(f.args[0], true), node(f.args[1], false));
            // Between two constants there is nothing to solve: the kernel's check reports a fact that fails.
            if a != 0 || b != 0 {
                g.edges.push((b, a, nb - na - gap, Some(view.atom(f))));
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
    /// Whether values satisfy every edge: then no negative cycle exists, and nothing needs solving. Linear in the edges.
    fn satisfied(&self, vals: &[Option<i128>]) -> bool {
        let at = |x: usize| if x == 0 { Some(0) } else { vals.get(x - 1).copied().flatten() };
        self.edges.iter().all(|&(a, b, w, _)| matches!((at(a), at(b)), (Some(x), Some(y)) if y - x <= w))
    }
    /// Numeric values closest to the preferences that satisfy the graph and the learned constraints (spec 5.6). Every
    /// preferred value, clamped to its domain, is pinned at once; when the pins and the learned constraints are
    /// consistent (the usual case: the stored witness, and what a contribution adds), one pair of shortest-path runs
    /// gives every other unknown its lowest feasible value, which together with the pins is a solution, and with
    /// consistent pins each run ends after a pass or two over the edges. Only when the preferences conflict with what
    /// was learned are the unknowns pinned one at a time, in order.
    fn solve(&self, view: &View, learned: &[Diff], prefs: &BTreeMap<usize, i64>) -> Option<BTreeMap<usize, i64>> {
        let nums: Vec<usize> =
            (0..view.syms().len()).filter(|&u| view.syms()[u].ty.numeric() && !crate::open::is_choice(view, u)).collect();
        let dom = |u: usize| match view.syms()[u].dom {
            Dom::Range(lo, hi) => (lo as i128, hi as i128),
            Dom::Set(_) => (0, 0),
        };
        let pin = |u: usize, v: i128| [Diff { a: Some(u), b: None, c: v }, Diff { a: None, b: Some(u), c: -v }];
        let mut extra = learned.to_vec();
        let pinned: BTreeMap<usize, i128> =
            nums.iter().filter_map(|&u| prefs.get(&u).map(|&p| (u, (p as i128).clamp(dom(u).0, dom(u).1)))).collect();
        extra.extend(pinned.iter().flat_map(|(&u, &v)| pin(u, v)));
        if let (Ok(hi), Ok(lo)) = (self.shortest(false, &extra), self.shortest(true, &extra)) {
            return nums
                .iter()
                .map(|&u| Some((u, i64::try_from(pinned.get(&u).copied().unwrap_or(dom(u).0).clamp(-lo[u + 1], hi[u + 1])).ok()?)))
                .collect();
        }
        let mut extra = learned.to_vec();
        let mut out = BTreeMap::new();
        for &u in &nums {
            let hi = self.shortest(false, &extra).ok()?[u + 1];
            let lo = -self.shortest(true, &extra).ok()?[u + 1];
            let v = prefs.get(&u).map_or(dom(u).0, |&p| p as i128).clamp(lo, hi);
            extra.extend(pin(u, v));
            out.insert(u, i64::try_from(v).ok()?);
        }
        Some(out)
    }
}

/// The best witness so far: its score (hard, then soft violations), the witness, and its check.
type Best<'a> = ((usize, usize), BTreeMap<String, String>, just::Universal<'a>);

/// The result of a search.
pub struct Found<'v> {
    /// The witness, if one without hard violations was found; otherwise the best assignment tried.
    pub witness: BTreeMap<String, String>,
    pub found: bool,
    /// Whether no witness at all can exist: the search stopped at a violation that counts and that no witness removes
    /// (the explainer's flags say it occurs under every witness, under an assignment reachable under every witness), or
    /// at a negative cycle. Otherwise a search that found nothing merely ran out (spec 5.6, step 5).
    pub definite: bool,
    /// The `before` facts of a negative cycle among domains and `before` facts: a contradiction.
    pub cycle: Option<Vec<String>>,
    /// The kernel's universal check of `witness` (with the search's `hard`), so that no caller repeats it; `None` when
    /// no check was made (a negative cycle, or a budget of zero).
    pub universal: Option<just::Universal<'v>>,
}

/// A search problem: preferred values, entity unknowns that must keep a value, and which violations count.
pub struct Search<'a, 'b> {
    pub view: &'a View,
    pub start: &'b BTreeMap<String, String>,
    pub fixed: &'b BTreeMap<String, String>,
    pub hard: &'b dyn Fn(&Violation) -> bool,
    pub soft: &'b dyn Fn(&Violation) -> bool,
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

/// The learned constraints that make a guard over unknowns fail, under every value of its choices: one set per
/// alternative.
fn learn(view: &View, sym: &Sym) -> Option<Vec<Vec<Diff>>> {
    let Sym::Guard((l, op, r, false)) = sym else { return None };
    let (mut k, mut coef) = (0i128, BTreeMap::new());
    for (sg, t) in l.iter().map(|x| (x.0.coef(), x.1)).chain(r.iter().map(|x| (-x.0.coef(), x.1))) {
        match t {
            T::Const(c) => k += sg * c as i128,
            T::Sym(u, n) => {
                *coef.entry(u).or_insert(0) += sg;
                k += sg * n as i128;
            }
            _ => {}
        }
    }
    coef.retain(|_, c| *c != 0);
    let alts = negations(*op).iter().filter_map(|&nop| diffs(&coef, k, nop));
    Some(alts.filter_map(|ds| ds.into_iter().map(|d| universal(view, d)).collect()).collect())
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

impl<'a> Search<'a, '_> {
    /// Runs the search. An error is a kernel error (such as `resource`) of some check.
    pub fn run(&self) -> Result<Found<'a>, Error> {
        let view = self.view;
        // A choice stands for its worst value, so that what is solved for holds under every assignment. When some
        // assignments are unreachable, the worst value may be one of them: if that leaves no solution, choices are
        // solved for as nodes instead (what some assignment admits), and the kernel's check decides.
        let mut g = Graph::new(view, true);
        if just::has_unreachable(view) && g.shortest(false, &[]).is_err() {
            g = Graph::new(view, false);
        }
        // The starting values, where they satisfy every domain and `before` fact, show that no negative cycle exists
        // without a shortest-path run over the whole graph (spec 5.6: the work is not the world's size squared).
        let start: Vec<Option<i128>> = view
            .syms()
            .iter()
            .enumerate()
            .map(|(u, k)| {
                self.fixed
                    .get(&k.name)
                    .or(self.start.get(&k.name))
                    .filter(|_| !crate::open::is_choice(view, u))
                    .and_then(|x| x.parse::<i128>().ok())
            })
            .collect();
        let (mut prefs, mut ents) = (BTreeMap::new(), BTreeMap::new());
        for (u, k) in view.syms().iter().enumerate().filter(|(u, _)| !crate::open::is_choice(view, *u)) {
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
                s.ents.iter().map(|(&u, &e)| (view.syms()[u].name.clone(), view.entities()[e as usize].0.clone())).collect();
            w.extend(nums.iter().map(|(&u, v)| (view.syms()[u].name.clone(), v.to_string())));
            w
        };
        if let Err(facts) = if g.satisfied(&start) { Ok(vec![]) } else { g.shortest(false, &[]) } {
            // No completion exists; report the violations under the domain-clamped preferences.
            let nums = view.syms().iter().enumerate().filter_map(|(u, k)| match k.dom {
                Dom::Range(..) if crate::open::is_choice(view, u) => None,
                Dom::Range(lo, hi) => Some((u, prefs.get(&u).copied().unwrap_or(lo).clamp(lo, hi))),
                _ => None,
            });
            let s = State { learned: vec![], ents, push: BTreeMap::new() };
            return Ok(Found { witness: text(&s, &nums.collect()), found: false, definite: true, cycle: Some(facts), universal: None });
        }
        // A fixed numeric unknown is pinned to its value for the whole search.
        let mut pins = vec![];
        for (u, k) in view.syms().iter().enumerate().filter(|(u, _)| !crate::open::is_choice(view, *u)) {
            if let (Dom::Range(..), Some(v)) = (&k.dom, self.fixed.get(&k.name).and_then(|x| x.parse::<i128>().ok())) {
                pins.push(Diff { a: Some(u), b: None, c: v });
                pins.push(Diff { a: None, b: Some(u), c: -v });
            }
        }
        pins.sort();
        let mut heap = BinaryHeap::from([Reverse((0usize, 0usize, 0usize, State { learned: pins, ents, push: BTreeMap::new() }))]);
        let (mut seen, mut checks, mut seq) = (BTreeSet::new(), 0, 0);
        let mut best: Option<Best<'a>> = None;
        let mut definite = false;
        // The unknowns that decide which choice assignments are reachable: what to vary when none is (kernel error
        // `unreachable`) or when a violation arises only under some assignments.
        let reach = just::reach_unknowns(view);
        let mut none_reachable: Option<Error> = None;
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
            // The kernel's universal check: a witness counts only when every choice assignment is free of hard violations.
            // A witness under which no assignment is reachable is no witness, but another may make some reachable.
            let u = match just::check_hard(view, &w, self.hard) {
                Err(e) if e.code == "unreachable" && !reach.is_empty() => {
                    checks += 1;
                    for t in self.vary(&s, &nums, &reach) {
                        if !seen.contains(&t) && heap.len() < 4096 {
                            seq += 1;
                            heap.push(Reverse((usize::MAX, 0, seq, t)));
                        }
                    }
                    none_reachable.get_or_insert(e);
                    continue;
                }
                r => r?,
            };
            checks += 1;
            let (next, score, keep, settled) = self.successors(&s, &nums, &u, best.as_ref().map(|b| b.0), &reach);
            definite |= settled;
            if keep || settled {
                best = Some((score, w, u));
            }
            let Some(next) = next else { break };
            for t in next {
                if !seen.contains(&t) && heap.len() < 4096 {
                    seq += 1;
                    heap.push(Reverse((score.0, score.1, seq, t)));
                }
            }
        }
        Ok(match best {
            Some((score, witness, u)) => {
                Found { found: score.0 == 0, definite: definite && score.0 > 0, witness, cycle: None, universal: Some(u) }
            }
            None if none_reachable.is_some() => return Err(none_reachable.expect("checked")),
            None => Found { found: false, definite: false, witness: BTreeMap::new(), cycle: None, universal: None },
        })
    }

    /// What one check under a state's witness tells: the states to try next (`None`: stop searching), the witness's
    /// score (hard, then soft violations), and whether it is the best so far and is kept.
    fn successors(
        &self,
        s: &State,
        nums: &BTreeMap<usize, i64>,
        u: &just::Universal,
        best: Option<(usize, usize)>,
        reach: &[usize],
    ) -> (Option<Vec<State>>, (usize, usize), bool, bool) {
        let view = self.view;
        let (model, vs) = (&u.model, &u.violations);
        let hard: Vec<&Violation> = vs.iter().filter(|v| (self.hard)(v)).collect();
        let soft: Vec<&Violation> = vs.iter().filter(|v| (self.soft)(v)).collect();
        let score = (hard.len(), soft.len());
        let better = best.is_none_or(|b| score < b);
        if score == (0, 0) {
            return (None, score, better, false);
        }
        // A violation that is not witness-dependent is reported under every witness: no search can remove it. With
        // choices it may arise under another assignment than earlier states reported, so it is what is reported. One
        // that arises only under some assignments is not settled so when which are reachable hangs on unknowns.
        let mut flags = just::justifier(model);
        if hard.iter().any(|v| {
            let f = flags.flags(v.pred, v.row).unwrap_or_else(|_| just::flags(model, v.pred, v.row));
            !f.witness_dependent && (reach.is_empty() || !f.choice_dependent)
        }) {
            return (None, score, better || !view.choices().is_empty(), true);
        }
        let Some(t) = hard.first().or(soft.first()) else { return (None, score, better, false) };
        // Everything one check tells: every violation that a single negated guard repairs is learned at once, in
        // one successor tried first; the first violation's alternatives are branched on as well.
        let targets: &[&Violation] = if hard.is_empty() { &soft } else { &hard };
        let mut all = s.clone();
        let mut several = 0;
        for v in targets {
            let j = justify(model, v.pred, v.row);
            if !j.flags.witness_dependent {
                continue;
            }
            let (guards, unks) = j.responsible(view);
            // One guard, and every unknown it rests on is in that guard: learning its negation repairs it.
            let covered = |g: &usize| matches!(&j.sym[*g], Sym::Guard((l, _, r, _)) if unks.iter().all(|u| l.iter().chain(r).any(|x| matches!(x.1, T::Sym(w, _) if w == *u))));
            if let [g] = guards.as_slice().iter().filter(|g| covered(g)).collect::<Vec<_>>()[..] {
                if guards.len() > 1 {
                    continue;
                }
                if let Some(ds) = learn(view, &j.sym[*g]).filter(|alts| alts.len() == 1).and_then(|mut alts| alts.pop()) {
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
        let j = justify(model, t.pred, t.row);
        let (guards, mut unks) = if j.flags.witness_dependent { j.responsible(view) } else { (vec![], vec![]) };
        if j.flags.choice_dependent {
            for &u in reach {
                if !unks.contains(&u) {
                    unks.push(u);
                }
            }
        }
        for gi in guards {
            for ds in learn(view, &j.sym[gi]).unwrap_or_default() {
                let mut t = s.clone();
                t.learned.extend(ds);
                t.learned.sort();
                t.learned.dedup();
                next.push(t);
            }
        }
        next.extend(self.vary(s, nums, &unks));
        (Some(next), score, better, false)
    }

    /// The states that vary each of the unknowns `unks` (not fixed ones): an entity-valued one takes each other
    /// candidate; a numeric one is pushed to either end of its feasible range.
    fn vary(&self, s: &State, nums: &BTreeMap<usize, i64>, unks: &[usize]) -> Vec<State> {
        let mut next = vec![];
        for &u in unks {
            let k = &self.view.syms()[u];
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
        next
    }
}

/// The feasible range of a numeric unknown given the domains and the `before` facts of the view, if they are
/// consistent: the ends a demonstration tries (spec 8).
pub fn range(view: &View, u: usize) -> Option<(i64, i64)> {
    let g = Graph::new(view, true);
    let hi = g.shortest(false, &[]).ok()?[u + 1];
    let lo = -g.shortest(true, &[]).ok()?[u + 1];
    Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?))
}

/// The feasible range of every numeric unknown and choice (an entity-valued one gets `(0, 0)`) under some choice
/// assignment, from one pair of shortest-path computations; `None` when the domains and `before` facts are
/// contradictory. Choices are nodes here: a value outside these ranges violates a `before` fact under every
/// assignment it occurs in.
pub fn ranges(view: &View) -> Option<Vec<(i64, i64)>> {
    let g = Graph::new(view, false);
    let hi = g.shortest(false, &[]).ok()?;
    let lo = g.shortest(true, &[]).ok()?;
    let clamp = |x: i128| x.clamp(i64::MIN as i128, i64::MAX as i128) as i64;
    Some((0..view.syms().len()).map(|u| (clamp(-lo[u + 1]), clamp(hi[u + 1]))).collect())
}

/// A witness found from nothing, never from a stored one: every numeric unknown at the lowest (`high`: highest) value
/// its domain and the `before` facts allow, every entity-valued one at its first (last) candidate as declared.
/// Admissible whenever the domains and `before` facts are consistent (`None` otherwise); not searched, so it may
/// violate other constraints. What reports compute from it depends on the view alone (spec 13.1).
pub fn canonical(view: &View, high: bool) -> Option<BTreeMap<String, String>> {
    let g = Graph::new(view, true);
    let hi = g.shortest(false, &[]).ok()?;
    let lo = g.shortest(true, &[]).ok()?;
    let mut w = BTreeMap::new();
    for (u, k) in view.syms().iter().enumerate().filter(|(u, _)| !crate::open::is_choice(view, *u)) {
        let v = match &k.dom {
            Dom::Range(..) => i64::try_from(if high { hi[u + 1] } else { -lo[u + 1] }).ok()?.to_string(),
            Dom::Set(c) => view.entities()[*(if high { c.last()? } else { c.first()? }) as usize].0.clone(),
        };
        w.insert(k.name.clone(), v);
    }
    // Pinning the low ends together may break a `before` fact between two unknowns; solve from them as preferences.
    let nums: BTreeMap<usize, i64> =
        view.syms().iter().enumerate().filter_map(|(u, k)| w.get(&k.name).and_then(|v| v.parse().ok()).map(|v| (u, v))).collect();
    let solved = g.solve(view, &[], &nums)?;
    for (u, v) in solved {
        w.insert(view.syms()[u].name.clone(), v.to_string());
    }
    Some(w)
}

/// A witness search from nothing (spec 5.4, 6.4, 13.1): from `canonical`, never from the stored witness, so that what
/// it finds depends on the view alone.
pub fn from_nothing<'v>(
    view: &'v View,
    fixed: &BTreeMap<String, String>,
    hard: &dyn Fn(&Violation) -> bool,
    budget: usize,
) -> Result<Found<'v>, Error> {
    let start = canonical(view, false).unwrap_or_default();
    let none = |_: &Violation| false;
    Search { view, start: &start, fixed, hard, soft: &none, budget }.run()
}

/// A witness found from nothing that gives the unknowns named in `prefs` those values where the domains and `before`
/// facts allow it (the others at their lowest, as in `canonical`): one under which a row the bounds' possible copy
/// derives with those values may be seen to hold.
pub fn near(view: &View, prefs: &BTreeMap<String, String>) -> Option<BTreeMap<String, String>> {
    let mut w = canonical(view, false)?;
    let g = Graph::new(view, true);
    let mut nums: BTreeMap<usize, i64> = BTreeMap::new();
    for (u, k) in view.syms().iter().enumerate().filter(|(u, _)| !crate::open::is_choice(view, *u)) {
        let v = prefs.get(&k.name).or(w.get(&k.name)).cloned()?;
        match &k.dom {
            Dom::Range(..) => _ = nums.insert(u, v.parse().ok()?),
            Dom::Set(c) => {
                if view.ent(&v).is_some_and(|e| c.contains(&(e as i64))) {
                    w.insert(k.name.clone(), view.entities()[view.ent(&v)?].0.clone());
                }
            }
        }
    }
    for (u, v) in g.solve(view, &[], &nums)? {
        w.insert(view.syms()[u].name.clone(), v.to_string());
    }
    Some(w)
}
