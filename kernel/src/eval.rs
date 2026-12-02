//! Semi-naive bottom-up evaluation of the ground program, stratum by stratum (spec 3.2), within a work budget
//! (spec 5.2). Nothing is recorded about how a fact was derived but the round of its stratum's evaluation in which it
//! first was, which is what an explainer needs to rebuild a derivation that is well founded.
use crate::check::{sum, RAtom, RLit, Rule, Val, View, T};
use crate::witness::{ground_atom, ground_rule};
use crate::{Error, Violation};
use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};

const NONE: u32 = u32::MAX;

/// Identity hasher for keys that are already mixed; maps are only looked up, never iterated.
#[derive(Default)]
struct Id(u64);
impl Hasher for Id {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!("only u64 keys are hashed")
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = n;
    }
}

fn mix(vals: impl Iterator<Item = Val>) -> u64 {
    let mut h: u64 = 0x9E37_79B9_7F4A_7C15;
    for v in vals {
        h = (h ^ v as u64).wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^= h >> 31;
    }
    h
}

/// Takes `n` units of work (spec 5.2), or fails with `resource` when they are not left.
pub(crate) fn spend(work: &mut u64, n: u64) -> Result<(), Error> {
    *work = work.checked_sub(n).ok_or_else(|| Error::new("resource", "work budget exceeded (see --max-work)".into()))?;
    Ok(())
}

/// What a value and an index entry of a row count as towards what is held, in units of about 8 bytes (spec 5.2).
const VALUE: usize = 2;
const ENTRY: usize = 5;

/// Hash index on some columns: key hash -> newest row; `next[r]` is the next older row with the same hash. Rows are
/// only appended, so every chain lists rows newest first, in decreasing row number; `Run::exec` relies on this.
struct Index {
    cols: Vec<usize>,
    head: HashMap<u64, u32, BuildHasherDefault<Id>>,
    next: Vec<u32>,
}

/// The facts of one predicate, in insertion order, with the round that first derived each, which only derived facts
/// have. Index 0 covers all columns and deduplicates.
pub(crate) struct Rel {
    arity: usize,
    n: u32,
    data: Vec<Val>,
    idx: Vec<Index>,
    round: Vec<u32>,
}

impl Rel {
    fn new(arity: usize) -> Rel {
        let all = Index { cols: (0..arity).collect(), head: HashMap::default(), next: vec![] };
        Rel { arity, n: 0, data: vec![], idx: vec![all], round: vec![] }
    }
    /// What a row counts as.
    fn weight(&self) -> u64 {
        (VALUE * self.arity + ENTRY * self.idx.len()) as u64
    }
    /// What the rows count as.
    fn held(&self) -> u64 {
        self.n as u64 * self.weight()
    }
    /// The index on some columns, made if there is none, in the `room` left.
    fn index(&mut self, cols: Vec<usize>, room: &mut u64) -> Result<usize, Error> {
        if let Some(i) = self.idx.iter().position(|x| x.cols == cols) {
            return Ok(i);
        }
        spend(room, self.n as u64 * ENTRY as u64)?;
        let mut ix = Index { cols, head: HashMap::default(), next: vec![] };
        for r in 0..self.n {
            let h = mix(ix.cols.iter().map(|&c| self.row(r)[c]));
            ix.next.push(ix.head.insert(h, r).unwrap_or(NONE));
        }
        self.idx.push(ix);
        Ok(self.idx.len() - 1)
    }
    fn row(&self, r: u32) -> &[Val] {
        &self.data[r as usize * self.arity..(r as usize + 1) * self.arity]
    }
    fn first(&self, ix: usize, h: u64) -> u32 {
        self.idx[ix].head.get(&h).copied().unwrap_or(NONE)
    }
    /// The row holding this tuple, if any.
    fn find(&self, t: &[Val]) -> Option<u32> {
        let mut r = self.first(0, mix(t.iter().copied()));
        while r != NONE && self.row(r) != t {
            r = self.idx[0].next[r as usize];
        }
        (r != NONE).then_some(r)
    }
    /// Appends the tuple, first derived in `round` (0 for a base fact, which keeps none), unless present; returns
    /// whether it was new. Fails with `resource` when there is no `room` left for it (spec 5.2).
    fn insert(&mut self, t: &[Val], round: u32, room: &mut u64) -> Result<bool, Error> {
        if self.find(t).is_some() {
            return Ok(false);
        }
        let r = self.n;
        if r >= NONE - 1 {
            return Err(Error::new("resource", "too many facts in one predicate".into()));
        }
        spend(room, self.weight())?;
        self.data.extend_from_slice(t);
        if round > 0 {
            self.round.push(round);
        }
        self.n += 1;
        for ix in &mut self.idx {
            let h = mix(ix.cols.iter().map(|&c| t[c]));
            ix.next.push(ix.head.insert(h, r).unwrap_or(NONE));
        }
        Ok(true)
    }
}

enum Act {
    Check(T),
    Bind(usize),
    Skip,
}

/// Lookup of one atom: its position among the positive atoms, index to probe, key terms for its columns, and what to do
/// with each column.
struct Probe {
    atom: usize,
    pred: usize,
    ix: usize,
    key: Vec<T>,
    acts: Vec<Act>,
}

/// Join order for one rule with positive atom `delta` first: positive atoms, then the guards (indices into the body),
/// then negations.
struct Plan {
    scans: Vec<Probe>,
    guards: Vec<usize>,
    negs: Vec<Probe>,
}

fn probe(atom: usize, a: &RAtom, bound: &mut [bool], rels: &mut [Rel], room: &mut u64) -> Result<Probe, Error> {
    let (mut cols, mut key, mut acts, mut fresh) = (vec![], vec![], vec![], vec![]);
    for (c, &t) in a.args.iter().enumerate() {
        match t {
            T::Any => acts.push(Act::Skip),
            T::Var(v) if !bound[v] => {
                bound[v] = true;
                fresh.push(v);
                acts.push(Act::Bind(v));
            }
            // Bound by an earlier column of this atom: checked against the row, not looked up.
            T::Var(v) if fresh.contains(&v) => acts.push(Act::Check(t)),
            _ => {
                cols.push(c);
                key.push(t);
                acts.push(Act::Check(t));
            }
        }
    }
    Ok(Probe { atom, pred: a.pred, ix: rels[a.pred].index(cols, room)?, key, acts })
}

/// Plans a rule with its positive atom `delta` first, then repeatedly the atom with the most bound columns (earliest on
/// ties), kept in a heap so that planning takes time `n log n` in the rule's size `n`. It costs `n` units of work.
fn plan(rule: &Rule, delta: usize, rels: &mut [Rel], work: &mut u64, room: &mut u64) -> Result<Plan, Error> {
    spend(work, rule.body.len() as u64)?;
    let pos: Vec<&RAtom> = rule.body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a) } else { None }).collect();
    // For each variable, the atoms in which it occurs, once per occurrence; for each atom, its bound columns.
    let mut occurs = vec![vec![]; rule.vars.len()];
    let mut nbound: Vec<usize> = vec![0; pos.len()];
    for (j, a) in pos.iter().enumerate() {
        for t in &a.args {
            match t {
                T::Var(v) => occurs[*v].push(j),
                T::Const(_) => nbound[j] += 1,
                _ => {}
            }
        }
    }
    let mut heap: BinaryHeap<(usize, Reverse<usize>)> = (0..pos.len()).map(|j| (nbound[j], Reverse(j))).collect();
    let (mut bound, mut taken, mut scans) = (vec![false; rule.vars.len()], vec![false; pos.len()], vec![]);
    let mut next = (!pos.is_empty()).then_some(delta);
    while let Some(j) = next {
        taken[j] = true;
        let p = probe(j, pos[j], &mut bound, rels, room)?;
        for v in p.acts.iter().filter_map(|a| if let Act::Bind(v) = a { Some(*v) } else { None }) {
            for &k in occurs[v].iter().filter(|&&k| !taken[k]) {
                nbound[k] += 1;
                heap.push((nbound[k], Reverse(k)));
            }
        }
        scans.push(p);
        // Entries are pushed again when a count grows; a stale one no longer has its atom's count.
        next = std::iter::from_fn(|| heap.pop()).find(|&(n, Reverse(k))| !taken[k] && n == nbound[k]).map(|(_, Reverse(k))| k);
    }
    let guards = (0..rule.body.len()).filter(|&i| matches!(rule.body[i], RLit::Guard(..))).collect();
    let negs = rule.body.iter().filter_map(|l| if let RLit::Neg(a) = l { Some(probe(0, a, &mut bound, rels, room)) } else { None });
    Ok(Plan { scans, guards, negs: negs.collect::<Result<_, _>>()? })
}

/// One execution of a plan: the bindings it enumerates, the work and the room left, and the distinct head tuples it
/// found, deduplicated as they are found. Memory stays proportional to the model, not to the bindings; the tuples are
/// checked against the model only when merged, while that hash bucket is in cache.
struct Run<'a> {
    rels: &'a [Rel],
    rule: &'a Rule,
    plan: &'a Plan,
    ranges: Vec<(u32, u32)>,
    env: Vec<Val>,
    work: u64,
    room: u64,
    head: Vec<Val>,
    new: Rel,
}

impl Run<'_> {
    fn val(&self, t: T) -> Val {
        match t {
            T::Var(v) => self.env[v],
            T::Const(c) => c,
            T::Any | T::Sym(..) => unreachable!("evaluated rules are ground"),
        }
    }
    fn matches(&mut self, acts: &[Act], row: &[Val]) -> bool {
        for (a, &x) in acts.iter().zip(row) {
            match *a {
                Act::Check(t) if self.val(t) != x => return false,
                Act::Bind(v) => self.env[v] = x,
                _ => {}
            }
        }
        true
    }
    /// The error `code` at this rule: `resource` when the budget is exhausted (spec 5.2), or `overflow`.
    #[cold]
    fn fail(&self, code: &'static str) -> Error {
        let what = if code == "resource" { "work budget exceeded (see --max-work)" } else { "arithmetic overflow in a guard" };
        Error::at(code, &self.rule.at.file, self.rule.at.line, what.into())
    }
    fn start(&self, s: usize) -> u32 {
        let p = &self.plan.scans[s];
        self.rels[p.pred].first(p.ix, mix(p.key.iter().map(|&t| self.val(t))))
    }
    /// Enumerates the matches of the positive atoms in plan order, depth first, with one cursor per atom in place of
    /// recursion: `cur[s]` is the next row of atom `s`'s hash chain to examine.
    fn exec(&mut self) -> Result<(), Error> {
        let (plan, rels) = (self.plan, self.rels);
        let n = plan.scans.len();
        if n == 0 {
            return self.finish();
        }
        let mut cur = vec![NONE; n];
        cur[0] = self.start(0);
        let (mut s, mut work) = (0, self.work);
        loop {
            let p = &plan.scans[s];
            let (rel, (lo, hi)) = (&rels[p.pred], self.ranges[p.atom]);
            let mut r = cur[s];
            // Chains list rows newest first (see `Index`), so the first row below `lo` ends the walk. Each row examined
            // counts against the budget. The last atom finishes every match in place; any other descends on its first.
            while r != NONE && r >= lo {
                if work == 0 {
                    return Err(self.fail("resource"));
                }
                work -= 1;
                if r < hi && self.matches(&p.acts, rel.row(r)) {
                    if s + 1 < n {
                        break;
                    }
                    self.finish()?;
                }
                r = rel.idx[p.ix].next[r as usize];
            }
            if r == NONE || r < lo {
                if s == 0 {
                    self.work = work;
                    return Ok(());
                }
                s -= 1;
                continue;
            }
            cur[s] = rel.idx[p.ix].next[r as usize];
            s += 1;
            cur[s] = self.start(s);
        }
    }
    /// All positive atoms matched: every guard is evaluated (so overflow does not depend on literal order), then negations.
    // Inlined: it runs once per match of the last atom, the hottest path of evaluation.
    #[inline(always)]
    fn finish(&mut self) -> Result<(), Error> {
        let mut ok = true;
        for &g in &self.plan.guards {
            if let RLit::Guard(a, op, b, _) = &self.rule.body[g] {
                match (sum(a, |t| self.val(t)), sum(b, |t| self.val(t))) {
                    // Entity ids compare like entity names (see `check::View::ents`).
                    (Some(x), Some(y)) => ok &= op.holds(x, y),
                    _ => return Err(self.fail("overflow")),
                }
            }
        }
        for p in &self.plan.negs {
            // Every variable of a negated atom is bound, so each column is a check or `_`.
            let rel = &self.rels[p.pred];
            let mut r = rel.first(p.ix, mix(p.key.iter().map(|&t| self.val(t))));
            while ok && r != NONE {
                ok = !p.acts.iter().zip(rel.row(r)).all(|(a, &x)| !matches!(a, Act::Check(t) if self.val(*t) != x));
                r = rel.idx[p.ix].next[r as usize];
            }
        }
        if ok {
            let mut head = std::mem::take(&mut self.head);
            head.clear();
            head.extend(self.rule.head.args.iter().map(|&t| self.val(t)));
            self.new.insert(&head, 0, &mut self.room)?;
            self.head = head;
        }
        Ok(())
    }
}

/// A part of a view that is evaluated together: some predicates, their facts (those without unknowns or choices
/// first), the rules for them, the strata of those rules in order, and the constraints and `unreachable` statements
/// among them. In a view without choices an `unreachable` statement is checked statically and never evaluated (spec
/// 2.3), so no part holds its rules. Built once per check, so that what an assignment sets up is its own part only.
pub(crate) struct Part {
    preds: Vec<usize>,
    facts: Vec<u32>,
    rules: Vec<usize>,
    strata: Vec<usize>,
    pub(crate) heads: Vec<usize>,
}

impl Part {
    pub(crate) fn new(view: &View, keep: impl Fn(usize) -> bool) -> Part {
        let preds: Vec<usize> = (0..view.preds().len()).filter(|&p| keep(p)).collect();
        let keep = &keep;
        let facts = [false, true].into_iter().flat_map(|symbolic| {
            let fs = view.facts().iter().enumerate();
            fs.filter(move |(_, f)| f.args.iter().any(|t| matches!(t, T::Sym(..))) == symbolic && keep(f.pred)).map(|(i, _)| i as u32)
        });
        let facts = facts.collect();
        let evaluated = |p: usize| keep(p) && (!view.preds()[p].unreachable || !view.choices().is_empty());
        // The rules of a stratum share their head's component, so the first one's head stands for them all.
        let strata: Vec<usize> = (0..view.strata().len()).filter(|&s| evaluated(view.rules()[view.strata()[s][0]].head.pred)).collect();
        let rules = strata.iter().flat_map(|&s| view.strata()[s].iter().copied()).collect();
        let heads = preds.iter().copied().filter(|&p| view.preds()[p].constraint).collect();
        Part { preds, facts, rules, strata, heads }
    }
}

/// The perfect model of a view under a witness and a choice assignment.
pub struct Model<'v> {
    view: &'v View,
    /// The witness and the choice assignment: the value of each unknown and choice, by index into `View::syms`.
    vals: Vec<Val>,
    /// The view's rules and constraints with those values applied, where they are evaluated.
    rules: Vec<Rule>,
    rels: Vec<Rel>,
    /// What may still be held (spec 5.2).
    room: u64,
}

/// The model under `vals`, with the predicates of `vary` computed afresh on `prev`, which must come from this function
/// for the same view, witness and parts; without it, those of `fixed` are computed first. Every evaluated predicate is
/// in one part, and `fixed` reads only `fixed`. Each assignment costs the work of setting `vary` up besides evaluation.
/// The facts of the first model, and of each made from it, may count as `room` in all (spec 5.2).
//
// Why reusing `fixed` gives the model of evaluating everything afresh: by induction over the strata, a predicate that
// no choice affects has the same facts under every assignment, since its facts hold no choice and its rules read only
// such predicates. So computing it once computes it for every assignment; and as its strata read only such predicates,
// computing them before the others, which then follow in their own order, keeps a valid stratum order. Rows, their
// order and their rounds depend only on what a stratum reads, so they match too. An error in a fixed stratum would
// arise under every assignment, and arises at the first; only the work counted differs (spec 5.2).
pub(crate) fn evaluate<'v>(
    view: &'v View,
    prev: Option<Model<'v>>,
    vals: &[Val],
    fixed: &Part,
    vary: &Part,
    work: &mut u64,
    room: u64,
) -> Result<Model<'v>, Error> {
    let mut m = match prev {
        Some(m) => m,
        None => {
            let rels = view.preds().iter().map(|p| Rel::new(p.cols.len())).collect();
            let mut m = Model { view, rules: view.rules().to_vec(), rels, vals: vals.to_vec(), room };
            m.compute(fixed, work)?;
            m
        }
    };
    spend(work, vary.rules.len() as u64)?;
    m.vals = vals.to_vec();
    for &p in &vary.preds {
        m.room += m.rels[p].held();
        m.rels[p] = Rel::new(view.preds()[p].cols.len());
    }
    m.compute(vary, work)?;
    Ok(m)
}

impl<'v> Model<'v> {
    /// Applies the values to the part's rules, adds its facts (a unit of work each), and evaluates its strata in order.
    /// Every predicate those strata read outside the part must already be complete.
    fn compute(&mut self, part: &Part, work: &mut u64) -> Result<(), Error> {
        let view = self.view;
        for &ri in &part.rules {
            self.rules[ri] = ground_rule(&view.rules()[ri], &self.vals)?;
        }
        for &i in &part.facts {
            spend(work, 1)?;
            let f = &view.facts()[i as usize];
            let overflow = || Error::new("overflow", format!("an offset term overflows in the fact {}", view.atom(f)));
            let t = ground_atom(f, &self.vals).ok_or_else(overflow)?;
            let t: Vec<Val> = t.args.iter().map(|t| if let T::Const(c) = t { *c } else { unreachable!("facts are ground") }).collect();
            self.rels[f.pred].insert(&t, 0, &mut self.room)?;
        }
        for &s in &part.strata {
            self.stratum(s, work)?;
        }
        Ok(())
    }

    /// Evaluates one stratum to its least fixpoint, semi-naively. The first round runs each rule once, its first
    /// positive atom as delta, over all facts. Later rounds see only new facts as delta, which only predicates of this
    /// stratum get: one plan per atom of such a predicate, made when it first has something to do.
    fn stratum(&mut self, s: usize, work: &mut u64) -> Result<(), Error> {
        let (view, rules, rels, room) = (self.view, &self.rules, &mut self.rels, &mut self.room);
        let heads = &view.heads()[s];
        let slot = |p: usize| view.place(p).filter(|x| x.0 == s).map(|x| x.1);
        let mut cands: Vec<(usize, usize, Option<Plan>)> = vec![];
        for &ri in &view.strata()[s] {
            let pos: Vec<usize> = rules[ri].body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a.pred) } else { None }).collect();
            cands.extend((0..pos.len().max(1)).filter(|&d| d == 0 || slot(pos[d]).is_some()).map(|d| (ri, d, None)));
        }
        let (mut ds, mut round) = (vec![0u32; heads.len()], 0);
        loop {
            round += 1;
            let end: Vec<u32> = heads.iter().map(|&p| rels[p].n).collect();
            for (ri, d, plan) in &mut cands {
                let rule = &rules[*ri];
                let at = |e: Error| if e.line > 0 { e } else { Error::at(e.code, &rule.at.file, rule.at.line, e.msg) };
                // Atoms before the delta atom see old facts, the delta atom new ones, later atoms all. A predicate of a
                // lower stratum is complete: all its facts are new in the first round and old after.
                let ranges: Vec<(u32, u32)> = (rule.body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a.pred) } else { None }))
                    .enumerate()
                    .map(|(j, p)| {
                        let (old, all) = match slot(p) {
                            Some(k) => (ds[k], end[k]),
                            None => (if round == 1 { 0 } else { rels[p].n }, rels[p].n),
                        };
                        match j.cmp(d) {
                            Ordering::Less => (0, old),
                            Ordering::Equal => (old, all),
                            Ordering::Greater => (0, all),
                        }
                    })
                    .collect();
                if ranges.iter().any(|(lo, hi)| lo >= hi) || (ranges.is_empty() && round > 1) {
                    continue;
                }
                let plan: &Plan = match plan {
                    Some(p) => p,
                    None => plan.insert(self::plan(rule, *d, rels, work, room).map_err(at)?),
                };
                let new = Rel::new(rule.head.args.len());
                let env = vec![0; rule.vars.len()];
                let mut run = Run { rels: &*rels, rule, plan, ranges, env, work: *work, room: *room, head: vec![], new };
                run.exec().map_err(at)?;
                (*work, *room) = (run.work, run.room);
                let new = run.new;
                let rel = &mut rels[rule.head.pred];
                for i in 0..new.n {
                    rel.insert(new.row(i), round, room).map_err(at)?;
                }
                *room += new.held();
            }
            let grew = heads.iter().zip(&end).any(|(&p, &e)| rels[p].n > e);
            ds = end;
            if !grew {
                return Ok(());
            }
        }
    }

    /// The view.
    pub fn view(&self) -> &'v View {
        self.view
    }
    /// The value of each unknown and choice, by index into `View::syms`: the witness and the choice assignment.
    pub fn values(&self) -> &[Val] {
        &self.vals
    }
    /// The view's rules, constraints and `unreachable` statements with those values applied, where they are evaluated;
    /// as written where they are not.
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }
    /// The choice assignment the model is under, as (name, value text), bytewise by name (spec 5.2).
    pub fn choices(&self) -> Vec<(String, String)> {
        self.view.assignment(&self.vals)
    }
    /// The number of facts of a predicate.
    pub fn count(&self, pred: usize) -> u32 {
        self.rels.get(pred).map_or(0, |r| r.n)
    }
    /// The values of a fact, by predicate and row.
    pub fn row(&self, pred: usize, row: u32) -> Option<&[Val]> {
        self.rels.get(pred).filter(|r| row < r.n).map(|r| r.row(row))
    }
    /// The row of a fact, if it holds.
    pub fn find(&self, pred: usize, tuple: &[Val]) -> Option<u32> {
        self.rels.get(pred)?.find(tuple)
    }
    /// The round of its stratum's evaluation in which a fact was first derived, from 1; 0 for a base fact. A fact has
    /// a derivation whose body facts of the same stratum all have smaller rounds.
    pub fn round(&self, pred: usize, row: u32) -> Option<u32> {
        let rel = self.rels.get(pred).filter(|r| row < r.n)?;
        Some(rel.round.get(row as usize).copied().unwrap_or(0))
    }
    /// An atom with the values applied to its unknowns and choices; `None` when an offset overflows or a symbol is
    /// not the view's.
    pub fn ground(&self, a: &RAtom) -> Option<RAtom> {
        a.args.iter().all(|t| !matches!(t, T::Sym(u, _) if *u >= self.vals.len())).then(|| ground_atom(a, &self.vals))?
    }
    /// What may still be held (spec 5.2).
    pub(crate) fn room(&self) -> u64 {
        self.room
    }
    /// The rows of the given constraints or `unreachable` statements, as violations, unsorted, in the `room` left: each
    /// counts 8 for each character of its atom (spec 5.2).
    pub(crate) fn heads(&self, preds: &[usize], room: &mut u64) -> Result<Vec<Violation>, Error> {
        let view = self.view;
        let mut out = vec![];
        for &c in preds {
            let p = &view.preds()[c];
            for row in 0..self.rels[c].n {
                let vals = self.rels[c].row(row);
                let args = vals.iter().zip(&p.cols).map(|(v, ty)| view.val(*ty, *v)).collect();
                let atom = view.atom(&RAtom { pred: c, args: vals.iter().map(|&v| T::Const(v)).collect() });
                spend(room, 8 * atom.len() as u64).map_err(|e| match self.rules.iter().find(|r| r.head.pred == c) {
                    Some(r) => Error::at(e.code, &r.at.file, r.at.line, e.msg),
                    None => e,
                })?;
                out.push(Violation { constraint: p.name.clone(), args, atom, pred: c, row });
            }
        }
        Ok(out)
    }
    /// Every fact of the model (not constraints), canonical, sorted bytewise.
    pub fn dump(&self) -> Vec<String> {
        let mut out = vec![];
        for (p, rel) in self.rels.iter().enumerate().filter(|(p, _)| !self.view.preds()[*p].constraint) {
            out.extend((0..rel.n).map(|r| self.view.atom(&RAtom { pred: p, args: rel.row(r).iter().map(|&v| T::Const(v)).collect() })));
        }
        out.sort();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load_str;

    /// Everything evaluated afresh.
    fn afresh(v: &View) -> Result<Model<'_>, Error> {
        evaluate(v, None, &[], &Part::new(v, |_| false), &Part::new(v, |_| true), &mut { crate::DEFAULT_MAX_WORK }, u64::MAX)
    }

    fn model_of(src: &str) -> Vec<String> {
        afresh(&load_str(src).unwrap()).unwrap().dump()
    }

    #[test]
    fn guard_arithmetic() {
        use crate::check::Sign;
        let t = |a: &[(i64, Val)]| {
            let side: Vec<(Sign, T)> = a.iter().map(|&(s, v)| (if s < 0 { Sign::Minus } else { Sign::Plus }, T::Const(v))).collect();
            sum(&side, |t| if let T::Const(c) = t { c } else { 0 })
        };
        assert_eq!(t(&[(1, 3), (1, 4), (-1, 10)]), Some(-3));
        assert_eq!(t(&[(1, i64::MAX), (1, 1), (-1, 1)]), None);
        assert_eq!(t(&[(1, i64::MAX), (-1, 1), (1, 1)]), Some(i64::MAX));
        assert_eq!(t(&[(1, i64::MIN), (-1, 1)]), None);
        assert_eq!(t(&[(1, 0), (-1, i64::MIN)]), None);
        // Every sign is read as written, the first one included, as the proof checker reads it.
        assert_eq!(t(&[(-1, 3), (1, 1)]), Some(-2));
        assert_eq!(t(&[(-1, i64::MIN)]), None);
    }

    #[test]
    fn overflow_is_independent_of_literal_order() {
        // The first guard fails for N = 1, yet the second still overflows: overflow is an error either way.
        let src = "pred n(int). pred r(int). n(1). n(9223372036854775807). r(N) :- n(N), N > 5, N + 1 > 0.";
        let v = load_str(src).unwrap();
        assert_eq!(afresh(&v).err().unwrap().code, "overflow");
        let src = "pred n(int). pred r(int). n(1). r(N) :- n(N), N > 5, N + 1 > 0.";
        assert_eq!(model_of(src), ["n(1)"]);
        // A false negated atom does not spare the guard; an unmatched positive atom does.
        let code = |s: &str| afresh(&load_str(s).unwrap()).err().map_or("ok", |e| e.code);
        let big = "pred n(int). pred m(int). pred r(int). n(9223372036854775807). m(9223372036854775807).";
        assert_eq!(code(&format!("{big} r(N) :- n(N), not m(N), N + 1 > 0.")), "overflow");
        assert_eq!(code(&format!("{big} r(N) :- n(N), m(1), N + 1 > 0.")), "ok");
        assert_eq!(code(&format!("{big} constraint c() :- not m(1), 1 - 9223372036854775807 - 3 < 0.")), "overflow");
    }

    #[test]
    fn entity_order_is_bytewise() {
        let src = "sort s. entity b : s. entity a_ : s. entity a : s. entity ab : s. pred p(s). pred lt(s, s). pred top(s, s).\n\
                   p(b). p(a_). p(a). p(ab). top(b, a_). lt(X, Y) :- p(X), p(Y), top(T, E), X < Y, Y <= T, X != E.";
        let m = model_of(src);
        let lt: Vec<&String> = m.iter().filter(|f| f.starts_with("lt")).collect();
        assert_eq!(lt, ["lt(a,a_)", "lt(a,ab)", "lt(a,b)", "lt(ab,b)"]);
    }

    #[test]
    fn negation_with_anonymous() {
        let src = "sort s. entity a : s. entity b : s. pred p(s). pred q(s, s). pred r(s).\n\
                   p(a). p(b). q(a, b). r(X) :- p(X), not q(X, _).";
        assert_eq!(model_of(src), ["p(a)", "p(b)", "q(a,b)", "r(b)"]);
    }

    #[test]
    fn recursion_and_zero_arity() {
        let src = "sort s. entity a : s. entity b : s. entity c : s. pred e(s, s). pred t(s, s). pred go().\n\
                   e(a, b). e(b, c). t(X, Y) :- e(X, Y). t(X, Z) :- t(X, Y), t(Y, Z). go() :- not e(c, a).";
        assert_eq!(model_of(src), ["e(a,b)", "e(b,c)", "go()", "t(a,b)", "t(a,c)", "t(b,c)"]);
    }
}
