//! Semi-naive bottom-up evaluation of the ground program, stratum by stratum (spec 3.2), within a work budget
//! (spec 5.2), recording for each derived fact the rule and body facts that first derived it.
use crate::check::{sum, RAtom, RLit, Rule, Val, View, T};
use crate::witness::{ground_atom, ground_rule};
use crate::Error;
use std::collections::HashMap;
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

/// Hash index on some columns: key hash -> newest row; `next[r]` is the next older row with the same hash. Rows are
/// only appended, so every chain lists rows newest first, in decreasing row number; `Run::exec` relies on this.
struct Index {
    cols: Vec<usize>,
    head: HashMap<u64, u32, BuildHasherDefault<Id>>,
    next: Vec<u32>,
}

/// The facts of one predicate, in insertion order. Index 0 covers all columns and deduplicates.
pub(crate) struct Rel {
    arity: usize,
    n: u32,
    data: Vec<Val>,
    idx: Vec<Index>,
    /// Derived rows: start in `pool` of [rule, body row...]. Base rows: whether a fact without symbols gave it.
    why: Vec<u32>,
    pool: Vec<u32>,
    literal: Vec<bool>,
}

impl Rel {
    fn new(arity: usize) -> Rel {
        let mut r = Rel { arity, n: 0, data: vec![], idx: vec![], why: vec![], pool: vec![], literal: vec![] };
        r.index((0..arity).collect());
        r
    }
    fn index(&mut self, cols: Vec<usize>) -> usize {
        if let Some(i) = self.idx.iter().position(|x| x.cols == cols) {
            return i;
        }
        let mut ix = Index { cols, head: HashMap::default(), next: vec![] };
        for r in 0..self.n {
            let h = mix(ix.cols.iter().map(|&c| self.row(r)[c]));
            ix.next.push(ix.head.insert(h, r).unwrap_or(NONE));
        }
        self.idx.push(ix);
        self.idx.len() - 1
    }
    /// Number of facts.
    pub(crate) fn count(&self) -> u32 {
        self.n
    }
    /// The values of a row.
    pub(crate) fn row(&self, r: u32) -> &[Val] {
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
    /// Appends the tuple unless present; returns its new row.
    fn insert(&mut self, t: &[Val]) -> Option<u32> {
        if self.find(t).is_some() {
            return None;
        }
        let r = self.n;
        assert!(r < NONE - 1, "too many facts in one predicate");
        self.data.extend_from_slice(t);
        self.n += 1;
        for ix in &mut self.idx {
            let h = mix(ix.cols.iter().map(|&c| t[c]));
            ix.next.push(ix.head.insert(h, r).unwrap_or(NONE));
        }
        Some(r)
    }
}

enum Act {
    Check(T),
    Bind(usize),
    Skip,
}

/// Lookup of one atom: index to probe, key terms for its columns, and what to do with each column.
struct Probe {
    atom: usize,
    pred: usize,
    ix: usize,
    key: Vec<T>,
    acts: Vec<Act>,
}

/// Join order for one rule with positive atom `delta` first: positive atoms, then all guards, then negations.
struct Plan {
    scans: Vec<Probe>,
    negs: Vec<Probe>,
}

fn probe(atom: usize, a: &RAtom, bound: &mut [bool], rels: &mut [Rel]) -> Probe {
    let before = bound.to_vec();
    let (mut cols, mut key, mut acts) = (vec![], vec![], vec![]);
    for (c, &t) in a.args.iter().enumerate() {
        match t {
            T::Any => acts.push(Act::Skip),
            T::Var(v) if !bound[v] => {
                bound[v] = true;
                acts.push(Act::Bind(v));
            }
            T::Var(v) if !before[v] => acts.push(Act::Check(t)),
            _ => {
                cols.push(c);
                key.push(t);
                acts.push(Act::Check(t));
            }
        }
    }
    Probe { atom, pred: a.pred, ix: rels[a.pred].index(cols), key, acts }
}

fn plan(rule: &Rule, delta: usize, rels: &mut [Rel]) -> Plan {
    let pos: Vec<&RAtom> = rule.body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a) } else { None }).collect();
    let mut bound = vec![false; rule.vars.len()];
    let mut left: Vec<usize> = (0..pos.len()).collect();
    let mut scans = vec![];
    while !left.is_empty() {
        // The delta atom first, then the atom with the most bound columns (earliest on ties).
        let nbound = |j: usize| pos[j].args.iter().filter(|t| matches!(t, T::Const(_)) || matches!(t, T::Var(v) if bound[*v])).count();
        let j = if scans.is_empty() { delta } else { *left.iter().max_by_key(|&&j| (nbound(j), usize::MAX - j)).unwrap() };
        left.retain(|&k| k != j);
        scans.push(probe(j, pos[j], &mut bound, rels));
    }
    let negs = rule.body.iter().filter_map(|l| if let RLit::Neg(a) = l { Some(probe(0, a, &mut bound, rels)) } else { None });
    Plan { scans, negs: negs.collect() }
}

/// One execution of a plan: the bindings it enumerates, the work left, and the distinct head tuples it found, deduplicated
/// as they are found, with the body rows of each. Memory stays proportional to the model, not to the bindings; the
/// tuples are checked against the model only when merged, while that hash bucket is in cache.
struct Run<'a> {
    rels: &'a [Rel],
    rule: &'a Rule,
    plan: &'a Plan,
    ranges: Vec<(u32, u32)>,
    env: Vec<Val>,
    rows: Vec<u32>,
    work: u64,
    head: Vec<Val>,
    new: Rel,
    new_rows: Vec<u32>,
}

impl Run<'_> {
    fn val(&self, t: T) -> Val {
        match t {
            T::Var(v) => self.env[v],
            T::Const(c) => c,
            T::Any | T::Sym(_) => unreachable!("evaluated rules are ground"),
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
            let (rel, (lo, hi)) = (&rels[p.pred], self.ranges[s]);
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
                    self.rows[p.atom] = r;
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
            self.rows[p.atom] = r;
            s += 1;
            cur[s] = self.start(s);
        }
    }
    /// All positive atoms matched: every guard is evaluated (so overflow does not depend on literal order), then negations.
    // Inlined: it runs once per match of the last atom, the hottest path of evaluation.
    #[inline(always)]
    fn finish(&mut self) -> Result<(), Error> {
        let mut ok = true;
        for l in &self.rule.body {
            if let RLit::Guard(a, op, b, _) = l {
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
            if self.new.insert(&head).is_some() {
                self.new_rows.extend_from_slice(&self.rows);
            }
            self.head = head;
        }
        Ok(())
    }
}

/// The perfect model of a view under a witness.
pub struct Model<'v> {
    /// The view.
    pub view: &'v View,
    /// The witness and the choice assignment: the value of each unknown and choice, by index into `View::syms`.
    pub vals: Vec<Val>,
    /// The view's rules and constraints with those values applied.
    pub(crate) rules: Vec<Rule>,
    pub(crate) rels: Vec<Rel>,
    /// For a base row given by facts with unknowns or choices: those facts, as indices into `View::facts`.
    pub(crate) sources: HashMap<(usize, u32), Vec<usize>>,
}

/// Computes the model of a well-formed view under a value for each unknown and choice, examining at most `work`
/// candidate bindings; `work` is decreased by the number examined.
pub fn evaluate<'v>(view: &'v View, vals: Vec<Val>, work: &mut u64) -> Result<Model<'v>, Error> {
    let rules: Vec<Rule> = view.rules.iter().map(|r| ground_rule(r, &vals)).collect();
    let mut rels: Vec<Rel> = view.preds.iter().map(|p| Rel::new(p.cols.len())).collect();
    let mut sources: HashMap<(usize, u32), Vec<usize>> = HashMap::new();
    // Facts without symbols go first, so that a row's `literal` flag records whether one of them gives it.
    for literal in [true, false] {
        for (i, f) in view.facts.iter().enumerate().filter(|(_, f)| literal != f.args.iter().any(|t| matches!(t, T::Sym(_)))) {
            let rel = &mut rels[f.pred];
            let t: Vec<Val> = ground_atom(f, &vals).args.iter().map(|t| if let T::Const(c) = t { *c } else { unreachable!() }).collect();
            let r = rel.insert(&t).inspect(|_| rel.literal.push(literal)).or_else(|| rel.find(&t)).expect("inserted");
            if !literal {
                sources.entry((f.pred, r)).or_default().push(i);
            }
        }
    }
    let mut recursive = vec![false; rels.len()];
    for stratum in &view.strata {
        stratum.iter().for_each(|&ri| recursive[rules[ri].head.pred] = true);
        // The first round runs each rule once, its first positive atom as delta, over all facts. Later rounds see only
        // new facts as delta, which only predicates of this stratum get: one plan per atom of such a predicate.
        let mut plans = vec![];
        for &ri in stratum {
            let pos: Vec<usize> = rules[ri].body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a.pred) } else { None }).collect();
            for d in (0..pos.len().max(1)).filter(|&d| d == 0 || recursive[pos[d]]) {
                plans.push((ri, d, plan(&rules[ri], d, &mut rels)));
            }
        }
        let mut ds = vec![0u32; rels.len()];
        let mut first = true;
        loop {
            let end: Vec<u32> = rels.iter().map(|r| r.n).collect();
            for (ri, d, p) in &plans {
                // Atoms before the delta atom see old facts, the delta atom new ones, later atoms all.
                let ranges: Vec<(u32, u32)> = p
                    .scans
                    .iter()
                    .map(|s| match s.atom.cmp(d) {
                        std::cmp::Ordering::Less => (0, ds[s.pred]),
                        std::cmp::Ordering::Equal => (ds[s.pred], end[s.pred]),
                        std::cmp::Ordering::Greater => (0, end[s.pred]),
                    })
                    .collect();
                if ranges.iter().any(|(lo, hi)| lo >= hi) || (p.scans.is_empty() && !first) {
                    continue;
                }
                let (rule, n) = (&rules[*ri], p.scans.len());
                let mut run = Run {
                    rels: &rels,
                    rule,
                    plan: p,
                    ranges,
                    env: vec![0; rule.vars.len()],
                    rows: vec![0; n],
                    work: *work,
                    head: vec![],
                    new: Rel::new(rule.head.args.len()),
                    new_rows: vec![],
                };
                run.exec()?;
                let (new, new_rows) = (run.new, run.new_rows);
                *work = run.work;
                let rel = &mut rels[rule.head.pred];
                for i in 0..new.n {
                    if rel.insert(new.row(i)).is_some() {
                        rel.why.push(u32::try_from(rel.pool.len()).expect("too many derivations"));
                        rel.pool.push(*ri as u32);
                        rel.pool.extend_from_slice(&new_rows[i as usize * n..(i as usize + 1) * n]);
                    }
                }
            }
            first = false;
            let grew = rels.iter().zip(&end).any(|(r, &e)| r.n > e);
            ds = end;
            if !grew {
                break;
            }
        }
        stratum.iter().for_each(|&ri| recursive[rules[ri].head.pred] = false);
    }
    Ok(Model { view, vals, rules, rels, sources })
}

fn npos(r: &Rule) -> usize {
    r.body.iter().filter(|l| matches!(l, RLit::Pos(_))).count()
}

impl Model<'_> {
    /// For a derived row: the rule that first derived it and the rows of its positive body atoms, in body order.
    pub(crate) fn derivation(&self, pred: usize, row: u32) -> Option<(usize, &[u32])> {
        let rel = &self.rels[pred];
        let start = *rel.why.get(row as usize)? as usize;
        let rule = rel.pool[start] as usize;
        Some((rule, &rel.pool[start + 1..start + 1 + npos(&self.rules[rule])]))
    }
    /// For a base row: whether some fact of the view without unknowns or choices is exactly this row.
    pub(crate) fn literal(&self, pred: usize, row: u32) -> bool {
        self.rels[pred].literal.get(row as usize).copied().unwrap_or(false)
    }
    /// A row as a ground atom.
    pub(crate) fn atom(&self, pred: usize, row: u32) -> RAtom {
        RAtom { pred, args: self.rels[pred].row(row).iter().map(|&v| T::Const(v)).collect() }
    }
    /// The choice assignment the model is under, as (name, value text), bytewise by name (spec 5.2).
    pub fn choices(&self) -> Vec<(String, String)> {
        self.view.assignment(&self.vals)
    }
    /// Every fact of the model (not constraints), canonical, sorted bytewise.
    pub fn dump(&self) -> Vec<String> {
        let mut out: Vec<String> = (0..self.rels.len())
            .filter(|&p| !self.view.preds[p].constraint)
            .flat_map(|p| (0..self.rels[p].n).map(move |r| (p, r)))
            .map(|(p, r)| self.view.atom(&self.atom(p, r)))
            .collect();
        out.sort();
        out
    }
    /// The predicate and row of the ground atom `pred(args)`, given as canonical texts, if it holds.
    pub fn lookup(&self, pred: &str, args: &[&str]) -> Option<(usize, u32)> {
        let p = self.view.pred(pred)?;
        let cols = &self.view.preds[p].cols;
        if cols.len() != args.len() {
            return None;
        }
        let vals = args
            .iter()
            .zip(cols)
            .map(|(a, ty)| if ty.numeric() { a.parse::<Val>().ok() } else { self.view.ent(a).map(|e| e as Val) })
            .collect::<Option<Vec<_>>>()?;
        Some((p, self.rels[p].find(&vals)?))
    }
    /// Whether the ground atom `pred(args)` holds in the model.
    pub fn holds(&self, pred: &str, args: &[&str]) -> bool {
        self.lookup(pred, args).is_some()
    }
    /// The facts of a predicate as canonical argument texts, in derivation order.
    pub fn facts(&self, pred: &str) -> Vec<Vec<String>> {
        let Some(p) = self.view.pred(pred) else { return vec![] };
        let cols = &self.view.preds[p].cols;
        let rel = &self.rels[p];
        (0..rel.n).map(|r| rel.row(r).iter().zip(cols).map(|(v, ty)| self.view.val(*ty, *v)).collect()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load_str;

    fn model_of(src: &str) -> Vec<String> {
        let v = load_str(src).unwrap();
        evaluate(&v, vec![], &mut { crate::DEFAULT_MAX_WORK }).unwrap().dump()
    }

    #[test]
    fn guard_arithmetic() {
        let t = |a: &[(i64, Val)]| {
            sum(&a.iter().map(|&(s, v)| (s, T::Const(v))).collect::<Vec<_>>(), |t| if let T::Const(c) = t { c } else { 0 })
        };
        assert_eq!(t(&[(1, 3), (1, 4), (-1, 10)]), Some(-3));
        assert_eq!(t(&[(1, i64::MAX), (1, 1), (-1, 1)]), None);
        assert_eq!(t(&[(1, i64::MAX), (-1, 1), (1, 1)]), Some(i64::MAX));
        assert_eq!(t(&[(1, i64::MIN), (-1, 1)]), None);
        assert_eq!(t(&[(1, 0), (-1, i64::MIN)]), None);
    }

    #[test]
    fn overflow_is_independent_of_literal_order() {
        // The first guard fails for N = 1, yet the second still overflows: overflow is an error either way.
        let src = "pred n(int). pred r(int). n(1). n(9223372036854775807). r(N) :- n(N), N > 5, N + 1 > 0.";
        let v = load_str(src).unwrap();
        assert_eq!(evaluate(&v, vec![], &mut { crate::DEFAULT_MAX_WORK }).err().unwrap().code, "overflow");
        let src = "pred n(int). pred r(int). n(1). r(N) :- n(N), N > 5, N + 1 > 0.";
        assert_eq!(model_of(src), ["n(1)"]);
        // A false negated atom does not spare the guard; an unmatched positive atom does.
        let code = |s: &str| evaluate(&load_str(s).unwrap(), vec![], &mut { crate::DEFAULT_MAX_WORK }).err().map_or("ok", |e| e.code);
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
