//! Justifications and flags (explain spec 2), rebuilt from the kernel's model, which records no derivations. A derived
//! fact is justified by a rule instance whose body holds in the model and whose body facts of the fact's own stratum
//! were first derived in earlier rounds (`Model::round`), so that every justification is well founded. Instances are
//! searched for only for the facts asked about, and memory grows with what is asked: the instances found, and an index
//! for each predicate and set of columns that a search looks up.
use loreproof_kernel::syntax::Op;
use loreproof_kernel::{sum, Error, Model, RAtom, RLit, Rule, Side, Val, View, ON_CHOICE, ON_UNKNOWN, T};
use std::collections::{BinaryHeap, HashMap, HashSet};

/// A guard: left sum, operator, right sum, and whether it compares entities.
pub type Guard = (Side, Op, Side, bool);

/// One node of a justification (explain spec 3), in structured form; `Node::text` gives its text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// A rule instance or the violated constraint: its index in `View::rules` (whose `stmt` gives the statement), the
    /// derived atom, the binding as (variable, value text) sorted by variable, and the body as node indices.
    Rule { rule: usize, atom: RAtom, binding: Vec<(String, String)>, body: Vec<usize> },
    /// A base fact, and the facts of the view as written (unknowns and choices kept) that the witness and the choice
    /// assignment map to it, sorted by text.
    Fact { atom: RAtom, sources: Vec<RAtom> },
    /// A negated atom's pattern found absent, instantiated and as written (binding applied, unknowns and choices kept), and
    /// whether a closure covers it.
    Absent { pattern: RAtom, written: RAtom, closed: bool },
    /// A guard, instantiated and as written (binding applied, unknowns and choices kept).
    Guard { guard: Guard, written: Guard },
    /// A derived atom expanded earlier, by this call or an earlier one of the same `Justifier`.
    Seen { atom: RAtom },
}

/// Text of a variable-free guard, such as `3 + 16 <= 20` or `?e != alda`.
pub fn guard_text(view: &View, (l, op, r, ent): &Guard) -> String {
    let side = |s: &Side| {
        let mut out = String::new();
        for (i, &(sign, t)) in s.iter().enumerate() {
            out += match (i, sign.coef()) {
                (0, 1) => "",
                (0, _) => "-",
                (_, 1) => " + ",
                _ => " - ",
            };
            out += &view.term(if *ent { loreproof_kernel::Ty::Sort(0) } else { loreproof_kernel::Ty::Int }, t);
        }
        out
    };
    format!("{} {} {}", side(l), op.text(), side(r))
}

impl Node {
    /// The text of explain spec 3: the atom of a rule, fact or seen node, the pattern of an absent node, a guard's
    /// comparison.
    pub fn text(&self, view: &View) -> String {
        match self {
            Node::Rule { atom, .. } | Node::Fact { atom, .. } | Node::Seen { atom } | Node::Absent { pattern: atom, .. } => view.atom(atom),
            Node::Guard { guard, .. } => guard_text(view, guard),
        }
    }
}

/// A justification stored flat, so that nothing that builds, walks, prints or drops it recurses. `nodes[0]` is the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree {
    pub nodes: Vec<Node>,
}

/// The flags of explain spec 2. Open absences are (instantiated, as written) patterns, sorted and unique by the first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flags {
    pub witness_dependent: bool,
    pub choice_dependent: bool,
    pub open_absences: Vec<(RAtom, RAtom)>,
}

/// Flag bit of an open absence, beside `ON_UNKNOWN` and `ON_CHOICE`.
const OPEN: u8 = 4;

/// One literal of a rule instance: a positive atom's (predicate, row), or a leaf node.
enum Part {
    Kid(usize, u32),
    Leaf(Node),
}

/// A rule instance that derives a fact: the rule, the value of each variable, and the row of each positive body atom
/// in body order.
struct Instance {
    rule: usize,
    env: Vec<Val>,
    rows: Vec<u32>,
}

/// How a rule's body is searched once its head is matched: the positive atoms in the order they are looked up, each
/// with the columns bound by then (its index key), and the columns of each negated atom that are not `_`.
struct Plan {
    steps: Vec<(usize, Vec<usize>)>,
    negs: Vec<Vec<usize>>,
}

const NONE: u32 = u32::MAX;

/// The rows of a predicate by a hash of their values in some columns: the first row of each hash, and for each row the
/// next with the same hash, rows ascending. Rows that only share the hash are told apart by their values.
struct Index {
    first: HashMap<u64, u32>,
    next: Vec<u32>,
}

fn hash(vals: impl Iterator<Item = Val>) -> u64 {
    vals.fold(0x9E37_79B9_7F4A_7C15, |h: u64, v| {
        let h = (h ^ v as u64).wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^ (h >> 31)
    })
}

impl Index {
    /// The first row whose columns may hold these values.
    fn start(&self, key: impl Iterator<Item = Val>) -> u32 {
        self.first.get(&hash(key)).copied().unwrap_or(NONE)
    }
}

/// Justifies facts of one model on request. A derived atom expanded by one call of `tree` appears as a `Seen` node in
/// every later one, so a single `Justifier` used in violation order gives the whole-output sharing of explain spec 2,
/// and a fresh one gives one atom's justification in full. Searching examines at most `max_work` candidate rows in
/// all; beyond that a call fails with `resource`.
pub struct Justifier<'a, 'v> {
    m: &'a Model<'v>,
    work: u64,
    seen: HashSet<(usize, u32)>,
    /// Flag bits of rows already examined by `flags`, for their whole derivation.
    bits: HashMap<(usize, u32), u8>,
    found: HashMap<(usize, u32), Instance>,
    plans: HashMap<usize, Plan>,
    index: HashMap<(usize, Vec<usize>), Index>,
    /// For each predicate: indices of its closures, and of its facts that contain unknowns or choices.
    closures: Vec<Vec<usize>>,
    symbol_facts: Vec<Vec<usize>>,
    /// Built for a predicate with facts with unknowns or choices on its first fact node.
    sources: HashMap<usize, Sources>,
}

/// Of one predicate: the facts of the view with unknowns or choices by the values they take, and the values of the
/// facts without.
type Sources = (HashMap<Vec<Val>, Vec<usize>>, HashSet<Vec<Val>>);

/// A rule instance as its rule, its binding and one part per body literal.
type Parts = (usize, Vec<Val>, Vec<Part>);

fn consts(a: &RAtom) -> Option<Vec<Val>> {
    a.args.iter().map(|t| if let T::Const(c) = t { Some(*c) } else { None }).collect()
}

fn positive(rule: &Rule) -> impl Iterator<Item = &RAtom> {
    rule.body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a) } else { None })
}

/// The order in which a body's positive atoms are looked up: repeatedly the one with the most bound columns, earliest
/// on ties, starting from the variables `bound`; kept in a heap so that this takes time `n log n` in the body's size.
fn order(rule: &Rule, mut bound: Vec<bool>) -> Plan {
    let pos: Vec<&RAtom> = positive(rule).collect();
    let mut occurs = vec![vec![]; bound.len()];
    let mut nbound = vec![0; pos.len()];
    for (j, a) in pos.iter().enumerate() {
        for t in &a.args {
            match t {
                T::Var(v) if !bound[*v] => occurs[*v].push(j),
                T::Var(_) | T::Const(_) => nbound[j] += 1,
                _ => {}
            }
        }
    }
    let mut heap: BinaryHeap<(usize, std::cmp::Reverse<usize>)> = (0..pos.len()).map(|j| (nbound[j], std::cmp::Reverse(j))).collect();
    let (mut taken, mut steps) = (vec![false; pos.len()], vec![]);
    while let Some((n, std::cmp::Reverse(j))) = heap.pop() {
        if taken[j] || n != nbound[j] {
            continue;
        }
        taken[j] = true;
        let cols = (0..pos[j].args.len())
            .filter(|&c| matches!(pos[j].args[c], T::Const(_)) || matches!(pos[j].args[c], T::Var(v) if bound[v]))
            .collect();
        for t in &pos[j].args {
            if let T::Var(v) = *t {
                if !bound[v] {
                    bound[v] = true;
                    for &k in occurs[v].iter().filter(|&&k| !taken[k]) {
                        nbound[k] += 1;
                        heap.push((nbound[k], std::cmp::Reverse(k)));
                    }
                }
            }
        }
        steps.push((j, cols));
    }
    let negs = rule.body.iter().filter_map(|l| if let RLit::Neg(a) = l { Some(a) } else { None });
    Plan { steps, negs: negs.map(|a| (0..a.args.len()).filter(|&c| a.args[c] != T::Any).collect()).collect() }
}

impl<'a, 'v> Justifier<'a, 'v> {
    /// A justifier for which nothing has been expanded yet.
    pub fn new(m: &'a Model<'v>, max_work: u64) -> Self {
        let view = m.view();
        let (mut closures, mut symbol_facts) = (vec![vec![]; view.preds().len()], vec![vec![]; view.preds().len()]);
        view.closures().iter().enumerate().for_each(|(i, c)| closures[c.pred].push(i));
        for (i, f) in view.facts().iter().enumerate().filter(|(_, f)| view.bits(&f.args) != 0) {
            symbol_facts[f.pred].push(i);
        }
        Justifier {
            m,
            work: max_work,
            seen: HashSet::new(),
            bits: HashMap::new(),
            found: HashMap::new(),
            plans: HashMap::new(),
            index: HashMap::new(),
            closures,
            symbol_facts,
            sources: HashMap::new(),
        }
    }

    /// Builds the index of a predicate on some columns, unless built.
    fn index(&mut self, pred: usize, cols: &[usize]) {
        let m = self.m;
        self.index.entry((pred, cols.to_vec())).or_insert_with(|| {
            let mut ix = Index { first: HashMap::new(), next: vec![NONE; m.count(pred) as usize] };
            for r in (0..m.count(pred)).rev() {
                let row = m.row(pred, r).unwrap_or_default();
                ix.next[r as usize] = ix.first.insert(hash(cols.iter().map(|&c| row[c])), r).unwrap_or(NONE);
            }
            ix
        });
    }

    /// A rule instance that derives row `row` of predicate `pred`, for a derived row: the first found, rules in view
    /// order and candidate rows ascending. Depth-first with one cursor per atom, without recursion.
    fn search(&mut self, pred: usize, row: u32) -> Result<Option<&Instance>, Error> {
        let (m, view) = (self.m, self.m.view());
        if self.found.contains_key(&(pred, row)) || !view.preds().get(pred).is_some_and(|p| p.derived) {
            return Ok(self.found.get(&(pred, row)));
        }
        let (Some(fact), Some(round)) = (m.row(pred, row), m.round(pred, row)) else { return Ok(None) };
        let stratum = view.stratum(pred);
        for (ri, rule) in m.rules().iter().enumerate().filter(|(_, r)| r.head.pred == pred) {
            // Match the head; then every head variable is bound, so each rule has one plan.
            let mut env: Vec<Option<Val>> = vec![None; rule.vars.len()];
            let head = rule.head.args.iter().zip(fact).all(|(t, &v)| match *t {
                T::Var(x) => *env[x].get_or_insert(v) == v,
                T::Const(c) => c == v,
                _ => false,
            });
            if !head {
                continue;
            }
            if !self.plans.contains_key(&ri) {
                let plan = order(rule, env.iter().map(Option::is_some).collect());
                let pos: Vec<&RAtom> = positive(rule).collect();
                for (j, cols) in &plan.steps {
                    self.index(pos[*j].pred, cols);
                }
                let negs = rule.body.iter().filter_map(|l| if let RLit::Neg(a) = l { Some(a.pred) } else { None });
                for (p, cols) in negs.zip(&plan.negs) {
                    self.index(p, cols);
                }
                self.plans.insert(ri, plan);
            }
            let (plan, pos) = (&self.plans[&ri], positive(rule).collect::<Vec<_>>());
            let n = plan.steps.len();
            // The index of each step, and the first row of a step that may agree with the bound columns.
            let ixs: Vec<&Index> = plan.steps.iter().map(|(j, cols)| &self.index[&(pos[*j].pred, cols.clone())]).collect();
            let start = |k: usize, env: &[Option<Val>]| {
                let (j, cols) = &plan.steps[k];
                ixs[k].start(cols.iter().map(|&c| match pos[*j].args[c] {
                    T::Const(v) => v,
                    T::Var(x) => env[x].unwrap_or_default(),
                    _ => 0,
                }))
            };
            let (mut at, mut rows, mut fresh) = (vec![NONE; n], vec![0u32; pos.len()], vec![vec![]; n]);
            if n > 0 {
                at[0] = start(0, &env);
            }
            let mut k = 0;
            let mut work = self.work;
            let found = loop {
                if k == n {
                    let env: Vec<Val> = env.iter().map(|v| v.unwrap_or_default()).collect();
                    if self.holds(rule, plan, &env) {
                        break Some(Instance { rule: ri, env, rows: rows.clone() });
                    }
                    if n == 0 {
                        break None;
                    }
                    k -= 1;
                }
                for x in fresh[k].drain(..) {
                    env[x] = None;
                }
                let j = plan.steps[k].0;
                let a = pos[j];
                let same = stratum.is_some() && view.stratum(a.pred) == stratum;
                let mut next = None;
                while at[k] != NONE {
                    let r = at[k];
                    at[k] = ixs[k].next[r as usize];
                    work = work
                        .checked_sub(1)
                        .ok_or_else(|| Error::new("resource", "work budget exceeded while explaining (see --max-work)".into()))?;
                    if same && m.round(a.pred, r).is_none_or(|x| x >= round) {
                        continue;
                    }
                    // Bind the atom's free variables to the row, checking every column.
                    let vals = m.row(a.pred, r).unwrap_or_default();
                    let mut ok = true;
                    for (t, &v) in a.args.iter().zip(vals) {
                        match *t {
                            T::Var(x) if env[x].is_none() => {
                                env[x] = Some(v);
                                fresh[k].push(x);
                            }
                            T::Var(x) => ok &= env[x] == Some(v),
                            T::Const(c) => ok &= c == v,
                            _ => {}
                        }
                    }
                    if ok {
                        next = Some(r);
                        break;
                    }
                    for x in fresh[k].drain(..) {
                        env[x] = None;
                    }
                }
                match next {
                    Some(r) => {
                        rows[j] = r;
                        k += 1;
                        if k < n {
                            at[k] = start(k, &env);
                        }
                    }
                    None if k == 0 => break None,
                    None => k -= 1,
                }
            };
            self.work = work;
            if let Some(inst) = found {
                self.found.insert((pred, row), inst);
                return Ok(self.found.get(&(pred, row)));
            }
        }
        Ok(None)
    }

    /// Whether the guards and negated atoms of a rule hold under a complete binding.
    fn holds(&self, rule: &Rule, plan: &Plan, env: &[Val]) -> bool {
        let val = |t: T| {
            if let T::Var(x) = t {
                env[x]
            } else if let T::Const(c) = t {
                c
            } else {
                0
            }
        };
        let mut negs = plan.negs.iter();
        rule.body.iter().all(|l| match l {
            RLit::Pos(_) => true,
            RLit::Guard(a, op, b, _) => matches!((sum(a, val), sum(b, val)), (Some(x), Some(y)) if op.holds(x, y)),
            RLit::Neg(a) => {
                let cols = negs.next().map_or(&[][..], Vec::as_slice);
                let Some(ix) = self.index.get(&(a.pred, cols.to_vec())) else { return true };
                let mut r = ix.start(cols.iter().map(|&c| val(a.args[c])));
                while r != NONE {
                    let row = self.m.row(a.pred, r).unwrap_or_default();
                    if cols.iter().all(|&c| row.get(c) == Some(&val(a.args[c]))) {
                        return false;
                    }
                    r = ix.next[r as usize];
                }
                true
            }
        })
    }

    /// A base row's fact node. Its sources are the facts of the view that the values map to it: the row itself when a
    /// fact without unknowns or choices gives it, which every row of a predicate without such facts has.
    fn fact(&mut self, pred: usize, row: u32) -> Node {
        let (m, view) = (self.m, self.m.view());
        let vals = m.row(pred, row).unwrap_or_default().to_vec();
        let atom = RAtom { pred, args: vals.iter().map(|&v| T::Const(v)).collect() };
        if self.symbol_facts.get(pred).is_none_or(Vec::is_empty) {
            return Node::Fact { sources: vec![atom.clone()], atom };
        }
        let (symbolic, literal) = self.sources.entry(pred).or_insert_with(|| {
            let (mut symbolic, mut literal): Sources = Default::default();
            for (i, f) in view.facts().iter().enumerate().filter(|(_, f)| f.pred == pred) {
                match (view.bits(&f.args) != 0, m.ground(f).as_ref().and_then(consts)) {
                    (true, Some(vals)) => symbolic.entry(vals).or_default().push(i),
                    (false, Some(vals)) => _ = literal.insert(vals),
                    _ => {}
                }
            }
            (symbolic, literal)
        });
        let mut sources: Vec<RAtom> = symbolic.get(&vals).into_iter().flatten().map(|&i| view.facts()[i].clone()).collect();
        if literal.contains(&vals) {
            sources.push(atom.clone());
        }
        sources.sort_by_cached_key(|a| view.atom(a));
        Node::Fact { atom, sources }
    }

    /// The rule instance that derives a row, if the row is derived: its rule, its binding and one part per body literal.
    fn instance(&mut self, pred: usize, row: u32) -> Result<Option<Parts>, Error> {
        let Some(inst) = self.search(pred, row)? else { return Ok(None) };
        let (ri, env, rows) = (inst.rule, inst.env.clone(), inst.rows.clone());
        let (m, view) = (self.m, self.m.view());
        let (rule, written) = (&m.rules()[ri], &view.rules()[ri]);
        let term = |t: T| if let T::Var(x) = t { T::Const(env[x]) } else { t };
        let atom = |a: &RAtom| RAtom { pred: a.pred, args: a.args.iter().map(|&t| term(t)).collect() };
        let side = |s: &Side| s.iter().map(|&(k, t)| (k, term(t))).collect::<Side>();
        let mut rows = rows.into_iter();
        // The view's own rule keeps the unknowns and choices that their values replaced in the evaluated one.
        let parts = rule.body.iter().zip(&written.body).map(|(l, w)| match (l, w) {
            (RLit::Pos(a), _) => Part::Kid(a.pred, rows.next().unwrap_or_default()),
            (RLit::Neg(a), RLit::Neg(w)) => {
                let pattern = atom(a);
                let closed = self.closures[a.pred].iter().any(|&c| View::covers(&view.closures()[c], &pattern));
                Part::Leaf(Node::Absent { pattern, written: atom(w), closed })
            }
            (RLit::Guard(a, op, b, e), RLit::Guard(wa, _, wb, _)) => {
                Part::Leaf(Node::Guard { guard: (side(a), *op, side(b), *e), written: (side(wa), *op, side(wb), *e) })
            }
            _ => unreachable!("grounding keeps the shape of the body"),
        });
        let parts = parts.collect();
        Ok(Some((ri, env, parts)))
    }

    /// The justification of row `row` of predicate `pred`. Built with an explicit stack; children are popped in body
    /// order, so the first occurrence of a derived atom in output order is the one expanded.
    pub fn tree(&mut self, pred: usize, row: u32) -> Result<Tree, Error> {
        let (m, view) = (self.m, self.m.view());
        let at = |p: usize, r: u32| RAtom { pred: p, args: m.row(p, r).unwrap_or_default().iter().map(|&v| T::Const(v)).collect() };
        let mut nodes = vec![Node::Seen { atom: at(pred, row) }];
        let mut todo = vec![(0, pred, row)];
        while let Some((slot, p, r)) = todo.pop() {
            nodes[slot] = match self.instance(p, r)? {
                None => self.fact(p, r),
                Some(_) if !self.seen.insert((p, r)) => Node::Seen { atom: at(p, r) },
                Some((ri, env, parts)) => {
                    let (mut body, mut kids) = (vec![], vec![]);
                    for part in parts {
                        body.push(nodes.len());
                        nodes.push(match part {
                            Part::Kid(q, s) => {
                                kids.push((nodes.len(), q, s));
                                Node::Seen { atom: RAtom { pred: q, args: vec![] } }
                            }
                            Part::Leaf(n) => n,
                        });
                    }
                    todo.extend(kids.into_iter().rev());
                    let vars = &view.rules()[ri].vars;
                    let mut binding: Vec<(String, String)> =
                        vars.iter().zip(&env).map(|((n, ty), v)| (n.clone(), view.val(*ty, *v))).collect();
                    binding.sort();
                    Node::Rule { rule: ri, atom: at(p, r), binding, body }
                }
            };
        }
        Ok(Tree { nodes })
    }

    /// Whether an absent pattern could be present under another witness (`ON_UNKNOWN`) or choice assignment
    /// (`ON_CHOICE`): for a base predicate, a fact with an unknown (a choice) may match it; for a derived one, such a
    /// fact belongs to a predicate it depends on.
    fn could_appear(&self, pat: &RAtom) -> u8 {
        let view = self.m.view();
        if view.preds()[pat.pred].derived {
            return view.depends(pat.pred) & (ON_UNKNOWN | ON_CHOICE);
        }
        let facts = self.symbol_facts[pat.pred].iter().map(|&f| &view.facts()[f]);
        facts.filter(|f| view.may_match(f, pat)).fold(0, |b, f| b | view.bits(&f.args))
    }

    /// The flag bits of a row over its whole derivation, memoized per row: post-order with an explicit stack. The
    /// derivations form a DAG, since a derived row's body rows of its stratum have smaller rounds.
    fn bits(&mut self, pred: usize, row: u32) -> Result<u8, Error> {
        let mut todo = vec![(pred, row, false)];
        while let Some((p, r, ready)) = todo.pop() {
            if self.bits.contains_key(&(p, r)) {
                continue;
            }
            let Some((ri, _, parts)) = self.instance(p, r)? else {
                // A base fact depends on unknowns (choices) when none of its sources is free of them.
                let view = self.m.view();
                let Node::Fact { sources, .. } = self.fact(p, r) else { unreachable!("fact gives a fact node") };
                let all = sources.iter().fold(ON_UNKNOWN | ON_CHOICE, |b, f| b & view.bits(&f.args));
                self.bits.insert((p, r), all);
                continue;
            };
            if !ready {
                todo.push((p, r, true));
                todo.extend(parts.iter().filter_map(|x| if let Part::Kid(q, s) = x { Some((*q, *s, false)) } else { None }));
                continue;
            }
            let view = self.m.view();
            let mut b = view.rules()[ri].body.iter().fold(0, |b, l| match l {
                RLit::Pos(a) | RLit::Neg(a) => b | view.bits(&a.args),
                RLit::Guard(x, _, y, _) => b | view.bits(x.iter().chain(y).map(|t| &t.1)),
            });
            for part in &parts {
                match part {
                    Part::Kid(q, s) => b |= self.bits[&(*q, *s)],
                    Part::Leaf(Node::Absent { pattern, closed, .. }) => {
                        b |= if *closed { 0 } else { OPEN } | self.could_appear(pattern);
                    }
                    Part::Leaf(_) => {}
                }
            }
            self.bits.insert((p, r), b);
        }
        Ok(self.bits[&(pred, row)])
    }

    /// The flags of row `row` of predicate `pred`, over its whole derivation, whatever earlier calls expanded.
    pub fn flags(&mut self, pred: usize, row: u32) -> Result<Flags, Error> {
        let bits = self.bits(pred, row)?;
        let mut open = vec![];
        // Only rows whose derivation has an open absence are visited, each once.
        let mut todo = if bits & OPEN != 0 { vec![(pred, row)] } else { vec![] };
        let mut done = HashSet::new();
        while let Some((p, r)) = todo.pop() {
            for part in self.instance(p, r)?.map(|x| x.2).unwrap_or_default() {
                match part {
                    Part::Kid(q, s) if self.bits[&(q, s)] & OPEN != 0 && done.insert((q, s)) => todo.push((q, s)),
                    Part::Leaf(Node::Absent { pattern, written, closed: false }) => open.push((pattern, written)),
                    _ => {}
                }
            }
        }
        let view = self.m.view();
        let mut open: Vec<(String, String, RAtom, RAtom)> = open.into_iter().map(|(p, w)| (view.atom(&p), view.atom(&w), p, w)).collect();
        open.sort();
        open.dedup_by(|a, b| a.0 == b.0);
        let open_absences = open.into_iter().map(|x| (x.2, x.3)).collect();
        Ok(Flags { witness_dependent: bits & ON_UNKNOWN != 0, choice_dependent: bits & ON_CHOICE != 0, open_absences })
    }
}
