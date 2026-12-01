//! Certificate search (system spec 5, "Certificate search"). Nothing here is trusted: a certificate counts only once
//! the kernel's proof checker accepts it.
//!
//! The main path turns the kernel's own justification of a model row into a certificate, step for step: a fact node
//! is a `fact` step, an absent node an `absent` step, a rule node a `derive` step whose `using` lists the `before`
//! facts that make its guards over unknowns certain, and a `seen` node is the step already emitted for that atom. So
//! the cost is linear in the justification, which shares repeated sub-derivations, and whenever the justification
//! uses no absence a proof cannot use and its guards follow from the domains and `before` facts, it gives a
//! certificate (unless it joins an unknown to a constant, which holds only under the witness). A bounded top-down
//! search over the view is kept as a fallback for goals the justification does not give.
//!
//! Guards over unknowns are decided on the difference graph of kernel spec 4.3, built once per view: potentials
//! by Bellman-Ford, then Dijkstra from each source a guard needs, cached. Each `derive` step lists only the `before`
//! facts on the shortest paths its guards use.
use crate::just::{self, subst, Just, Sym};
use loreproof_kernel::check::{Dom, RAtom, RLit, View, T};
use loreproof_kernel::justify::Guard;
use loreproof_kernel::syntax::Op;
use loreproof_kernel::{Model, Node};
use std::cell::{OnceCell, RefCell};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashMap, HashSet};
use std::rc::Rc;

/// Work budget of one fallback search (candidate facts and rule bodies examined).
const WORK: usize = 100_000;
/// Depth limit of the fallback search.
const DEPTH: usize = 64;
const INF: i128 = i128::MAX / 4;

/// Shortest paths from one node: distances, and for each node the edge it was reached by (from, `before` fact).
type Paths = (Vec<i128>, Vec<Option<(usize, Option<usize>)>>);

/// The difference graph of a view (kernel spec 4.3) over node 0 (the zero point) and `u + 1` (unknown `u`).
pub struct Diffs {
    adj: Vec<Vec<(usize, i128, Option<usize>)>>,
    /// The `before` facts with an edge, as text.
    befores: Vec<String>,
    /// Feasible potentials; `None` when the graph has a negative cycle (then every requirement is certain).
    pot: Option<Vec<i128>>,
    cache: RefCell<HashMap<usize, Rc<Paths>>>,
}

impl Diffs {
    pub fn new(view: &View) -> Diffs {
        let n = view.syms.len() + 1;
        let mut adj: Vec<Vec<(usize, i128, Option<usize>)>> = vec![vec![]; n];
        for (u, k) in view.syms.iter().enumerate() {
            if let Dom::Range(lo, hi) = k.dom {
                adj[0].push((u + 1, hi as i128, None));
                adj[u + 1].push((0, -(lo as i128), None));
            }
        }
        let mut befores = vec![];
        let bp = view.pred("before");
        for f in view.facts.iter().filter(|f| Some(f.pred) == bp) {
            // An offset term `?u + n` is node `u` and offset `n`, an integer the zero point and its value.
            let node = |t: T| match t {
                T::Sym(u, n) => (u + 1, n as i128),
                T::Const(c) => (0, c as i128),
                _ => (0, 0),
            };
            let T::Const(g) = f.args[2] else { continue };
            let ((a, na), (b, nb)) = (node(f.args[0]), node(f.args[1]));
            if a != 0 || b != 0 {
                // a + g <= b: an edge from b to a of weight nb - na - g.
                adj[b].push((a, nb - na - g as i128, Some(befores.len())));
                befores.push(view.atom(f));
            }
        }
        // Potentials: shortest distances from a virtual source joined to every node by a zero edge.
        let mut p = vec![0i128; n];
        let mut feasible = false;
        for _ in 0..=n {
            let mut changed = false;
            for a in 0..n {
                for &(b, w, _) in &adj[a] {
                    if p[a] + w < p[b] {
                        p[b] = p[a] + w;
                        changed = true;
                    }
                }
            }
            if !changed {
                feasible = true;
                break;
            }
        }
        Diffs { adj, befores, pot: feasible.then_some(p), cache: RefCell::new(HashMap::new()) }
    }

    fn paths(&self, from: usize, pot: &[i128]) -> Rc<Paths> {
        if let Some(p) = self.cache.borrow().get(&from) {
            return p.clone();
        }
        let n = self.adj.len();
        let (mut d, mut via) = (vec![INF; n], vec![None; n]);
        d[from] = 0;
        let mut heap = BinaryHeap::from([Reverse((0i128, from))]);
        while let Some(Reverse((k, a))) = heap.pop() {
            if k > d[a] {
                continue;
            }
            for &(b, w, f) in &self.adj[a] {
                let nd = d[a] + w + pot[a] - pot[b];
                if nd < d[b] {
                    d[b] = nd;
                    via[b] = Some((a, f));
                    heap.push(Reverse((nd, b)));
                }
            }
        }
        for (b, x) in d.iter_mut().enumerate() {
            if *x < INF {
                *x = *x - pot[from] + pot[b];
            }
        }
        let p = Rc::new((d, via));
        self.cache.borrow_mut().insert(from, p.clone());
        p
    }

    /// Whether `x - y <= c` is certain (kernel spec 4.3); if so, the `before` facts it needs (indices into `befores`).
    fn req(&self, x: usize, y: usize, c: i128) -> Option<Vec<usize>> {
        let Some(pot) = &self.pot else { return Some((0..self.befores.len()).collect()) };
        let p = self.paths(y, pot);
        if p.0[x] > c {
            return None;
        }
        let mut used = vec![];
        let mut v = x;
        while v != y {
            let (a, f) = p.1[v]?;
            used.extend(f);
            v = a;
        }
        Some(used)
    }
}

/// Whether an instantiated guard is certain (kernel spec 4.3); if so, the `before` facts it needs.
fn certain<'d>(view: &View, diffs: impl FnOnce() -> &'d Diffs, (l, op, r, ent): &Guard) -> Option<Vec<usize>> {
    let yes = |b: bool| b.then(Vec::new);
    if *ent {
        return yes(match (l[0].1, r[0].1) {
            (T::Const(a), T::Const(b)) => op.holds(a, b),
            (T::Sym(a, _), T::Sym(b, _)) if a == b => *op == Op::Eq,
            (T::Sym(u, _), T::Const(c)) | (T::Const(c), T::Sym(u, _)) => *op == Op::Ne && !view.syms[u].dom.has(c),
            (T::Sym(a, _), T::Sym(b, _)) => {
                *op == Op::Ne
                    && matches!((&view.syms[a].dom, &view.syms[b].dom), (Dom::Set(x), Dom::Set(y)) if x.iter().all(|v| !y.contains(v)))
            }
            _ => false,
        });
    }
    if l.iter().chain(r).all(|x| matches!(x.1, T::Const(_))) {
        let sum = |s: &[(i64, T)]| {
            let mut it = s.iter().map(|&(k, t)| (k, if let T::Const(c) = t { c } else { 0 }));
            let first = it.next()?.1;
            it.try_fold(first, |acc, (k, c)| if k > 0 { acc.checked_add(c) } else { acc.checked_sub(c) })
        };
        return yes(matches!((sum(l), sum(r)), (Some(a), Some(b)) if op.holds(a, b)));
    }
    let (mut k, mut coef): (i128, HashMap<usize, i128>) = (0, HashMap::new());
    for (s, t) in l.iter().map(|&(s, t)| (s, t)).chain(r.iter().map(|&(s, t)| (-s, t))) {
        match t {
            T::Const(c) => k += s as i128 * c as i128,
            T::Sym(u, n) => {
                *coef.entry(u).or_default() += s as i128;
                k += s as i128 * n as i128;
            }
            _ => return None,
        }
    }
    coef.retain(|_, c| *c != 0);
    if coef.values().any(|c| c.abs() > 1)
        || coef.values().filter(|&&c| c == 1).count() > 1
        || coef.values().filter(|&&c| c == -1).count() > 1
    {
        return None;
    }
    let diffs = diffs();
    let x = coef.iter().find(|e| *e.1 == 1).map_or(0, |e| e.0 + 1);
    let y = coef.iter().find(|e| *e.1 == -1).map_or(0, |e| e.0 + 1);
    // E = x - y + k, compared with 0.
    let le = |c: i128| diffs.req(x, y, c);
    let ge = |c: i128| diffs.req(y, x, c);
    match op {
        Op::Le => le(-k),
        Op::Lt => le(-k - 1),
        Op::Ge => ge(k),
        Op::Gt => ge(k - 1),
        Op::Eq => Some([le(-k)?, ge(k)?].concat()),
        Op::Ne => le(-k - 1).or_else(|| ge(k - 1)),
    }
}

/// Certificates for one view. The difference graph and the fact index are built when first needed and shared by
/// every certificate of the view.
pub struct Certifier<'v> {
    pub view: &'v View,
    diffs: OnceCell<Rc<Diffs>>,
    index: OnceCell<Index>,
}

/// Facts of one predicate by the term in one column.
type ColIndex = HashMap<T, Vec<usize>>;

/// Facts by predicate, and by (predicate, column, term) once a column is first used.
struct Index {
    by_pred: Vec<Vec<usize>>,
    by_col: RefCell<HashMap<(usize, usize), Rc<ColIndex>>>,
}

/// One step of a certificate under construction: its text and conclusion.
struct Steps {
    text: Vec<String>,
    at: HashMap<String, usize>,
}

impl Steps {
    fn push(&mut self, t: String) -> usize {
        if let Some(&s) = self.at.get(&t) {
            return s;
        }
        self.text.push(t.clone());
        self.at.insert(t, self.text.len());
        self.text.len()
    }
    fn finish(mut self, name: &str, goal: &str, last: usize, violation: bool) -> String {
        if last != self.text.len() {
            // A root deduplicated against an earlier step is repeated as the last step.
            let t = self.text[last - 1].clone();
            self.text.push(t);
        }
        let mut out = format!("proof {name}: {}{goal}.\n", if violation { "violation " } else { "" });
        for (k, s) in self.text.iter().enumerate() {
            out += &format!("  {}: {s}.\n", k + 1);
        }
        out + "qed.\n"
    }
}

impl<'v> Certifier<'v> {
    pub fn new(view: &'v View) -> Self {
        Certifier { view, diffs: OnceCell::new(), index: OnceCell::new() }
    }
    /// A certifier for a view with the same unknowns and `before` facts as `other`'s (a hypothetical addition of a
    /// ground fact), sharing its difference graph.
    pub fn sharing(view: &'v View, other: &Certifier) -> Self {
        let c = Certifier::new(view);
        let _ = c.diffs.set(other.diffs().clone());
        c
    }
    fn diffs(&self) -> &Rc<Diffs> {
        self.diffs.get_or_init(|| Rc::new(Diffs::new(self.view)))
    }
    fn index(&self) -> &Index {
        self.index.get_or_init(|| {
            let mut by_pred = vec![vec![]; self.view.preds.len()];
            self.view.facts.iter().enumerate().for_each(|(i, f)| by_pred[f.pred].push(i));
            Index { by_pred, by_col: RefCell::new(HashMap::new()) }
        })
    }

    /// Whether a guard is certain from the domains and `before` facts of the view.
    pub fn certain(&self, g: &Guard) -> bool {
        certain(self.view, || self.diffs().as_ref(), g).is_some()
    }

    /// The `using` clause for a set of `before` facts.
    fn using(&self, used: &BTreeSet<usize>) -> String {
        if used.is_empty() {
            return String::new();
        }
        let d = self.diffs();
        let mut t: Vec<&str> = used.iter().map(|&i| d.befores[i].as_str()).collect();
        t.sort();
        t.dedup();
        format!(" using {}", t.join(", "))
    }

    /// A certificate of `goal` (or, with `violation`, of that violation) for a row of `model` (a model of this view):
    /// from its justification, else by the fallback search. Verified by the kernel.
    pub fn for_row(&self, model: &Model, pred: usize, row: u32, goal: &RAtom, violation: bool, name: &str) -> Option<String> {
        let j = just::justify(model, pred, row);
        self.for_just(&j, goal, violation, name).or_else(|| self.search(goal, violation, name))
    }

    /// A certificate from a justification of this view, if it gives one whose conclusion is `goal`; kernel-verified.
    pub fn for_just(&self, j: &Just, goal: &RAtom, violation: bool, name: &str) -> Option<String> {
        let text = self.steps_of(self.view, j, violation)?;
        (text.0 == self.view.atom(goal)).then(|| text.1.finish(name, &text.0, text.2, violation)).filter(|c| verify(self.view, c).is_ok())
    }

    /// A certificate from a justification in another view whose predicates map to this view's by `plain` (the
    /// witness-free bounds: their certain copy has this view's names and no unknowns); kernel-verified.
    pub fn for_foreign(
        &self,
        jview: &View,
        j: &Just,
        plain: &dyn Fn(String) -> String,
        goal: &str,
        violation: bool,
        name: &str,
    ) -> Option<String> {
        let text = self.steps_foreign(jview, j, plain, violation)?;
        (text.0 == goal).then(|| text.1.finish(name, &text.0, text.2, violation)).filter(|c| verify(self.view, c).is_ok())
    }

    fn steps_of(&self, jview: &View, j: &Just, violation: bool) -> Option<(String, Steps, usize)> {
        self.steps_foreign(jview, j, &|s| s, violation)
    }

    /// The steps of a justification, post-order: (root conclusion text, steps, root step).
    fn steps_foreign(&self, jview: &View, j: &Just, plain: &dyn Fn(String) -> String, violation: bool) -> Option<(String, Steps, usize)> {
        let nodes = &j.tree.nodes;
        let n = nodes.len();
        let target: HashMap<&RAtom, usize> =
            nodes.iter().enumerate().filter_map(|(i, x)| if let Node::Rule { atom, .. } = x { Some((atom, i)) } else { None }).collect();
        let mut step: Vec<Option<usize>> = vec![None; n];
        let mut steps = Steps { text: vec![], at: HashMap::new() };
        let mut stack = vec![(0usize, false)];
        let foreign = !std::ptr::eq(jview, self.view);
        while let Some((i, ready)) = stack.pop() {
            if step[i].is_some() {
                continue;
            }
            let deps: Vec<usize> = match &nodes[i] {
                Node::Rule { body, .. } => body.clone(),
                Node::Seen { atom } => vec![*target.get(atom)?],
                _ => vec![],
            };
            if !ready {
                stack.push((i, true));
                stack.extend(deps.iter().filter(|&&d| step[d].is_none()).map(|&d| (d, false)));
                continue;
            }
            step[i] = Some(match (&nodes[i], &j.sym[i]) {
                (Node::Fact { .. }, Sym::Atom(a)) => steps.push(format!("fact {}", plain(jview.atom(a)))),
                (Node::Seen { .. }, _) => step[deps[0]]?,
                (Node::Absent { .. }, Sym::Absent(p)) => {
                    let text = plain(jview.atom(p));
                    let name = text.split('(').next().unwrap_or("");
                    if self.view.pred(name).is_none_or(|q| self.view.preds[q].derived) {
                        return None;
                    }
                    steps.push(format!("absent {text}"))
                }
                // Guards are checked with their rule.
                (Node::Guard { .. }, _) => 0,
                (Node::Rule { rule, body, .. }, Sym::Atom(head)) => {
                    let r = &jview.rules[*rule];
                    let env = &j.env[i];
                    if env.iter().any(|t| matches!(t, T::Any | T::Var(_))) {
                        return None;
                    }
                    let mut from: Vec<usize> = vec![];
                    let mut used = BTreeSet::new();
                    for (lit, &c) in r.body.iter().zip(body) {
                        match (lit, &j.sym[c]) {
                            (RLit::Pos(a), Sym::Atom(got)) => {
                                // The instantiated body atom must be the child's conclusion as written: a join of an
                                // unknown with a constant holds only under the witness.
                                let want = subst(a, env);
                                if want.args.iter().zip(&got.args).any(|(w, g)| *w != T::Any && w != g) {
                                    return None;
                                }
                            }
                            (RLit::Guard(..), Sym::Guard(g)) => {
                                let has_unknown = g.0.iter().chain(&g.2).any(|x| matches!(x.1, T::Sym(..)));
                                if has_unknown && foreign {
                                    return None;
                                }
                                used.extend(certain(jview, || self.diffs().as_ref(), g)?);
                                continue;
                            }
                            _ => {}
                        }
                        let s = step[c]?;
                        if !from.contains(&s) {
                            from.push(s);
                        }
                    }
                    let is_root_violation = violation && i == 0;
                    if jview.preds[r.head.pred].constraint && !is_root_violation {
                        return None;
                    }
                    let mut t = format!("derive {}{}", if is_root_violation { "violation " } else { "" }, plain(jview.atom(head)));
                    if !r.vars.is_empty() {
                        let b: Vec<String> = r.vars.iter().zip(env).map(|((n, ty), v)| format!("{n} = {}", jview.term(*ty, *v))).collect();
                        t += &format!(" with {}", b.join(", "));
                    }
                    if !from.is_empty() {
                        t += &format!(" from {}", from.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(", "));
                    }
                    t += &self.using(&used);
                    steps.push(t)
                }
                _ => return None,
            });
        }
        let root = match &j.sym[0] {
            Sym::Atom(a) => plain(jview.atom(a)),
            _ => return None,
        };
        if violation != matches!(&nodes[0], Node::Rule { rule, .. } if jview.preds[jview.rules[*rule].head.pred].constraint) {
            return None;
        }
        let last = step[0]?;
        Some((root, steps, last))
    }

    /// The fallback: a bounded top-down search over the view (unknowns opaque, negated atoms need a closed absence
    /// of a base predicate, guards certain from the domains and `before` facts); kernel-verified.
    pub fn search(&self, goal: &RAtom, violation: bool, name: &str) -> Option<String> {
        if goal.args.iter().any(|t| matches!(t, T::Any | T::Var(_))) {
            return None;
        }
        let mut p = Prover { c: self, known: HashMap::new(), answers: HashMap::new(), active: HashSet::new(), work: 0 };
        if !p.solve(goal, 0).contains(goal) {
            return None;
        }
        let mut steps = Steps { text: vec![], at: HashMap::new() };
        let last = p.emit(&Kid::Atom(goal.clone()), &mut steps, violation)?;
        let out = steps.finish(name, &self.view.atom(goal), last, violation);
        verify(self.view, &out).ok().map(|_| out)
    }

    /// Every instance of a pattern (`T::Any` where open) that the fallback search proves, each with a certificate the
    /// kernel accepted, at most `limit`: answers that may name unknowns, which hold for every admissible completion.
    pub fn instances(&self, pat: &RAtom, violation: bool, name: &str, limit: usize) -> Vec<(RAtom, String)> {
        let mut p = Prover { c: self, known: HashMap::new(), answers: HashMap::new(), active: HashSet::new(), work: 0 };
        let mut out = vec![];
        for g in p.solve(pat, 0) {
            if out.len() >= limit {
                break;
            }
            if g.args.iter().any(|t| matches!(t, T::Any | T::Var(_))) {
                continue;
            }
            let mut steps = Steps { text: vec![], at: HashMap::new() };
            let Some(last) = p.emit(&Kid::Atom(g.clone()), &mut steps, violation) else { continue };
            let c = steps.finish(name, &self.view.atom(&g), last, violation);
            if verify(self.view, &c).is_ok() {
                out.push((g, c));
            }
        }
        out
    }

    /// Whether a justification of this view holds, as written, for every admissible completion of the unknowns: each
    /// body atom is its child's conclusion as written (no unknown joined to a constant), each guard over unknowns is
    /// certain from the domains and `before` facts, and each absence holds whatever the witness (no fact with an
    /// unknown may match a base pattern; a derived pattern depends on no such fact). An open absence is allowed: the
    /// violation is then `missing` and has no certificate, but it does not hang on the witness (spec 5, "Certificate
    /// search"; the kernel's `witness_dependent` flag is coarser).
    pub fn everywhere(&self, j: &Just) -> bool {
        let view = self.view;
        for (i, n) in j.tree.nodes.iter().enumerate() {
            match (n, &j.sym[i]) {
                (Node::Rule { rule, body, .. }, _) => {
                    let r = &view.rules[*rule];
                    let env = &j.env[i];
                    if env.iter().any(|t| matches!(t, T::Any | T::Var(_))) {
                        return false;
                    }
                    for (lit, &c) in r.body.iter().zip(body) {
                        match (lit, &j.sym[c]) {
                            (RLit::Pos(a), Sym::Atom(got)) => {
                                let want = subst(a, env);
                                if want.args.iter().zip(&got.args).any(|(w, g)| *w != T::Any && w != g) {
                                    return false;
                                }
                            }
                            (RLit::Guard(..), Sym::Guard(g)) if certain(view, || self.diffs().as_ref(), g).is_none() => return false,
                            _ => {}
                        }
                    }
                }
                (Node::Absent { .. }, Sym::Absent(p)) => {
                    let unknown_facts = |q: usize| view.facts.iter().any(|f| f.pred == q && just::has_unknown(view, f));
                    let open = if view.preds[p.pred].derived {
                        just::base_deps(view, p.pred).into_iter().any(unknown_facts)
                    } else {
                        view.facts.iter().any(|f| just::has_unknown(view, f) && view.may_match(f, p))
                    };
                    if open {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }

    /// Why a justification gives no certificate: the first absence a proof cannot use, or guard that is not certain
    /// from the domains and `before` facts (spec 5, "Certificate search").
    pub fn obstacle(&self, jview: &View, j: &Just) -> String {
        let d = OnceCell::new();
        for (i, n) in j.tree.nodes.iter().enumerate() {
            let text = j.text(jview, i);
            match (n, &j.sym[i]) {
                (Node::Absent { pattern, .. }, _) if jview.preds[pattern.pred].derived => {
                    return format!("it relies on the absence of {text}, a derived fact, which no proof can use");
                }
                (Node::Absent { closed: false, .. }, _) => return format!("it relies on the absence of {text}, which no closure covers"),
                (_, Sym::Guard(g)) if certain(jview, || d.get_or_init(|| Diffs::new(jview)), g).is_none() => {
                    return format!("the guard {text} does not follow from the domains and before facts")
                }
                _ => {}
            }
        }
        "the search found no certificate within its budget".into()
    }
}

#[derive(Clone)]
enum Kid {
    Atom(RAtom),
    Absent(RAtom),
}

enum Deriv {
    Fact,
    Rule { rule: usize, env: Vec<T>, kids: Vec<Kid>, using: BTreeSet<usize> },
}

struct Prover<'c, 'v> {
    c: &'c Certifier<'v>,
    known: HashMap<RAtom, Deriv>,
    answers: HashMap<RAtom, Vec<RAtom>>,
    active: HashSet<RAtom>,
    work: usize,
}

impl Prover<'_, '_> {
    /// The facts that may be instances of a base pattern: through the index on its first bound column.
    fn candidates(&self, pat: &RAtom) -> Rc<Vec<usize>> {
        let ix = self.c.index();
        let Some((col, &val)) = pat.args.iter().enumerate().find(|(_, t)| !matches!(t, T::Any)) else {
            return Rc::new(ix.by_pred[pat.pred].clone());
        };
        let m = ix
            .by_col
            .borrow_mut()
            .entry((pat.pred, col))
            .or_insert_with(|| {
                let mut m: HashMap<T, Vec<usize>> = HashMap::new();
                for &f in &ix.by_pred[pat.pred] {
                    m.entry(self.c.view.facts[f].args[col]).or_default().push(f);
                }
                Rc::new(m)
            })
            .clone();
        Rc::new(m.get(&val).cloned().unwrap_or_default())
    }

    /// Every provable instance of a pattern (`T::Any` where unbound), each recorded with one derivation.
    fn solve(&mut self, pat: &RAtom, depth: usize) -> Vec<RAtom> {
        if let Some(a) = self.answers.get(pat) {
            return a.clone();
        }
        if depth > DEPTH || self.work > WORK || !self.active.insert(pat.clone()) {
            return vec![];
        }
        let view = self.c.view;
        let mut out = vec![];
        if !view.preds[pat.pred].derived {
            let cands = self.candidates(pat);
            self.work += cands.len();
            for &f in cands.iter() {
                let fa = &view.facts[f];
                if fa.args.iter().zip(&pat.args).all(|(a, p)| *p == T::Any || a == p) {
                    self.known.entry(fa.clone()).or_insert(Deriv::Fact);
                    out.push(fa.clone());
                }
            }
        } else {
            for ri in (0..view.rules.len()).filter(|&ri| view.rules[ri].head.pred == pat.pred) {
                let r = &view.rules[ri];
                let mut env: Vec<Option<T>> = vec![None; r.vars.len()];
                let ok = r.head.args.iter().zip(&pat.args).all(|(h, p)| match (h, p) {
                    (_, T::Any) => true,
                    (T::Var(x), p) => *env[*x].get_or_insert(*p) == *p,
                    (h, p) => h == p,
                });
                if ok {
                    // Positive atoms first, in the order written; negations and guards once everything is bound.
                    let mut order: Vec<usize> = (0..r.body.len()).filter(|&j| matches!(r.body[j], RLit::Pos(_))).collect();
                    order.extend((0..r.body.len()).filter(|&j| !matches!(r.body[j], RLit::Pos(_))));
                    self.body(ri, &order, &mut env, &mut vec![], &mut BTreeSet::new(), depth, &mut out);
                }
            }
        }
        self.active.remove(pat);
        out.sort();
        out.dedup();
        self.answers.insert(pat.clone(), out.clone());
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn body(
        &mut self,
        ri: usize,
        order: &[usize],
        env: &mut Vec<Option<T>>,
        kids: &mut Vec<Kid>,
        using: &mut BTreeSet<usize>,
        depth: usize,
        out: &mut Vec<RAtom>,
    ) {
        let view = self.c.view;
        let r = &view.rules[ri];
        let Some((&j, rest)) = order.split_first() else {
            let e: Vec<T> = env.iter().map(|x| x.unwrap_or(T::Any)).collect();
            let head = subst(&r.head, &e);
            self.known.entry(head.clone()).or_insert(Deriv::Rule { rule: ri, env: e, kids: kids.clone(), using: using.clone() });
            out.push(head);
            return;
        };
        let bound = |env: &[Option<T>], t: T| if let T::Var(x) = t { env[x].unwrap_or(T::Any) } else { t };
        match &r.body[j] {
            RLit::Pos(a) => {
                let pat = RAtom { pred: a.pred, args: a.args.iter().map(|&t| bound(env, t)).collect() };
                for g in self.solve(&pat, depth + 1) {
                    if self.work > WORK {
                        return;
                    }
                    self.work += 1;
                    let saved = env.clone();
                    let ok = a.args.iter().zip(&g.args).all(|(t, v)| match t {
                        T::Var(x) => *env[*x].get_or_insert(*v) == *v,
                        T::Any => true,
                        t => t == v,
                    });
                    if ok {
                        kids.push(Kid::Atom(g));
                        self.body(ri, rest, env, kids, using, depth, out);
                        kids.pop();
                    }
                    *env = saved;
                }
            }
            RLit::Neg(a) => {
                let p = RAtom { pred: a.pred, args: a.args.iter().map(|&t| bound(env, t)).collect() };
                let closed = !view.preds[p.pred].derived
                    && view.closures.iter().any(|c| View::covers(c, &p))
                    && !view.facts.iter().any(|f| view.may_match(f, &p));
                if closed {
                    kids.push(Kid::Absent(p));
                    self.body(ri, rest, env, kids, using, depth, out);
                    kids.pop();
                }
            }
            RLit::Guard(l, op, rr, ent) => {
                let side = |s: &[(i64, T)]| s.iter().map(|&(k, t)| (k, bound(env, t))).collect::<Vec<_>>();
                if let Some(u) = certain(view, || self.c.diffs().as_ref(), &(side(l), *op, side(rr), *ent)) {
                    let saved = using.clone();
                    using.extend(u);
                    self.body(ri, rest, env, kids, using, depth, out);
                    *using = saved;
                }
            }
        }
    }

    /// The steps proving `a`, appended in dependency order; returns its step number.
    fn emit(&self, a: &Kid, steps: &mut Steps, violation: bool) -> Option<usize> {
        let view = self.c.view;
        // Iterative post-order, so that deep derivations do not recurse.
        let mut done: HashMap<RAtom, usize> = HashMap::new();
        let mut stack: Vec<(Kid, bool)> = vec![(a.clone(), false)];
        let mut last = 0;
        while let Some((k, ready)) = stack.pop() {
            let text = match &k {
                Kid::Absent(p) => format!("absent {}", view.atom(p)),
                Kid::Atom(x) => {
                    if done.contains_key(x) {
                        continue;
                    }
                    match self.known.get(x)? {
                        Deriv::Fact => format!("fact {}", view.atom(x)),
                        Deriv::Rule { rule, env, kids, using } => {
                            if !ready {
                                stack.push((k.clone(), true));
                                stack.extend(kids.iter().rev().map(|c| (c.clone(), false)));
                                continue;
                            }
                            let mut from: Vec<usize> = vec![];
                            for c in kids {
                                let s = match c {
                                    Kid::Atom(y) => *done.get(y)?,
                                    Kid::Absent(p) => *steps.at.get(&format!("absent {}", view.atom(p)))?,
                                };
                                if !from.contains(&s) {
                                    from.push(s);
                                }
                            }
                            let r = &view.rules[*rule];
                            let root = matches!(&k, Kid::Atom(y) if matches!(a, Kid::Atom(g) if g == y));
                            let mut t = format!("derive {}{}", if violation && root { "violation " } else { "" }, view.atom(x));
                            if !env.is_empty() {
                                let b: Vec<String> =
                                    r.vars.iter().zip(env).map(|((n, ty), v)| format!("{n} = {}", view.term(*ty, *v))).collect();
                                t += &format!(" with {}", b.join(", "));
                            }
                            if !from.is_empty() {
                                t += &format!(" from {}", from.iter().map(|s| s.to_string()).collect::<Vec<_>>().join(", "));
                            }
                            t += &self.c.using(using);
                            t
                        }
                    }
                }
            };
            let s = steps.push(text);
            if let Kid::Atom(x) = &k {
                done.insert(x.clone(), s);
            }
            last = s;
        }
        Some(last)
    }
}

/// Verifies a certificate file with the kernel; `Ok` only when every proof in it is valid.
pub fn verify(view: &View, text: &str) -> Result<(), String> {
    match loreproof_kernel::verify(view, "proof", text.as_bytes()) {
        Err(e) => Err(format!("{} error: {}", e.code, e.msg)),
        Ok(rs) => rs.into_iter().try_for_each(|(name, r)| r.map_err(|(step, why)| format!("proof {name} invalid at step {step}: {why}"))),
    }
}
