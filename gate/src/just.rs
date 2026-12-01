//! Kernel checks and justifications as the gate uses them. A justification is the kernel's tree of one model row,
//! built by a fresh `Justifier` (so it is complete), with every node also in symbolic form: the terms as written,
//! unknowns by name. The kernel's `written` forms keep only the unknowns that the rule text itself contains; a
//! variable bound from a fact such as `happened(e, p, ?t)` still carries the witness value there, so the gate
//! substitutes the symbolic binding instead. No output presents a witness value as a fact (system spec 5).
use loreproof_kernel::check::{RAtom, RLit, View, T};
use loreproof_kernel::justify::Guard;
use loreproof_kernel::{Error, Flags, Justifier, Model, Node, Tree, Violation};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Settings of one command, from its options (`--max-work`, `--search-budget`, `--lock-wait`).
pub mod settings {
    use std::sync::atomic::{AtomicU64, Ordering};
    static MAX_WORK: AtomicU64 = AtomicU64::new(loreproof_kernel::DEFAULT_MAX_WORK);
    static SEARCH: AtomicU64 = AtomicU64::new(64);
    static LOCK_WAIT: AtomicU64 = AtomicU64::new(120);
    /// The work budget of each kernel check (kernel spec 5.2; default the kernel's own). A check that exceeds it has
    /// no verdict.
    pub fn max_work() -> u64 {
        MAX_WORK.load(Ordering::Relaxed)
    }
    /// Kernel checks per witness search of a continuity (system spec 5, step 3; default 64).
    pub fn search_budget() -> usize {
        SEARCH.load(Ordering::Relaxed) as usize
    }
    /// Seconds a command that changes a world waits for the world's lock (default 120).
    pub fn lock_wait() -> u64 {
        LOCK_WAIT.load(Ordering::Relaxed)
    }
    pub fn set(max_work: Option<u64>, search: Option<u64>, lock_wait: Option<u64>) {
        max_work.into_iter().for_each(|v| MAX_WORK.store(v, Ordering::Relaxed));
        search.into_iter().for_each(|v| SEARCH.store(v, Ordering::Relaxed));
        lock_wait.into_iter().for_each(|v| LOCK_WAIT.store(v, Ordering::Relaxed));
    }
}

/// The witness file for a view from a value map; `None` if some unknown has no value.
pub fn witness_text(view: &View, map: &BTreeMap<String, String>) -> Option<String> {
    view.unks.iter().map(|u| map.get(&u.name).map(|v| format!("{} = {v}.\n", u.name))).collect()
}

/// A kernel check under a witness given as a value map.
pub fn check<'v>(view: &'v View, w: &BTreeMap<String, String>) -> Result<(Model<'v>, Vec<Violation>), Error> {
    let text = witness_text(view, w).ok_or_else(|| Error::new("witness", "the witness does not cover every unknown".into()))?;
    loreproof_kernel::check(view, Some(("witness", text.as_bytes())), settings::max_work())
}

/// Whether a violation is a world violation rather than an expectation failure (spec 4).
pub fn is_world(v: &Violation) -> bool {
    !v.constraint.starts_with("expect_")
}

pub fn has_unknown(a: &RAtom) -> bool {
    a.args.iter().any(|t| matches!(t, T::Unk(_)))
}

/// The symbolic form of a node: an atom (fact source, rule head, seen atom), an absent pattern, or a guard.
#[derive(Clone, Debug)]
pub enum Sym {
    Atom(RAtom),
    Absent(RAtom),
    Guard(Guard),
}

/// One row's justification with its flags and symbolic nodes; `env[i]` is a rule node's symbolic binding.
pub struct Just {
    pub tree: Tree,
    pub sym: Vec<Sym>,
    pub env: Vec<Vec<T>>,
    pub flags: Flags,
}

/// Justifies row `row` of predicate `pred` in full.
pub fn justify(m: &Model, pred: usize, row: u32) -> Just {
    let view = m.view;
    let tree = Justifier::new(m).tree(pred, row);
    let flags = Justifier::new(m).flags(pred, row);
    let n = tree.nodes.len();
    let target: HashMap<&RAtom, usize> =
        tree.nodes.iter().enumerate().filter_map(|(i, x)| if let Node::Rule { atom, .. } = x { Some((atom, i)) } else { None }).collect();
    let mut sym: Vec<Option<Sym>> = vec![None; n];
    let mut env: Vec<Vec<T>> = vec![vec![]; n];
    // Post-order with an explicit stack; a seen node depends on the node that expanded its atom.
    let mut stack = vec![(0usize, false)];
    while let Some((i, ready)) = stack.pop() {
        if sym[i].is_some() {
            continue;
        }
        let deps: Vec<usize> = match &tree.nodes[i] {
            Node::Rule { body, .. } => body.clone(),
            Node::Seen { atom } => target.get(atom).copied().into_iter().collect(),
            _ => vec![],
        };
        if !ready {
            stack.push((i, true));
            stack.extend(deps.into_iter().filter(|&d| sym[d].is_none()).map(|d| (d, false)));
            continue;
        }
        let atom_of = |s: &Option<Sym>| if let Some(Sym::Atom(a)) = s { Some(a.clone()) } else { None };
        sym[i] = Some(match &tree.nodes[i] {
            // A literal source holds whatever the witness; otherwise the first source as written.
            Node::Fact { atom, sources } => Sym::Atom(sources.iter().find(|s| !has_unknown(s)).or(sources.first()).unwrap_or(atom).clone()),
            Node::Seen { atom } => Sym::Atom(target.get(atom).and_then(|&t| atom_of(&sym[t])).unwrap_or_else(|| atom.clone())),
            Node::Absent { written, .. } => Sym::Absent(written.clone()),
            Node::Guard { written, .. } => Sym::Guard(written.clone()),
            Node::Rule { rule, body, .. } => {
                let r = &view.rules[*rule];
                let mut e: Vec<Option<T>> = vec![None; r.vars.len()];
                for (lit, &c) in r.body.iter().zip(body) {
                    let (RLit::Pos(a), Some(Sym::Atom(s))) = (lit, &sym[c]) else { continue };
                    for (t, v) in a.args.iter().zip(&s.args) {
                        if let T::Var(x) = t {
                            // An unknown beats the literal value the witness happens to make it equal to.
                            if e[*x].is_none() || (matches!(e[*x], Some(T::Const(_))) && matches!(v, T::Unk(_))) {
                                e[*x] = Some(*v);
                            }
                        }
                    }
                }
                let e: Vec<T> = e.into_iter().map(|x| x.unwrap_or(T::Any)).collect();
                for (lit, &c) in r.body.iter().zip(body) {
                    match lit {
                        RLit::Neg(a) => sym[c] = Some(Sym::Absent(subst(a, &e))),
                        RLit::Guard(l, op, rr, ent) => sym[c] = Some(Sym::Guard((side(l, &e), *op, side(rr, &e), *ent))),
                        RLit::Pos(_) => {}
                    }
                }
                let head = subst(&r.head, &e);
                env[i] = e;
                Sym::Atom(head)
            }
        });
    }
    Just { tree, sym: sym.into_iter().map(|s| s.expect("every node is reached")).collect(), env, flags }
}

pub fn subst(a: &RAtom, env: &[T]) -> RAtom {
    RAtom { pred: a.pred, args: a.args.iter().map(|t| if let T::Var(x) = t { env[*x] } else { *t }).collect() }
}

fn side(s: &[(i64, T)], env: &[T]) -> Vec<(i64, T)> {
    s.iter().map(|&(k, t)| (k, if let T::Var(x) = t { env[x] } else { t })).collect()
}

/// Base predicates that `pred` depends on, directly or through derived ones, positively or negatively.
pub fn base_deps(view: &View, pred: usize) -> BTreeSet<usize> {
    let (mut seen, mut todo, mut out) = (BTreeSet::from([pred]), vec![pred], BTreeSet::new());
    while let Some(p) = todo.pop() {
        if !view.preds[p].derived {
            out.insert(p);
            continue;
        }
        for r in view.rules.iter().filter(|r| r.head.pred == p) {
            for l in &r.body {
                if let RLit::Pos(a) | RLit::Neg(a) = l {
                    if seen.insert(a.pred) {
                        todo.push(a.pred);
                    }
                }
            }
        }
    }
    out
}

impl Just {
    /// The text of node `i`, terms as written.
    pub fn text(&self, view: &View, i: usize) -> String {
        match &self.sym[i] {
            Sym::Atom(a) | Sym::Absent(a) => view.atom(a),
            Sym::Guard((l, op, r, e)) => view.guard_text(l, *op, r, *e),
        }
    }
    /// The root atom as written.
    pub fn root(&self, view: &View) -> String {
        self.text(view, 0)
    }
    /// The symbolic binding of the root, as (variable, term text), sorted by variable.
    pub fn binding(&self, view: &View, i: usize) -> Vec<(String, String)> {
        let Node::Rule { rule, .. } = &self.tree.nodes[i] else { return vec![] };
        let vars = &view.rules[*rule].vars;
        let mut b: Vec<(String, String)> = vars.iter().zip(&self.env[i]).map(|((n, ty), t)| (n.clone(), view.term(*ty, *t))).collect();
        b.sort();
        b
    }
    /// Every source fact of every fact node, as written, deduplicated, in tree order.
    pub fn sources(&self) -> Vec<RAtom> {
        let mut out: Vec<RAtom> = vec![];
        for n in &self.tree.nodes {
            if let Node::Fact { sources, .. } = n {
                for s in sources.iter().filter(|s| !out.contains(s)).collect::<Vec<_>>() {
                    out.push(s.clone());
                }
            }
        }
        out
    }
    /// Open absences, as written, deduplicated.
    pub fn open_absences(&self, view: &View) -> Vec<String> {
        let mut out: Vec<String> = vec![];
        for (i, n) in self.tree.nodes.iter().enumerate() {
            if matches!(n, Node::Absent { closed: false, .. }) && !out.contains(&self.text(view, i)) {
                out.push(self.text(view, i));
            }
        }
        out
    }
    /// What the witness search may vary for this justification (spec 5, step 3): the guards over unknowns (node
    /// indices), and the unknowns of facts with no literal source and of the facts that could fill an absence (for a
    /// base pattern, those that may match it; for a derived one, the unknown-bearing facts of what it depends on).
    pub fn responsible(&self, view: &View) -> (Vec<usize>, Vec<usize>) {
        let mut guards = vec![];
        let mut unks: Vec<usize> = vec![];
        let add = |a: &RAtom, unks: &mut Vec<usize>| {
            for t in &a.args {
                if let T::Unk(u) = t {
                    if !unks.contains(u) {
                        unks.push(*u);
                    }
                }
            }
        };
        for (i, n) in self.tree.nodes.iter().enumerate() {
            match n {
                Node::Fact { sources, .. } if sources.iter().all(has_unknown) => sources.iter().for_each(|s| add(s, &mut unks)),
                Node::Guard { .. } if matches!(&self.sym[i], Sym::Guard((l, _, r, _)) if l.iter().chain(r).any(|x| matches!(x.1, T::Unk(_)))) => {
                    guards.push(i)
                }
                Node::Absent { pattern, .. } => {
                    let deps = if view.preds[pattern.pred].derived { base_deps(view, pattern.pred) } else { BTreeSet::new() };
                    for f in view.facts.iter().filter(|f| has_unknown(f)) {
                        if (deps.is_empty() && view.may_match(f, pattern)) || deps.contains(&f.pred) {
                            add(f, &mut unks);
                        }
                    }
                }
                _ => {}
            }
        }
        (guards, unks)
    }
    /// The unknowns this justification hangs on: those of `responsible`, guards included.
    pub fn hangs_on(&self, view: &View) -> Vec<String> {
        let (guards, mut unks) = self.responsible(view);
        for g in guards {
            if let Sym::Guard((l, _, r, _)) = &self.sym[g] {
                for (_, t) in l.iter().chain(r) {
                    if let T::Unk(u) = t {
                        if !unks.contains(u) {
                            unks.push(*u);
                        }
                    }
                }
            }
        }
        let mut out: Vec<String> = unks.into_iter().map(|u| view.unks[u].name.clone()).collect();
        out.sort();
        out
    }
}

/// A ground atom as written (constants and unknowns) resolved against a view, if it fits its vocabulary.
pub fn resolve(view: &View, a: &loreproof_kernel::syntax::Atom) -> Option<RAtom> {
    use loreproof_kernel::syntax::Term;
    let p = view.pred(&a.pred)?;
    let cols = &view.preds[p].cols;
    if cols.len() != a.args.len() {
        return None;
    }
    let args = a.args.iter().zip(cols).map(|(t, ty)| match t {
        Term::Ent(e) if !ty.numeric() => view.ent(e).map(|x| T::Const(x as i64)),
        Term::Int(n) if ty.numeric() => Some(T::Const(*n)),
        Term::Unk(u) => view.unk(u).map(T::Unk),
        _ => None,
    });
    Some(RAtom { pred: p, args: args.collect::<Option<_>>()? })
}
