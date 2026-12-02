//! Kernel checks and justifications as the gate uses them. A justification is the kernel's tree of one model row,
//! built by a fresh `Justifier` (so it is complete), with every node also in symbolic form: the terms as written,
//! unknowns by name. The kernel's `written` forms keep only the unknowns that the rule text itself contains; a
//! variable bound from a fact such as `happened(e, p, ?t)` still carries the witness value there, so the gate
//! substitutes the symbolic binding instead. No output presents a witness value as a fact (system spec 5).
use loreproof_kernel::check::{RAtom, RLit, Ty, View, T};
use loreproof_kernel::justify::Guard;
use loreproof_kernel::syntax::Stmt;
use loreproof_kernel::{Checked, Error, Flags, Justifier, Model, Node, Tree, Violation};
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

/// The witness file for a view from a value map: every unknown (choices take no value in a witness); `None` if some
/// unknown has no value.
pub fn witness_text(view: &View, map: &BTreeMap<String, String>) -> Option<String> {
    crate::open::unknowns(view).map(|k| &view.syms[k].name).map(|u| map.get(u).map(|v| format!("{u} = {v}.\n"))).collect()
}

/// A choice assignment as (choice, value text), bytewise by name: the kernel's `Model::choices`.
pub type Assignment = Vec<(String, String)>;

/// The most choice combinations over which the gate reports exactly (system spec 5, item 5): a violation with the
/// combinations it occurs under, a read with what holds under every reachable one. Above it, the kernel's
/// `choice_dependent` flag decides, and the output says that it is approximate.
pub const EXACT: u64 = 4096;

/// How many choice combinations a view has: the product of its choices' domain sizes (1 without choices), saturating.
pub fn combinations(view: &View) -> u64 {
    view.choices().iter().fold(1u64, |n, &c| n.saturating_mul(view.syms[c].dom.size()))
}

/// Whether a view has an `unreachable` statement (kernel spec 2.3).
pub fn has_unreachable(view: &View) -> bool {
    view.preds.iter().any(|p| p.unreachable)
}

/// "N of M": the reachable choice combinations out of all of them, as verdicts state them (spec 5, item 5).
pub fn reachable_text(reachable: u64, of: u64) -> String {
    format!("{reachable} of {of}")
}

fn kernel_check<'v>(view: &'v View, w: &BTreeMap<String, String>, choices: Option<&Assignment>) -> Result<Checked<'v>, Error> {
    let text = witness_text(view, w).ok_or_else(|| Error::new("witness", "the witness does not cover every unknown".into()))?;
    let ch: Option<String> = choices.map(|a| a.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect());
    let ch = ch.as_ref().map(|c| ("choices", c.as_bytes()));
    loreproof_kernel::check(view, Some(("witness", text.as_bytes())), ch, settings::max_work())
}

/// A kernel check under a witness given as a value map, for every choice assignment (kernel spec 3.5): the model and
/// violations of the first assignment that yields a violation, or of the last assignment when none does.
pub fn check<'v>(view: &'v View, w: &BTreeMap<String, String>) -> Result<(Model<'v>, Vec<Violation>), Error> {
    kernel_check(view, w, None).map(|c| (c.model, c.violations))
}

/// A kernel check of one choice assignment (the kernel's `--choices`): for explaining, never for consistency. An
/// assignment that is not reachable has no violations here.
pub fn check_under<'v>(view: &'v View, w: &BTreeMap<String, String>, a: &Assignment) -> Result<(Model<'v>, Vec<Violation>), Error> {
    kernel_check(view, w, Some(a)).map(|c| (c.model, c.violations))
}

/// Every choice assignment of a view under a witness, in the kernel's order (kernel spec 3.5), each with its model and
/// whether it is reachable; what no choice can affect is evaluated once (`eval::reevaluate`, the kernel's own reuse).
/// For reporting and reading, never for consistency: that is the kernel's `check`. Returns the number of reachable
/// assignments and of all of them. The work budget is shared, and each assignment costs a unit, as in the kernel.
pub fn each<'v>(
    view: &'v View,
    w: &BTreeMap<String, String>,
    f: &mut dyn FnMut(&Assignment, &Model<'v>, bool) -> Result<(), Error>,
) -> Result<(u64, u64), Error> {
    use loreproof_kernel::eval;
    let text = witness_text(view, w).ok_or_else(|| Error::new("witness", "the witness does not cover every unknown".into()))?;
    let mut vals: Vec<i64> =
        loreproof_kernel::witness::assign(view, "witness", text.as_bytes(), false)?.into_iter().map(Option::unwrap_or_default).collect();
    let order = view.choices();
    let doms: Vec<Vec<i64>> = order.iter().map(|&c| view.syms[c].dom.values()).collect();
    if combinations(view) > loreproof_kernel::MAX_ASSIGNMENTS {
        return Err(Error::new("resource", format!("more than {} choice assignments", loreproof_kernel::MAX_ASSIGNMENTS)));
    }
    let affected = eval::affected(view);
    let (mut at, mut work, mut prev, mut reachable, mut total) = (vec![0usize; order.len()], settings::max_work(), None, 0u64, 0u64);
    loop {
        for (j, &c) in order.iter().enumerate() {
            vals[c] = doms[j][at[j]];
        }
        work = work.checked_sub(1).ok_or_else(|| Error::new("resource", "work budget exceeded (see --max-work)".into()))?;
        let model = eval::reevaluate(view, prev.take(), vals.clone(), &affected, &mut work)?;
        let reach = order.is_empty() || loreproof_kernel::justify::unreachable(&model).is_empty();
        reachable += u64::from(reach);
        total += 1;
        f(&model.choices(), &model, reach)?;
        let Some(j) = (0..order.len()).rev().find(|&j| at[j] + 1 < doms[j].len()) else { return Ok((reachable, total)) };
        at[j] += 1;
        at[j + 1..].fill(0);
        prev = Some(model);
    }
}

/// The view with every choice replaced by its value under one assignment, and no choice left (kernel spec 4.4): what a
/// proof under that assignment is checked against.
pub fn fixed_view(view: &View, a: &Assignment) -> Result<View, Error> {
    let text: String = a.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
    let given = loreproof_kernel::witness::assign(view, "choices", text.as_bytes(), true)?;
    crate::canon::kernel_view(loreproof_kernel::witness::fix_view(view, &given)?)
}

/// A universal check in which violations of the constraints that do not count (`hard` false: others' expectations)
/// do not hide those that do. The kernel stops at the first assignment that violates anything; when that assignment
/// violates only constraints that do not count, they are taken out of a copy of the view and the kernel's universal
/// check is repeated, until it reports every assignment consistent or a violation that counts. Without choices there
/// is one assignment, so one check says everything.
pub struct Universal<'v> {
    /// The model and violations of the original view under one assignment: the one with a violation that counts, if
    /// any; otherwise the first the kernel reported.
    pub model: Model<'v>,
    pub violations: Vec<Violation>,
    /// Constraints that do not count, found violated under a later assignment, with that assignment.
    pub elsewhere: BTreeMap<String, Assignment>,
    /// When every assignment was checked and none violates a constraint that counts: how many are reachable, and how
    /// many there are (kernel spec 3.5).
    pub counts: Option<(u64, u64)>,
}

impl Universal<'_> {
    /// The assignment under which a constraint is violated, if it is (empty: the reported one, or no choices).
    pub fn fails(&self, constraint: &str) -> Option<Assignment> {
        if self.violations.iter().any(|v| v.constraint == constraint) {
            return Some(self.model.choices());
        }
        self.elsewhere.get(constraint).cloned()
    }
}

pub fn check_hard<'v>(view: &'v View, w: &BTreeMap<String, String>, hard: &dyn Fn(&Violation) -> bool) -> Result<Universal<'v>, Error> {
    check_kind(view, w, &|_, v| hard(v))
}

/// Which violations count, given the model they are in (a violation's kind, `contradiction` or `missing`, is read from
/// its justification there).
pub type Hard<'a> = &'a dyn Fn(&Model, &Violation) -> bool;

/// A world violation of any kind.
pub fn world(_: &Model, v: &Violation) -> bool {
    is_world(v)
}

/// A world violation of kind `contradiction`: its justification relies on no open absence (spec 5, item 1).
pub fn contradiction(m: &Model, v: &Violation) -> bool {
    is_world(v) && Justifier::new(m).flags(v.pred, v.row).open_absences.is_empty()
}

/// `check_hard` with violations that count judged in their model. With choices, a constraint violated under one
/// assignment only in ways that do not count is taken out to look at the next, so a caller that needs every
/// assignment judged exactly evaluates them itself (`each`).
pub fn check_kind<'v>(view: &'v View, w: &BTreeMap<String, String>, hard: Hard) -> Result<Universal<'v>, Error> {
    let first = kernel_check(view, w, None)?;
    let counts = first.all.then_some((first.reachable, first.assignments));
    let mut out = Universal { model: first.model, violations: first.violations, elsewhere: BTreeMap::new(), counts };
    if first.all || view.choices().is_empty() || out.violations.iter().any(|v| hard(&out.model, v)) {
        return Ok(out);
    }
    let mut removed: BTreeSet<String> = out.violations.iter().map(|v| v.constraint.clone()).collect();
    loop {
        let stmts = view.stmts.iter().filter(|l| !matches!(&l.stmt, Stmt::Constraint(n, ..) if removed.contains(n))).cloned();
        let peeled = crate::canon::kernel_view(stmts)?;
        let c = kernel_check(&peeled, w, None)?;
        if c.all {
            // Taking constraints out changes no assignment's reachability.
            out.counts = Some((c.reachable, c.assignments));
            return Ok(out);
        }
        let a = c.model.choices();
        if c.violations.iter().any(|v| hard(&c.model, v)) {
            let (model, violations) = check_under(view, w, &a)?;
            return Ok(Universal { model, violations, elsewhere: out.elsewhere, counts: None });
        }
        for v in &c.violations {
            out.elsewhere.entry(v.constraint.clone()).or_insert_with(|| a.clone());
            removed.insert(v.constraint.clone());
        }
    }
}

/// Whether a violation is a world violation rather than an expectation failure (spec 4).
pub fn is_world(v: &Violation) -> bool {
    !v.constraint.starts_with("expect_")
}

/// Whether an atom as written has an unknown or a choice: it is not stated literally.
pub fn has_sym(a: &RAtom) -> bool {
    a.args.iter().any(|t| matches!(t, T::Sym(..)))
}

/// Whether an atom as written has an unknown (not only choices): what it gives may depend on the witness.
pub fn has_unknown(view: &View, a: &RAtom) -> bool {
    a.args.iter().any(|t| matches!(t, T::Sym(k, _) if !crate::open::is_choice(view, *k)))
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
            // A literal source holds whatever the witness and the choices; otherwise one with no unknown holds whatever
            // the witness (the kernel's flag is then false); otherwise the first source as written.
            Node::Fact { atom, sources } => Sym::Atom(
                sources
                    .iter()
                    .find(|s| !has_sym(s))
                    .or(sources.iter().find(|s| !has_unknown(view, s)))
                    .or(sources.first())
                    .unwrap_or(atom)
                    .clone(),
            ),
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
                            if e[*x].is_none() || (matches!(e[*x], Some(T::Const(_))) && matches!(v, T::Sym(..))) {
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

/// Whether an absent pattern, as written, could be present under another witness. A base pattern could be when some
/// fact may match it and the two do not both stand for fixed values: the fact has an unknown, or the pattern has one
/// (`not stamp(?u)` beside `stamp(5)` fails when `?u` is 5). A derived pattern could be when anything it depends on is
/// a fact with an unknown, or when the pattern has an unknown and the predicate can hold for some value at all: it has
/// facts beneath it, or a rule with no positive atom.
pub fn absence_varies(view: &View, p: &RAtom) -> bool {
    let unknown_facts = |q: usize| view.facts.iter().any(|f| f.pred == q && has_unknown(view, f));
    if view.preds[p.pred].derived {
        let deps = base_deps(view, p.pred);
        if deps.iter().any(|&q| unknown_facts(q)) {
            return true;
        }
        has_unknown(view, p) && (view.facts.iter().any(|f| deps.contains(&f.pred)) || groundless_rule(view, p.pred))
    } else {
        let pu = has_unknown(view, p);
        view.facts.iter().any(|f| (pu || has_unknown(view, f)) && view.may_match(f, p))
    }
}

/// Whether some rule that `pred` depends on (its own included) has no positive atom, so that it may hold without any
/// fact.
fn groundless_rule(view: &View, pred: usize) -> bool {
    let (mut seen, mut todo) = (BTreeSet::from([pred]), vec![pred]);
    while let Some(p) = todo.pop() {
        for r in view.rules.iter().filter(|r| r.head.pred == p) {
            if !r.body.iter().any(|l| matches!(l, RLit::Pos(_))) {
                return true;
            }
            for l in &r.body {
                if let RLit::Pos(a) | RLit::Neg(a) = l {
                    if view.preds[a.pred].derived && seen.insert(a.pred) {
                        todo.push(a.pred);
                    }
                }
            }
        }
    }
    false
}

/// The unknowns (not choices) on which it may depend which choice assignments are reachable (kernel spec 3.5): those
/// written in an `unreachable` body or in a rule it depends on, and those of the facts beneath it. When there are
/// none, every witness has the same reachable assignments; otherwise an assignment reachable under one witness may
/// not be under another, so a violation that arises only under some assignments may vanish under another witness
/// even when the kernel's `witness_dependent` flag, which is about one assignment, is false.
pub fn reach_unknowns(view: &View) -> Vec<usize> {
    let mut seen: BTreeSet<usize> = view.preds.iter().enumerate().filter(|(_, p)| p.unreachable).map(|(i, _)| i).collect();
    let mut todo: Vec<usize> = seen.iter().copied().collect();
    let mut out: BTreeSet<usize> = BTreeSet::new();
    let unknown = |t: &T, out: &mut BTreeSet<usize>| {
        if let T::Sym(k, _) = t {
            if !crate::open::is_choice(view, *k) {
                out.insert(*k);
            }
        }
    };
    while let Some(p) = todo.pop() {
        if !view.preds[p].derived && !view.preds[p].constraint {
            for f in view.facts.iter().filter(|f| f.pred == p) {
                f.args.iter().for_each(|t| unknown(t, &mut out));
            }
            continue;
        }
        for r in view.rules.iter().filter(|r| r.head.pred == p) {
            for l in &r.body {
                match l {
                    RLit::Pos(a) | RLit::Neg(a) => {
                        a.args.iter().for_each(|t| unknown(t, &mut out));
                        if seen.insert(a.pred) {
                            todo.push(a.pred);
                        }
                    }
                    RLit::Guard(x, _, y, _) => x.iter().chain(y).for_each(|t| unknown(&t.1, &mut out)),
                }
            }
        }
    }
    out.into_iter().collect()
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
    /// What this justification rests on that canon leaves open: the guards over unknowns or choices (node indices), and
    /// the symbols of facts with no literal source and of the facts that could fill an absence (for a base pattern,
    /// those that may match it; for a derived one, the symbol-bearing facts of what it depends on).
    fn open_parts(&self, view: &View) -> (Vec<usize>, Vec<usize>) {
        let mut guards = vec![];
        let mut syms: Vec<usize> = vec![];
        let add = |a: &RAtom, syms: &mut Vec<usize>| {
            for t in &a.args {
                if let T::Sym(u, _) = t {
                    if !syms.contains(u) {
                        syms.push(*u);
                    }
                }
            }
        };
        for (i, n) in self.tree.nodes.iter().enumerate() {
            match n {
                Node::Fact { sources, .. } if sources.iter().all(has_sym) => sources.iter().for_each(|s| add(s, &mut syms)),
                Node::Guard { .. } if matches!(&self.sym[i], Sym::Guard((l, _, r, _)) if l.iter().chain(r).any(|x| matches!(x.1, T::Sym(..)))) => {
                    guards.push(i)
                }
                Node::Absent { pattern, .. } => {
                    let deps = if view.preds[pattern.pred].derived { base_deps(view, pattern.pred) } else { BTreeSet::new() };
                    for f in view.facts.iter().filter(|f| has_sym(f)) {
                        if (deps.is_empty() && view.may_match(f, pattern)) || deps.contains(&f.pred) {
                            add(f, &mut syms);
                        }
                    }
                }
                _ => {}
            }
        }
        (guards, syms)
    }
    /// What the witness search may vary for this justification (spec 5, step 3): the guards over unknowns (node
    /// indices), and the unknowns of `open_parts`. Choices are never varied: every value of a choice must be served.
    pub fn responsible(&self, view: &View) -> (Vec<usize>, Vec<usize>) {
        let (guards, syms) = self.open_parts(view);
        let unknown = |t: &T| matches!(t, T::Sym(k, _) if !crate::open::is_choice(view, *k));
        let guards = guards
            .into_iter()
            .filter(|&g| matches!(&self.sym[g], Sym::Guard((l, _, r, _)) if l.iter().chain(r).any(|x| unknown(&x.1))))
            .collect();
        (guards, syms.into_iter().filter(|&k| !crate::open::is_choice(view, k)).collect())
    }
    /// The unknowns and choices this justification hangs on: those of `open_parts`, guards included, sorted by name.
    pub fn hangs_on(&self, view: &View) -> Vec<String> {
        let (guards, mut syms) = self.open_parts(view);
        for g in guards {
            if let Sym::Guard((l, _, r, _)) = &self.sym[g] {
                for (_, t) in l.iter().chain(r) {
                    if let T::Sym(u, _) = t {
                        if !syms.contains(u) {
                            syms.push(*u);
                        }
                    }
                }
            }
        }
        let mut out: Vec<String> = syms.into_iter().map(|u| view.syms[u].name.clone()).collect();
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
    // An entity of the column's sort, an integer in a numeric column, an unknown or choice of the column's type (with
    // an offset only when numeric): the kernel's typing of a fact (kernel spec 2.3, 2.7 item 3).
    let args = a.args.iter().zip(cols).map(|(t, ty)| match t {
        Term::Ent(e) => view.ent(e).filter(|&x| Ty::Sort(view.ents[x].1) == *ty).map(|x| T::Const(x as i64)),
        Term::Int(n) if ty.numeric() => Some(T::Const(*n)),
        Term::Sym(u) => view.sym(u).filter(|&k| view.syms[k].ty == *ty).map(|k| T::Sym(k, 0)),
        Term::Off(u, n) if ty.numeric() => view.sym(u).filter(|&k| view.syms[k].ty == *ty).map(|k| T::Sym(k, *n)),
        _ => None,
    });
    Some(RAtom { pred: p, args: args.collect::<Option<_>>()? })
}
