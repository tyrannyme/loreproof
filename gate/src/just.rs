//! Kernel checks and justifications as the gate uses them. A justification is the kernel's tree of one model row,
//! built by a fresh `Justifier` (so it is complete), with every node also in symbolic form: the terms as written,
//! unknowns by name. The kernel's `written` forms keep only the unknowns that the rule text itself contains; a
//! variable bound from a fact such as `happened(e, p, ?t)` still carries the witness value there, so the gate
//! substitutes the symbolic binding instead. No output presents a witness value as a fact (system spec 13.1).
use loreproof_explain::Guard;
use loreproof_explain::{Flags, Justifier, Node, Tree};
use loreproof_kernel::syntax::Stmt;
use loreproof_kernel::{Checked, Error, Model, Violation};
use loreproof_kernel::{RAtom, RLit, Sign, Ty, View, T};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Settings of one command, from its options (`--max-work`, `--search-budget`, `--lock-wait`).
pub mod settings {
    use std::sync::atomic::{AtomicU64, Ordering};
    static MAX_WORK: AtomicU64 = AtomicU64::new(loreproof_kernel::DEFAULT_MAX_WORK);
    /// The default search budget, and the least a command that changes a world and replay search with: a smaller one
    /// would decide less, and what is undecided is classed more leniently than what is decided (spec 5.4).
    pub const DEFAULT_SEARCH: u64 = 64;
    static SEARCH: AtomicU64 = AtomicU64::new(DEFAULT_SEARCH);
    static LOCK_WAIT: AtomicU64 = AtomicU64::new(120);
    static SMALL: AtomicU64 = AtomicU64::new(0);
    static THREADS: AtomicU64 = AtomicU64::new(0);
    static SIZE: AtomicU64 = AtomicU64::new(0);
    static HELD: AtomicU64 = AtomicU64::new(0);
    /// Statements in all the views a worker thread may hold at once that the default allows: the default number of
    /// threads is this divided by the statements of the largest view (`size`), so that a large world is not held many
    /// times over.
    pub const STATEMENTS_PER_THREADS: u64 = 200_000;
    /// Threads for independent checks (`--threads N`): the number given, or by default the cores this process may use,
    /// at most eight, and at most one per `STATEMENTS_PER_THREADS` statements of the largest view loaded so far; whichever
    /// it is, no more than leave the models held at once within what one check alone may hold (kernel spec 5.2: the work
    /// budget divided by 5), by the largest model so far; at least one. Every result is the same whatever the number.
    pub fn threads() -> usize {
        let n = match THREADS.load(Ordering::Relaxed) {
            0 => {
                let cores = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8) as u64;
                cores.min(STATEMENTS_PER_THREADS / SIZE.load(Ordering::Relaxed).max(1))
            }
            n => n,
        };
        n.min(max_work() / 5 / HELD.load(Ordering::Relaxed).max(1)).max(1) as usize
    }
    /// Records what a check that made a model holds (see `threads`), estimated from the model's rows and their width as the
    /// kernel counts them (kernel spec 5.2): with two indexes on each predicate, and once more as facts not yet merged,
    /// which have one; and the atoms of its violations.
    pub fn holds(m: &loreproof_kernel::Model, violations: &[loreproof_kernel::Violation]) {
        let rows = m.view().preds().iter().enumerate().map(|(p, x)| m.count(p) as u64 * (4 * x.cols.len() as u64 + 15)).sum::<u64>();
        let texts = violations.iter().map(|v| 8 * v.atom.len() as u64).sum::<u64>();
        HELD.fetch_max(rows + texts, Ordering::Relaxed);
    }
    pub fn set_threads(n: Option<u64>) {
        THREADS.store(n.unwrap_or(0), Ordering::Relaxed);
    }
    /// Records the statements of a view loaded (see `threads`).
    pub fn size(statements: usize) {
        SIZE.fetch_max(statements as u64, Ordering::Relaxed);
    }
    /// Whether the limits above which the gate falls back (`--small-limits`, for tests only) are made tiny, so that the
    /// fallbacks are exercised on small worlds.
    pub fn small() -> bool {
        SMALL.load(Ordering::Relaxed) != 0
    }
    /// A limit: its value, or its value under `--small-limits`.
    pub fn limit(normal: usize, small: usize) -> usize {
        if self::small() {
            small
        } else {
            normal
        }
    }
    pub fn set_small(on: bool) {
        SMALL.store(u64::from(on), Ordering::Relaxed);
    }
    /// The work budget of each kernel check (kernel spec 5.2; default the kernel's own). A check that exceeds it has
    /// no verdict.
    pub fn max_work() -> u64 {
        MAX_WORK.load(Ordering::Relaxed)
    }
    /// Kernel checks per witness search of a continuity (system spec 5.6, step 3; default 64).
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
    crate::open::unknowns(view).map(|k| &view.syms()[k].name).map(|u| map.get(u).map(|v| format!("{u} = {v}.\n"))).collect()
}

/// A choice assignment as (choice, value text), bytewise by name: the kernel's `Model::choices`.
pub type Assignment = Vec<(String, String)>;

/// The most choice combinations over which the gate reports exactly (4,096; 4 under `--small-limits`) (system spec 13.4): a violation with the
/// combinations it occurs under, a read with what holds under every reachable one. Above it, the kernel's
/// `choice_dependent` flag decides, and the output says that it is approximate.
pub fn exact() -> u64 {
    settings::limit(COMBINATIONS as usize, 4) as u64
}

/// The value of `exact` outside tests, which class rules use (spec 7.2).
pub const COMBINATIONS: u64 = 4096;

/// How many choice combinations a view has: the product of its choices' domain sizes (1 without choices), saturating.
pub fn combinations(view: &View) -> u64 {
    view.choices().iter().fold(1u64, |n, &c| n.saturating_mul(view.syms()[c].dom.size()))
}

/// Whether a view has an `unreachable` statement (kernel spec 2.3).
pub fn has_unreachable(view: &View) -> bool {
    view.preds().iter().any(|p| p.unreachable)
}

/// "N of M": the reachable choice combinations out of all of them, as verdicts state them (spec 5.5).
pub fn reachable_text(reachable: u64, of: u64) -> String {
    format!("{reachable} of {of}")
}

/// Time and kernel checks spent in named parts of a command, for `LP_TIME` (development only).
pub static PARTS: std::sync::Mutex<BTreeMap<&'static str, (std::time::Duration, u64, u64)>> = std::sync::Mutex::new(BTreeMap::new());

/// Runs `f`, adding its time and kernel checks to part `name` when `LP_TIME` is set.
pub fn timed<T>(name: &'static str, f: impl FnOnce() -> T) -> T {
    if std::env::var_os("LP_TIME").is_none() {
        return f();
    }
    let (t, c) = (std::time::Instant::now(), CHECKS.load(std::sync::atomic::Ordering::Relaxed));
    let r = f();
    if let Ok(mut m) = PARTS.lock() {
        let e = m.entry(name).or_default();
        e.0 += t.elapsed();
        e.1 += CHECKS.load(std::sync::atomic::Ordering::Relaxed) - c;
        e.2 += 1;
    }
    r
}

/// Worker threads running `par_map` work beyond the threads that called it, across the whole process.
static WORKERS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// `f` applied to every item, the results in the items' order: independent work (each item's result depends on that item
/// alone) spread over `settings::threads()` threads. Calls may nest; the process never runs more threads at once than
/// that, so an inner call that finds none free runs in the calling thread. The results are those of a serial map.
pub fn par_map<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    use std::sync::atomic::Ordering::SeqCst;
    // Each thread may hold a kernel view and model: the number is bounded, and smaller for a large world.
    let cores = settings::threads();
    let mut extra = 0;
    while extra + 1 < items.len() {
        let busy = WORKERS.load(SeqCst);
        if busy + 1 >= cores {
            break;
        }
        if WORKERS.compare_exchange(busy, busy + 1, SeqCst, SeqCst).is_ok() {
            extra += 1;
        }
    }
    if extra == 0 {
        return items.iter().map(&f).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<R>>> = items.iter().map(|_| std::sync::Mutex::new(None)).collect();
    let work = || loop {
        let i = next.fetch_add(1, SeqCst);
        let Some(item) = items.get(i) else { break };
        let r = f(item);
        *slots[i].lock().unwrap_or_else(|e| e.into_inner()) = Some(r);
    };
    let panicked = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..extra).map(|_| sc.spawn(work)).collect();
        let mine = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work)).err();
        let theirs = hs.into_iter().filter_map(|h| h.join().err()).next();
        mine.or(theirs)
    });
    WORKERS.fetch_sub(extra, SeqCst);
    if let Some(e) = panicked {
        std::panic::resume_unwind(e);
    }
    slots.into_iter().map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner()).expect("every item was mapped")).collect()
}

/// Whether a check ran out of its work budget since `begin` (spec 5.6): such a check has no verdict, and neither has
/// anything that would be read from its absence, so `pipeline::run` then decides nothing.
static EXHAUSTED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn begin() {
    EXHAUSTED.store(false, std::sync::atomic::Ordering::Relaxed);
}

pub fn exhausted() -> bool {
    EXHAUSTED.load(std::sync::atomic::Ordering::Relaxed)
}

/// Notes an error that came from the work budget; the limit on choice assignments is not a setting.
pub fn spent(e: &Error) {
    if e.code == "resource" && !e.msg.contains("choice assignments") {
        EXHAUSTED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Kernel checks made by this process (for `LP_TIME`, a measure that does not depend on the machine's load).
pub static CHECKS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn kernel_check<'v>(view: &'v View, w: &BTreeMap<String, String>, choices: Option<&Assignment>) -> Result<Checked<'v>, Error> {
    CHECKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let text = witness_text(view, w).ok_or_else(|| Error::new("witness", "the witness does not cover every unknown".into()))?;
    let ch: Option<String> = choices.map(|a| a.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect());
    let ch = ch.as_ref().map(|c| ("choices", c.as_bytes()));
    let c = loreproof_kernel::check(view, Some(("witness", text.as_bytes())), ch, settings::max_work()).inspect_err(spent)?;
    settings::holds(&c.model, &c.violations);
    Ok(c)
}

/// A kernel check under a witness given as a value map, for every choice assignment (kernel spec 3.5): the model and
/// violations of the first assignment that yields a violation, or of the last assignment when none does.
pub fn check<'v>(view: &'v View, w: &BTreeMap<String, String>) -> Result<(Model<'v>, Vec<Violation>), Error> {
    kernel_check(view, w, None).map(|c| (c.model, c.violations))
}

/// A kernel check of one choice assignment (the kernel's `--choices`): for explaining, never for consistency. An
/// assignment that is not reachable has no violations here.
pub fn check_under<'v>(view: &'v View, w: &BTreeMap<String, String>, a: &Assignment) -> Result<(Model<'v>, Vec<Violation>), Error> {
    kernel_check(view, w, (!a.is_empty()).then_some(a)).map(|c| (c.model, c.violations))
}

/// The violations and the satisfied `unreachable` heads of a model, each sorted by atom: what the kernel's check
/// reports, read from the model (kernel spec 3.5).
pub fn heads(m: &Model) -> (Vec<Violation>, Vec<Violation>) {
    let view = m.view();
    let mut out: Vec<Violation> = vec![];
    for (c, p) in view.preds().iter().enumerate().filter(|(_, p)| p.constraint || p.unreachable) {
        for row in 0..m.count(c) {
            let vals = m.row(c, row).unwrap_or_default();
            let args = vals.iter().zip(&p.cols).map(|(v, ty)| view.val(*ty, *v)).collect();
            let atom = view.atom(&RAtom { pred: c, args: vals.iter().map(|&v| T::Const(v)).collect() });
            out.push(Violation { constraint: p.name.clone(), args, atom, pred: c, row });
        }
    }
    out.sort_by(|a, b| a.atom.cmp(&b.atom));
    let (unreachable, violations) = out.into_iter().partition(|v| view.preds()[v.pred].unreachable);
    (violations, unreachable)
}

/// The violated constraints of a model, sorted by atom.
pub fn violations(m: &Model) -> Vec<Violation> {
    heads(m).0
}

/// Every choice assignment of a view under a witness, in the kernel's order (kernel spec 3.5), each with its model and
/// whether it is reachable: one kernel check per assignment, with that assignment as its choices file. For reporting
/// and reading, never for consistency: that is the kernel's universal `check`. Returns the number of reachable
/// assignments and of all of them.
pub fn each<'v>(
    view: &'v View,
    w: &BTreeMap<String, String>,
    f: &mut dyn FnMut(&Assignment, Model<'v>, bool) -> Result<(), Error>,
) -> Result<(u64, u64), Error> {
    let order = view.choices();
    if combinations(view) > loreproof_kernel::MAX_ASSIGNMENTS {
        return Err(Error::new("resource", format!("more than {} choice assignments", loreproof_kernel::MAX_ASSIGNMENTS)));
    }
    let doms: Vec<Vec<i64>> = order.iter().map(|&c| view.syms()[c].dom.values().collect()).collect();
    let (mut at, mut reachable, mut total) = (vec![0usize; order.len()], 0u64, 0u64);
    loop {
        let a: Assignment =
            order.iter().enumerate().map(|(j, &c)| (view.syms()[c].name.clone(), view.val(view.syms()[c].ty, doms[j][at[j]]))).collect();
        let c = kernel_check(view, w, (!order.is_empty()).then_some(&a))?;
        let reach = c.unreachable.is_empty();
        reachable += u64::from(reach);
        total += 1;
        let a = c.model.choices();
        f(&a, c.model, reach)?;
        let Some(j) = (0..order.len()).rev().find(|&j| at[j] + 1 < doms[j].len()) else { return Ok((reachable, total)) };
        at[j] += 1;
        at[j + 1..].fill(0);
    }
}

/// The view with every choice replaced by its value under one assignment, and no choice declared (kernel spec 4.4):
/// what a proof under that assignment is checked against. Built through the kernel's static checks (`View::new`).
pub fn fixed_view(view: &View, a: &Assignment) -> Result<View, Error> {
    use loreproof_kernel::syntax::{Atom, Kind, Lit, Located, Term};
    let value = |u: &str, n: i64| -> Option<Term> {
        let (_, v) = a.iter().find(|(k, _)| k == u)?;
        Some(match v.parse::<i64>() {
            Ok(x) => Term::Int(x.checked_add(n)?),
            Err(_) => Term::Ent(v.clone()),
        })
    };
    let term = |t: &Term| match t {
        Term::Sym(u) => value(u, 0).unwrap_or_else(|| t.clone()),
        Term::Off(u, n) => value(u, *n).unwrap_or_else(|| t.clone()),
        _ => t.clone(),
    };
    let atom = |x: &Atom| Atom { pred: x.pred.clone(), args: x.args.iter().map(term).collect() };
    let body = |b: &[Lit]| -> Vec<Lit> {
        b.iter()
            .map(|l| match l {
                Lit::Pos(x) => Lit::Pos(atom(x)),
                Lit::Neg(x) => Lit::Neg(atom(x)),
                Lit::Guard(x, op, y) => {
                    let side = |s: &Vec<(i64, Term)>| s.iter().map(|(k, t)| (*k, term(t))).collect();
                    Lit::Guard(side(x), *op, side(y))
                }
            })
            .collect()
    };
    let stmts = view.statements().iter().filter(|l| !matches!(l.stmt, Stmt::Symbol(.., Kind::Choice))).map(|l| {
        let stmt = match &l.stmt {
            Stmt::Fact(x) => Stmt::Fact(atom(x)),
            Stmt::Constraint(n, vs, b) => Stmt::Constraint(n.clone(), vs.clone(), body(b)),
            Stmt::Unreachable(n, vs, b) => Stmt::Unreachable(n.clone(), vs.clone(), body(b)),
            s => s.clone(),
        };
        Located { stmt, at: l.at.clone() }
    });
    View::new(stmts.collect())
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
    /// What it says, without its model and violations: those take memory in proportion to the model, so a command that
    /// looks at every continuity keeps this of each and makes the model again (`check_under`) where it reports on it.
    pub fn summary(&self) -> Summary {
        Summary {
            under: self.model.choices(),
            violated: self.violations.iter().map(|v| v.constraint.clone()).collect(),
            elsewhere: self.elsewhere.clone(),
            counts: self.counts,
        }
    }
}

/// A `Universal` without its model: the assignment the model was under, and the constraints violated under it.
pub struct Summary {
    pub under: Assignment,
    pub violated: BTreeSet<String>,
    pub elsewhere: BTreeMap<String, Assignment>,
    pub counts: Option<(u64, u64)>,
}

impl Summary {
    /// The assignment under which a constraint is violated, if it is (empty: the reported one, or no choices).
    pub fn fails(&self, constraint: &str) -> Option<Assignment> {
        if self.violated.contains(constraint) {
            return Some(self.under.clone());
        }
        self.elsewhere.get(constraint).cloned()
    }
    /// The constraints violated under some assignment.
    pub fn failing(&self) -> BTreeSet<String> {
        self.violated.iter().chain(self.elsewhere.keys()).cloned().collect()
    }
}

/// A universal check in which violations that do not count (`hard` false) do not hide those that do (see `Universal`).
/// Which violations count is decided by the constraint alone (a world constraint, an expectation of the contribution),
/// never by how one justification happens to read, so taking a constraint out never hides a violation of it that counts.
pub fn check_hard<'v>(view: &'v View, w: &BTreeMap<String, String>, hard: &dyn Fn(&Violation) -> bool) -> Result<Universal<'v>, Error> {
    let first = kernel_check(view, w, None)?;
    let counts = first.all.then_some((first.reachable, first.assignments));
    let mut out = Universal { model: first.model, violations: first.violations, elsewhere: BTreeMap::new(), counts };
    if first.all || view.choices().is_empty() || out.violations.iter().any(hard) {
        return Ok(out);
    }
    let mut removed: BTreeSet<String> = out.violations.iter().map(|v| v.constraint.clone()).collect();
    loop {
        let stmts = view.statements().iter().filter(|l| !matches!(&l.stmt, Stmt::Constraint(n, ..) if removed.contains(n))).cloned();
        let peeled = View::new(stmts.collect())?;
        let c = kernel_check(&peeled, w, None)?;
        if c.all {
            // Taking constraints out changes no assignment's reachability.
            out.counts = Some((c.reachable, c.assignments));
            return Ok(out);
        }
        let a = c.model.choices();
        if c.violations.iter().any(hard) {
            let (model, violations) = check_under(view, w, &a)?;
            return Ok(Universal { model, violations, elsewhere: out.elsewhere, counts: None });
        }
        for v in &c.violations {
            out.elsewhere.entry(v.constraint.clone()).or_insert_with(|| a.clone());
            removed.insert(v.constraint.clone());
        }
    }
}

/// Whether a constraint's name is a world constraint's rather than an expectation's (spec 4.1).
pub fn is_world_name(name: &str) -> bool {
    !name.starts_with("expect_")
}

/// Whether a violation is a world violation rather than an expectation failure (spec 4.1).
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

/// A justifier of a model with the command's work budget (`--max-work`).
pub fn justifier<'a, 'v>(m: &'a Model<'v>) -> Justifier<'a, 'v> {
    Justifier::new(m, settings::max_work())
}

/// The justification of a row in full. Should the explainer run out of work (it never does within the default
/// budget), the row stands alone as a fact with no source, which shows nothing and certifies nothing.
pub fn tree(m: &Model, pred: usize, row: u32) -> Tree {
    justifier(m)
        .tree(pred, row)
        .inspect_err(spent)
        .unwrap_or_else(|_| Tree { nodes: vec![Node::Fact { atom: row_atom(m, pred, row), sources: vec![] }] })
}

/// The flags of a row. Should the explainer run out of work, the row is taken to hang on everything and to rest on
/// an open absence: the weakest reading, under which nothing is reported as settled.
pub fn flags(m: &Model, pred: usize, row: u32) -> Flags {
    justifier(m).flags(pred, row).inspect_err(spent).unwrap_or_else(|_| {
        let a = row_atom(m, pred, row);
        Flags { witness_dependent: true, choice_dependent: true, open_absences: vec![(a.clone(), a)] }
    })
}

fn row_atom(m: &Model, pred: usize, row: u32) -> RAtom {
    RAtom { pred, args: m.row(pred, row).unwrap_or_default().iter().map(|&v| T::Const(v)).collect() }
}

/// Justifies row `row` of predicate `pred` in full.
pub fn justify(m: &Model, pred: usize, row: u32) -> Just {
    let view = m.view();
    let tree = tree(m, pred, row);
    let flags = flags(m, pred, row);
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
                let r = &view.rules()[*rule];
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

fn side(s: &[(Sign, T)], env: &[T]) -> Vec<(Sign, T)> {
    s.iter().map(|&(k, t)| (k, if let T::Var(x) = t { env[x] } else { t })).collect()
}

/// Base predicates that `pred` depends on, directly or through derived ones, positively or negatively.
pub fn base_deps(view: &View, pred: usize) -> BTreeSet<usize> {
    let (mut seen, mut todo, mut out) = (BTreeSet::from([pred]), vec![pred], BTreeSet::new());
    while let Some(p) = todo.pop() {
        if !view.preds()[p].derived {
            out.insert(p);
            continue;
        }
        for r in view.rules().iter().filter(|r| r.head.pred == p) {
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

/// The unknowns (not choices) on which it may depend which choice assignments are reachable (kernel spec 3.5): those
/// written in an `unreachable` body or in a rule it depends on, and those of the facts beneath it. When there are
/// none, every witness has the same reachable assignments; otherwise an assignment reachable under one witness may
/// not be under another, so a violation that arises only under some assignments may vanish under another witness
/// even when the kernel's `witness_dependent` flag, which is about one assignment, is false.
pub fn reach_unknowns(view: &View) -> Vec<usize> {
    let mut seen: BTreeSet<usize> = view.preds().iter().enumerate().filter(|(_, p)| p.unreachable).map(|(i, _)| i).collect();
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
        if !view.preds()[p].derived && !view.preds()[p].constraint {
            for f in view.facts().iter().filter(|f| f.pred == p) {
                f.args.iter().for_each(|t| unknown(t, &mut out));
            }
            continue;
        }
        for r in view.rules().iter().filter(|r| r.head.pred == p) {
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
            Sym::Guard(g) => loreproof_explain::guard_text(view, g),
        }
    }
    /// The root atom as written.
    pub fn root(&self, view: &View) -> String {
        self.text(view, 0)
    }
    /// The symbolic binding of the root, as (variable, term text), sorted by variable.
    pub fn binding(&self, view: &View, i: usize) -> Vec<(String, String)> {
        let Node::Rule { rule, .. } = &self.tree.nodes[i] else { return vec![] };
        let vars = &view.rules()[*rule].vars;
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
                // An unknown written in a constraint's body atom (`mark(?u)`) holds that atom to its value.
                Node::Rule { rule, .. } => {
                    for l in &view.rules()[*rule].body {
                        if let RLit::Pos(a) | RLit::Neg(a) = l {
                            add(a, &mut syms);
                        }
                    }
                }
                Node::Absent { pattern, .. } => {
                    let deps = if view.preds()[pattern.pred].derived { base_deps(view, pattern.pred) } else { BTreeSet::new() };
                    for f in view.facts().iter().filter(|f| has_sym(f)) {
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
    /// What the witness search may vary for this justification (spec 5.6, step 3): the guards over unknowns (node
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
        let mut out: Vec<String> = syms.into_iter().map(|u| view.syms()[u].name.clone()).collect();
        out.sort();
        out
    }
}

/// A ground atom as written (constants and unknowns) resolved against a view, if it fits its vocabulary.
pub fn resolve(view: &View, a: &loreproof_kernel::syntax::Atom) -> Option<RAtom> {
    use loreproof_kernel::syntax::Term;
    let p = view.pred(&a.pred)?;
    let cols = &view.preds()[p].cols;
    if cols.len() != a.args.len() {
        return None;
    }
    // An entity of the column's sort, an integer in a numeric column, an unknown or choice of the column's type (with
    // an offset only when numeric): the kernel's typing of a fact (kernel spec 2.3, 2.7 item 3).
    let args = a.args.iter().zip(cols).map(|(t, ty)| match t {
        Term::Ent(e) => view.ent(e).filter(|&x| Ty::Sort(view.entities()[x].1) == *ty).map(|x| T::Const(x as i64)),
        Term::Int(n) if ty.numeric() => Some(T::Const(*n)),
        Term::Sym(u) => view.sym(u).filter(|&k| view.syms()[k].ty == *ty).map(|k| T::Sym(k, 0)),
        Term::Off(u, n) if ty.numeric() => view.sym(u).filter(|&k| view.syms()[k].ty == *ty).map(|k| T::Sym(k, *n)),
        _ => None,
    });
    Some(RAtom { pred: p, args: args.collect::<Option<_>>()? })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A large model leaves fewer threads, whether their number was given or not (spec 5.6).
    #[test]
    fn the_number_of_threads_depends_on_what_the_models_hold() {
        let text: String = (0..200).map(|i| format!("entity e{i} : person. p(e{i}).\n")).collect();
        let src = format!("sort person. pred p(person). pred q(person, person).\nq(X, Y) :- p(X), p(Y).\n{text}");
        let view = loreproof_kernel::load(&[("t".into(), src.into_bytes())]).unwrap();
        settings::set(Some(10_000_000), None, None);
        settings::set_threads(Some(8));
        assert_eq!(settings::threads(), 8);
        // 40,000 rows of two columns count as 23 each, and 200 of one as 19: two such models, of the 2,000,000 allowed.
        assert!(check(&view, &BTreeMap::new()).unwrap().1.is_empty());
        assert_eq!(settings::threads(), 2);
        settings::set(Some(1_000_000), None, None);
        assert_eq!(settings::threads(), 1);
        settings::set(Some(loreproof_kernel::DEFAULT_MAX_WORK), None, None);
        settings::set_threads(None);
    }
}
