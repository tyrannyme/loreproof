//! Witness-free bounds on a view (system spec 13.3): what holds under every completion of the unknowns, and
//! what holds under some completion. Read commands answer from these and never look at the stored witness, so no
//! output can depend on a witness value. No domain is enumerated: what the bounds cost depends on the constants
//! written in the view, never on how wide a domain is.
//!
//! The view is rewritten into two copies of every predicate and evaluated by the kernel once, with no unknowns:
//! - the *certain* copy keeps the original names: it has the facts without unknowns, and in its rules a negated atom
//!   `not q(..)` becomes `not U(q)(..)`;
//! - the *possible* copy `U(p)` has every fact, each unknown replaced by each of its *points*, and in its rules a
//!   negated atom stays over the certain copy.
//!
//! The points of a numeric unknown are the integers written anywhere in the view and the ends of every unknown's
//! feasible range (by domains and `before` facts) that lie in its own range, plus one *gap value* for each gap between
//! consecutive such integers inside the range; an entity-valued unknown's points are its candidates, which are written
//! out. A gap value stands for every value of its gap: it is not written anywhere in the view, so it joins with no
//! constant, no certain row contains it, and the only literal whose truth could differ inside the gap is a guard. So in
//! the possible copy a guard over a variable may also be passed when that variable holds a gap value (a rule variant
//! with `gap(X)` in place of the guard). Mapping every unknown's value to its point or its gap value then maps any
//! completion's derivation to one in the possible copy: `certain(p) ⊆ p ⊆ possible(p)` restricted to written values,
//! under every admissible witness, so a certain row holds in every admissible completion and a written row outside
//! the possible copy holds in none. Only the facts of predicates that some rule or kept constraint reads, or that the
//! caller asks for, are expanded. Completions here include those that violate constraints other than `before`: a row
//! outside `certain` may still hold in every admissible completion, which is what certificates are for. The rewritten
//! statements keep their original positions, so places and statements are reported as written; nothing is rendered
//! as text and parsed again.
//!
//! Choices (kernel 1.3) are read exactly while the view has at most `just::exact()` combinations of their values (spec
//! 13.4): they stay choices in the rewritten view, which is evaluated once per combination (what no choice can
//! affect only once, `just::each`), and every value of a numeric choice's domain counts as written, so that the gap
//! argument below still holds under each combination. `unreachable` statements are kept in the certain copy (negations
//! over the possible copy, unknowns ranging over values no certain fact gives), so a combination they rule out under
//! every completion is skipped and the rest are kept: what holds under every one kept holds under every reachable one.
//! A `Reading` counts, per row, the combinations it is certain and possible under: certain under all of them is shown,
//! possible under some is left out, possible under none is not mentioned. Above that number, choices are expanded as
//! unknowns are, in `points`: the possible copy covers every pair of a witness and a choice assignment, so a certain
//! row holds under every assignment too, and a row left out names the choices it hangs on beside the unknowns; the
//! `unreachable` statements are left out, so this reading is approximate (it may leave out what holds under every
//! reachable combination). The feasible ranges are those some assignment admits (`search::ranges`), which is wider
//! than or equal to what one witness serving every assignment admits, so the bounds stay sound for both readings.
//!
//! Why a gap value is enough, whatever the guards (offsets such as `X + 16 <= Y`, two unknowns compared, two variables
//! summed): in the possible copy a guard is never what keeps a gap value out, since the variant with `gap(X)` in its
//! place passes whenever any of its variables holds one; and when none does, every value is written or a range end
//! and the guard is evaluated exactly. So no guard needs a second point inside a gap. The certain copy never sees a
//! gap value. `gate/tests/soundness.rs` checks this by brute force over random worlds.
use crate::just::{self, settings};
use crate::text::Text;
use loreproof_explain::Node;
use loreproof_kernel::syntax::{Atom, Lit, Located, Op, Pos, Stmt, Term};
use loreproof_kernel::Model;
use loreproof_kernel::{Dom, RLit, Ty, View, T};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Most facts the possible copy may expand to; beyond it, reads that need the bounds are refused. It counts points,
/// which come from the constants written in the view, so it is reached only by facts with several unknowns each.
const MAX_EXPANSION: usize = 2_000_000;
/// Most rows whose derivations `Bounds::distinct` reads for the numbers that facts without unknowns give.
const PINNED_ROWS: usize = 2000;
/// Most variants of one rule in the possible copy; beyond it, its guards over numeric variables are dropped there.
const MAX_VARIANTS: usize = 256;

pub struct Bounds {
    pub view: View,
    /// Prefix of the possible copy's predicate names.
    pre: String,
    /// Possible-copy fact text -> whether a fact without unknowns gives it, and the unknowns of those that do not.
    origins: HashMap<String, (bool, BTreeSet<String>)>,
    /// Possible-copy predicate name -> original name.
    back: Vec<(String, String)>,
    /// The gap values: they stand for a gap between written integers and are never shown as a value.
    gaps: BTreeSet<i64>,
    /// Choices are read exactly: they stay choices here, and each reachable combination is evaluated.
    pub exact: bool,
    /// The view has more than `just::exact()` combinations of choice values, so they are read as unknowns are, and
    /// what holds under every reachable combination may be left out.
    pub approximate: bool,
    /// The unknowns and choices (by name) of the facts of each base predicate of the original view, by its name.
    fact_syms: HashMap<String, BTreeSet<String>>,
    /// The markers: one value per open numeric term (`?u` or `?u + n`) that stands for that term itself, with the term
    /// as written and its feasible range (see `points`).
    markers: Markers,
    /// For each fact of the possible copy expanded from one fact with open terms: what each term took there.
    taken: HashMap<String, Taken>,
    /// The predicates whose possible copy is their certain copy: nothing beneath them has an open term, so the two would
    /// have the same rows (see `fixed`).
    same: BTreeSet<String>,
    /// The predicates this view has rows for: those read, expanded or kept, and everything they depend on. Rows of any
    /// other predicate are not here, so reading one is refused.
    covered: BTreeSet<String>,
}

/// What the bounds say over every combination of choice values that is not ruled out (spec 13.4): per row of the
/// predicates read, how many combinations it is certain and possible under, and a model of the first combination for
/// justifications. Without choices, or above `just::exact()` combinations, there is one model and one "combination".
/// Per row (argument texts), how many combinations it is certain under, and possible under, by predicate.
type Counts = HashMap<String, (BTreeMap<Vec<String>, u64>, BTreeMap<Vec<String>, u64>)>;

pub struct Reading<'b> {
    pub model: Model<'b>,
    pub combinations: u64,
    /// The rows of the predicates read, counted over the combinations; `None` when there is one model and no choice,
    /// whose rows are read from `model` when asked for (no row is held twice).
    rows: Option<Counts>,
    bounds: &'b Bounds,
}

impl Reading<'_> {
    /// Rows of the certain copy of `p` under every combination, and of its possible copy under some, as argument
    /// texts, sorted.
    pub fn rows(&self, p: &str) -> (Vec<Vec<String>>, Vec<Vec<String>>) {
        self.rows_where(p, &|_| true)
    }
    /// `rows`, only those for which `keep` holds: read from the model one at a time, so that what is held is what is
    /// kept.
    pub fn rows_where(&self, p: &str, keep: &dyn Fn(&[String]) -> bool) -> (Vec<Vec<String>>, Vec<Vec<String>>) {
        let Some(rows) = &self.rows else {
            let read = |q: &str| {
                let mut out: Vec<Vec<String>> = vec![];
                model_rows(&self.model, q, &mut |r| {
                    if keep(&r) {
                        out.push(r);
                    }
                });
                out.sort();
                out.dedup();
                out
            };
            return (read(p), read(&self.bounds.upred(p)));
        };
        let Some((c, u)) = rows.get(p) else { return (vec![], vec![]) };
        (
            c.iter().filter(|x| *x.1 == self.combinations && keep(x.0)).map(|x| x.0.clone()).collect(),
            u.keys().filter(|x| keep(x)).cloned().collect(),
        )
    }
    /// Whether this reading has the rows of `p`.
    pub fn covers(&self, p: &str) -> bool {
        match &self.rows {
            Some(rows) => rows.contains_key(p),
            None => self.bounds.covered.contains(p),
        }
    }
    /// Whether a row of `p` is certain under every combination.
    pub fn certain(&self, p: &str, row: &[String]) -> bool {
        let Some(rows) = &self.rows else { return lookup(&self.model, p, row) };
        rows.get(p).and_then(|x| x.0.get(row)).is_some_and(|&n| n == self.combinations)
    }
    /// Whether a row of `p` is possible under some combination.
    pub fn possible(&self, p: &str, row: &[String]) -> bool {
        let Some(rows) = &self.rows else { return lookup(&self.model, &self.bounds.upred(p), row) };
        rows.get(p).is_some_and(|x| x.1.contains_key(row))
    }
    /// Whether whether a row holds differs between combinations: certain under some and not all, or possible under
    /// some and not all.
    pub fn varies(&self, p: &str, row: &[String]) -> bool {
        let Some(rows) = &self.rows else { return false };
        let Some((c, u)) = rows.get(p) else { return false };
        let (c, u) = (c.get(row).copied().unwrap_or(0), u.get(row).copied().unwrap_or(0));
        (c > 0 && c < self.combinations) || (u > 0 && u < self.combinations)
    }
}

/// Every row of a predicate of a model as argument texts, in row order, one at a time.
fn model_rows(m: &Model, pred: &str, f: &mut dyn FnMut(Vec<String>)) {
    let view = m.view();
    let Some(p) = view.pred(pred) else { return };
    let cols = &view.preds()[p].cols;
    for r in 0..m.count(p) {
        if let Some(row) = m.row(p, r) {
            f(row.iter().zip(cols).map(|(v, ty)| view.val(*ty, *v)).collect());
        }
    }
}

/// Whether a row given as argument texts is in a model.
fn lookup(m: &Model, pred: &str, row: &[String]) -> bool {
    let refs: Vec<&str> = row.iter().map(String::as_str).collect();
    loreproof_explain::text::lookup(m, pred, &refs).is_some()
}

/// The predicates of a view that `roots` depend on, `roots` included: through every rule, constraint and `unreachable`
/// statement whose head is among them.
fn closure(view: &View, roots: impl IntoIterator<Item = usize>) -> BTreeSet<usize> {
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut todo: Vec<usize> = roots.into_iter().collect();
    while let Some(p) = todo.pop() {
        if !seen.insert(p) {
            continue;
        }
        for r in view.rules().iter().filter(|r| r.head.pred == p) {
            for l in &r.body {
                if let RLit::Pos(a) | RLit::Neg(a) = l {
                    todo.push(a.pred);
                }
            }
        }
    }
    seen
}

fn ty_name(view: &View, ty: Ty) -> String {
    match ty {
        Ty::Sort(k) => view.sorts()[k].clone(),
        Ty::Int => "int".into(),
        Ty::Time => "time".into(),
    }
}

fn unknowns_of(a: &Atom) -> Vec<String> {
    let mut out: Vec<String> =
        a.args.iter().filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u.clone()) } else { None }).collect();
    out.dedup();
    out
}

/// The offset terms `?u + n` (`n` not 0) over numeric symbols in the facts and constraint bodies of a view.
fn offsets(view: &View) -> BTreeSet<(usize, i64)> {
    let atoms = view.facts().iter().chain(
        view.rules().iter().flat_map(|r| r.body.iter().filter_map(|l| if let RLit::Pos(a) | RLit::Neg(a) = l { Some(a) } else { None })),
    );
    atoms.flat_map(|a| a.args.iter()).filter_map(|t| if let T::Sym(u, n) = t { (*n != 0).then_some((*u, *n)) } else { None }).collect()
}

/// The values each symbol, alone or with an offset, takes in the possible copy, by (symbol, offset).
type Points = HashMap<(usize, i64), Vec<Term>>;

/// What each open term of a fact took in one expansion: (symbol, offset, value).
type Taken = Vec<(String, i64, String)>;

/// The markers of `points`: value -> (the term as written, the low and high ends of its feasible range, its symbol, its
/// offset).
type Markers = BTreeMap<i64, (String, i64, i64, i64, i64)>;

/// The integers written in the view (facts, rules, constraints, closures, domains).
fn written(view: &View) -> BTreeSet<i64> {
    fn atom(a: &Atom, out: &mut BTreeSet<i64>) {
        out.extend(a.args.iter().filter_map(|t| if let Term::Int(n) = t { Some(*n) } else { None }));
    }
    fn lits(body: &[Lit], out: &mut BTreeSet<i64>) {
        for l in body {
            match l {
                Lit::Pos(a) | Lit::Neg(a) => atom(a, out),
                Lit::Guard(x, _, y) => out.extend(x.iter().chain(y).filter_map(|t| if let Term::Int(n) = &t.1 { Some(*n) } else { None })),
            }
        }
    }
    let mut out = BTreeSet::new();
    for l in view.statements() {
        match &l.stmt {
            Stmt::Fact(a) | Stmt::Closed(a) => atom(a, &mut out),
            Stmt::Symbol(_, _, loreproof_kernel::syntax::Dom::Range(lo, hi), _) => out.extend([*lo, *hi]),
            Stmt::Rule(h, body) => {
                atom(h, &mut out);
                lits(body, &mut out);
            }
            Stmt::Constraint(_, _, body) => lits(body, &mut out),
            _ => {}
        }
    }
    out
}

/// The values each unknown takes in the possible copy (see the module comment), and the gap values. With `exact`, a
/// choice takes no points (it stays a choice) and every value of a numeric choice's domain counts as written.
///
/// An offset term `?u + n` is read as a term of its own, ranging over `?u`'s feasible range shifted by `n`, with the
/// points and gap values of that range: its value lies in that range in every completion, and a value of it that is
/// not written joins no constant, exactly as for an unknown. It is read apart from `?u` (a completion maps `?u` and
/// `?u + n` to points independently), which only adds possible rows, so `p ⊆ possible(p)` still holds.
///
/// Each open numeric term also takes one *marker*: a value above every point, which stands for the term itself, so that
/// a row derived from it is one answer however many values the term may take (spec 13.3: the number left out
/// counts distinct answers). A marker is written nowhere and is no gap value: it joins only with the same term, and a
/// guard over it passes only when some value of the term's range satisfies it (`variants`).
fn points(view: &View, exact: bool) -> (Points, BTreeMap<i64, i64>, Markers) {
    let ranges = crate::search::ranges(view);
    let mut pts = written(view);
    for &u in view.choices().iter().filter(|_| exact) {
        if let Dom::Range(..) = view.syms()[u].dom {
            pts.extend(view.syms()[u].dom.values());
        }
    }
    let range = |u: usize| -> Option<(i64, i64)> {
        let Dom::Range(lo, hi) = view.syms()[u].dom else { return None };
        Some(ranges.as_ref().map_or((lo, hi), |r| (r[u].0.max(lo), r[u].1.min(hi))))
    };
    // Every symbol alone, and each offset term over an open numeric one, with its shifted range.
    let open = |u: usize| !(exact && crate::open::is_choice(view, u));
    let terms: Vec<(usize, i64)> =
        (0..view.syms().len()).map(|u| (u, 0)).chain(offsets(view).into_iter().filter(|&(u, _)| open(u))).collect();
    let shifted = |u: usize, n: i64| range(u).filter(|(lo, hi)| lo <= hi).map(|(lo, hi)| (lo.saturating_add(n), hi.saturating_add(n)));
    for &(u, n) in &terms {
        if let Some((lo, hi)) = shifted(u, n) {
            pts.insert(lo);
            pts.insert(hi);
        }
    }
    let list: Vec<i64> = pts.iter().copied().collect();
    // Each gap value with the last value of its gap.
    let gaps: BTreeMap<i64, i64> = list.windows(2).filter(|w| w[1] - w[0] > 1).map(|w| (w[0] + 1, w[1] - 1)).collect();
    let mut out = HashMap::new();
    let mut markers = Markers::new();
    // Each symbol's markers are `base + n` for its offsets `n`, so that two terms over one symbol keep their difference;
    // the bases lie above every point and far enough apart that no two symbols' markers meet.
    let reach = terms.iter().map(|t| t.1.unsigned_abs()).max().unwrap_or(0);
    let width = reach.checked_mul(2).and_then(|w| w.checked_add(4)).and_then(|w| i64::try_from(w).ok());
    let top = list.last().copied().unwrap_or(0);
    let base = |u: usize| -> Option<i64> {
        let first = top.checked_add(i64::try_from(reach).ok()?)?.checked_add(2)?;
        first.checked_add(width?.checked_mul(i64::try_from(u).ok()?)?)
    };
    // Every open term takes all its points here: an unknown, and with kernel 1.3 a choice (`crate::open`).
    for (u, n) in terms {
        let vals = match &view.syms()[u].dom {
            _ if !open(u) => vec![],
            Dom::Set(es) => es.iter().map(|&e| Term::Ent(view.entities()[e as usize].0.clone())).collect(),
            Dom::Range(..) => match shifted(u, n) {
                Some((lo, hi)) => {
                    let mut v: Vec<Term> = pts.range(lo..=hi).chain(gaps.range(lo..=hi).map(|g| g.0)).map(|&v| Term::Int(v)).collect();
                    if let Some(m) = base(u).and_then(|b| b.checked_add(n)) {
                        let term = if n == 0 { view.syms()[u].name.clone() } else { view.term(view.syms()[u].ty, T::Sym(u, n)) };
                        markers.insert(m, (term, lo, hi, u as i64, n));
                        v.push(Term::Int(m));
                    }
                    v
                }
                None => vec![],
            },
        };
        out.insert((u, n), vals);
    }
    (out, gaps, markers)
}

impl Bounds {
    /// Builds the bounds of a view for reading `preds`, rows for which `relevant` holds: with the choices read
    /// exactly when there are at most `just::exact()` combinations of them and the reading needs it.
    pub fn build(
        view: &View,
        keep: &dyn Fn(&str) -> bool,
        expand: &dyn Fn(&str) -> bool,
        preds: &[&str],
        relevant: &dyn Fn(&[String]) -> bool,
    ) -> Result<Bounds, String> {
        let choices = !view.choices().is_empty();
        let many = just::combinations(view) > just::exact();
        let mut b = Self::build_with(view, keep, expand, preds, false)?;
        b.approximate = choices && many;
        if !choices || many {
            return Ok(b);
        }
        // Read with the choices as unknowns first: a row certain there is certain under every combination, and one
        // possible under none holds under none. Only a row left out there whose predicate a choice can reach needs
        // every combination evaluated.
        let r = b.read(preds)?;
        let reached = |p: &str| {
            let Some(k) = view.pred(p) else { return true };
            let deps = just::base_deps(view, k);
            let fact = view
                .facts()
                .iter()
                .any(|f| deps.contains(&f.pred) && f.args.iter().any(|t| matches!(t, T::Sym(u, _) if crate::open::is_choice(view, *u))));
            let choice = |t: &T| matches!(t, T::Sym(u, _) if crate::open::is_choice(view, *u));
            let body = view.rules().iter().filter(|x| x.head.pred == k).flat_map(|x| &x.body).any(|l| match l {
                RLit::Pos(a) | RLit::Neg(a) => a.args.iter().any(choice),
                RLit::Guard(x, _, y, _) => x.iter().chain(y).any(|t| choice(&t.1)),
            });
            fact || body
        };
        let needed = preds.iter().any(|p| {
            let (c, u) = r.rows(p);
            u.iter().any(|x| relevant(x) && !c.contains(x)) && reached(p)
        });
        drop(r);
        if !needed {
            return Ok(b);
        }
        Self::build_with(view, keep, expand, preds, true)
    }

    /// Builds the bounds of a view. Constraints are dropped except those for which `keep` holds, which are kept in
    /// the certain copy and become a derived predicate (named with the prefix) in the possible copy. The facts of a
    /// base predicate are expanded into the possible copy when some rule or kept constraint reads it or `expand` holds.
    ///
    /// Only the predicates read (`preds`), expanded or kept, and those they depend on, are copied (`covered`); and a
    /// predicate with no open term beneath it has one copy that serves as both (`same`), since its possible rows are its
    /// certain rows.
    fn build_with(
        view: &View,
        keep: &dyn Fn(&str) -> bool,
        expand: &dyn Fn(&str) -> bool,
        preds: &[&str],
        exact: bool,
    ) -> Result<Bounds, String> {
        let names: BTreeSet<String> = view.preds().iter().map(|p| p.name.clone()).collect();
        let mut pre = "lpu_".to_string();
        while names.iter().any(|n| n.starts_with(&pre)) {
            pre.insert(3, 'u');
        }
        let (values, gaps, markers) = points(view, exact);
        let unk_values = |n: &str, off: i64| view.sym(n).and_then(|k| values.get(&(k, off)).cloned()).unwrap_or_default();
        // Whether a `?name` takes its points here: every unknown, and a choice unless it is read exactly.
        let open = |n: &str| !exact || view.sym(n).is_none_or(|k| !crate::open::is_choice(view, k));
        let open_sym = |k: usize| open(&view.syms()[k].name);
        // What is copied: the predicates read, expanded or kept (and, read exactly, the `unreachable` statements), and
        // everything they depend on.
        let roots = (0..view.preds().len()).filter(|&k| {
            let p = &view.preds()[k];
            preds.contains(&p.name.as_str()) || expand(&p.name) || (p.constraint && keep(&p.name)) || (p.unreachable && exact)
        });
        let covered_ids = closure(view, roots);
        let covered: BTreeSet<String> = covered_ids.iter().map(|&k| view.preds()[k].name.clone()).collect();
        // The predicates with an open term beneath them: a fact of theirs, or a rule body of theirs, names an open
        // unknown or choice, or reads such a predicate. Every other one has the same rows in both copies: its facts and
        // rules are the same in both, and the values a rule of the possible copy may meet beyond those of the certain
        // copy (gap values and markers) come only from open terms. Kept constraints and `before` keep their two copies.
        let mut opened: BTreeSet<usize> = BTreeSet::new();
        for f in view.facts() {
            if f.args.iter().any(|t| matches!(t, T::Sym(k, _) if open_sym(*k))) {
                opened.insert(f.pred);
            }
        }
        loop {
            let before = opened.len();
            for r in view.rules() {
                if opened.contains(&r.head.pred) {
                    continue;
                }
                let reads_open = r.body.iter().any(|l| match l {
                    RLit::Pos(a) | RLit::Neg(a) => {
                        opened.contains(&a.pred) || a.args.iter().any(|t| matches!(t, T::Sym(k, _) if open_sym(*k)))
                    }
                    RLit::Guard(x, _, y, _) => x.iter().chain(y).any(|t| matches!(t.1, T::Sym(k, _) if open_sym(k))),
                });
                if reads_open {
                    opened.insert(r.head.pred);
                }
            }
            if opened.len() == before {
                break;
            }
        }
        let same: BTreeSet<String> = view
            .preds()
            .iter()
            .enumerate()
            .filter(|(k, p)| !opened.contains(k) && !(p.constraint && keep(&p.name)) && p.name != "before")
            .map(|(_, p)| p.name.clone())
            .collect();
        let covers = |p: &str| covered.contains(p);
        // The possible copy's name of a predicate: its own when the two copies are one.
        let u = |p: &str| if same.contains(p) { p.to_string() } else { format!("{pre}{p}") };
        // Predicates read by a rule, a kept constraint, or (read exactly) an `unreachable` statement.
        let mut read: BTreeSet<&str> = BTreeSet::new();
        for l in view.statements() {
            let body = match &l.stmt {
                Stmt::Rule(_, b) => b,
                Stmt::Constraint(n, _, b) if keep(n) => b,
                Stmt::Unreachable(_, _, b) if exact => b,
                _ => continue,
            };
            read.extend(body.iter().filter_map(|x| if let Lit::Pos(a) | Lit::Neg(a) = x { Some(a.pred.as_str()) } else { None }));
        }
        let rv_pred = |ty: &str| format!("{pre}rv{ty}");
        let mr_pred = |ty: &str| format!("{pre}mr{ty}");
        let mut kept_stmts: Vec<Located> = vec![];
        let mut extra: Vec<Stmt> = vec![];
        let mut origins: HashMap<String, (bool, BTreeSet<String>)> = HashMap::new();
        let mut back: Vec<(String, String)> = vec![(u("before"), "before".into())];
        extra.push(Stmt::Pred(u("before"), vec!["time".into(), "time".into(), "int".into()], false));
        // The ranged values, for guards (`variants`): each gap value with the ends of its gap, and each marker with
        // its term's range and symbol (a gap value's symbol is -1).
        let mut ranged: BTreeMap<i64, (i64, i64, i64)> = markers.iter().map(|(&m, (_, lo, hi, u, _))| (m, (*lo, *hi, *u))).collect();
        ranged.extend(gaps.iter().map(|(&g, &end)| (g, (g, end, -1))));
        let gaps: BTreeSet<i64> = gaps.into_keys().collect();
        for ty in ["int", "time"] {
            extra.push(Stmt::Pred(rv_pred(ty), vec![ty.into()], false));
            extra.push(Stmt::Pred(mr_pred(ty), vec![ty.into(), ty.into(), ty.into(), "int".into()], false));
            for (&v, (lo, hi, sym)) in &ranged {
                extra.push(Stmt::Fact(Atom { pred: rv_pred(ty), args: vec![Term::Int(v)] }));
                let args = vec![Term::Int(v), Term::Int(*lo), Term::Int(*hi), Term::Int(*sym)];
                extra.push(Stmt::Fact(Atom { pred: mr_pred(ty), args }));
            }
        }
        let vpreds = Preds { rv: &rv_pred, mr: &mr_pred, ranged: !ranged.is_empty() };
        let mut expanded = 0usize;
        let mut taken: HashMap<String, Option<Taken>> = HashMap::new();
        let mut doms: BTreeMap<(String, i64), String> = BTreeMap::new();
        let rename = |a: &Atom, to_u: bool| Atom { pred: if to_u { u(&a.pred) } else { a.pred.clone() }, args: a.args.clone() };
        for (si, l) in view.statements().iter().enumerate() {
            let st = &l.stmt;
            // The numeric variables of a rule or constraint, from its resolved form.
            let numeric: BTreeMap<String, &str> = view
                .rules()
                .iter()
                .find(|r| r.stmt == Some(si))
                .map(|r| {
                    r.vars
                        .iter()
                        .filter_map(|(n, t)| match t {
                            Ty::Int => Some((n.clone(), "int")),
                            Ty::Time => Some((n.clone(), "time")),
                            Ty::Sort(_) => None,
                        })
                        .collect()
                })
                .unwrap_or_default();
            let kept = match st {
                Stmt::Sort(_) | Stmt::Entity(..) | Stmt::Same(..) => Some(st.clone()),
                Stmt::Pred(p, cols, _) => {
                    if covers(p) && !same.contains(p) {
                        extra.push(Stmt::Pred(u(p), cols.clone(), false));
                        back.push((u(p), p.clone()));
                    }
                    Some(st.clone())
                }
                Stmt::Closed(a) => {
                    if covers(&a.pred) && !same.contains(&a.pred) {
                        extra.push(Stmt::Closed(rename(a, true)));
                    }
                    covers(&a.pred).then(|| st.clone())
                }
                Stmt::Symbol(n, ..) => (!open(n)).then(|| st.clone()),
                Stmt::Fact(a) if !covers(&a.pred) => None,
                Stmt::Fact(a) => {
                    let unks: Vec<String> = unknowns_of(a).into_iter().filter(|n| open(n)).collect();
                    if unks.is_empty() {
                        if !same.contains(&a.pred) {
                            let t = rename(a, true);
                            origins.entry(t.text()).or_default().0 = true;
                            extra.push(Stmt::Fact(t));
                        }
                        Some(st.clone())
                    } else {
                        if !read.contains(a.pred.as_str()) && !expand(&a.pred) {
                            continue;
                        }
                        let mut rows: Vec<Vec<Term>> = vec![vec![]];
                        for t in &a.args {
                            let opts: Vec<Term> = match t {
                                Term::Sym(n) if open(n) => unk_values(n, 0),
                                Term::Off(n, off) if open(n) => unk_values(n, *off),
                                other => vec![other.clone()],
                            };
                            expanded = expanded.saturating_add(rows.len().saturating_mul(opts.len()));
                            if expanded > MAX_EXPANSION {
                                return Err(format!(
                                    "the unknowns of {a} would expand the bounds beyond {MAX_EXPANSION} facts: too many written values to bound what holds in every completion"
                                , a = a.text()));
                            }
                            rows = rows.iter().flat_map(|r| opts.iter().map(move |o| [r.clone(), vec![o.clone()]].concat())).collect();
                        }
                        for r in rows {
                            // What each open term of the fact takes in this expansion; a text given by two facts
                            // takes nothing in particular.
                            let took: Taken = a
                                .args
                                .iter()
                                .zip(&r)
                                .filter_map(|(t, v)| match t {
                                    Term::Sym(n) if open(n) => Some((n.clone(), 0, v.text())),
                                    Term::Off(n, off) if open(n) => Some((n.clone(), *off, v.text())),
                                    _ => None,
                                })
                                .collect();
                            let t = Atom { pred: u(&a.pred), args: r };
                            let text = t.text();
                            match taken.get(&text) {
                                Some(Some(prev)) if *prev != took => _ = taken.insert(text.clone(), None),
                                Some(_) => {}
                                None => _ = taken.insert(text.clone(), Some(took)),
                            }
                            origins.entry(text).or_default().1.extend(unks.iter().cloned());
                            extra.push(Stmt::Fact(t));
                        }
                        None
                    }
                }
                Stmt::Rule(h, _) if !covers(&h.pred) => None,
                Stmt::Rule(h, body) => {
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    if !same.contains(&h.pred) {
                        let p: Vec<Lit> =
                            body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                        for b in variants(&p, &numeric, &vpreds) {
                            extra.push(Stmt::Rule(rename(h, true), b));
                        }
                    }
                    Some(Stmt::Rule(h.clone(), c))
                }
                Stmt::Constraint(name, vars, body) | Stmt::Unreachable(name, vars, body)
                    if (matches!(st, Stmt::Constraint(..)) && keep(name)) || (matches!(st, Stmt::Unreachable(..)) && exact) =>
                {
                    let unreachable = matches!(st, Stmt::Unreachable(..));
                    // An unknown in a constraint body becomes a variable ranging over a domain predicate that has
                    // no certain facts and every point of the unknown as possible facts; an offset term `?u + n`
                    // another, over the points of its shifted range.
                    let mut body = body.clone();
                    let mut map: BTreeMap<(String, i64), String> = BTreeMap::new();
                    let fresh = |k: usize| format!("LpU{k}x");
                    let sub = |t: &Term, map: &mut BTreeMap<(String, i64), String>| match t {
                        Term::Sym(n) | Term::Off(n, _) if open(n) => {
                            let off = if let Term::Off(_, o) = t { *o } else { 0 };
                            let k = map.len();
                            Term::Var(map.entry((n.clone(), off)).or_insert_with(|| fresh(k)).clone())
                        }
                        other => other.clone(),
                    };
                    for l in body.iter_mut() {
                        match l {
                            Lit::Pos(a) | Lit::Neg(a) => a.args = a.args.iter().map(|t| sub(t, &mut map)).collect(),
                            Lit::Guard(x, _, y) => {
                                for s in x.iter_mut().chain(y.iter_mut()) {
                                    s.1 = sub(&s.1, &mut map);
                                }
                            }
                        }
                    }
                    let mut numeric = numeric.clone();
                    for ((n, off), v) in &map {
                        let k = view.sym(n).ok_or(format!("{n} is not an unknown of this view"))?;
                        let d = doms.len();
                        let dp = doms.entry((n.clone(), *off)).or_insert_with(|| format!("{pre}dom{d}")).clone();
                        let t = ty_name(view, view.syms()[k].ty);
                        if t == "int" || t == "time" {
                            numeric.insert(v.clone(), if t == "int" { "int" } else { "time" });
                        }
                        if !extra.iter().any(|x| matches!(x, Stmt::Pred(p, ..) if *p == dp)) {
                            extra.push(Stmt::Pred(dp.clone(), vec![t.clone()], false));
                            extra.push(Stmt::Pred(u(&dp), vec![t], false));
                            for val in values.get(&(k, *off)).into_iter().flatten() {
                                let f = Atom { pred: u(&dp), args: vec![val.clone()] };
                                origins.entry(f.text()).or_default().1.insert(n.clone());
                                extra.push(Stmt::Fact(f));
                            }
                        }
                        body.push(Lit::Pos(Atom { pred: dp, args: vec![Term::Var(v.clone())] }));
                    }
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    // An `unreachable` statement is kept in the certain copy only: what it rules out under every
                    // completion.
                    if unreachable {
                        kept_stmts.push(Located { stmt: Stmt::Unreachable(name.clone(), vars.clone(), c), at: l.at.clone() });
                        continue;
                    }
                    let p: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                    // The possible copy of a kept constraint is a derived predicate over its head variables.
                    let rule = view.rules().iter().find(|r| r.stmt == Some(si)).ok_or("a kept constraint is not resolved")?;
                    let cols: Vec<String> = rule.vars.iter().take(vars.len()).map(|(_, t)| ty_name(view, *t)).collect();
                    extra.push(Stmt::Pred(u(name), cols, false));
                    let head = Atom { pred: u(name), args: vars.iter().map(|v| Term::Var(v.clone())).collect() };
                    for b in variants(&p, &numeric, &vpreds) {
                        extra.push(Stmt::Rule(head.clone(), b));
                    }
                    Some(Stmt::Constraint(name.clone(), vars.clone(), c))
                }
                Stmt::Constraint(..) | Stmt::Unreachable(..) => None,
            };
            if let Some(stmt) = kept {
                kept_stmts.push(Located { stmt, at: l.at.clone() });
            }
        }
        let file: std::sync::Arc<str> = format!("{pre}copy").into();
        kept_stmts.extend(extra.into_iter().enumerate().map(|(i, stmt)| Located { stmt, at: Pos { file: file.clone(), line: i + 1 } }));
        let mut fact_syms: HashMap<String, BTreeSet<String>> = HashMap::new();
        for f in view.facts() {
            for t in &f.args {
                if let T::Sym(k, _) = t {
                    fact_syms.entry(view.preds()[f.pred].name.clone()).or_default().insert(view.syms()[*k].name.clone());
                }
            }
        }
        let view = View::new(kept_stmts).map_err(|e| format!("{} error while bounding the view: {}", e.code, e.msg))?;
        let taken = taken.into_iter().filter_map(|(k, v)| Some((k, v?))).collect();
        Ok(Bounds { view, pre, origins, back, gaps, exact, approximate: false, fact_syms, markers, taken, same, covered })
    }

    /// Reads the predicates `preds` (and their possible copies) over every combination of choice values that the
    /// certain copy of the `unreachable` statements does not rule out (one model without choices, or when not exact).
    /// No unknowns, so no witness.
    pub fn read(&self, preds: &[&str]) -> Result<Reading<'_>, String> {
        let err = |e: loreproof_kernel::Error| match e.code {
            "resource" => "too expensive to evaluate: the work budget ran out".to_string(),
            c => format!("{c} error: {}", e.msg),
        };
        if let Some(p) = preds.iter().find(|p| self.view.pred(p).is_some() && !self.covered.contains(**p)) {
            return Err(format!("{p} is not read by these bounds"));
        }
        // Without choices there is one model: it is kept, and rows are read from it when asked for.
        if self.view.choices().is_empty() {
            just::CHECKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let model = loreproof_kernel::check(&self.view, None, None, settings::max_work())
                .inspect_err(just::spent)
                .map(|c| c.model)
                .map_err(err)?;
            return Ok(Reading { model, combinations: 1, rows: None, bounds: self });
        }
        let mut rows: Counts = HashMap::new();
        let (mut first, mut combinations) = (None, 0u64);
        just::each(&self.view, &BTreeMap::new(), &mut |a, m, reachable| {
            let m = &m;
            if !reachable {
                return Ok(());
            }
            combinations += 1;
            first.get_or_insert_with(|| a.clone());
            for p in preds {
                let e = rows.entry(p.to_string()).or_default();
                for r in loreproof_explain::text::facts(m, p) {
                    *e.0.entry(r).or_insert(0) += 1;
                }
                for r in loreproof_explain::text::facts(m, &self.upred(p)) {
                    *e.1.entry(r).or_insert(0) += 1;
                }
            }
            Ok(())
        })
        .map_err(err)?;
        let Some(first) = first else { return Err("no choice combination is reachable".into()) };
        let choices: String = first.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
        let ch = (!first.is_empty()).then_some(("choices", choices.as_bytes()));
        let model =
            loreproof_kernel::check(&self.view, None, ch, settings::max_work()).inspect_err(just::spent).map(|c| c.model).map_err(err)?;
        Ok(Reading { model, combinations, rows: Some(rows), bounds: self })
    }

    /// The possible copy's name of a predicate or kept constraint.
    pub fn upred(&self, p: &str) -> String {
        if self.same.contains(p) {
            return p.to_string();
        }
        format!("{}{p}", self.pre)
    }

    /// Text with possible-copy names replaced by the original ones.
    pub fn plain(&self, s: &str) -> String {
        if !s.contains(&self.pre) {
            return s.to_string();
        }
        let mut out = s.to_string();
        let mut back = self.back.clone();
        back.sort_by_key(|b| std::cmp::Reverse(b.0.len()));
        for (u, o) in &back {
            out = out.replace(&format!("{u}("), &format!("{o}("));
        }
        out
    }

    /// The unknowns and choices a possible row hangs on: those of the possible facts in its derivation (in the
    /// reading's model) that no fact without them gives, followed through negated atoms whose truth may vary; and, when
    /// whether it holds differs between combinations of choice values, the choices its predicate depends on. When
    /// neither names anything, the open terms of the facts its predicate depends on. Witness-free and deterministic.
    pub fn hangs(&self, r: &Reading, p: &str, args: &[String]) -> BTreeSet<String> {
        let m = &r.model;
        let view = m.view();
        let mut out = BTreeSet::new();
        let mut seen: BTreeSet<(usize, u32)> = BTreeSet::new();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let mut todo: Vec<(usize, u32)> = loreproof_explain::text::lookup(m, &self.upred(p), &refs).into_iter().collect();
        while let Some((pi, row)) = todo.pop() {
            if !seen.insert((pi, row)) || seen.len() > 400 {
                continue;
            }
            let tree = just::tree(m, pi, row);
            for n in &tree.nodes {
                match n {
                    Node::Fact { sources, .. } => {
                        for src in sources {
                            if let Some((false, us)) = self.origins.get(&view.atom(src)) {
                                out.extend(us.iter().cloned());
                            }
                            // Read exactly, a choice stays a term of the facts that hold it.
                            out.extend(src.args.iter().filter_map(|t| {
                                if let T::Sym(k, _) = t {
                                    Some(view.syms()[*k].name.clone())
                                } else {
                                    None
                                }
                            }));
                        }
                    }
                    Node::Absent { pattern, .. } if !view.preds()[pattern.pred].name.starts_with(&self.pre) => {
                        let name = &view.preds()[pattern.pred].name;
                        let want: Vec<String> = pattern
                            .args
                            .iter()
                            .zip(&view.preds()[pattern.pred].cols)
                            .map(|(t, ty)| if let T::Const(c) = t { view.val(*ty, *c) } else { "_".into() })
                            .collect();
                        let up = self.upred(name);
                        let Some(upi) = view.pred(&up) else { continue };
                        // The first eight rows that match, read one at a time.
                        let cols = &view.preds()[upi].cols;
                        let mut found = 0;
                        for k in 0..m.count(upi) {
                            let Some(row) = m.row(upi, k) else { continue };
                            let row: Vec<String> = row.iter().zip(cols).map(|(v, ty)| view.val(*ty, *v)).collect();
                            if matches(&row, &want) {
                                todo.push((upi, k));
                                found += 1;
                                if found == 8 {
                                    break;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        // The open terms of the facts the predicate depends on: its choices when combinations differ, all of them
        // when nothing else was found.
        let varies = r.varies(p, args);
        if varies || out.is_empty() {
            let deps = view.pred(p).map(|pi| just::base_deps(view, pi)).unwrap_or_default();
            let orig =
                |q: usize| self.back.iter().find(|b| b.0 == view.preds()[q].name).map_or(view.preds()[q].name.clone(), |b| b.1.clone());
            let choice = |n: &str| view.sym(n).is_some_and(|k| crate::open::is_choice(view, k));
            for q in deps {
                for n in self.fact_syms.get(&orig(q)).into_iter().flatten() {
                    // Read exactly, the choices are symbols of this view; otherwise all open terms count.
                    if !varies || choice(n) || !self.exact {
                        out.insert(n.clone());
                    }
                }
            }
        }
        out
    }

    /// The certain rows' values of a predicate's column, as integers (the years at which a state is evaluated); the
    /// possible rows' when there are no certain ones, without gap values.
    pub fn column_values(&self, r: &Reading, p: &str, col: usize) -> BTreeSet<i64> {
        let (c, u) = r.rows(p);
        let src = if c.is_empty() { u } else { c };
        src.iter().filter_map(|r| r.get(col)?.parse().ok()).filter(|v| !self.gaps.contains(v) && !self.markers.contains_key(v)).collect()
    }

    /// The term a marker stands for, as written (`?e+12`), its range and its symbol.
    pub fn marker(&self, v: &str) -> Option<&(String, i64, i64, i64, i64)> {
        v.parse::<i64>().ok().and_then(|v| self.markers.get(&v))
    }

    /// A possible row as an answer of the original view: a marker is read as the term it stands for, any other value as
    /// the constant it is; `None` when the row holds a gap value (a value of some term that it does not name).
    pub fn answer(&self, view: &View, pred: usize, row: &[String]) -> Option<loreproof_kernel::RAtom> {
        let cols = &view.preds()[pred].cols;
        let args = row
            .iter()
            .zip(cols)
            .map(|(v, ty)| {
                if let Some((_, _, _, u, n)) = self.marker(v) {
                    return Some(T::Sym(*u as usize, *n));
                }
                match ty {
                    Ty::Sort(_) => view.ent(v).map(|e| T::Const(e as i64)),
                    _ => v.parse::<i64>().ok().filter(|x| !self.gaps.contains(x)).map(T::Const),
                }
            })
            .collect::<Option<Vec<T>>>()?;
        Some(loreproof_kernel::RAtom { pred, args })
    }

    /// The distinct answers among rows of the possible copy that hold in some completion (spec 13.3: the number
    /// left out counts distinct bindings): a row with a marker is one answer, its term's; a row that only gives one
    /// of a marker row's terms a value in its range is that same answer; the other rows count once each, every gap
    /// value read as "a value not written". Returns one representative row per answer, in order.
    pub fn distinct<'r>(&self, r: &Reading, pred: &str, rows: &[&'r Vec<String>]) -> Vec<&'r Vec<String>> {
        let marked: Vec<&Vec<String>> = rows.iter().copied().filter(|r| r.iter().any(|v| self.marker(v).is_some())).collect();
        let within = |m: &str, v: &str| match (self.marker(m), v.parse::<i64>()) {
            (Some((_, lo, hi, _, _)), Ok(x)) => *lo <= x && x <= *hi,
            _ => false,
        };
        let subsumed = |r: &Vec<String>| marked.iter().any(|m| m.iter().zip(r).all(|(a, b)| a == b || within(a, b)));
        let reading = r;
        // No row is dropped here as holding in no completion: one derivation that gives an unknown two values says
        // nothing of another derivation of the same row, so whether it holds is decided by the caller (`every.rs`).
        let mut out: Vec<&Vec<String>> = marked.clone();
        let mut keys: BTreeSet<Vec<String>> = BTreeSet::new();
        for r in rows.iter().copied().filter(|x| !x.iter().any(|v| self.marker(v).is_some())) {
            if subsumed(r) {
                continue;
            }
            // A number that no fact without unknowns in its derivation gives is a value of unknown terms: one binding
            // however many values they may take.
            let pinned = if keys.len() < PINNED_ROWS { self.derivation(reading, pred, r) } else { r.iter().cloned().collect() };
            let key: Vec<String> = r
                .iter()
                .map(|v| match v.parse::<i64>() {
                    Ok(x) if self.gaps.contains(&x) || !pinned.contains(v) => "~".into(),
                    _ => v.clone(),
                })
                .collect();
            if keys.insert(key) {
                out.push(r);
            }
        }
        out
    }

    /// The values the derivation of a possible row (in the reading's model) gives the unknowns, by name: a gap value is a
    /// value of its gap, so each is a real value (a marker is no value and is left out). `None` when the row is not in
    /// the possible copy.
    pub fn taken_values(&self, r: &Reading, pred: &str, row: &[String]) -> Option<BTreeMap<String, String>> {
        let m = &r.model;
        let refs: Vec<&str> = row.iter().map(String::as_str).collect();
        let (pi, k) = loreproof_explain::text::lookup(m, &self.upred(pred), &refs)?;
        let mut out = BTreeMap::new();
        for n in &just::tree(m, pi, k).nodes {
            let Node::Fact { sources, .. } = n else { continue };
            for src in sources {
                for (u, off, v) in self.taken.get(&m.view().atom(src)).into_iter().flatten() {
                    let value = match v.parse::<i64>() {
                        Ok(x) if self.markers.contains_key(&x) => continue,
                        Ok(x) => x.checked_sub(*off).map(|x| x.to_string()),
                        Err(_) => Some(v.clone()),
                    };
                    if let Some(value) = value {
                        out.entry(u.clone()).or_insert(value);
                    }
                }
            }
        }
        Some(out)
    }

    /// The numbers that facts without unknowns give in the derivation of a possible row (in the reading's model).
    fn derivation(&self, r: &Reading, pred: &str, row: &[String]) -> BTreeSet<String> {
        let m = &r.model;
        let refs: Vec<&str> = row.iter().map(String::as_str).collect();
        let Some((pi, k)) = loreproof_explain::text::lookup(m, &self.upred(pred), &refs) else {
            return row.iter().cloned().collect();
        };
        let mut out = BTreeSet::new();
        for n in &just::tree(m, pi, k).nodes {
            let Node::Fact { sources, .. } = n else { continue };
            for src in sources {
                let text = m.view().atom(src);
                if self.origins.get(&text).is_none_or(|o| o.0) {
                    out.extend(text.split_once('(').map_or("", |x| x.1).trim_end_matches(')').split(',').map(str::to_string));
                }
            }
        }
        out
    }
}

/// The predicates the possible copy's variants use, by numeric type: the ranged values (gap values and markers), and
/// each with its range and symbol.
struct Preds<'a> {
    rv: &'a dyn Fn(&str) -> String,
    mr: &'a dyn Fn(&str) -> String,
    ranged: bool,
}

/// The variants of a possible-copy body. For each guard over numeric variables and each set of them that hold ranged
/// values (gap values and markers, see `points`), the others holding plain values: with none, the guard itself; with
/// some, the guard over the ends of their ranges that make it easiest to satisfy (`relaxed`), so that it passes when
/// some values in those ranges satisfy it. A gap value's range is its gap, so every completion's values pass where
/// they should; a marker's is its term's. Two markers of one symbol keep their offsets' difference, so a guard over
/// just those two whose coefficients cancel is evaluated exactly. Beyond `MAX_VARIANTS`, those guards are dropped.
fn variants(body: &[Lit], numeric: &BTreeMap<String, &str>, p: &Preds) -> Vec<Vec<Lit>> {
    let mut out: Vec<Vec<Lit>> = vec![vec![]];
    let gvars = |l: &Lit| -> Vec<(String, &str)> {
        let Lit::Guard(x, _, y) = l else { return vec![] };
        let mut v: Vec<(String, &str)> = x
            .iter()
            .chain(y)
            .filter_map(|t| if let Term::Var(n) = &t.1 { numeric.get(n).map(|ty| (n.clone(), *ty)) } else { None })
            .collect();
        v.sort();
        v.dedup();
        v
    };
    let options = |k: usize| if p.ranged { (1usize << k.min(8)) + if k >= 2 { k * (k - 1) } else { 0 } } else { 1 };
    let total: usize = body.iter().map(|l| options(gvars(l).len())).fold(1usize, |a, b| a.saturating_mul(b));
    for (gi, l) in body.iter().enumerate() {
        let vs = gvars(l);
        if vs.is_empty() || !p.ranged {
            out.iter_mut().for_each(|b| b.push(l.clone()));
            continue;
        }
        if total > MAX_VARIANTS {
            continue;
        }
        let Lit::Guard(x, op, y) = l else { continue };
        let plain = |set: &BTreeSet<&str>| -> Vec<Lit> {
            vs.iter()
                .filter(|(v, _)| !set.contains(v.as_str()))
                .map(|(v, ty)| Lit::Neg(Atom { pred: (p.rv)(ty), args: vec![Term::Var(v.clone())] }))
                .collect()
        };
        let ranged = |v: &str, ty: &str, sym: String| {
            Lit::Pos(Atom { pred: (p.mr)(ty), args: vec![Term::Var(v.into()), Term::Var(lo(v)), Term::Var(hi(v)), Term::Var(sym)] })
        };
        let mut alts: Vec<Vec<Lit>> = vec![[vec![l.clone()], plain(&BTreeSet::new())].concat()];
        for mask in 1usize..(1 << vs.len()) {
            let set: Vec<&(String, &str)> = (0..vs.len()).filter(|i| mask & (1 << i) != 0).map(|i| &vs[i]).collect();
            let names: BTreeSet<&str> = set.iter().map(|x| x.0.as_str()).collect();
            let mut alt: Vec<Lit> = set.iter().map(|(v, ty)| ranged(v, ty, sym(v))).collect();
            if let [(a, _), (b, _)] = set.as_slice() {
                // Two ranged values of one symbol are taken below; here, of two symbols (or two gap values).
                alt.push(Lit::Guard(vec![(1, Term::Var(sym(a)))], Op::Ne, vec![(1, Term::Var(sym(b)))]));
            }
            alt.extend(relaxed(x, *op, y, &names));
            alt.extend(plain(&names));
            alts.push(alt);
            if let [(a, ta), (b, tb)] = set.as_slice() {
                // One symbol: two gap values that are one, read over the gap; two markers, exactly when the coefficients
                // cancel (their difference is that of their offsets), else over the term's range.
                let one = format!("LpuSym{gi}");
                let both = vec![ranged(a, ta, one.clone()), ranged(b, tb, one.clone())];
                let gap = Lit::Guard(vec![(1, Term::Var(one.clone()))], Op::Lt, vec![(1, Term::Int(0))]);
                alts.push([both.clone(), vec![gap], relaxed(x, *op, y, &names), plain(&names)].concat());
                let marker = Lit::Guard(vec![(1, Term::Var(one))], Op::Ge, vec![(1, Term::Int(0))]);
                let cancel = coefficient(x, y, a) + coefficient(x, y, b) == 0;
                let guard = if cancel { vec![l.clone()] } else { relaxed(x, *op, y, &names) };
                alts.push([both, vec![marker], guard, plain(&names)].concat());
            }
        }
        out = out.iter().flat_map(|b| alts.iter().map(move |a| [b.clone(), a.clone()].concat())).collect();
    }
    out
}

/// A variable's coefficient in `x - y`.
fn coefficient(x: &[(i64, Term)], y: &[(i64, Term)], v: &str) -> i64 {
    let of = |s: &[(i64, Term)]| s.iter().filter(|(_, t)| matches!(t, Term::Var(n) if n == v)).map(|(k, _)| *k).sum::<i64>();
    of(x) - of(y)
}

/// The variable for the symbol of a ranged variable's value.
fn sym(v: &str) -> String {
    format!("LpuSym_{v}")
}

/// The variable for the low end of a marker variable's range.
fn lo(v: &str) -> String {
    format!("LpuLo_{v}")
}

/// The variable for the high end of a marker variable's range.
fn hi(v: &str) -> String {
    format!("LpuHi_{v}")
}

/// A guard `x op y` relaxed over the ranges of the variables in `set`: it holds when some values in those ranges
/// satisfy the guard. With `E = x - y`, `<` and `<=` need the least value of `E`, `>` and `>=` the greatest, `=`
/// both, and `!=` nothing.
fn relaxed(x: &[(i64, Term)], op: Op, y: &[(i64, Term)], set: &BTreeSet<&str>) -> Vec<Lit> {
    // An addend's coefficient in `E` is its sign on the left and the opposite on the right; the least `E` takes each
    // variable's low end where the coefficient is positive and its high end where it is negative.
    let side = |s: &[(i64, Term)], left: bool, least: bool| -> Vec<(i64, Term)> {
        s.iter()
            .map(|(sign, t)| match t {
                Term::Var(v) if set.contains(v.as_str()) => {
                    let positive = (*sign > 0) == left;
                    (*sign, Term::Var(if positive == least { lo(v) } else { hi(v) }))
                }
                other => (*sign, other.clone()),
            })
            .collect()
    };
    let g = |least: bool, op: Op| Lit::Guard(side(x, true, least), op, side(y, false, least));
    match op {
        Op::Lt | Op::Le => vec![g(true, op)],
        Op::Gt | Op::Ge => vec![g(false, op)],
        Op::Eq => vec![g(true, Op::Le), g(false, Op::Ge)],
        Op::Ne => vec![],
    }
}

/// Whether a row matches a pattern of argument texts, `_` matching anything.
pub fn matches(row: &[String], want: &[String]) -> bool {
    row.len() == want.len() && row.iter().zip(want).all(|(r, w)| w == "_" || r == w)
}

/// "the nearest years at which P is evaluated": the closest values below and above `t`.
pub fn nearest(years: &BTreeSet<i64>, t: i64) -> Vec<i64> {
    let below = years.range(..t).next_back().copied();
    let above = years.range(t + 1..).next().copied();
    below.into_iter().chain(above).collect()
}
