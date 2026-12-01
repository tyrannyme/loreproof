//! Witness-free bounds on a view (system spec 5, item 3): what holds under every completion of the unknowns, and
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
//! Choices (kernel 1.3) are expanded exactly as unknowns are, in `points`, the one place that decides what values an
//! open term takes here: the possible copy covers every pair of a witness and a choice assignment, so a certain row
//! holds under every assignment too, and a row left out names the choices it hangs on beside the unknowns. The
//! feasible ranges are those some assignment admits (`search::ranges`), which is wider than or equal to what one
//! witness serving every assignment admits, so the bounds stay sound for both readings.
//!
//! Why a gap value is enough, whatever the guards (offsets such as `X + 16 <= Y`, two unknowns compared, two variables
//! summed): in the possible copy a guard is never what keeps a gap value out, since the variant with `gap(X)` in its
//! place passes whenever any of its variables holds one; and when none does, every value is written or a range end
//! and the guard is evaluated exactly. So no guard needs a second point inside a gap. The certain copy never sees a
//! gap value. `gate/tests/soundness.rs` checks this by brute force over random worlds.
use crate::just::settings;
use loreproof_kernel::check::{Dom, Ty, View, T};
use loreproof_kernel::syntax::{Atom, Lit, Located, Pos, Stmt, Term};
use loreproof_kernel::{Justifier, Model, Node};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Most facts the possible copy may expand to; beyond it, reads that need the bounds are refused. It counts points,
/// which come from the constants written in the view, so it is reached only by facts with several unknowns each.
const MAX_EXPANSION: usize = 2_000_000;
/// Most variants of one rule in the possible copy; beyond it, its guards over numeric variables are dropped there.
const MAX_VARIANTS: usize = 64;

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
}

fn ty_name(view: &View, ty: Ty) -> String {
    match ty {
        Ty::Sort(k) => view.sorts[k].clone(),
        Ty::Int => "int".into(),
        Ty::Time => "time".into(),
    }
}

fn unknowns_of(a: &Atom) -> Vec<String> {
    let mut out: Vec<String> = a.args.iter().filter_map(|t| if let Term::Sym(u) = t { Some(u.clone()) } else { None }).collect();
    out.dedup();
    out
}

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
    for l in &view.stmts {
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

/// The values each unknown takes in the possible copy (see the module comment), and the gap values.
fn points(view: &View) -> (Vec<Vec<Term>>, BTreeSet<i64>) {
    let ranges = crate::search::ranges(view);
    let mut pts = written(view);
    let range = |u: usize| -> Option<(i64, i64)> {
        let Dom::Range(lo, hi) = view.syms[u].dom else { return None };
        Some(ranges.as_ref().map_or((lo, hi), |r| (r[u].0.max(lo), r[u].1.min(hi))))
    };
    for u in 0..view.syms.len() {
        if let Some((lo, hi)) = range(u).filter(|(lo, hi)| lo <= hi) {
            pts.insert(lo);
            pts.insert(hi);
        }
    }
    let list: Vec<i64> = pts.iter().copied().collect();
    let gaps: BTreeSet<i64> = list.windows(2).filter(|w| w[1] - w[0] > 1).map(|w| w[0] + 1).collect();
    let mut out = vec![];
    // Every open term takes all its points here: an unknown, and with kernel 1.3 a choice (`crate::open`).
    for (u, k) in view.syms.iter().enumerate() {
        out.push(match &k.dom {
            Dom::Set(es) => es.iter().map(|&e| Term::Ent(view.ents[e as usize].0.clone())).collect(),
            Dom::Range(..) => match range(u).filter(|(lo, hi)| lo <= hi) {
                Some((lo, hi)) => pts.range(lo..=hi).chain(gaps.range(lo..=hi)).map(|&v| Term::Int(v)).collect(),
                None => vec![],
            },
        });
    }
    (out, gaps)
}

impl Bounds {
    /// Builds the bounds of a view. Constraints are dropped except those for which `keep` holds, which are kept in
    /// the certain copy and become a derived predicate (named with the prefix) in the possible copy. The facts of a
    /// base predicate are expanded into the possible copy when some rule or kept constraint reads it or `expand` holds.
    pub fn build(view: &View, keep: &dyn Fn(&str) -> bool, expand: &dyn Fn(&str) -> bool) -> Result<Bounds, String> {
        let names: BTreeSet<String> = view.preds.iter().map(|p| p.name.clone()).collect();
        let mut pre = "lpu_".to_string();
        while names.iter().any(|n| n.starts_with(&pre)) {
            pre.insert(3, 'u');
        }
        let u = |p: &str| format!("{pre}{p}");
        let (values, gaps) = points(view);
        let unk_values = |n: &str| view.sym(n).map(|k| values[k].clone()).unwrap_or_default();
        // Predicates read by a rule or a kept constraint.
        let mut read: BTreeSet<&str> = BTreeSet::new();
        for l in &view.stmts {
            let body = match &l.stmt {
                Stmt::Rule(_, b) => b,
                Stmt::Constraint(n, _, b) if keep(n) => b,
                _ => continue,
            };
            read.extend(body.iter().filter_map(|x| if let Lit::Pos(a) | Lit::Neg(a) = x { Some(a.pred.as_str()) } else { None }));
        }
        let gap_pred = |ty: &str| format!("{pre}gap{ty}");
        let mut kept_stmts: Vec<Located> = vec![];
        let mut extra: Vec<Stmt> = vec![];
        let mut origins: HashMap<String, (bool, BTreeSet<String>)> = HashMap::new();
        let mut back: Vec<(String, String)> = vec![(u("before"), "before".into())];
        extra.push(Stmt::Pred(u("before"), vec!["time".into(), "time".into(), "int".into()], false));
        for ty in ["int", "time"] {
            extra.push(Stmt::Pred(gap_pred(ty), vec![ty.into()], false));
            extra.extend(gaps.iter().map(|&g| Stmt::Fact(Atom { pred: gap_pred(ty), args: vec![Term::Int(g)] })));
        }
        let mut expanded = 0usize;
        let mut doms: BTreeMap<String, String> = BTreeMap::new();
        let rename = |a: &Atom, to_u: bool| Atom { pred: if to_u { u(&a.pred) } else { a.pred.clone() }, args: a.args.clone() };
        for (si, l) in view.stmts.iter().enumerate() {
            let st = &l.stmt;
            // The numeric variables of a rule or constraint, from its resolved form.
            let numeric: BTreeMap<String, &str> = view
                .rules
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
                Stmt::Sort(_) | Stmt::Entity(..) => Some(st.clone()),
                Stmt::Pred(p, cols, _) => {
                    extra.push(Stmt::Pred(u(p), cols.clone(), false));
                    back.push((u(p), p.clone()));
                    Some(st.clone())
                }
                Stmt::Closed(a) => {
                    extra.push(Stmt::Closed(rename(a, true)));
                    Some(st.clone())
                }
                Stmt::Symbol(..) => None,
                Stmt::Fact(a) => {
                    let unks = unknowns_of(a);
                    if unks.is_empty() {
                        let t = rename(a, true);
                        origins.entry(t.to_string()).or_default().0 = true;
                        extra.push(Stmt::Fact(t));
                        Some(st.clone())
                    } else {
                        if !read.contains(a.pred.as_str()) && !expand(&a.pred) {
                            continue;
                        }
                        let mut rows: Vec<Vec<Term>> = vec![vec![]];
                        for t in &a.args {
                            let opts: Vec<Term> = match t {
                                Term::Sym(n) => unk_values(n),
                                other => vec![other.clone()],
                            };
                            expanded = expanded.saturating_add(rows.len().saturating_mul(opts.len()));
                            if expanded > MAX_EXPANSION {
                                return Err(format!(
                                    "the unknowns of {a} would expand the bounds beyond {MAX_EXPANSION} facts: too many written values to bound what holds in every completion"
                                ));
                            }
                            rows = rows.iter().flat_map(|r| opts.iter().map(move |o| [r.clone(), vec![o.clone()]].concat())).collect();
                        }
                        for r in rows {
                            let t = Atom { pred: u(&a.pred), args: r };
                            origins.entry(t.to_string()).or_default().1.extend(unks.iter().cloned());
                            extra.push(Stmt::Fact(t));
                        }
                        None
                    }
                }
                Stmt::Rule(h, body) => {
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    let p: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                    for b in variants(&p, &numeric, &gap_pred) {
                        extra.push(Stmt::Rule(rename(h, true), b));
                    }
                    Some(Stmt::Rule(h.clone(), c))
                }
                Stmt::Constraint(name, vars, body) if keep(name) => {
                    // An unknown in a constraint body becomes a variable ranging over a domain predicate that has
                    // no certain facts and every point of the unknown as possible facts.
                    let mut body = body.clone();
                    let mut map: BTreeMap<String, String> = BTreeMap::new();
                    let fresh = |k: usize| format!("LpU{k}x");
                    let sub = |t: &Term, map: &mut BTreeMap<String, String>| match t {
                        Term::Sym(n) => {
                            let k = map.len();
                            Term::Var(map.entry(n.clone()).or_insert_with(|| fresh(k)).clone())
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
                    for (n, v) in &map {
                        let k = view.sym(n).ok_or(format!("{n} is not an unknown of this view"))?;
                        let d = doms.len();
                        let dp = doms.entry(n.clone()).or_insert_with(|| format!("{pre}dom{d}")).clone();
                        let t = ty_name(view, view.syms[k].ty);
                        if t == "int" || t == "time" {
                            numeric.insert(v.clone(), if t == "int" { "int" } else { "time" });
                        }
                        if !extra.iter().any(|x| matches!(x, Stmt::Pred(p, ..) if *p == dp)) {
                            extra.push(Stmt::Pred(dp.clone(), vec![t.clone()], false));
                            extra.push(Stmt::Pred(u(&dp), vec![t], false));
                            for val in &values[k] {
                                let f = Atom { pred: u(&dp), args: vec![val.clone()] };
                                origins.entry(f.to_string()).or_default().1.insert(n.clone());
                                extra.push(Stmt::Fact(f));
                            }
                        }
                        body.push(Lit::Pos(Atom { pred: dp, args: vec![Term::Var(v.clone())] }));
                    }
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    let p: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                    // The possible copy of a kept constraint is a derived predicate over its head variables.
                    let rule = view.rules.iter().find(|r| r.stmt == Some(si)).ok_or("a kept constraint is not resolved")?;
                    let cols: Vec<String> = rule.vars.iter().take(vars.len()).map(|(_, t)| ty_name(view, *t)).collect();
                    extra.push(Stmt::Pred(u(name), cols, false));
                    let head = Atom { pred: u(name), args: vars.iter().map(|v| Term::Var(v.clone())).collect() };
                    for b in variants(&p, &numeric, &gap_pred) {
                        extra.push(Stmt::Rule(head.clone(), b));
                    }
                    Some(Stmt::Constraint(name.clone(), vars.clone(), c))
                }
                Stmt::Constraint(..) => None,
            };
            if let Some(stmt) = kept {
                kept_stmts.push(Located { stmt, at: l.at.clone() });
            }
        }
        let file: std::sync::Arc<str> = format!("{pre}copy").into();
        kept_stmts.extend(extra.into_iter().enumerate().map(|(i, stmt)| Located { stmt, at: Pos { file: file.clone(), line: i + 1 } }));
        let view = crate::canon::kernel_view(kept_stmts).map_err(|e| format!("{} error while bounding the view: {}", e.code, e.msg))?;
        Ok(Bounds { view, pre, origins, back, gaps })
    }

    /// The model of both copies: no unknowns, so no witness.
    pub fn model(&self) -> Result<Model<'_>, String> {
        loreproof_kernel::check(&self.view, None, None, settings::max_work()).map(|c| c.model).map_err(|e| match e.code {
            "resource" => "too expensive to evaluate: the work budget ran out".to_string(),
            c => format!("{c} error: {}", e.msg),
        })
    }

    /// The possible copy's name of a predicate or kept constraint.
    pub fn upred(&self, p: &str) -> String {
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

    /// Rows of the certain and the possible copy of `p`, as argument texts, sorted.
    pub fn rows(&self, m: &Model, p: &str) -> (Vec<Vec<String>>, Vec<Vec<String>>) {
        let mut c = m.facts(p);
        let mut u = m.facts(&self.upred(p));
        c.sort();
        u.sort();
        (c, u)
    }

    /// The unknowns a possible row hangs on: those of the possible facts in its derivation that no fact without
    /// unknowns gives, followed through negated atoms whose truth may vary. Witness-free and deterministic.
    pub fn hangs(&self, m: &Model, p: &str, args: &[String]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut seen: BTreeSet<(usize, u32)> = BTreeSet::new();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let mut todo: Vec<(usize, u32)> = m.lookup(&self.upred(p), &refs).into_iter().collect();
        while let Some((pi, row)) = todo.pop() {
            if !seen.insert((pi, row)) || seen.len() > 400 {
                continue;
            }
            let tree = Justifier::new(m).tree(pi, row);
            for n in &tree.nodes {
                match n {
                    Node::Fact { atom, .. } => {
                        if let Some((false, us)) = self.origins.get(&m.view.atom(atom)) {
                            out.extend(us.iter().cloned());
                        }
                    }
                    Node::Absent { pattern, .. } if !m.view.preds[pattern.pred].name.starts_with(&self.pre) => {
                        let name = &m.view.preds[pattern.pred].name;
                        let want: Vec<String> = pattern
                            .args
                            .iter()
                            .zip(&m.view.preds[pattern.pred].cols)
                            .map(|(t, ty)| if let T::Const(c) = t { m.view.val(*ty, *c) } else { "_".into() })
                            .collect();
                        let up = self.upred(name);
                        let Some(upi) = m.view.pred(&up) else { continue };
                        for (r, row) in m.facts(&up).iter().enumerate().filter(|(_, r)| matches(r, &want)).take(8) {
                            let _ = row;
                            todo.push((upi, r as u32));
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// The certain rows' values of a predicate's column, as integers (the years at which a state is evaluated); the
    /// possible rows' when there are no certain ones, without gap values.
    pub fn column_values(&self, m: &Model, p: &str, col: usize) -> BTreeSet<i64> {
        let (c, u) = self.rows(m, p);
        let src = if c.is_empty() { u } else { c };
        src.iter().filter_map(|r| r.get(col)?.parse().ok()).filter(|v| !self.gaps.contains(v)).collect()
    }

    /// Whether a value is a gap value (it stands for a gap between written integers).
    pub fn is_gap(&self, v: &str) -> bool {
        v.parse::<i64>().is_ok_and(|v| self.gaps.contains(&v))
    }
}

/// The variants of a possible-copy body: each guard over numeric variables is kept, or replaced by `gap(X)` for one of
/// its variables (a gap value passes every guard). Beyond `MAX_VARIANTS`, those guards are dropped instead.
fn variants(body: &[Lit], numeric: &BTreeMap<String, &str>, gap: &dyn Fn(&str) -> String) -> Vec<Vec<Lit>> {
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
    let total: usize = body.iter().map(|l| gvars(l).len() + 1).product();
    for l in body {
        let vs = gvars(l);
        if vs.is_empty() {
            out.iter_mut().for_each(|b| b.push(l.clone()));
        } else if total > MAX_VARIANTS {
            continue;
        } else {
            let mut next = vec![];
            for b in &out {
                next.push([b.clone(), vec![l.clone()]].concat());
                for (v, ty) in &vs {
                    next.push([b.clone(), vec![Lit::Pos(Atom { pred: gap(ty), args: vec![Term::Var(v.clone())] })]].concat());
                }
            }
            out = next;
        }
    }
    out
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
