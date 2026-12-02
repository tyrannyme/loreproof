//! Proof certificate checking (spec 4). It depends only on parsing, the static checks and this module, never on the
//! evaluator (`eval`): that is the whole trusted base for anything called proved (spec 6). Under one choice
//! assignment (spec 4.4), `witness` also validates the choices file and replaces each choice by its value beforehand.
//! A choice is treated exactly as an unknown here (spec 2.3): both are `T::Sym`, so "unknown" below covers both. An
//! offset term `?u + n` is `T::Sym(u, n)`: equal only to the same unknown with the same offset, and `u + n` in a guard
//! and in a `before` fact (spec 4.2).
use crate::check::{sum, Dom, RAtom, RLit, Rule, Sign, Ty, Val, View, T};
use crate::syntax::{Atom, Op, Proof, Step, Term};
use std::collections::{HashMap, HashSet};

/// The outcome of one proof: valid, or the first invalid step's number and the reason.
pub type Verdict = Result<(), (usize, String)>;

/// What a step establishes: an atom (`fact`, `derive`) or an absent pattern (`absent`).
enum Concl {
    Atom(RAtom),
    Pattern(RAtom),
}

type R<X> = Result<X, String>;

/// Checks every proof against the view, in file order.
pub fn verify(view: &View, proofs: &[Proof]) -> Vec<(String, Verdict)> {
    let facts: HashSet<&RAtom> = view.facts().iter().collect();
    proofs.iter().map(|p| (p.name.clone(), proof(view, &facts, p))).collect()
}

fn proof(view: &View, facts: &HashSet<&RAtom>, p: &Proof) -> Verdict {
    let mut concl = vec![];
    for (i, s) in p.steps.iter().enumerate() {
        concl.push(step(view, facts, &concl, s).map_err(|m| (i + 1, m))?);
    }
    let last = p.steps.len();
    let goal = resolve(view, &p.goal, p.violation, false).map_err(|m| (last, format!("goal: {m}")))?;
    match concl.last() {
        Some(Concl::Atom(a)) if *a == goal => Ok(()),
        _ => Err((last, "the last step does not conclude the goal".into())),
    }
}

/// A term typed against a column or variable type; unknowns stay opaque; `_` only in a `pattern`.
fn term(view: &View, t: &Term, ty: Ty, pattern: bool) -> R<T> {
    match t {
        Term::Any if pattern => Ok(T::Any),
        Term::Int(n) if ty.numeric() => Ok(T::Const(*n)),
        Term::Ent(e) => match view.ent(e) {
            Some(id) if Ty::Sort(view.entities()[id].1) == ty => Ok(T::Const(id as Val)),
            _ => Err(format!("{e} is not an entity of the expected sort")),
        },
        Term::Sym(u) => match view.sym(u) {
            Some(k) if view.syms()[k].ty == ty => Ok(T::Sym(k, 0)),
            _ => Err(format!("{u} is not an unknown or choice of the expected type")),
        },
        Term::Off(u, n) => match view.sym(u) {
            Some(k) if view.syms()[k].ty == ty && ty.numeric() => Ok(T::Sym(k, *n)),
            _ => Err(format!("{u} with an offset is not a numeric unknown or choice of the expected type")),
        },
        Term::Int(n) => Err(format!("{n} is not an entity of the expected sort")),
        Term::Any => Err("_ cannot appear here".into()),
        Term::Var(x) => Err(format!("variable {x} cannot appear here")),
    }
}

/// An atom of a predicate (or, with `constraint`, a constraint) of the view, with well-typed terms; `_` only in a `pattern`.
fn resolve(view: &View, a: &Atom, constraint: bool, pattern: bool) -> R<RAtom> {
    let kind = if constraint { "constraint" } else { "predicate" };
    // An `unreachable` statement is neither a predicate nor a constraint here: no proof concludes or uses it.
    let ok = |p: &usize| view.preds()[*p].constraint == constraint && !view.preds()[*p].unreachable;
    let p = view.pred(&a.pred).filter(ok).ok_or(format!("{} is not a {kind}", a.pred))?;
    let cols = &view.preds()[p].cols;
    if cols.len() != a.args.len() {
        return Err(format!("{} takes {} arguments", a.pred, cols.len()));
    }
    let args = a.args.iter().zip(cols).map(|(t, ty)| term(view, t, *ty, pattern)).collect::<R<_>>()?;
    Ok(RAtom { pred: p, args })
}

fn step(view: &View, facts: &HashSet<&RAtom>, concl: &[Concl], s: &Step) -> R<Concl> {
    match s {
        Step::Fact(a) => {
            let a = resolve(view, a, false, false)?;
            if !facts.contains(&a) {
                return Err(format!("{} is not a fact of the view", view.atom(&a)));
            }
            Ok(Concl::Atom(a))
        }
        Step::Absent(a) => {
            let a = resolve(view, a, false, true)?;
            if view.preds()[a.pred].derived {
                return Err(format!("{} is not a base predicate", view.preds()[a.pred].name));
            }
            if !view.closures().iter().any(|c| View::covers(c, &a)) {
                return Err(format!("no closure covers {}", view.atom(&a)));
            }
            if let Some(f) = view.facts().iter().find(|f| view.may_match(f, &a)) {
                return Err(format!("fact {} may match {}", view.atom(f), view.atom(&a)));
            }
            Ok(Concl::Pattern(a))
        }
        Step::Derive { violation, atom, with, from, using } => {
            let a = resolve(view, atom, *violation, false)?;
            let mut have = vec![];
            for &n in from {
                if n == 0 || n > concl.len() {
                    return Err(format!("step {n} is not an earlier step"));
                }
                have.push(&concl[n - 1]);
            }
            let mut before = vec![];
            for u in using {
                let f = resolve(view, u, false, false)?;
                if view.preds()[f.pred].name != "before" || !facts.contains(&f) {
                    return Err(format!("{} is not a before fact of the view", view.atom(&f)));
                }
                before.push(f);
            }
            let mut why = None;
            for r in view.rules().iter().filter(|r| r.head.pred == a.pred) {
                match instance(view, r, &a, with, &have, &before) {
                    Ok(()) => return Ok(Concl::Atom(a)),
                    Err(m) => _ = why.get_or_insert(m),
                }
            }
            Err(why.unwrap_or(format!("no rule concludes {}", atom.pred)))
        }
    }
}

/// Whether the rule, under the binding, derives `a` from the listed steps and `before` facts (spec 4.2, `derive`).
fn instance(view: &View, r: &Rule, a: &RAtom, with: &[(String, Term)], have: &[&Concl], before: &[RAtom]) -> R<()> {
    let mut env = vec![];
    for (name, ty) in &r.vars {
        let b: Vec<_> = with.iter().filter(|w| &w.0 == name).collect();
        let [b] = b[..] else { return Err(format!("variable {name} must be bound exactly once")) };
        env.push(term(view, &b.1, *ty, false).map_err(|e| format!("{name}: {e}"))?);
    }
    if with.len() != r.vars.len() {
        return Err(format!("a binding names a variable that the rule at {} does not have", r.at));
    }
    let sub = |t: T| if let T::Var(x) = t { env[x] } else { t };
    let inst = |b: &RAtom| RAtom { pred: b.pred, args: b.args.iter().map(|&t| sub(t)).collect() };
    // One difference graph serves every guard of the instance (see `Graph`).
    let mut graph = None;
    let guard_unknowns = || {
        let terms = r.body.iter().flat_map(|l| if let RLit::Guard(x, _, y, _) = l { [&x[..], &y[..]].concat() } else { vec![] });
        terms.filter_map(|(_, t)| if let T::Sym(u, _) = sub(t) { Some(u) } else { None }).collect::<Vec<_>>()
    };
    if inst(&r.head) != *a {
        return Err(format!("the binding does not give {} from the rule at {}", view.atom(a), r.at));
    }
    for l in &r.body {
        match l {
            RLit::Pos(b) => {
                let b = inst(b);
                let found = |c: &&Concl| matches!(c, Concl::Atom(x) if x.pred == b.pred && b.args.iter().zip(&x.args).all(|(p, q)| *p == T::Any || p == q));
                if !have.iter().any(found) {
                    return Err(format!("{} is not concluded by a listed fact or derive step", view.atom(&b)));
                }
            }
            RLit::Neg(b) => {
                let b = inst(b);
                if !have.iter().any(|c| matches!(c, Concl::Pattern(x) if *x == b)) {
                    return Err(format!("absence of {} is not a listed absent step", view.atom(&b)));
                }
            }
            RLit::Guard(x, op, y, ent) => {
                let side = |s: &[(Sign, T)]| s.iter().map(|&(k, t)| (k, sub(t))).collect::<Vec<_>>();
                let g = graph.get_or_insert_with(|| Graph::new(view, before, &guard_unknowns()));
                if !certain(view, &side(x), *op, &side(y), *ent, g) {
                    return Err(format!("a guard of the rule at {} is not certain", r.at));
                }
            }
        }
    }
    Ok(())
}

fn members(view: &View, t: T) -> Vec<Val> {
    match t {
        T::Sym(u, _) => match &view.syms()[u].dom {
            Dom::Set(s) => s.clone(),
            Dom::Range(..) => vec![],
        },
        T::Const(c) => vec![c],
        _ => vec![],
    }
}

/// The difference graph of spec 4.3 for some `before` facts: node 0 is the zero point `z`, then one node per numeric
/// unknown of those facts or of the guards it serves. A node for an unknown that no `before` fact mentions only adds
/// the cycle `z -> u -> z` of weight `hi - lo >= 0`, which changes no other distance and makes no negative cycle, so
/// one graph for all the guards of a rule instance answers as the graph of each guard alone would.
pub(crate) struct Graph {
    node: HashMap<usize, usize>,
    edges: Vec<(usize, usize, i128)>,
    negative_cycle: bool,
    /// Shortest distances from each source node asked so far.
    dist: HashMap<usize, Vec<Option<i128>>>,
}

impl Graph {
    /// The graph of the `before` facts `using`, with nodes also for the given unknowns.
    pub(crate) fn new(view: &View, using: &[RAtom], unknowns: &[usize]) -> Graph {
        let mut node = HashMap::new();
        let mut edges = vec![];
        let in_facts = using.iter().flat_map(|f| &f.args).filter_map(|t| if let T::Sym(u, _) = t { Some(*u) } else { None });
        for u in unknowns.iter().copied().chain(in_facts) {
            if let (Dom::Range(lo, hi), false) = (&view.syms()[u].dom, node.contains_key(&u)) {
                let k = node.len() + 1;
                node.insert(u, k);
                edges.push((0, k, i128::from(*hi)));
                edges.push((k, 0, -i128::from(*lo)));
            }
        }
        // A time argument as a node and an offset: an integer `n` is `z + n`, an offset term `?u + n` is `u + n`. So
        // `before(a + p, b + q, g)`, that is `a - b <= q - p - g`, is an edge from `b` to `a` of weight `q - p - g`.
        let at = |t: T| match t {
            T::Const(n) => (0, i128::from(n)),
            T::Sym(u, n) => (node[&u], i128::from(n)),
            _ => unreachable!("facts hold constants and unknowns"),
        };
        for f in using {
            match f.args[..] {
                // Two integers give no edge; an unknown gap gives none either.
                [T::Const(_), T::Const(_), _] | [_, _, T::Sym(..)] => {}
                [a, b, T::Const(g)] => {
                    let ((a, p), (b, q)) = (at(a), at(b));
                    edges.push((b, a, q - p - i128::from(g)));
                }
                _ => unreachable!("before has three columns"),
            }
        }
        // Every node has edges to and from z, so a negative cycle anywhere is reachable from z.
        let (_, negative_cycle) = shortest(node.len() + 1, &edges, 0);
        Graph { node, edges, negative_cycle, dist: HashMap::new() }
    }
    /// Whether `p - q <= c` is certain: the shortest path from `q` to `p` is at most `c`, or there is a negative cycle.
    fn req(&mut self, p: Option<usize>, q: Option<usize>, c: i128) -> bool {
        let id = |u: Option<usize>| u.map_or(0, |u| self.node[&u]);
        let (p, q, n) = (id(p), id(q), self.node.len() + 1);
        let Graph { edges, dist, negative_cycle, .. } = self;
        *negative_cycle || dist.entry(q).or_insert_with(|| shortest(n, edges, q).0)[p].is_some_and(|d| d <= c)
    }
}

/// Whether an instantiated guard holds for every admissible completion, given the graph of the `before` facts used
/// (spec 4.3). The graph must have a node for each numeric unknown of the guard.
pub(crate) fn certain(view: &View, l: &[(Sign, T)], op: Op, r: &[(Sign, T)], ent: bool, g: &mut Graph) -> bool {
    if ent {
        // Entity ids compare like entity names (see `check::View::ents`).
        let (a, b) = (l[0].1, r[0].1);
        return match (a, b, op) {
            (T::Const(x), T::Const(y), _) => op.holds(x, y),
            (_, _, Op::Eq) => a == b,
            (_, _, Op::Ne) => {
                let mb = members(view, b);
                members(view, a).iter().all(|v| !mb.contains(v))
            }
            _ => false,
        };
    }
    // Without unknowns the guard is evaluated as in a check, in 64-bit arithmetic; overflow is not certain.
    let ground = |s: &[(Sign, T)]| sum(s, |t| if let T::Const(c) = t { c } else { unreachable!() });
    if l.iter().chain(r).all(|x| matches!(x.1, T::Const(_))) {
        return matches!((ground(l), ground(r)), (Some(a), Some(b)) if op.holds(a, b));
    }
    // E = l - r = k + sum of coefficient * unknown, in exact arithmetic (no i64 sum of terms reaches 2^127).
    let mut k: i128 = 0;
    let mut coef: HashMap<usize, i128> = HashMap::new();
    // Each addend with its sign's coefficient (`Sign::coef`, as in `sum`), negated on the right.
    for (sign, t) in l.iter().map(|&(s, t)| (s.coef(), t)).chain(r.iter().map(|&(s, t)| (-s.coef(), t))) {
        match t {
            T::Const(c) => k += sign * i128::from(c),
            T::Sym(u, n) => {
                *coef.entry(u).or_default() += sign;
                k += sign * i128::from(n);
            }
            _ => unreachable!("instantiated guards hold constants and unknowns"),
        }
    }
    coef.retain(|_, c| *c != 0);
    let count = |c: i128| coef.values().filter(|&&e| e == c).count();
    if coef.values().any(|e| e.abs() > 1) || count(1) > 1 || count(-1) > 1 {
        return false;
    }
    let x = coef.iter().find(|e| *e.1 == 1).map(|e| *e.0);
    let y = coef.iter().find(|e| *e.1 == -1).map(|e| *e.0);
    match op {
        Op::Le => g.req(x, y, -k),
        Op::Lt => g.req(x, y, -k - 1),
        Op::Ge => g.req(y, x, k),
        Op::Gt => g.req(y, x, k - 1),
        Op::Eq => g.req(x, y, -k) && g.req(y, x, k),
        Op::Ne => g.req(x, y, -k - 1) || g.req(y, x, k - 1),
    }
}

/// Bellman-Ford distances from `src`, and whether a negative cycle is reachable from it.
fn shortest(n: usize, edges: &[(usize, usize, i128)], src: usize) -> (Vec<Option<i128>>, bool) {
    let mut d = vec![None; n];
    d[src] = Some(0);
    for _ in 0..n {
        let mut changed = false;
        for &(a, b, w) in edges {
            if let Some(da) = d[a] {
                if d[b].is_none_or(|db| da + w < db) {
                    d[b] = Some(da + w);
                    changed = true;
                }
            }
        }
        if !changed {
            return (d, false);
        }
    }
    (d, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{load_str, verify_str};

    const V: &str = "sort s. entity a : s. entity b : s. entity c : s.\n\
        unknown ?t : time in [0, 10]. unknown ?u : time in [20, 30]. unknown ?w : time in [0, 100].\n\
        unknown ?n : int in [-5, 5]. unknown ?e : s in {a, b}. unknown ?f : s in {c}. unknown ?g : s in {b, c}.\n\
        before(?t, ?w, 5). before(?w, 50, 0). before(40, ?w, 1). before(1, 2, 3).\n\
        before(?t + 3, ?w - 2, 1). before(?w - 10, 30, 0). before(?w + 5, ?w + 2, 0). before(?w + 2, ?w + 5, 3).";

    fn g(guard: &str, using: &[&str]) -> bool {
        let v = load_str(&format!("{V} constraint hold() :- {guard}.")).unwrap();
        let RLit::Guard(x, op, y, ent) = &v.rules().last().unwrap().body[0] else { panic!("not a guard") };
        let facts: Vec<RAtom> = using.iter().map(|u| v.facts().iter().find(|f| v.atom(f) == *u).unwrap().clone()).collect();
        let unknowns: Vec<usize> = x.iter().chain(y).filter_map(|(_, t)| if let T::Sym(u, _) = t { Some(*u) } else { None }).collect();
        certain(&v, x, *op, y, *ent, &mut Graph::new(&v, &facts, &unknowns))
    }

    #[test]
    fn certain_entity_guards() {
        assert!(g("?e = ?e", &[]));
        assert!(!g("?e <= ?e", &[]));
        assert!(g("?e != ?f", &[]));
        assert!(!g("?e != ?g", &[]));
        assert!(!g("?e = ?f", &[]));
    }

    #[test]
    fn certain_numeric_guards() {
        assert!(g("?t < ?u", &[]));
        assert!(g("?t + 10 <= ?u", &[]));
        assert!(!g("?t + 11 <= ?u", &[]));
        assert!(g("?u > ?t", &[]));
        assert!(g("?t != ?u", &[]));
        assert!(!g("?t = ?u", &[]));
        assert!(g("?n >= -5", &[]));
        assert!(!g("?n > -5", &[]));
        assert!(g("?t - ?t = 0", &[]));
        assert!(g("3 + 4 = 7", &[]));
        // Ground guards use checked 64-bit arithmetic; guards with unknowns use exact integers.
        assert!(!g("9223372036854775807 + 1 > 0", &[]));
        assert!(!g("9223372036854775807 + 1 - 1 > 0", &[]));
        assert!(g("?t + 9223372036854775807 > ?t - 1", &[]));
        assert!(!g("?t + ?t < 100", &[]));
        assert!(!g("?t + ?u < 100", &[]));
        assert!(!g("?t - ?u - ?w < 100", &[]));
        // Only through before facts.
        assert!(!g("?t + 5 <= ?w", &[]));
        assert!(g("?t + 5 <= ?w", &["before(?t,?w,5)"]));
        assert!(!g("?t + 6 <= ?w", &["before(?t,?w,5)"]));
        assert!(g("?t + 5 < 51", &["before(?t,?w,5)", "before(?w,50,0)"]));
        // Integer arguments to before: before(40, ?w, 1) gives ?w >= 41.
        assert!(g("?w > 40", &["before(40,?w,1)"]));
        assert!(!g("?w > 41", &["before(40,?w,1)"]));
        // Two integers: no edge.
        assert!(!g("?w > 40", &["before(1,2,3)"]));
        // 40 + 1 <= ?w <= 50 together with ?w <= 50 is satisfiable; ?w >= 41 and ?w <= 50 bound ?w.
        assert!(g("?w <= 50", &["before(40,?w,1)", "before(?w,50,0)"]));
    }

    #[test]
    fn offsets_in_before_facts_and_guards() {
        // `?t + 3 + 1 <= ?w - 2` and `?w - 10 <= 30`.
        assert!(g("?t + 6 <= ?w", &["before(?t+3,?w-2,1)"]));
        assert!(!g("?t + 7 <= ?w", &["before(?t+3,?w-2,1)"]));
        assert!(g("?w <= 40", &["before(?w-10,30,0)"]));
        assert!(!g("?w <= 39", &["before(?w-10,30,0)"]));
        // One unknown on both sides: a loop on its node, negative (contradictory facts) or not.
        assert!(g("?w > 1000", &["before(?w+5,?w+2,0)"]));
        assert!(!g("?w > 1000", &["before(?w+2,?w+5,3)"]));
        // Offset terms reach a guard through a binding: `?w + 668 < ?w + 700` needs no fact.
        let v = load_str(V).unwrap();
        let (w, n) = (v.sym("?w").unwrap(), v.sym("?n").unwrap());
        let cert = |l: T, op, r: T| certain(&v, &[(Sign::Plus, l)], op, &[(Sign::Plus, r)], false, &mut Graph::new(&v, &[], &[w, n]));
        assert!(cert(T::Sym(w, 668), Op::Lt, T::Sym(w, 700)));
        assert!(!cert(T::Sym(w, 700), Op::Lt, T::Sym(w, 668)));
        assert!(cert(T::Sym(w, 3), Op::Eq, T::Sym(w, 3)) && cert(T::Sym(w, 3), Op::Ne, T::Sym(w, 4)));
        assert!(cert(T::Sym(w, -1), Op::Le, T::Const(99)) && !cert(T::Sym(w, 0), Op::Le, T::Const(99)));
        assert!(cert(T::Sym(n, i64::MAX), Op::Gt, T::Const(i64::MAX - 6)) && !cert(T::Sym(n, i64::MAX), Op::Gt, T::Const(i64::MAX - 5)));
    }

    #[test]
    fn negative_cycle_makes_everything_certain() {
        let v = "unknown ?a : time in [0, 10]. unknown ?b : time in [0, 10]. before(?a, ?b, 5). before(?b, ?a, 5).\n\
                 pred p(). constraint never() :- p(), ?a > 1000.";
        let proof = "proof x: violation never().\n 1: derive violation never() from 1 using before(?a,?b,5), before(?b,?a,5).\nqed.";
        let out = verify_str(v, proof).unwrap();
        assert_eq!(out[0].1, Err((1, "step 1 is not an earlier step".into())));
        let v2 = v.replace("pred p(). constraint never() :- p(), ?a > 1000.", "pred p(). p(). constraint never() :- p(), ?a > 1000.");
        let proof2 =
            "proof x: violation never().\n 1: fact p().\n 2: derive violation never() from 1 using before(?a,?b,5), before(?b,?a,5).\nqed.";
        assert_eq!(verify_str(&v2, proof2).unwrap()[0].1, Ok(()));
        let proof3 = "proof x: violation never().\n 1: fact p().\n 2: derive violation never() from 1 using before(?a,?b,5).\nqed.";
        assert!(verify_str(&v2, proof3).unwrap()[0].1.is_err());
        // Unknowns that cancel still go through the graph, so a negative cycle makes even `?a - ?a > 5` certain.
        let v3 = format!("{v2} constraint odd() :- p(), ?a - ?a > 5.");
        let proof4 = proof2.replace("never", "odd");
        assert_eq!(verify_str(&v3, &proof4).unwrap()[0].1, Ok(()));
        assert!(verify_str(&v3, &proof4.replace(", before(?b,?a,5)", "")).unwrap()[0].1.is_err());
    }
}
