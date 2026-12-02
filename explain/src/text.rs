//! What the kernel no longer does for the layers above it: the canonical text of statements as written, the classes
//! of names that `same` makes, and lookups in a model by canonical text.
use loreproof_kernel::syntax::{Atom, Dom, Kind, Lit, Stmt, Sum, Term};
use loreproof_kernel::{Model, View};

/// The text of a term as written; an offset term as `?u+5` or `?u-5` (kernel spec 5.1).
pub fn term(t: &Term) -> String {
    match t {
        Term::Var(s) | Term::Ent(s) | Term::Sym(s) => s.clone(),
        Term::Any => "_".into(),
        Term::Int(n) => n.to_string(),
        Term::Off(s, n) => format!("{s}{}{}", if *n < 0 { '-' } else { '+' }, n.unsigned_abs()),
    }
}

/// Canonical form of kernel spec 5.1: `p(a1,...,an)`.
pub fn atom(a: &Atom) -> String {
    format!("{}({})", a.pred, a.args.iter().map(term).collect::<Vec<_>>().join(","))
}

fn sum(s: &Sum) -> String {
    let mut out = String::new();
    for (i, (k, t)) in s.iter().enumerate() {
        out += match (i, *k > 0) {
            (0, true) => "",
            (0, false) => "-",
            (_, true) => " + ",
            _ => " - ",
        };
        out += &term(t);
    }
    out
}

/// A body literal as written.
pub fn lit(l: &Lit) -> String {
    match l {
        Lit::Pos(a) => atom(a),
        Lit::Neg(a) => format!("not {}", atom(a)),
        Lit::Guard(l, op, r) => format!("{} {} {}", sum(l), op.text(), sum(r)),
    }
}

fn body(b: &[Lit]) -> String {
    b.iter().map(lit).collect::<Vec<_>>().join(", ")
}

/// Canonical text of a statement: one line, atoms as in kernel spec 5.1, single spaces elsewhere. It parses back to
/// the same statement.
pub fn stmt(s: &Stmt) -> String {
    match s {
        Stmt::Sort(s) => format!("sort {s}."),
        Stmt::Pred(p, tys, g) => format!("pred {p}({}){}.", tys.join(","), if *g { " guarded" } else { "" }),
        Stmt::Entity(e, s) => format!("entity {e} : {s}."),
        Stmt::Same(a, b) => format!("same {a} = {b}."),
        Stmt::Symbol(u, ty, dom, kind) => {
            let dom = match dom {
                Dom::Range(lo, hi) => format!("[{lo},{hi}]"),
                Dom::Set(es) => format!("{{{}}}", es.join(",")),
            };
            let (word, mark) = match kind {
                Kind::Choice => ("choice", String::new()),
                Kind::Unknown(m) => ("unknown", m.map_or(String::new(), |m| format!(" {}", m.text()))),
            };
            format!("{word} {u} : {ty} in {dom}{mark}.")
        }
        Stmt::Fact(a) => format!("{}.", atom(a)),
        Stmt::Rule(h, b) => format!("{} :- {}.", atom(h), body(b)),
        Stmt::Constraint(c, vs, b) => format!("constraint {c}({}) :- {}.", vs.join(","), body(b)),
        Stmt::Unreachable(u, vs, b) => format!("unreachable {u}({}) :- {}.", vs.join(","), body(b)),
        Stmt::Closed(a) => format!("closed {}.", atom(a)),
    }
}

/// The classes of two or more names that `same` makes (kernel spec 2.6), each with its representative first and then
/// the other names bytewise, in bytewise order of representative.
pub fn aliases(view: &View) -> Vec<Vec<&str>> {
    let mut classes: Vec<Vec<&str>> = vec![vec![]; view.entities().len()];
    for (name, _) in view.entities() {
        if let Some(rep) = view.ent(name) {
            classes[rep].push(name);
        }
    }
    classes.retain(|c| c.len() > 1);
    classes
}

/// The predicate and row of the ground atom `pred(args)`, given as canonical texts, if it holds in the model.
pub fn lookup(m: &Model, pred: &str, args: &[&str]) -> Option<(usize, u32)> {
    let view = m.view();
    let p = view.pred(pred)?;
    let cols = &view.preds()[p].cols;
    if cols.len() != args.len() {
        return None;
    }
    let vals = args.iter().zip(cols).map(|(a, ty)| if ty.numeric() { a.parse().ok() } else { view.ent(a).map(|e| e as i64) });
    Some((p, m.find(p, &vals.collect::<Option<Vec<_>>>()?)?))
}

/// Whether the ground atom `pred(args)`, given as canonical texts, holds in the model.
pub fn holds(m: &Model, pred: &str, args: &[&str]) -> bool {
    lookup(m, pred, args).is_some()
}

/// The facts of a predicate as canonical argument texts, in row order.
pub fn facts(m: &Model, pred: &str) -> Vec<Vec<String>> {
    let view = m.view();
    let Some(p) = view.pred(pred) else { return vec![] };
    let cols = &view.preds()[p].cols;
    (0..m.count(p)).filter_map(|r| m.row(p, r)).map(|row| row.iter().zip(cols).map(|(v, ty)| view.val(*ty, *v)).collect()).collect()
}
