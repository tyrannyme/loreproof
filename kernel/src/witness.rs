//! Witness validation (spec 3.1) and its application to facts and constraint bodies (spec 3.2).
use crate::check::{RAtom, RLit, Rule, Val, View, T};
use crate::syntax::{parse_witness, Term};
use crate::Error;

/// Validates a witness file against the view; returns the value of each unknown, by index.
pub fn assign(view: &View, file: &str, src: &[u8]) -> Result<Vec<Val>, Error> {
    let mut vals: Vec<Option<Val>> = vec![None; view.unks.len()];
    let bad = |line: usize, msg: String| Err(Error::at("witness", file, line, msg));
    for (u, value, at) in parse_witness(file, src)? {
        let Some(k) = view.unk(&u) else { return bad(at, format!("{u} is not a declared unknown")) };
        if vals[k].is_some() {
            return bad(at, format!("{u} is assigned twice"));
        }
        let unk = &view.unks[k];
        let v = match (&value, unk.ty.numeric()) {
            (Term::Int(n), true) => Some(*n),
            (Term::Ent(e), false) => view.ent(e).map(|id| id as Val),
            _ => None,
        };
        match v.filter(|&v| unk.dom.has(v)) {
            Some(v) => vals[k] = Some(v),
            None => return bad(at, format!("value for {u} is outside its domain")),
        }
    }
    match vals.iter().position(Option::is_none) {
        Some(k) => bad(0, format!("{} is not assigned", view.unks[k].name)),
        None => Ok(vals.into_iter().flatten().collect()),
    }
}

/// Replaces unknowns by their witness values.
pub fn ground_term(t: T, wit: &[Val]) -> T {
    match t {
        T::Unk(u) => T::Const(wit[u]),
        t => t,
    }
}

/// An atom with its unknowns replaced by witness values.
pub fn ground_atom(a: &RAtom, wit: &[Val]) -> RAtom {
    RAtom { pred: a.pred, args: a.args.iter().map(|t| ground_term(*t, wit)).collect() }
}

/// A rule or constraint with its unknowns replaced by witness values.
pub fn ground_rule(r: &Rule, wit: &[Val]) -> Rule {
    let side = |s: &[(i64, T)]| s.iter().map(|(k, t)| (*k, ground_term(*t, wit))).collect();
    let body = r
        .body
        .iter()
        .map(|l| match l {
            RLit::Pos(a) => RLit::Pos(ground_atom(a, wit)),
            RLit::Neg(a) => RLit::Neg(ground_atom(a, wit)),
            RLit::Guard(a, op, b, e) => RLit::Guard(side(a), *op, side(b), *e),
        })
        .collect();
    Rule { head: r.head.clone(), body, vars: r.vars.clone(), at: r.at.clone(), stmt: r.stmt }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load_str;

    const V: &str = "sort person. entity ann : person. entity bob : person. entity cy : person.\n\
        unknown ?t : time in [-5, 10]. unknown ?who : person in {ann, bob}.";

    fn code(w: &str) -> &'static str {
        assign(&load_str(V).unwrap(), "w", w.as_bytes()).err().map_or("ok", |e| e.code)
    }

    #[test]
    fn validation() {
        assert_eq!(code("?t = -5. ?who = bob."), "ok");
        assert_eq!(code("?t = 10. ?who = ann."), "ok");
        assert_eq!(code("?t = 11. ?who = ann."), "witness");
        assert_eq!(code("?t = -6. ?who = ann."), "witness");
        assert_eq!(code("?t = 1. ?who = cy."), "witness");
        assert_eq!(code("?t = 1. ?who = dan."), "witness");
        assert_eq!(code("?t = ann. ?who = ann."), "witness");
        assert_eq!(code("?t = 1. ?who = 1."), "witness");
        assert_eq!(code("?t = 1."), "witness");
        assert_eq!(code("?t = 1. ?who = ann. ?t = 1."), "witness");
        assert_eq!(code("?t = 1. ?who = ann. ?x = 1."), "witness");
        assert_eq!(code("?t = 1 ?who = ann."), "parse");
        let none = load_str("sort s.").unwrap();
        assert!(assign(&none, "w", b"").is_ok());
        assert_eq!(assign(&none, "w", b"?x = 1.").unwrap_err().code, "witness");
    }
}
