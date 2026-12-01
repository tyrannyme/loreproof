//! Validation of witness and choices files (spec 3.1, 3.5), their application to facts and constraint bodies
//! (spec 3.2), and the replacement of choices by their values in a view and in proofs (spec 4.4).
use crate::check::{RAtom, RLit, Rule, Val, View, ON_CHOICE, ON_UNKNOWN, T};
use crate::syntax::{parse_witness, Atom, Kind, Lit, Located, Proof, Step, Stmt, Term};
use crate::Error;

/// Validates a witness file (`choices` false) or a choices file (`choices` true) against the view: it assigns every
/// unknown (or every choice) exactly once, within its domain, and nothing else. Returns the values by symbol index,
/// `None` for the symbols of the other kind.
pub fn assign(view: &View, file: &str, src: &[u8], choices: bool) -> Result<Vec<Option<Val>>, Error> {
    let (bit, kind) = if choices { (ON_CHOICE, "choice") } else { (ON_UNKNOWN, "unknown") };
    let mut vals: Vec<Option<Val>> = vec![None; view.syms.len()];
    let bad = |line: usize, msg: String| Err(Error::at("witness", file, line, msg));
    for (u, value, at) in parse_witness(file, src)? {
        let Some(k) = view.sym(&u).filter(|&k| view.syms[k].bit() == bit) else { return bad(at, format!("{u} is not a declared {kind}")) };
        if vals[k].is_some() {
            return bad(at, format!("{u} is assigned twice"));
        }
        let unk = &view.syms[k];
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
    match (0..vals.len()).find(|&k| vals[k].is_none() && view.syms[k].bit() == bit) {
        Some(k) => bad(0, format!("{} is not assigned", view.syms[k].name)),
        None => Ok(vals),
    }
}

/// Replaces unknowns and choices by their values.
pub fn ground_term(t: T, wit: &[Val]) -> T {
    match t {
        T::Sym(u) => T::Const(wit[u]),
        t => t,
    }
}

/// An atom with its unknowns and choices replaced by their values.
pub fn ground_atom(a: &RAtom, wit: &[Val]) -> RAtom {
    RAtom { pred: a.pred, args: a.args.iter().map(|t| ground_term(*t, wit)).collect() }
}

/// A rule or constraint with its unknowns and choices replaced by their values.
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

/// A term with a choice replaced by its value from `given` (`assign` of a choices file); any other term as it is.
fn fix_term(view: &View, given: &[Option<Val>], t: &Term) -> Term {
    let value = if let Term::Sym(u) = t { view.sym(u).and_then(|k| Some((view.syms[k].ty, given[k]?))) } else { None };
    match value {
        Some((ty, v)) if ty.numeric() => Term::Int(v),
        Some((_, v)) => Term::Ent(view.ents[v as usize].0.clone()),
        None => t.clone(),
    }
}

fn fix_atom(view: &View, given: &[Option<Val>], a: &Atom) -> Atom {
    Atom { pred: a.pred.clone(), args: a.args.iter().map(|t| fix_term(view, given, t)).collect() }
}

fn fix_body(view: &View, given: &[Option<Val>], body: &[Lit]) -> Vec<Lit> {
    let side = |s: &[(i64, Term)]| s.iter().map(|(k, t)| (*k, fix_term(view, given, t))).collect();
    body.iter()
        .map(|l| match l {
            Lit::Pos(a) => Lit::Pos(fix_atom(view, given, a)),
            Lit::Neg(a) => Lit::Neg(fix_atom(view, given, a)),
            Lit::Guard(a, op, b) => Lit::Guard(side(a), *op, side(b)),
        })
        .collect()
}

/// The view's statements with every choice replaced by its value from `given` (`assign` of a choices file) and the
/// choice declarations left out (spec 4.4): a view without choices once checked again. Rules hold no choices.
pub fn fix_view(view: &View, given: &[Option<Val>]) -> Vec<Located> {
    let fix = |s: &Stmt| match s {
        Stmt::Symbol(.., Kind::Choice) => None,
        Stmt::Fact(a) => Some(Stmt::Fact(fix_atom(view, given, a))),
        Stmt::Constraint(n, vs, b) => Some(Stmt::Constraint(n.clone(), vs.clone(), fix_body(view, given, b))),
        Stmt::Unreachable(n, vs, b) => Some(Stmt::Unreachable(n.clone(), vs.clone(), fix_body(view, given, b))),
        s => Some(s.clone()),
    };
    view.stmts.iter().filter_map(|l| Some(Located { stmt: fix(&l.stmt)?, at: l.at.clone() })).collect()
}

/// A proof with every choice of the view replaced by its value from `given` (spec 4.4).
pub fn fix_proof(view: &View, given: &[Option<Val>], p: &Proof) -> Proof {
    let atom = |a: &Atom| fix_atom(view, given, a);
    let steps = p
        .steps
        .iter()
        .map(|s| match s {
            Step::Fact(a) => Step::Fact(atom(a)),
            Step::Absent(a) => Step::Absent(atom(a)),
            Step::Derive { violation, atom: a, with, from, using } => Step::Derive {
                violation: *violation,
                atom: atom(a),
                with: with.iter().map(|(x, t)| (x.clone(), fix_term(view, given, t))).collect(),
                from: from.clone(),
                using: using.iter().map(atom).collect(),
            },
        })
        .collect();
    Proof { name: p.name.clone(), violation: p.violation, goal: atom(&p.goal), steps }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load_str;

    const V: &str = "sort person. entity ann : person. entity bob : person. entity cy : person.\n\
        unknown ?t : time in [-5, 10]. unknown ?who : person in {ann, bob}.";

    fn code(w: &str) -> &'static str {
        assign(&load_str(V).unwrap(), "w", w.as_bytes(), false).err().map_or("ok", |e| e.code)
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
        assert!(assign(&none, "w", b"", false).is_ok());
        assert_eq!(assign(&none, "w", b"?x = 1.", false).unwrap_err().code, "witness");
    }

    #[test]
    fn witness_and_choices_files_assign_one_kind_each() {
        let view = load_str(&format!("{V} choice ?c : int in [1, 2]. choice ?e : person in {{cy}}.")).unwrap();
        let code = |w: &str, choices: bool| assign(&view, "w", w.as_bytes(), choices).err().map_or("ok", |e| e.code);
        assert_eq!(code("?t = 1. ?who = ann.", false), "ok");
        assert_eq!(code("?t = 1. ?who = ann. ?c = 1.", false), "witness");
        assert_eq!(code("?c = 2. ?e = cy.", true), "ok");
        assert_eq!(code("?c = 2.", true), "witness");
        assert_eq!(code("?c = 3. ?e = cy.", true), "witness");
        assert_eq!(code("?c = 2. ?e = ann.", true), "witness");
        assert_eq!(code("?c = 2. ?e = cy. ?c = 2.", true), "witness");
        assert_eq!(code("?c = 2. ?e = cy. ?t = 1.", true), "witness");
        assert_eq!(code("?c = 2 ?e = cy.", true), "parse");
        let (sym, vals) = (|n: &str| view.sym(n).unwrap(), assign(&view, "w", b"?e = cy. ?c = 2.", true).unwrap());
        assert_eq!((vals[sym("?c")], vals[sym("?e")], vals[sym("?t")]), (Some(2), Some(2), None));
    }
}
