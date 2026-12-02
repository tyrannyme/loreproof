//! Validation of witness and choices files (spec 3.1, 3.5), their application to facts and constraint bodies
//! (spec 3.2), and the replacement of choices by their values in a view and in proofs (spec 4.4).
use crate::check::{RAtom, RLit, Rule, Sign, Val, View, ON_CHOICE, ON_UNKNOWN, T};
use crate::syntax::{parse_witness, Atom, Kind, Lit, Located, Proof, Step, Stmt, Term};
use crate::Error;

/// Validates a witness file (`choices` false) or a choices file (`choices` true) against the view: it assigns every
/// unknown (or every choice) exactly once, within its domain, and nothing else. Returns the values by symbol index,
/// `None` for the symbols of the other kind.
pub fn assign(view: &View, file: &str, src: &[u8], choices: bool) -> Result<Vec<Option<Val>>, Error> {
    let (bit, kind) = if choices { (ON_CHOICE, "choice") } else { (ON_UNKNOWN, "unknown") };
    let mut vals: Vec<Option<Val>> = vec![None; view.syms().len()];
    let bad = |line: usize, msg: String| Err(Error::at("witness", file, line, msg));
    for (u, value, at) in parse_witness(file, src)? {
        let Some(k) = view.sym(&u).filter(|&k| view.syms()[k].bit() == bit) else {
            return bad(at, format!("{u} is not a declared {kind}"));
        };
        if vals[k].is_some() {
            return bad(at, format!("{u} is assigned twice"));
        }
        let unk = &view.syms()[k];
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
    match (0..vals.len()).find(|&k| vals[k].is_none() && view.syms()[k].bit() == bit) {
        Some(k) => bad(0, format!("{} is not assigned", view.syms()[k].name)),
        None => Ok(vals),
    }
}

/// Replaces unknowns and choices by their values, plus their offsets; `None` when that overflows (spec 2.3).
pub(crate) fn ground_term(t: T, wit: &[Val]) -> Option<T> {
    match t {
        T::Sym(u, n) => wit[u].checked_add(n).map(T::Const),
        t => Some(t),
    }
}

/// An atom with its unknowns and choices replaced by their values; `None` when an offset overflows.
pub(crate) fn ground_atom(a: &RAtom, wit: &[Val]) -> Option<RAtom> {
    Some(RAtom { pred: a.pred, args: a.args.iter().map(|t| ground_term(*t, wit)).collect::<Option<_>>()? })
}

/// A rule or constraint with its unknowns and choices replaced by their values; `overflow` when an offset overflows.
pub(crate) fn ground_rule(r: &Rule, wit: &[Val]) -> Result<Rule, Error> {
    let overflow = || Error::at("overflow", &r.at.file, r.at.line, "an offset term overflows under these values".into());
    let side = |s: &[(Sign, T)]| s.iter().map(|(k, t)| Some((*k, ground_term(*t, wit)?))).collect::<Option<_>>();
    let body = r
        .body
        .iter()
        .map(|l| match l {
            RLit::Pos(a) => Some(RLit::Pos(ground_atom(a, wit)?)),
            RLit::Neg(a) => Some(RLit::Neg(ground_atom(a, wit)?)),
            RLit::Guard(a, op, b, e) => Some(RLit::Guard(side(a)?, *op, side(b)?, *e)),
        })
        .collect::<Option<_>>()
        .ok_or_else(overflow)?;
    Ok(Rule { head: r.head.clone(), body, vars: r.vars.clone(), at: r.at.clone(), stmt: r.stmt })
}

type Fixed<X> = Result<X, String>;

/// A term with a choice replaced by its value from `given` (`assign` of a choices file), plus its offset; any other
/// term as it is. An offset that overflows is an error (spec 2.1). An offset on an entity-valued choice is left for
/// the static checks or the proof checker to reject: it names a choice that the fixed view no longer declares.
fn fix_term(view: &View, given: &[Option<Val>], t: &Term) -> Fixed<Term> {
    let (u, n) = match t {
        Term::Sym(u) => (u, None),
        Term::Off(u, n) => (u, Some(*n)),
        _ => return Ok(t.clone()),
    };
    Ok(match view.sym(u).and_then(|k| Some((view.syms()[k].ty, given[k]?))) {
        Some((ty, v)) if ty.numeric() => Term::Int(v.checked_add(n.unwrap_or(0)).ok_or(format!("{u} plus {} overflows", n.unwrap_or(0)))?),
        Some((_, v)) if n.is_none() => Term::Ent(view.entities()[v as usize].0.clone()),
        _ => t.clone(),
    })
}

fn fix_atom(view: &View, given: &[Option<Val>], a: &Atom) -> Fixed<Atom> {
    Ok(Atom { pred: a.pred.clone(), args: a.args.iter().map(|t| fix_term(view, given, t)).collect::<Fixed<_>>()? })
}

fn fix_body(view: &View, given: &[Option<Val>], body: &[Lit]) -> Fixed<Vec<Lit>> {
    let side = |s: &[(i64, Term)]| s.iter().map(|(k, t)| Ok((*k, fix_term(view, given, t)?))).collect::<Fixed<_>>();
    body.iter()
        .map(|l| match l {
            Lit::Pos(a) => Ok(Lit::Pos(fix_atom(view, given, a)?)),
            Lit::Neg(a) => Ok(Lit::Neg(fix_atom(view, given, a)?)),
            Lit::Guard(a, op, b) => Ok(Lit::Guard(side(a)?, *op, side(b)?)),
        })
        .collect()
}

/// The view's statements with every choice replaced by its value from `given` (`assign` of a choices file) and the
/// choice declarations left out (spec 4.4): a view without choices once checked again. Rules hold no choices.
pub(crate) fn fix_view(view: &View, given: &[Option<Val>]) -> Result<Vec<Located>, Error> {
    let fix = |s: &Stmt| match s {
        Stmt::Fact(a) => Ok(Stmt::Fact(fix_atom(view, given, a)?)),
        Stmt::Constraint(n, vs, b) => Ok(Stmt::Constraint(n.clone(), vs.clone(), fix_body(view, given, b)?)),
        Stmt::Unreachable(n, vs, b) => Ok(Stmt::Unreachable(n.clone(), vs.clone(), fix_body(view, given, b)?)),
        s => Ok(s.clone()),
    };
    let kept = view.statements().iter().filter(|l| !matches!(l.stmt, Stmt::Symbol(.., Kind::Choice)));
    kept.map(|l| Ok(Located { stmt: fix(&l.stmt).map_err(|m| Error::at("overflow", &l.at.file, l.at.line, m))?, at: l.at.clone() }))
        .collect()
}

/// A proof with every choice of the view replaced by its value from `given` (spec 4.4); `file` names the proof file in
/// the error for an offset that overflows.
pub(crate) fn fix_proof(view: &View, given: &[Option<Val>], p: &Proof, file: &str) -> Result<Proof, Error> {
    let fixed = || -> Fixed<Proof> {
        let atom = |a: &Atom| fix_atom(view, given, a);
        let steps = p
            .steps
            .iter()
            .map(|s| match s {
                Step::Fact(a) => Ok(Step::Fact(atom(a)?)),
                Step::Absent(a) => Ok(Step::Absent(atom(a)?)),
                Step::Derive { violation, atom: a, with, from, using } => Ok(Step::Derive {
                    violation: *violation,
                    atom: atom(a)?,
                    with: with.iter().map(|(x, t)| Ok((x.clone(), fix_term(view, given, t)?))).collect::<Fixed<_>>()?,
                    from: from.clone(),
                    using: using.iter().map(atom).collect::<Fixed<_>>()?,
                }),
            })
            .collect::<Fixed<_>>()?;
        Ok(Proof { name: p.name.clone(), violation: p.violation, goal: atom(&p.goal)?, steps })
    };
    fixed().map_err(|m| Error::at("overflow", file, 0, format!("proof {}: {m}", p.name)))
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
