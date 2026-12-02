//! Choice combinations that a contribution makes unreachable (system spec 5.5, 7.2): nothing is checked under them any
//! more, so taking one away is a relaxation, the owner's, whatever made it unreachable. Decided on the effect: the
//! statements that `unreachable` statements read, in each view before and after the contribution, and when those differ,
//! the combinations reachable under each.
use crate::authority::{Class, Reason};
use crate::canon::Canon;
use crate::just::{self, Assignment};
use crate::pipeline::ContEval;
use crate::text::Text;
use loreproof_kernel::syntax::{Atom, Kind, Lit, Located, Pos, Stmt, Term};
use loreproof_kernel::View;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The atoms and the terms of a statement.
fn parts(s: &Stmt) -> (Vec<&Atom>, Vec<&Term>) {
    let mut atoms: Vec<&Atom> = vec![];
    let mut terms: Vec<&Term> = vec![];
    match s {
        Stmt::Fact(a) => atoms.push(a),
        Stmt::Rule(h, _) => atoms.push(h),
        _ => {}
    }
    if let Stmt::Rule(_, b) | Stmt::Unreachable(_, _, b) = s {
        for l in b {
            match l {
                Lit::Pos(a) | Lit::Neg(a) => atoms.push(a),
                Lit::Guard(x, _, y) => terms.extend(x.iter().chain(y).map(|t| &t.1)),
            }
        }
    }
    terms.extend(atoms.iter().flat_map(|a| &a.args));
    (atoms, terms)
}

/// The predicates that `unreachable` statements read, directly or through derived predicates, with the statements that
/// read each and the atoms they read it by.
fn read<'a>(stmts: &[&'a Stmt]) -> BTreeMap<&'a str, (BTreeSet<&'a str>, Vec<&'a Atom>)> {
    let mut rules: HashMap<&str, Vec<&[Lit]>> = HashMap::new();
    let mut todo: Vec<(&str, &Atom)> = vec![];
    let atoms = |b: &'a [Lit]| b.iter().filter_map(|l| if let Lit::Pos(a) | Lit::Neg(a) = l { Some(a) } else { None });
    for s in stmts {
        match s {
            Stmt::Rule(h, b) => rules.entry(&h.pred).or_default().push(b),
            Stmt::Unreachable(n, _, b) => todo.extend(atoms(b).map(|a| (n.as_str(), a))),
            _ => {}
        }
    }
    let mut out: BTreeMap<&str, (BTreeSet<&str>, Vec<&Atom>)> = BTreeMap::new();
    while let Some((n, a)) = todo.pop() {
        let e = out.entry(&a.pred).or_default();
        if e.0.insert(n) {
            todo.extend(rules.get(a.pred.as_str()).into_iter().flatten().flat_map(|b| atoms(b)).map(|x| (n, x)));
        }
        if !e.1.contains(&a) {
            e.1.push(a);
        }
    }
    out
}

/// Base predicate -> the `unreachable` statements that read it, for `coverage`.
pub fn readers(canon: &Canon) -> BTreeMap<String, Vec<String>> {
    let stmts: Vec<&Stmt> = canon.stmts_in("trunk").into_iter().map(|i| &canon.stmts[i].src.stmt).collect();
    let derived: BTreeSet<&str> =
        stmts.iter().filter_map(|s| if let Stmt::Rule(h, _) = s { Some(h.pred.as_str()) } else { None }).collect();
    let by = read(&stmts).into_iter().filter(|(p, _)| !derived.contains(p));
    by.map(|(p, (n, _))| (p.to_string(), n.into_iter().map(str::to_string).collect())).collect()
}

/// What decides which combinations of a view are reachable: its `unreachable` statements, the rules and facts they may
/// read, its `same` statements, and the choices and unknowns among all of these.
fn deciding<'a>(stmts: &[&'a Stmt]) -> Vec<&'a Stmt> {
    let read = read(stmts);
    let same = stmts.iter().any(|s| matches!(s, Stmt::Same(..)));
    let may = |p: &Atom, f: &Atom| {
        p.args.iter().zip(&f.args).all(|(p, f)| match (p, f) {
            (Term::Ent(a), Term::Ent(b)) => a == b || same,
            (Term::Int(a), Term::Int(b)) => a == b,
            _ => true,
        })
    };
    let mut out: Vec<&Stmt> = stmts
        .iter()
        .copied()
        .filter(|s| match s {
            Stmt::Fact(f) => read.get(f.pred.as_str()).is_some_and(|(_, ps)| ps.iter().any(|p| may(p, f))),
            Stmt::Rule(h, _) => read.contains_key(h.pred.as_str()),
            Stmt::Unreachable(..) | Stmt::Same(..) => true,
            _ => false,
        })
        .collect();
    let named: BTreeSet<&str> = out
        .iter()
        .flat_map(|s| parts(s).1)
        .filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u.as_str()) } else { None })
        .collect();
    out.extend(stmts.iter().filter(|s| matches!(s, Stmt::Symbol(u, ..) if named.contains(u.as_str()))));
    out
}

/// The combinations of the choices among some deciding statements, each with whether it is reachable; `Err` with why
/// that was not decided.
fn combinations(all: &[&Stmt], deciding: &[&Stmt]) -> Result<Vec<(Assignment, bool)>, String> {
    let unknown = deciding.iter().find_map(|s| if let Stmt::Symbol(u, _, _, k) = s { (*k != Kind::Choice).then_some(u) } else { None });
    if let Some(u) = unknown {
        return Err(format!("which combinations are reachable depends on {u}"));
    }
    let declares = |s: &&&Stmt| matches!(s, Stmt::Sort(_) | Stmt::Pred(..) | Stmt::Entity(..));
    let mut at = 0;
    let located = all.iter().filter(declares).chain(deciding).map(|s| {
        at += 1;
        Located { stmt: (*s).clone(), at: Pos { file: "reach".into(), line: at } }
    });
    let view = View::new(located.collect()).map_err(|e| e.msg)?;
    if just::combinations(&view) > just::COMBINATIONS {
        return Err(format!("there are more than {} combinations", just::COMBINATIONS));
    }
    let mut out = vec![];
    let each = just::each(&view, &BTreeMap::new(), &mut |a, _, reachable| {
        out.push((a.clone(), reachable));
        Ok(())
    });
    each.map_err(|e| e.msg)?;
    Ok(out)
}

/// The reasons a contribution is the owner's because, in some continuity, a choice combination that was reachable before
/// it is not after it, or because that was not decided though what `unreachable` statements read there changed. A
/// combination of a choice that is new extends those of the others, and was reachable when what it extends was. `bases`
/// is the continuity whose view each had before.
pub fn lost(canon: &Canon, cand: &Canon, added: &[usize], bases: &BTreeMap<String, String>, evals: &[ContEval]) -> Vec<Reason> {
    let mut out: Vec<Reason> = vec![];
    let has = |s: &Stmt| matches!(s, Stmt::Unreachable(..));
    if !canon.stmts_in("trunk").into_iter().any(|i| has(&canon.stmts[i].src.stmt)) {
        return out;
    }
    for ev in evals {
        let Some(base) = bases.get(&ev.name) else { continue };
        let built = canon.build(base, false, &BTreeSet::new());
        let before: Vec<&Stmt> = built.statements().collect();
        let after: Vec<&Stmt> = ev.view.statements().iter().map(|l| &l.stmt).collect();
        let (db, da) = (deciding(&before), deciding(&after));
        let texts = |d: &[&Stmt]| d.iter().map(|s| s.text()).collect::<BTreeSet<String>>();
        let (tb, ta) = (texts(&db), texts(&da));
        if tb == ta {
            continue;
        }
        let shared = |d: &[&Stmt]| -> BTreeSet<String> {
            d.iter().filter_map(|s| if let Stmt::Symbol(u, ..) = s { Some(u.clone()) } else { None }).collect()
        };
        let shared: BTreeSet<String> = shared(&db).intersection(&shared(&da)).cloned().collect();
        let on = |a: &Assignment| -> Assignment { a.iter().filter(|(c, _)| shared.contains(c)).cloned().collect() };
        let why = match (combinations(&before, &db), combinations(&after, &da)) {
            (Ok(b), Ok(a)) => {
                let was: BTreeSet<Assignment> = b.iter().filter(|x| x.1).map(|x| on(&x.0)).collect();
                let gone: Vec<&Assignment> = a.iter().filter(|x| !x.1 && was.contains(&on(&x.0))).map(|x| &x.0).collect();
                let Some(first) = gone.first() else { continue };
                let first = first.iter().map(|(c, v)| format!("{c}={v}")).collect::<Vec<_>>().join(", ");
                format!(
                    "makes {} choice combination(s) of {} unreachable that were reachable, such as {first}: nothing is checked under them any more (a relaxation, the owner's)",
                    gone.len(),
                    ev.name
                )
            }
            (Err(e), _) | (_, Err(e)) => format!(
                "an unreachable statement may read this in {}, and that every choice combination stays reachable was not decided ({e}): classed as a relaxation (the owner's)",
                ev.name
            ),
        };
        let mine = added.iter().map(|&i| &cand.stmts[i].src).filter(|s| ta.contains(&s.text) && !tb.contains(&s.text));
        let mut rs: Vec<Reason> =
            mine.map(|s| Reason { class: Class::C, line: s.line, statement: s.text.clone(), reason: why.clone() }).collect();
        if rs.is_empty() {
            rs.push(Reason { class: Class::C, line: 0, statement: format!("choice combinations of {}", ev.name), reason: why });
        }
        rs.retain(|r| !out.iter().any(|o| o.line == r.line && o.statement == r.statement));
        out.extend(rs);
    }
    out
}
