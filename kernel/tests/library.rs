//! Findings D and E of the 2.0 audit: the library's boundary. Statements built without the parser are checked like
//! parsed ones (spec 2.7), so a shape the grammar forbids is an error, never a panic or a disagreement between a check
//! and a proof; a view is read through accessors and extended only through the static checks; and no public function
//! panics on a value its signature admits, such as an index out of range or a value from another view.
use loreproof_kernel::syntax::{parse_view, Atom, Dom as SDom, Kind, Lit, Located, Op, Pos, Stmt, Term};
use loreproof_kernel::{check, load, verify, Dom, RAtom, Sign, Ty, View, DEFAULT_MAX_WORK, T};

fn at() -> Pos {
    Pos { file: "built".into(), line: 1 }
}

fn located(stmts: Vec<Stmt>) -> Vec<Located> {
    stmts.into_iter().map(|stmt| Located { stmt, at: at() }).collect()
}

fn atom(pred: &str, args: Vec<Term>) -> Atom {
    Atom { pred: pred.into(), args }
}

fn x() -> Term {
    Term::Var("X".into())
}

/// The view `pred p(int). p(1). unknown ?u : int in [0, 3].` with more statements, built by hand.
fn built(more: Vec<Stmt>) -> Result<View, loreproof_kernel::Error> {
    let mut s = vec![
        Stmt::Pred("p".into(), vec!["int".into()], false),
        Stmt::Fact(atom("p", vec![Term::Int(1)])),
        Stmt::Symbol("?u".into(), "int".into(), SDom::Range(0, 3), Kind::Unknown(None)),
    ];
    s.extend(more);
    View::new(located(s))
}

fn guard(l: Vec<(i64, Term)>, r: Vec<(i64, Term)>) -> Stmt {
    Stmt::Constraint("c".into(), vec!["X".into()], vec![Lit::Pos(atom("p", vec![x()])), Lit::Guard(l, Op::Gt, r)])
}

/// Finding D: each shape that used to panic in evaluation, and the guards whose sum a check and a proof read
/// differently, is the error `parse` on entry.
#[test]
fn forbidden_shapes_are_errors() {
    let int = |n| Term::Int(n);
    let shapes = [
        ("fact with a variable", Stmt::Fact(atom("p", vec![x()]))),
        ("fact with _", Stmt::Fact(atom("p", vec![Term::Any]))),
        ("_ in a guard", guard(vec![(1, x())], vec![(1, Term::Any)])),
        ("empty guard side", guard(vec![], vec![(1, int(0))])),
        ("unknown in a rule head", { Stmt::Rule(atom("q", vec![Term::Sym("?u".into())]), vec![Lit::Pos(atom("p", vec![x()]))]) }),
        ("first addend negative", guard(vec![(-1, x())], vec![(1, int(0))])),
        ("sign 0", guard(vec![(1, x()), (0, int(5))], vec![(1, int(0))])),
        ("sign 2", guard(vec![(1, x()), (2, int(5))], vec![(1, int(0))])),
        ("negative literal after the first addend", guard(vec![(1, x()), (1, int(-5))], vec![(1, int(0))])),
        ("offset in a guard", guard(vec![(1, Term::Off("?u".into(), 1))], vec![(1, int(0))])),
        (
            "unknown in a rule body",
            Stmt::Rule(atom("q", vec![x()]), vec![Lit::Pos(atom("p", vec![x()])), Lit::Pos(atom("p", vec![Term::Sym("?u".into())]))]),
        ),
        ("empty body", Stmt::Constraint("c".into(), vec![], vec![])),
        ("bad name", Stmt::Fact(atom("p\nviolation x()", vec![int(1)]))),
        ("reserved name", Stmt::Sort("not".into())),
        ("bad entity", Stmt::Entity("Bob".into(), "s".into())),
        ("bad variable", Stmt::Constraint("c".into(), vec!["x".into()], vec![Lit::Pos(atom("p", vec![Term::Var("x".into())]))])),
        ("bad symbol", Stmt::Symbol("u".into(), "int".into(), SDom::Range(0, 1), Kind::Choice)),
        ("empty domain", Stmt::Symbol("?e".into(), "s".into(), SDom::Set(vec![]), Kind::Choice)),
        ("range on a sort", Stmt::Symbol("?e".into(), "s".into(), SDom::Range(0, 1), Kind::Choice)),
        ("offset out of the grammar", Stmt::Fact(atom("p", vec![Term::Off("?u".into(), i64::MIN)]))),
    ];
    for (what, stmt) in shapes {
        let decls = vec![Stmt::Sort("s".into()), Stmt::Pred("q".into(), vec!["int".into()], false), stmt];
        assert_eq!(built(decls).err().map(|e| e.code), Some("parse"), "{what}");
    }
    // The same statements as the parser makes them are accepted, and check as parsed text does.
    let ok = guard(vec![(1, x()), (-1, int(5))], vec![(1, int(0))]);
    let view = built(vec![ok]).unwrap();
    let text =
        load(&[("t".into(), b"pred p(int). p(1). unknown ?u : int in [0, 3]. constraint c(X) :- p(X), X - 5 > 0.".to_vec())]).unwrap();
    let w = Some(("w", &b"?u = 0."[..]));
    assert_eq!(check(&view, w, None, DEFAULT_MAX_WORK).unwrap().violations, check(&text, w, None, DEFAULT_MAX_WORK).unwrap().violations);
}

/// The unsound case of finding D: `-1 > 0` hand-built with a negative first sign was read as `1 > 0` by the evaluator
/// and as `-1 > 0` by the proof checker, so a check and a proof disagreed. It is rejected; the same comparison as the
/// grammar writes it is read alike by both, through one function.
#[test]
fn a_check_and_a_proof_read_a_sum_alike() {
    let neg = guard(vec![(-1, x())], vec![(1, Term::Int(0))]);
    assert_eq!(built(vec![neg]).err().map(|e| e.code), Some("parse"));
    let view = load(&[("t".into(), b"pred p(int). p(1). constraint c(X) :- p(X), 0 - X > -2.".to_vec())]).unwrap();
    let checked = check(&view, None, None, DEFAULT_MAX_WORK).unwrap();
    assert_eq!(checked.violations.iter().map(|v| v.atom.as_str()).collect::<Vec<_>>(), ["c(1)"]);
    let proof = b"proof v: violation c(1).\n 1: fact p(1).\n 2: derive violation c(1) with X = 1 from 1.\nqed.";
    assert_eq!(verify(&view, "p", proof).unwrap()[0].1, Ok(()));
    let view = load(&[("t".into(), b"pred p(int). p(1). constraint c(X) :- p(X), 0 - X > 0.".to_vec())]).unwrap();
    assert!(check(&view, None, None, DEFAULT_MAX_WORK).unwrap().violations.is_empty());
    assert!(verify(&view, "p", proof).unwrap()[0].1.is_err());
}

/// The layer above adds statements to a view for a hypothetical check without re-parsing text; what it adds is
/// checked with the rest.
#[test]
fn views_grow_through_the_static_checks() {
    let base = load(&[("t".into(), b"pred p(int). pred d(int). d(X) :- p(X). constraint big(X) :- d(X), X > 5.".to_vec())]).unwrap();
    assert!(check(&base, None, None, DEFAULT_MAX_WORK).unwrap().violations.is_empty());
    let more = base.with(located(vec![Stmt::Fact(atom("p", vec![Term::Int(9)]))])).unwrap();
    let c = check(&more, None, None, DEFAULT_MAX_WORK).unwrap();
    assert_eq!(c.violations.iter().map(|v| v.atom.as_str()).collect::<Vec<_>>(), ["big(9)"]);
    assert_eq!(more.statements().len(), base.statements().len() + 1);
    // A fact of a derived predicate, which once made derivation lookups point at wrong rows, is a `type` error.
    assert_eq!(base.with(located(vec![Stmt::Fact(atom("d", vec![Term::Int(9)]))])).err().map(|e| e.code), Some("type"));
    assert_eq!(base.with(located(vec![Stmt::Fact(atom("p", vec![x()]))])).err().map(|e| e.code), Some("parse"));
    assert_eq!(base.with(parse_view("x", b"p(a).").unwrap()).err().map(|e| e.code), Some("name"));
}

/// Finding E: indices out of range and values from another view give `None`, `0` or a marked text, never a panic.
#[test]
fn no_panic_on_values_the_signatures_admit() {
    let view =
        load(&[("t".into(), b"sort s. entity a : s. pred p(s). pred d(s). p(a). d(X) :- p(X). unknown ?u : s in {a}.".to_vec())]).unwrap();
    let other = load(&[("o".into(), b"pred q(int, int, int, int). q(1, 2, 3, 4).".to_vec())]).unwrap();
    let c = check(&view, Some(("w", b"?u = a.")), None, DEFAULT_MAX_WORK).unwrap();
    let m = &c.model;
    let far = RAtom { pred: 999, args: vec![T::Const(-7), T::Sym(999, 3), T::Var(4), T::Any] };
    assert_eq!((m.row(999, 0), m.row(0, 999), m.find(999, &[1]), m.find(0, &[1, 2, 3, 4, 5])), (None, None, None, None));
    assert_eq!((m.round(999, 0), m.round(0, 999), m.count(999)), (None, None, 0));
    assert_eq!((m.ground(&far), m.ground(&RAtom { pred: 0, args: vec![T::Sym(5, 0)] })), (None, None));
    assert!(view.atom(&far).starts_with('#'));
    assert_eq!((view.val(Ty::Sort(0), 999), view.val(Ty::Sort(7), -1)), ("#999".to_string(), "#-1".to_string()));
    assert_eq!(view.term(Ty::Int, T::Sym(999, -2)), "?#-2");
    assert_eq!((view.stratum(999), view.depends(999), view.bits(&far.args)), (None, 0, 0));
    assert!(view.may_match(&far, &far) || !view.may_match(&far, &far));
    for q in other.facts() {
        let _ = (view.atom(q), view.may_match(q, q), View::covers(q, q), m.ground(q), m.find(q.pred, &[1, 2]));
    }
    let huge = Dom::Range(i64::MIN, i64::MAX);
    assert_eq!((huge.size(), huge.values().take(2).collect::<Vec<_>>()), (u64::MAX, vec![i64::MIN, i64::MIN + 1]));
    assert_eq!(Sign::Minus.coef(), -1);
}
