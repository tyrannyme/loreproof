//! The two evaluation strategies of spec 3.5 agree on generated views: evaluating once what no choice can affect
//! (`Strategy::Reuse`) and evaluating everything under each assignment (`Strategy::Afresh`), through `check_with` and
//! assignment by assignment through `eval::evaluate`, a chain of models against models made afresh. The views put
//! choices in facts, in constraint and `unreachable` bodies, in `before` facts and under negation, with recursion
//! through affected and unaffected predicates, and sometimes an overflow. Some terms are offset terms, one of which
//! overflows under one value of `?c` only, and some views make `a` and `b` one entity. The explainer's tests compare
//! the two strategies' explanations on the same views.
use crate::eval::{evaluate, Model, Part};
use crate::output::check_text;
use crate::{check_with, load, witness, Checked, Error, Strategy, Val, View, DEFAULT_MAX_WORK, ON_CHOICE};

/// xorshift64*: a fixed seed gives the same views on every run.
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n
    }
    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }
}

const DECLS: &str = "sort s. entity a : s. entity b : s.\n\
    pred e(int, int). pred f(int). pred g(s). pred h(int).\n\
    pred p(int). pred q(int). pred w(int). pred r(int, int). pred t(s).\n\
    choice ?c : int in [0, 2]. choice ?d : s in {a, b}. choice ?k : time in [0, 1]. unknown ?u : int in [0, 2].\n";

/// A random view over `DECLS`: some facts, rules, constraints and `unreachable` statements.
fn view_text(rng: &mut Rng) -> String {
    let int = ["0", "1", "2", "?c", "?u", "?c + 1", "?u - 2"];
    let (ent, time) = (["a", "b", "?d"], ["0", "1", "2", "?k", "?k + 1"]);
    let mut s = String::from(DECLS);
    for _ in 0..3 + rng.below(6) {
        s += &match rng.below(10) {
            0 | 1 => format!("e({}, {}).\n", rng.pick(&int), rng.pick(&int)),
            2 => format!("f({}).\n", rng.pick(&int)),
            3 => format!("g({}).\n", rng.pick(&ent)),
            4 | 5 => format!("h({}).\n", rng.pick(&int)),
            6 | 7 => format!("before({}, {}, {}).\n", rng.pick(&time), rng.pick(&time), rng.pick(&["0", "1", "?c", "?u"])),
            8 if rng.below(4) == 0 => "f(?c + 9223372036854775806).\n".into(),
            8 => "h(9223372036854775807).\n".into(),
            _ => "same b = a.\n".into(),
        };
    }
    let (derived, unary) = (["p", "q", "w"], ["f", "h", "p", "q", "w"]);
    for _ in 0..2 + rng.below(6) {
        let (d, b, c) = (rng.pick(&derived), rng.pick(&unary), rng.pick(&unary));
        s += &match rng.below(10) {
            0 => format!("{d}(X) :- {b}(X).\n"),
            1 => format!("{d}(X) :- {b}(X), not {c}(X).\n"),
            2 => format!("{d}(Y) :- {b}(X), e(X, Y).\n"),
            3 => format!("{d}(X) :- {b}(X), X + 1 > 1.\n"),
            4 => "r(X, Y) :- e(X, Y).\nr(X, Z) :- r(X, Y), e(Y, Z).\n".into(),
            5 => format!("{d}(X) :- r(X, _), not {b}(X).\n"),
            6 => format!("t(E) :- g(E), {b}(_).\n"),
            7 => format!("{d}(X) :- {b}(X), not t(a).\n"),
            8 => format!("{d}(X) :- {b}(X), {c}(X).\n"),
            _ => format!("{d}(1) :- not {b}(2), g(_).\n"),
        };
    }
    for i in 0..1 + rng.below(3) {
        let (b, c) = (rng.pick(&unary), rng.pick(&unary));
        s += &match rng.below(8) {
            0 => format!("constraint c{i}(X) :- {b}(X), X = ?c.\n"),
            1 => format!("constraint c{i}(X) :- {b}(X), not {c}(X).\n"),
            2 => format!("constraint c{i}() :- not t(?d).\n"),
            3 => format!("constraint c{i}(X, Y) :- r(X, Y), X >= Y.\n"),
            4 => format!("constraint c{i}(X) :- {b}(X), X + ?k > 2.\n"),
            5 => format!("constraint c{i}(X) :- {b}(X), not e(X, ?c).\n"),
            6 => format!("constraint c{i}(E) :- t(E), E != ?d.\n"),
            _ => format!("constraint c{i}(X) :- {b}(X), X > 1.\n"),
        };
    }
    for i in 0..rng.below(3) {
        let b = rng.pick(&unary);
        s += &match rng.below(6) {
            0 => "unreachable u{i}() :- f(?c), ?k = 1.\n".replace("{i}", &i.to_string()),
            1 => format!("unreachable u{i}(X) :- {b}(X), X < ?c.\n"),
            2 => format!("unreachable u{i}() :- not g(?d).\n"),
            3 => format!("unreachable u{i}() :- {b}(?u).\n"),
            4 => format!("unreachable u{i}(X) :- {b}(X), X = 2.\n"),
            _ => format!("unreachable u{i}() :- {b}(?c), not t(?d).\n"),
        };
    }
    s
}

/// What a result says, for comparison: the error code (messages may name another rule), or the whole text output
/// with every fact of the model and the round of each.
fn shown(r: &Result<Checked, Error>) -> String {
    match r {
        Err(e) => format!("error {}", e.code),
        Ok(c) => format!("{}{}/{} {:?}", check_text(r.as_ref(), true), c.reachable, c.assignments, rounds(&c.model)),
    }
}

/// Every fact's predicate, values and round, in row order.
fn rounds(m: &Model) -> Vec<(usize, Vec<Val>, u32)> {
    let preds = 0..m.view().preds().len();
    preds.flat_map(|p| (0..m.count(p)).map(move |r| (p, m.row(p, r).unwrap().to_vec(), m.round(p, r).unwrap()))).collect()
}

/// A model as a check under a choices file would report it.
fn as_checked(m: Model) -> Result<Checked, Error> {
    let all: Vec<usize> = (0..m.view().preds().len()).filter(|&p| m.view().preds()[p].constraint).collect();
    let mut heads = m.heads(&all, &mut { u64::MAX })?;
    heads.sort_by(|a, b| a.atom.cmp(&b.atom));
    let (unreachable, mut violations): (Vec<_>, Vec<_>) = heads.into_iter().partition(|v| m.view().preds()[v.pred].unreachable);
    if !unreachable.is_empty() {
        violations.clear();
    }
    Ok(Checked { model: m, violations, all: false, unreachable, reachable: 0, assignments: 1 })
}

/// Every choice assignment of the view, in the order of spec 3.5, as values by symbol index and as a choices file.
fn assignments(view: &View, wit: &[Val]) -> Vec<(Vec<Val>, String)> {
    let mut out = vec![(wit.to_vec(), String::new())];
    for &c in view.choices() {
        let sym = &view.syms()[c];
        out = out
            .into_iter()
            .flat_map(|(vals, file)| {
                sym.dom.values().map(move |v| {
                    let mut vals = vals.clone();
                    vals[c] = v;
                    (vals, format!("{file}{} = {}. ", sym.name, view.val(sym.ty, v)))
                })
            })
            .collect();
    }
    out
}

#[test]
fn reuse_and_afresh_agree_on_generated_views() {
    let vary = |v: &View, p: usize| v.depends(p) & ON_CHOICE != 0;
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut views, mut seen) = (0, std::collections::BTreeMap::<&str, usize>::new());
    while views < 600 {
        let text = view_text(&mut rng);
        let Ok(view) = load(&[("g.lore".into(), text.clone().into_bytes())]) else { continue };
        views += 1;
        let w = format!("?u = {}.", rng.below(3));
        let wit: Vec<Val> = witness::assign(&view, "w", w.as_bytes(), false).unwrap().into_iter().map(Option::unwrap_or_default).collect();
        let n_affected = (0..view.preds().len()).filter(|&p| vary(&view, p) && !view.preds()[p].constraint).count();
        let (fixed, varying) = (Part::new(&view, |p| !vary(&view, p)), Part::new(&view, |p| vary(&view, p)));
        let (none, all) = (Part::new(&view, |_| false), Part::new(&view, |_| true));
        // Every assignment checked: the status, the reported assignment, violations, model and counts agree.
        let run = |s| check_with(&view, Some(("w", w.as_bytes())), None, DEFAULT_MAX_WORK, s);
        let (reuse, afresh) = (run(Strategy::Reuse), run(Strategy::Afresh));
        assert_eq!(shown(&reuse), shown(&afresh), "{text}{w}");
        *seen
            .entry(match &reuse {
                Err(e) => e.code,
                Ok(c) if c.reachable < c.assignments && c.all => "skipped",
                Ok(c) if c.all => "consistent",
                Ok(_) => "violations",
            })
            .or_default() += 1;
        if n_affected > 0 && n_affected < 5 {
            *seen.entry("mixed").or_default() += 1;
        }
        // Each assignment, as a chain of reevaluations, against evaluating afresh; and through a choices file.
        let mut prev = None;
        for (vals, file) in assignments(&view, &wit) {
            let mut work = DEFAULT_MAX_WORK;
            let plain = evaluate(&view, None, &vals, &none, &all, &mut work, u64::MAX).and_then(as_checked);
            let chained = evaluate(&view, prev.take(), &vals, &fixed, &varying, &mut work, u64::MAX).and_then(as_checked);
            assert_eq!(shown(&chained), shown(&plain), "{text}{w}\n{file}");
            prev = chained.ok().map(|c| c.model);
            let one = |s| check_with(&view, Some(("w", w.as_bytes())), Some(("c", file.as_bytes())), DEFAULT_MAX_WORK, s);
            assert_eq!(shown(&one(Strategy::Reuse)), shown(&one(Strategy::Afresh)), "{text}{w}\n{file}");
        }
    }
    // The generator reaches every kind of outcome, and views where choices affect some predicates but not all.
    for kind in ["consistent", "violations", "skipped", "unreachable", "overflow", "mixed"] {
        assert!(seen.get(kind).copied().unwrap_or(0) >= 10, "{kind}: {seen:?}");
    }
}
