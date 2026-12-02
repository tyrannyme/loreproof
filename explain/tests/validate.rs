//! Every justification the explainer gives on the kernel's generated views (`kernel/src/reuse_tests.rs`) is checked
//! here independently of how it was found (explain spec 4): a rule or constraint node is an instance of its statement
//! under its binding, whose positive atoms are children that hold in the model, whose negated atoms are absent
//! patterns with no match and whose guards hold; every fact node is a base fact of the model with its sources; a
//! derived atom is expanded once in the whole output and `seen` afterwards only.
use loreproof_explain::{Justifier, Node};
use loreproof_kernel::{check, load, sum, Model, RAtom, RLit, Val, DEFAULT_MAX_WORK, T};
use std::collections::HashSet;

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

/// The atom's values when it is ground.
fn values(a: &RAtom) -> Vec<Val> {
    a.args.iter().map(|t| if let T::Const(c) = t { *c } else { panic!("not ground") }).collect()
}

/// Checks the trees of all violations, in order, with one justifier; returns the number of rule nodes.
fn validate(m: &Model) -> usize {
    let view = m.view();
    let (mut expanded, mut rules) = (HashSet::new(), 0);
    let mut j = Justifier::new(m, DEFAULT_MAX_WORK);
    let heads: Vec<(usize, u32)> = (0..view.preds().len())
        .filter(|&p| view.preds()[p].constraint && !view.preds()[p].unreachable)
        .flat_map(|p| (0..m.count(p)).map(move |r| (p, r)))
        .collect();
    for (p, r) in heads {
        let t = j.tree(p, r).unwrap();
        let mut todo = vec![0];
        while let Some(i) = todo.pop() {
            match &t.nodes[i] {
                Node::Rule { rule, atom, binding, body } => {
                    rules += 1;
                    assert!(expanded.insert(atom.clone()), "expanded twice: {}", view.atom(atom));
                    let r = &m.rules()[*rule];
                    let env: Vec<Val> = r
                        .vars
                        .iter()
                        .map(|(n, ty)| {
                            let v = &binding.iter().find(|b| &b.0 == n).unwrap().1;
                            if ty.numeric() {
                                v.parse().unwrap()
                            } else {
                                view.ent(v).unwrap() as Val
                            }
                        })
                        .collect();
                    let sub = |a: &RAtom| RAtom {
                        pred: a.pred,
                        args: a.args.iter().map(|t| if let T::Var(x) = t { T::Const(env[*x]) } else { *t }).collect(),
                    };
                    assert_eq!(sub(&r.head), *atom);
                    assert_eq!(body.len(), r.body.len());
                    for (l, &c) in r.body.iter().zip(body) {
                        let val = |t: T| {
                            if let T::Var(x) = t {
                                env[x]
                            } else if let T::Const(c) = t {
                                c
                            } else {
                                panic!()
                            }
                        };
                        match (l, &t.nodes[c]) {
                            (RLit::Pos(a), Node::Rule { atom: k, .. } | Node::Fact { atom: k, .. } | Node::Seen { atom: k }) => {
                                let want = sub(a);
                                assert!(want.pred == k.pred && want.args.iter().zip(&k.args).all(|(w, k)| *w == T::Any || w == k));
                                assert!(m.find(k.pred, &values(k)).is_some(), "{} does not hold", view.atom(k));
                            }
                            (RLit::Neg(a), Node::Absent { pattern, .. }) => {
                                assert_eq!(sub(a), *pattern);
                                let present = (0..m.count(a.pred)).any(|r| {
                                    pattern.args.iter().zip(m.row(a.pred, r).unwrap()).all(|(t, v)| *t == T::Any || *t == T::Const(*v))
                                });
                                assert!(!present, "{} is present", view.atom(pattern));
                            }
                            (RLit::Guard(a, op, b, _), Node::Guard { .. }) => assert!(op.holds(sum(a, val).unwrap(), sum(b, val).unwrap())),
                            (l, n) => panic!("{l:?} against {n:?}"),
                        }
                    }
                    // Children in output order, depth first.
                    todo.extend(body.iter().rev());
                }
                Node::Fact { atom, sources } => {
                    assert!(!view.preds()[atom.pred].derived && m.find(atom.pred, &values(atom)).is_some());
                    assert!(!sources.is_empty() && sources.iter().all(|s| m.ground(s).as_ref() == Some(atom)));
                }
                Node::Seen { atom } if i > 0 => assert!(expanded.contains(atom), "seen before expanded: {}", view.atom(atom)),
                Node::Guard { .. } | Node::Absent { .. } => {}
                n => panic!("unexpected {n:?}"),
            }
        }
    }
    rules
}

#[test]
fn justifications_are_valid() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut views, mut rules) = (0, 0);
    while views < 600 {
        let text = view_text(&mut rng);
        let Ok(view) = load(&[("g.lore".into(), text.clone().into_bytes())]) else { continue };
        views += 1;
        let w = format!("?u = {}.", rng.below(3));
        let (mut files, view) = (vec![String::new()], &view);
        for &c in view.choices() {
            let sym = &view.syms()[c];
            files = files
                .into_iter()
                .flat_map(|f| sym.dom.values().map(move |v| format!("{f}{} = {}. ", sym.name, view.val(sym.ty, v))))
                .collect();
        }
        for file in files {
            if let Ok(c) = check(view, Some(("w", w.as_bytes())), Some(("c", file.as_bytes())), DEFAULT_MAX_WORK) {
                rules += validate(&c.model);
            }
        }
    }
    assert!(rules >= 1000, "{rules}");
}
