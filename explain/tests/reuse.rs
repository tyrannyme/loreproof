//! The two evaluation strategies of kernel spec 3.5 give the same explanations: on the kernel's generated views
//! (`kernel/src/reuse_tests.rs`, whose generator this repeats), the JSON output with every fact, justification and
//! flag is the same whether what no choice affects is evaluated once or under each assignment, for the check over
//! every assignment and for each assignment through a choices file. Explanations depend on the model's rows and
//! rounds, which the kernel's test compares; this one compares what the explainer makes of them.
use loreproof_explain::check_json;
use loreproof_kernel::{check_with, load, Strategy, View, DEFAULT_MAX_WORK};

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

/// Every choice assignment of the view as a choices file, in the order of spec 3.5.
fn assignments(view: &View) -> Vec<String> {
    let mut out = vec![String::new()];
    for &c in view.choices() {
        let sym = &view.syms()[c];
        out = out
            .into_iter()
            .flat_map(|file| sym.dom.values().map(move |v| format!("{file}{} = {}. ", sym.name, view.val(sym.ty, v))))
            .collect();
    }
    out
}

#[test]
fn reuse_and_afresh_explain_alike() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut views, mut explained) = (0, 0);
    while views < 600 {
        let text = view_text(&mut rng);
        let Ok(view) = load(&[("g.lore".into(), text.clone().into_bytes())]) else { continue };
        views += 1;
        let w = format!("?u = {}.", rng.below(3));
        // An error compares by code: its message may name another rule (kernel spec 3.5).
        let json = |c: Option<&str>, s| {
            let r = check_with(&view, Some(("w", w.as_bytes())), c.map(|c| ("c", c.as_bytes())), DEFAULT_MAX_WORK, s);
            r.as_ref().err().map_or_else(|| check_json(&r, c.is_some(), DEFAULT_MAX_WORK).0, |e| e.code.to_string())
        };
        let all = json(None, Strategy::Reuse);
        assert_eq!(all, json(None, Strategy::Afresh), "{text}{w}");
        explained += usize::from(all.contains("\"kind\": \"rule\""));
        for file in assignments(&view) {
            assert_eq!(json(Some(&file), Strategy::Reuse), json(Some(&file), Strategy::Afresh), "{text}{w}\n{file}");
        }
    }
    assert!(explained >= 50, "{explained}");
}
