//! Choices through the library (spec 3.5): the check over every assignment against a brute force over choices files,
//! the shared work budget, the assignment limit, and flags and justifications under a reported assignment.
use loreproof_kernel::{check, load, Checked, Justifier, Node, View, DEFAULT_MAX_WORK};

fn view(src: &str) -> View {
    load(&[("v.lore".into(), src.as_bytes().to_vec())]).unwrap()
}

/// Every choice assignment as a choices file, in the order of spec 3.5, built independently of the kernel's odometer.
fn assignments(names: &[&str], values: &[&[&str]]) -> Vec<String> {
    let mut out = vec![String::new()];
    for (n, vs) in names.iter().zip(values) {
        out = out.iter().flat_map(|prefix| vs.iter().map(move |v| format!("{prefix}{n} = {v}. "))).collect();
    }
    out
}

/// For each view, `check` without a choices file reports the first assignment, in order, that `check` with a choices
/// file finds violated, with the same violations; or `all` when there is none.
#[test]
fn the_check_over_all_assignments_is_the_first_violated_one() {
    // Choice names sorted bytewise, values in the order of spec 3.5.
    let names = ["?a_b", "?ab", "?e"];
    let values: [&[&str]; 3] = [&["-1", "0", "1"], &["1", "2"], &["b_", "ba", "zed"]];
    let decls = "sort s. entity zed : s. entity ba : s. entity b_ : s. pred p(int). pred q(int). pred r(s).\n\
                 choice ?e : s in {zed, b_, ba}. choice ?ab : int in [1, 2]. choice ?a_b : int in [-1, 1].\n\
                 p(?a_b). q(?ab). r(?e).";
    let constraints = [
        "constraint c() :- p(X), q(Y), X + Y > 5.",
        "constraint c(X, Y) :- p(X), q(Y), X = 0, Y = 2.",
        "constraint c(E) :- r(E), p(1), E != b_.",
        "constraint c(Y) :- q(Y), not p(-1), not r(ba).",
        "constraint c() :- r(zed), ?ab < ?a_b + 1.",
        "constraint c(X) :- p(X), q(X).",
    ];
    for con in constraints {
        let v = view(&format!("{decls}\n{con}"));
        let all = check(&v, None, None, DEFAULT_MAX_WORK).unwrap();
        let first = assignments(&names, &values).into_iter().find_map(|a| {
            let one = check(&v, None, Some(("c", a.as_bytes())), DEFAULT_MAX_WORK).unwrap();
            assert!(!one.all);
            (!one.violations.is_empty()).then_some((one.model.choices(), one.violations))
        });
        match first {
            Some((choices, violations)) => {
                assert!(!all.all, "{con}");
                assert_eq!((all.model.choices(), all.violations), (choices, violations), "{con}");
            }
            None => assert!(all.all && all.violations.is_empty(), "{con}"),
        }
    }
}

#[test]
fn the_work_budget_is_shared_and_the_limit_counts_assignments() {
    // About 110 bindings per assignment: one assignment fits in 1,000, all hundred do not.
    let facts: String = (0..10).map(|i| format!("p({i}). ")).collect();
    let v = view(&format!("pred p(int). {facts}\nchoice ?c : int in [1, 100].\nconstraint c() :- p(X), p(Y), X + Y > 100 + ?c."));
    assert!(check(&v, None, Some(("c", b"?c = 7.")), 1000).is_ok());
    let e = check(&v, None, None, 1000).err().unwrap();
    assert_eq!(e.code, "resource");
    assert!(e.msg.ends_with("(choices ?c=10)"), "{}", e.msg);
    assert!(check(&v, None, None, DEFAULT_MAX_WORK).unwrap().all);
    // More than 1,000,000 assignments: `resource` before any evaluation, whatever the budget. A choices file names one
    // assignment, so the limit does not apply to it.
    let big = view("pred p(int). choice ?a : int in [1, 1000]. choice ?b : int in [0, 1000]. p(?a). constraint c() :- p(1).");
    assert_eq!(check(&big, None, None, DEFAULT_MAX_WORK).err().unwrap().code, "resource");
    let one = check(&big, None, Some(("c", b"?a = 1000. ?b = 0.")), DEFAULT_MAX_WORK).unwrap();
    assert!(one.violations.is_empty() && !one.all);
    let full = view("choice ?a : int in [-9223372036854775808, 9223372036854775807].");
    assert_eq!(check(&full, None, None, DEFAULT_MAX_WORK).err().unwrap().code, "resource");
}

#[test]
fn flags_and_justifications_under_the_reported_assignment() {
    let v = view(
        "sort s. entity a : s. entity b : s. pred p(s). pred q(s). pred lim(int). pred n(int).\n\
         unknown ?u : int in [0, 9]. choice ?c : s in {a, b}. choice ?d : int in [3, 6].\n\
         p(a). q(?c). closed q(_). lim(5). n(?u). n(?d).\n\
         constraint absent_q(X) :- p(X), not q(X).\n\
         constraint under(L) :- lim(L), L < ?d.\n\
         constraint at(N) :- n(N), N = 4.",
    );
    let Checked { model, violations, all } = check(&v, Some(("w", b"?u = 4.")), None, DEFAULT_MAX_WORK).unwrap();
    // (?c, ?d) = (a, 3) gives at(4) through n(?u) alone: a violation that needs an unknown, not a choice.
    assert!(!all);
    assert_eq!(model.choices(), [("?c".to_string(), "a".to_string()), ("?d".to_string(), "3".to_string())]);
    let atoms: Vec<&str> = violations.iter().map(|x| x.atom.as_str()).collect();
    assert_eq!(atoms, ["at(4)"]);
    let mut j = Justifier::new(&model);
    let f = j.flags(violations[0].pred, violations[0].row);
    assert!(f.witness_dependent && !f.choice_dependent);
    // Under (b, 6) every constraint is violated; nodes show the choices as written.
    let Checked { model, violations, .. } = check(&v, Some(("w", b"?u = 4.")), Some(("c", b"?c = b. ?d = 6.")), DEFAULT_MAX_WORK).unwrap();
    let mut j = Justifier::new(&model);
    let mut seen = vec![];
    for x in &violations {
        let f = j.flags(x.pred, x.row);
        let t = j.tree(x.pred, x.row);
        let Node::Rule { body, .. } = &t.nodes[0] else { panic!() };
        let written: Vec<String> = body
            .iter()
            .map(|&i| match &t.nodes[i] {
                Node::Absent { written, .. } => format!("not {}", v.atom(written)),
                Node::Guard { written: (l, op, r, e), .. } => v.guard_text(l, *op, r, *e),
                Node::Fact { sources, .. } => sources.iter().map(|s| v.atom(s)).collect::<Vec<_>>().join("|"),
                n => n.text(&v),
            })
            .collect();
        seen.push((x.atom.clone(), f.witness_dependent, f.choice_dependent, written.join(", ")));
    }
    let want = [
        ("absent_q(a)", false, true, "p(a), not q(a)"),
        ("at(4)", true, false, "n(?u), 4 = 4"),
        ("under(5)", false, true, "lim(5), 5 < ?d"),
    ];
    let got: Vec<(&str, bool, bool, &str)> = seen.iter().map(|s| (s.0.as_str(), s.1, s.2, s.3.as_str())).collect();
    assert_eq!(got, want);
}
