//! Justifications and flags (explain spec 2) through the library: closure coverage, witness and choice dependence,
//! `seen` sharing, and the nodes' structured forms.
use loreproof_explain::{guard_text, Justifier, Node, Tree};
use loreproof_kernel::{check, load, Checked, View, DEFAULT_MAX_WORK};

fn load_str(src: &str) -> View {
    load(&[("t.lore".into(), src.as_bytes().to_vec())]).unwrap()
}

fn view(src: &str) -> View {
    load_str(src)
}

const V: &str = "sort p. entity a : p. entity b : p. entity c : p.\n\
    pred e(p, p). pred t(p, p). pred banned(p). pred knight(p). pred lord(p, int).\n\
    unknown ?x : p in {a, b}.\n\
    e(a, b). e(b, c). e(?x, b). knight(c). lord(a, 3).\n\
    closed banned(_). closed lord(a, 3). closed lord(_, 4).\n\
    t(X, Y) :- e(X, Y).\nt(X, Z) :- e(X, Y), t(Y, Z).\n\
    constraint reach_c(X) :- t(X, Z), knight(Z), not banned(X), not e(X, X), X != Z.\n\
    constraint unlorded(X) :- knight(X), not lord(X, 3), not lord(X, _), not lord(X, 4).";

/// The tree as `atom[child,...]`, with `seen atom` for seen nodes (recursive: test trees are shallow).
fn shape(v: &View, t: &Tree, i: usize) -> String {
    match &t.nodes[i] {
        Node::Rule { body, .. } => {
            format!("{}[{}]", t.nodes[i].text(v), body.iter().map(|&c| shape(v, t, c)).collect::<Vec<_>>().join(","))
        }
        Node::Absent { .. } => format!("not {}", t.nodes[i].text(v)),
        Node::Seen { .. } => format!("seen {}", t.nodes[i].text(v)),
        n => n.text(v),
    }
}

/// Each violation as (atom, witness_dependent, open absences, tree shape), one justifier for all, in order.
fn report(src: &str, witness: &str) -> Vec<(String, bool, Vec<String>, String)> {
    let view = load_str(src);
    let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", witness.as_bytes())), None, DEFAULT_MAX_WORK).unwrap();
    let mut j = Justifier::new(&m, DEFAULT_MAX_WORK);
    vs.iter()
        .map(|v| {
            let f = j.flags(v.pred, v.row).unwrap();
            let open = f.open_absences.iter().map(|o| view.atom(&o.0)).collect();
            (v.atom.clone(), f.witness_dependent, open, shape(&view, &j.tree(v.pred, v.row).unwrap(), 0))
        })
        .collect()
}

#[test]
fn flags_and_closure_coverage() {
    let r = report(V, "?x = a.");
    let atoms: Vec<&str> = r.iter().map(|v| v.0.as_str()).collect();
    assert_eq!(atoms, ["reach_c(a)", "reach_c(b)", "unlorded(c)"]);
    // e(a,b) is given both by e(?x,b) and literally; the literal fact holds whatever the witness. The absent e(a,a)
    // cannot be matched by e(?x,b): their second columns separate them.
    assert_eq!(r[0].3, "reach_c(a)[t(a,c)[e(a,b),t(b,c)[e(b,c)]],knight(c),not banned(a),not e(a,a),a != c]");
    assert!(!r[0].1);
    assert_eq!(r[0].2, ["e(a,a)"]);
    // e(b,b) may be matched by e(?x,b): under ?x = b it holds.
    assert!(r[1].1);
    // t(b,c) was expanded for reach_c(a): later violations see it.
    assert_eq!(r[1].3, "reach_c(b)[seen t(b,c),knight(c),not banned(b),not e(b,b),b != c]");
    // lord(c,3) is not covered by lord(a,3); lord(c,_) needs a `_` closure column; lord(c,4) is covered.
    assert_eq!(r[2].2, ["lord(c,3)", "lord(c,_)"]);
    let r = report(V, "?x = b.");
    assert_eq!(r.iter().map(|v| v.0.as_str()).collect::<Vec<_>>(), ["reach_c(a)", "unlorded(c)"]);
}

#[test]
fn library_access() {
    let view = load_str(V);
    let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?x = a.")), None, DEFAULT_MAX_WORK).unwrap();
    use loreproof_explain::text::{facts, holds, lookup, stmt};
    assert!(holds(&m, "t", &["a", "c"]));
    assert!(!holds(&m, "t", &["c", "a"]));
    assert_eq!(facts(&m, "t").len(), 3);
    assert!(lookup(&m, "t", &["c", "a"]).is_none());
    let (p, row) = lookup(&m, "t", &["a", "c"]).unwrap();
    let t = Justifier::new(&m, DEFAULT_MAX_WORK).tree(p, row).unwrap();
    let Node::Rule { rule, binding, .. } = &t.nodes[0] else { panic!() };
    assert_eq!(stmt(&view.statements()[view.rules()[*rule].stmt.unwrap()].stmt), "t(X,Z) :- e(X,Y), t(Y,Z).");
    assert_eq!(binding, &[("X".into(), "a".into()), ("Y".into(), "b".into()), ("Z".into(), "c".into())]);
    let (p, row) = lookup(&m, "lord", &["a", "3"]).unwrap();
    assert_eq!(Justifier::new(&m, DEFAULT_MAX_WORK).tree(p, row).unwrap().nodes[0].text(&view), "lord(a,3)");
    // Structured nodes: the unlorded constraint, its absent nodes as written.
    let Node::Rule { body, .. } = &Justifier::new(&m, DEFAULT_MAX_WORK).tree(vs[2].pred, vs[2].row).unwrap().nodes[0] else { panic!() };
    assert_eq!(body.len(), 4);
}

#[test]
fn witness_dependent_needs_a_fact_without_a_literal_source() {
    let src = "pred n(int). pred m(int). unknown ?u : int in [0, 5]. n(?u). n(3). m(?u).\n\
               constraint a(N) :- n(N), N > 2. constraint b(N) :- m(N), N > 2.";
    let r = report(src, "?u = 3.");
    assert_eq!((r[0].0.as_str(), r[0].1), ("a(3)", false));
    assert_eq!((r[1].0.as_str(), r[1].1), ("b(3)", true));
    let view = load_str(src);
    let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?u = 3.")), None, DEFAULT_MAX_WORK).unwrap();
    let t = Justifier::new(&m, DEFAULT_MAX_WORK).tree(vs[0].pred, vs[0].row).unwrap();
    let Node::Fact { sources, .. } = &t.nodes[1] else { panic!() };
    assert_eq!(sources.iter().map(|s| view.atom(s)).collect::<Vec<_>>(), ["n(3)", "n(?u)"]);
}

#[test]
fn absences_that_another_witness_could_fill() {
    // From the kernel audit: q(?u) may match the absent q(a), so the violation hangs on the witness.
    let base = "sort s. entity a : s. entity b : s. pred p(s). pred q(s). p(a). closed q(_).\n\
                constraint c(X) :- p(X), not q(X).";
    let r = report(&format!("{base} unknown ?u : s in {{a, b}}. q(?u)."), "?u = b.");
    assert_eq!((r[0].0.as_str(), r[0].1), ("c(a)", true));
    // A domain that excludes a separates the fact from the pattern.
    let r = report(&format!("{base} entity d : s. unknown ?u : s in {{b, d}}. q(?u)."), "?u = b.");
    assert_eq!((r[0].0.as_str(), r[0].1), ("c(a)", false));
    // Derived absences (spec 3.4 amendment): coarse, by dependency on a predicate with an unknown fact.
    let derived = "pred t(int). pred picked(). unknown ?n : int in [-2, -1]. t(?n).\n\
                   picked() :- t(-2). constraint missing() :- not picked().";
    assert!(report(derived, "?n = -1.")[0].1);
    let certain = derived.replace("t(?n).", "t(?n). pred k(int). k(5). pred got(). got() :- k(-2).") + " constraint m2() :- not got().";
    let r = report(&certain, "?n = -1.");
    assert_eq!((r[0].0.as_str(), r[0].1, r[1].0.as_str(), r[1].1), ("m2()", false, "missing()", true));
    let negated = derived.replace("picked() :- t(-2).", "pred z(). z() :- not t(-1). picked() :- z().");
    let r = report(&negated, "?n = -1.");
    assert_eq!((r[0].0.as_str(), r[0].1), ("missing()", true));
}

#[test]
fn flags_look_through_seen_nodes() {
    let src = "pred e(int). pred f(int). pred r(int). unknown ?v : int in [5, 6]. e(1). f(?v).\n\
               r(N) :- e(N), not f(5).\nconstraint c1(N) :- r(N). constraint c2(N) :- r(N), N > 0.";
    let r = report(src, "?v = 6.");
    assert_eq!(r[1].3, "c2(1)[seen r(1),1 > 0]");
    assert!(r[0].1 && r[1].1);
    assert_eq!(r[1].2, ["f(5)"]);
}

#[test]
fn repeated_derived_atoms_are_seen() {
    let src = "pred e(int, int). pred t(int, int). e(1, 2). e(2, 3).\n\
               t(X, Y) :- e(X, Y). t(X, Z) :- t(X, Y), t(Y, Z).\n\
               constraint c(Z) :- t(1, Z), t(2, Z), t(1, Z).";
    // Base facts are leaves and repeat; a derived atom is expanded once, at its first depth-first occurrence.
    assert_eq!(report(src, "")[0].3, "c(3)[t(1,3)[t(1,2)[e(1,2)],t(2,3)[e(2,3)]],seen t(2,3),seen t(1,3)]");
}

#[test]
fn constraint_body_unknown_sets_the_flag() {
    let src = "pred n(int). n(5). unknown ?c : int in [0, 9].\nconstraint big(N) :- n(N), N > ?c.";
    let r = report(src, "?c = 1.");
    assert!(r[0].1);
    assert_eq!(r[0].3, "big(5)[n(5),5 > 1]");
    let view = load_str(src);
    let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?c = 1.")), None, DEFAULT_MAX_WORK).unwrap();
    let t = Justifier::new(&m, DEFAULT_MAX_WORK).tree(vs[0].pred, vs[0].row).unwrap();
    let Node::Guard { written, .. } = &t.nodes[2] else { panic!() };
    assert_eq!(guard_text(&view, written), "5 > ?c");
}

#[test]
fn entity_constants_in_guard_text() {
    let src = "sort s. entity alda : s. entity bo : s. pred p(s). p(bo). constraint c(X) :- p(X), X != alda, alda < X.";
    assert_eq!(report(src, "")[0].3, "c(bo)[p(bo),bo != alda,alda < bo]");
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
    let Checked { model, violations, all, .. } = check(&v, Some(("w", b"?u = 4.")), None, DEFAULT_MAX_WORK).unwrap();
    // (?c, ?d) = (a, 3) gives at(4) through n(?u) alone: a violation that needs an unknown, not a choice.
    assert!(!all);
    assert_eq!(model.choices(), [("?c".to_string(), "a".to_string()), ("?d".to_string(), "3".to_string())]);
    let atoms: Vec<&str> = violations.iter().map(|x| x.atom.as_str()).collect();
    assert_eq!(atoms, ["at(4)"]);
    let mut j = Justifier::new(&model, DEFAULT_MAX_WORK);
    let f = j.flags(violations[0].pred, violations[0].row).unwrap();
    assert!(f.witness_dependent && !f.choice_dependent);
    // Under (b, 6) every constraint is violated; nodes show the choices as written.
    let Checked { model, violations, .. } = check(&v, Some(("w", b"?u = 4.")), Some(("c", b"?c = b. ?d = 6.")), DEFAULT_MAX_WORK).unwrap();
    let mut j = Justifier::new(&model, DEFAULT_MAX_WORK);
    let mut seen = vec![];
    for x in &violations {
        let f = j.flags(x.pred, x.row).unwrap();
        let t = j.tree(x.pred, x.row).unwrap();
        let Node::Rule { body, .. } = &t.nodes[0] else { panic!() };
        let written: Vec<String> = body
            .iter()
            .map(|&i| match &t.nodes[i] {
                Node::Absent { written, .. } => format!("not {}", v.atom(written)),
                Node::Guard { written, .. } => guard_text(&v, written),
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
