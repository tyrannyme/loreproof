//! Violations, and on request their justifications and flags (spec 3.4). `check` only lists violations; a
//! `Justifier` builds trees and flags when asked, so their cost is paid only by those who ask.
use crate::check::{RAtom, RLit, Val, View, ON_CHOICE, ON_UNKNOWN, T};
use crate::eval::Model;
use crate::syntax::Op;
use std::collections::{HashMap, HashSet};

/// A violation: the constraint's name, its arguments and atom as canonical texts, and its predicate and row in the model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub constraint: String,
    pub args: Vec<String>,
    pub atom: String,
    pub pred: usize,
    pub row: u32,
}

/// A guard: left sum, operator, right sum, and whether it compares entities.
pub type Guard = (Vec<(i64, T)>, Op, Vec<(i64, T)>, bool);

/// One node of a justification (spec 5.3), in structured form; `Node::text` gives its text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// A rule instance or the violated constraint: its index in `View::rules` (whose `stmt` gives the statement), the
    /// derived atom, the binding as (variable, value text) sorted by variable, and the body as node indices.
    Rule { rule: usize, atom: RAtom, binding: Vec<(String, String)>, body: Vec<usize> },
    /// A base fact, and the facts of the view as written (unknowns and choices kept) that the witness and the choice
    /// assignment map to it, sorted by text.
    Fact { atom: RAtom, sources: Vec<RAtom> },
    /// A negated atom's pattern found absent, instantiated and as written (binding applied, unknowns and choices kept), and
    /// whether a closure covers it.
    Absent { pattern: RAtom, written: RAtom, closed: bool },
    /// A guard, instantiated and as written (binding applied, unknowns and choices kept).
    Guard { guard: Guard, written: Guard },
    /// A derived atom expanded earlier, by this call or an earlier one of the same `Justifier`.
    Seen { atom: RAtom },
}

impl Node {
    /// The text of spec 5.3: the atom of a rule, fact or seen node, the pattern of an absent node, a guard's comparison.
    pub fn text(&self, view: &View) -> String {
        match self {
            Node::Rule { atom, .. } | Node::Fact { atom, .. } | Node::Seen { atom } | Node::Absent { pattern: atom, .. } => view.atom(atom),
            Node::Guard { guard: (l, op, r, e), .. } => view.guard_text(l, *op, r, *e),
        }
    }
}

/// A justification stored flat, so that nothing that builds, walks, prints or drops it recurses. `nodes[0]` is the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree {
    pub nodes: Vec<Node>,
}

/// The flags of spec 3.4 and 3.5. Open absences are (instantiated, as written) patterns, sorted and unique by the first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flags {
    pub witness_dependent: bool,
    pub choice_dependent: bool,
    pub open_absences: Vec<(RAtom, RAtom)>,
}

/// Every violation of the model, sorted by its canonical atom. No justification is built.
pub fn violations(m: &Model) -> Vec<Violation> {
    heads(m, false)
}

/// The satisfied `unreachable` heads of the model (spec 3.5), as violations are, sorted by canonical atom.
pub fn unreachable(m: &Model) -> Vec<Violation> {
    heads(m, true)
}

/// The rows of every constraint (`unreachable` false) or every `unreachable` statement (true), sorted by atom.
fn heads(m: &Model, unreachable: bool) -> Vec<Violation> {
    let view = m.view;
    let mut out = vec![];
    for (c, p) in view.preds.iter().enumerate().filter(|(_, p)| p.constraint && p.unreachable == unreachable) {
        for row in 0..m.rels[c].count() {
            let args: Vec<String> = m.rels[c].row(row).iter().zip(&p.cols).map(|(v, ty)| view.val(*ty, *v)).collect();
            let atom = view.show(c, args.iter().cloned());
            out.push(Violation { constraint: p.name.clone(), args, atom, pred: c, row });
        }
    }
    out.sort_by(|a, b| a.atom.cmp(&b.atom));
    out
}

/// Flag bit of an open absence, beside `ON_UNKNOWN` and `ON_CHOICE`.
const OPEN: u8 = 4;

/// One literal of a rule instance: a positive atom's (predicate, row), or a leaf node.
enum Part {
    Kid(usize, u32),
    Leaf(Node),
}

/// Justifies atoms of one model on request. A derived atom expanded by one call of `tree` appears as a `Seen` node in
/// every later one, so a single `Justifier` used in violation order gives the whole-output sharing of spec 3.4, and a
/// fresh one gives one atom's justification in full.
pub struct Justifier<'a, 'v> {
    m: &'a Model<'v>,
    seen: HashSet<(usize, u32)>,
    /// Flag bits of rows already examined by `flags`, for their whole derivation.
    bits: HashMap<(usize, u32), u8>,
    /// For each predicate: indices of its closures, and of its facts that contain unknowns or choices.
    closures: Vec<Vec<usize>>,
    symbol_facts: Vec<Vec<usize>>,
}

impl<'a, 'v> Justifier<'a, 'v> {
    /// A justifier for which nothing has been expanded yet.
    pub fn new(m: &'a Model<'v>) -> Self {
        let view = m.view;
        let (mut closures, mut symbol_facts) = (vec![vec![]; view.preds.len()], vec![vec![]; view.preds.len()]);
        view.closures.iter().enumerate().for_each(|(i, c)| closures[c.pred].push(i));
        for (i, f) in view.facts.iter().enumerate().filter(|(_, f)| view.bits(&f.args) != 0) {
            symbol_facts[f.pred].push(i);
        }
        Justifier { m, seen: HashSet::new(), bits: HashMap::new(), closures, symbol_facts }
    }

    fn fact(&self, pred: usize, row: u32) -> Node {
        let (m, view) = (self.m, self.m.view);
        let mut sources: Vec<RAtom> = m.sources(pred, row).iter().map(|&i| view.facts[i].clone()).collect();
        if m.literal(pred, row) {
            sources.push(m.atom(pred, row));
        }
        sources.sort_by_cached_key(|a| view.atom(a));
        Node::Fact { atom: m.atom(pred, row), sources }
    }

    /// The rule instance that derived a row, if the row is derived: its rule, its binding and one part per body literal.
    fn instance(&self, pred: usize, row: u32) -> Option<(usize, Vec<Val>, Vec<Part>)> {
        let (m, view) = (self.m, self.m.view);
        let (ri, rows) = m.derivation(pred, row)?;
        let (rule, written) = (&m.rules[ri], &view.rules[ri]);
        let mut env: Vec<Val> = vec![0; rule.vars.len()];
        let pos = rule.body.iter().filter_map(|l| if let RLit::Pos(a) = l { Some(a) } else { None });
        for (a, &r) in pos.zip(rows) {
            for (t, &v) in a.args.iter().zip(m.rels[a.pred].row(r)) {
                if let T::Var(x) = t {
                    env[*x] = v;
                }
            }
        }
        let term = |t: T| if let T::Var(x) = t { T::Const(env[x]) } else { t };
        let atom = |a: &RAtom| RAtom { pred: a.pred, args: a.args.iter().map(|&t| term(t)).collect() };
        let side = |s: &[(i64, T)]| s.iter().map(|&(k, t)| (k, term(t))).collect::<Vec<_>>();
        let mut rows = rows.iter();
        // The view's own rule keeps the unknowns and choices that their values replaced in the evaluated one.
        let parts = rule.body.iter().zip(&written.body).map(|(l, w)| match (l, w) {
            (RLit::Pos(a), _) => Part::Kid(a.pred, *rows.next().expect("one row per positive atom")),
            (RLit::Neg(a), RLit::Neg(w)) => {
                let pattern = atom(a);
                let closed = self.closures[a.pred].iter().any(|&c| View::covers(&view.closures[c], &pattern));
                Part::Leaf(Node::Absent { pattern, written: atom(w), closed })
            }
            (RLit::Guard(a, op, b, e), RLit::Guard(wa, _, wb, _)) => {
                Part::Leaf(Node::Guard { guard: (side(a), *op, side(b), *e), written: (side(wa), *op, side(wb), *e) })
            }
            _ => unreachable!("grounding keeps the shape of the body"),
        });
        let parts = parts.collect();
        Some((ri, env, parts))
    }

    /// The justification of row `row` of predicate `pred`. Built with an explicit stack; children are popped in body
    /// order, so the first occurrence of a derived atom in output order is the one expanded.
    pub fn tree(&mut self, pred: usize, row: u32) -> Tree {
        let (m, view) = (self.m, self.m.view);
        let mut nodes = vec![Node::Seen { atom: m.atom(pred, row) }];
        let mut todo = vec![(0, pred, row)];
        while let Some((slot, p, r)) = todo.pop() {
            nodes[slot] = match self.instance(p, r) {
                None => self.fact(p, r),
                Some(_) if !self.seen.insert((p, r)) => Node::Seen { atom: m.atom(p, r) },
                Some((ri, env, parts)) => {
                    let (mut body, mut kids) = (vec![], vec![]);
                    for part in parts {
                        body.push(nodes.len());
                        nodes.push(match part {
                            Part::Kid(q, s) => {
                                kids.push((nodes.len(), q, s));
                                Node::Seen { atom: RAtom { pred: q, args: vec![] } }
                            }
                            Part::Leaf(n) => n,
                        });
                    }
                    todo.extend(kids.into_iter().rev());
                    let vars = &view.rules[ri].vars;
                    let mut binding: Vec<(String, String)> =
                        vars.iter().zip(&env).map(|((n, ty), v)| (n.clone(), view.val(*ty, *v))).collect();
                    binding.sort();
                    Node::Rule { rule: ri, atom: m.atom(p, r), binding, body }
                }
            };
        }
        Tree { nodes }
    }

    /// Whether an absent pattern could be present under another witness (`ON_UNKNOWN`, spec 3.4) or choice assignment
    /// (`ON_CHOICE`, spec 3.5): for a base predicate, a fact with an unknown (a choice) may match it; for a derived one,
    /// such a fact belongs to a predicate it depends on.
    fn could_appear(&self, pat: &RAtom) -> u8 {
        let view = self.m.view;
        if view.preds[pat.pred].derived {
            return view.uncertain[pat.pred];
        }
        let facts = self.symbol_facts[pat.pred].iter().map(|&f| &view.facts[f]);
        facts.filter(|f| view.may_match(f, pat)).fold(0, |b, f| b | view.bits(&f.args))
    }

    /// The flag bits of a row over its whole derivation, memoized per row: post-order with an explicit stack. The
    /// derivations form a DAG, since a derived row is inserted after every row of its body.
    fn bits(&mut self, pred: usize, row: u32) -> u8 {
        let mut todo = vec![(pred, row, false)];
        while let Some((p, r, ready)) = todo.pop() {
            if self.bits.contains_key(&(p, r)) {
                continue;
            }
            let Some((ri, _, parts)) = self.instance(p, r) else {
                // A base fact depends on unknowns (choices) when none of its sources is free of them.
                let (m, view) = (self.m, self.m.view);
                let sources = m.sources(p, r).iter();
                let all = sources.fold(ON_UNKNOWN | ON_CHOICE, |b, &f| b & view.bits(&view.facts[f].args));
                self.bits.insert((p, r), if m.literal(p, r) { 0 } else { all });
                continue;
            };
            if !ready {
                todo.push((p, r, true));
                todo.extend(parts.iter().filter_map(|x| if let Part::Kid(q, s) = x { Some((*q, *s, false)) } else { None }));
                continue;
            }
            let view = self.m.view;
            let mut b = view.rules[ri].body.iter().fold(0, |b, l| match l {
                RLit::Pos(a) | RLit::Neg(a) => b | view.bits(&a.args),
                RLit::Guard(x, _, y, _) => b | view.bits(x.iter().chain(y).map(|t| &t.1)),
            });
            for part in &parts {
                match part {
                    Part::Kid(q, s) => b |= self.bits[&(*q, *s)],
                    Part::Leaf(Node::Absent { pattern, closed, .. }) => {
                        b |= if *closed { 0 } else { OPEN } | self.could_appear(pattern);
                    }
                    Part::Leaf(_) => {}
                }
            }
            self.bits.insert((p, r), b);
        }
        self.bits[&(pred, row)]
    }

    /// The flags of row `row` of predicate `pred`, over its whole derivation, whatever earlier calls expanded.
    pub fn flags(&mut self, pred: usize, row: u32) -> Flags {
        let bits = self.bits(pred, row);
        let mut open = vec![];
        // Only rows whose derivation has an open absence are visited, each once.
        let mut todo = if bits & OPEN != 0 { vec![(pred, row)] } else { vec![] };
        let mut done = HashSet::new();
        while let Some((p, r)) = todo.pop() {
            for part in self.instance(p, r).expect("only derived rows have absences").2 {
                match part {
                    Part::Kid(q, s) if self.bits[&(q, s)] & OPEN != 0 && done.insert((q, s)) => todo.push((q, s)),
                    Part::Leaf(Node::Absent { pattern, written, closed: false }) => open.push((pattern, written)),
                    _ => {}
                }
            }
        }
        let view = self.m.view;
        let mut open: Vec<(String, String, RAtom, RAtom)> = open.into_iter().map(|(p, w)| (view.atom(&p), view.atom(&w), p, w)).collect();
        open.sort();
        open.dedup_by(|a, b| a.0 == b.0);
        let open_absences = open.into_iter().map(|x| (x.2, x.3)).collect();
        Flags { witness_dependent: bits & ON_UNKNOWN != 0, choice_dependent: bits & ON_CHOICE != 0, open_absences }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{check, load_str, Checked, DEFAULT_MAX_WORK};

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
        let view = load_str(src).unwrap();
        let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", witness.as_bytes())), None, DEFAULT_MAX_WORK).unwrap();
        let mut j = Justifier::new(&m);
        vs.iter()
            .map(|v| {
                let f = j.flags(v.pred, v.row);
                let open = f.open_absences.iter().map(|o| view.atom(&o.0)).collect();
                (v.atom.clone(), f.witness_dependent, open, shape(&view, &j.tree(v.pred, v.row), 0))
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
        let view = load_str(V).unwrap();
        let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?x = a.")), None, DEFAULT_MAX_WORK).unwrap();
        assert!(m.holds("t", &["a", "c"]));
        assert!(!m.holds("t", &["c", "a"]));
        assert_eq!(m.facts("t").len(), 3);
        assert!(m.lookup("t", &["c", "a"]).is_none());
        let (p, row) = m.lookup("t", &["a", "c"]).unwrap();
        let t = Justifier::new(&m).tree(p, row);
        let Node::Rule { rule, binding, .. } = &t.nodes[0] else { panic!() };
        assert_eq!(view.stmts[view.rules[*rule].stmt.unwrap()].stmt.to_string(), "t(X,Z) :- e(X,Y), t(Y,Z).");
        assert_eq!(binding, &[("X".into(), "a".into()), ("Y".into(), "b".into()), ("Z".into(), "c".into())]);
        let (p, row) = m.lookup("lord", &["a", "3"]).unwrap();
        assert_eq!(Justifier::new(&m).tree(p, row).nodes[0].text(&view), "lord(a,3)");
        // Structured nodes: the unlorded constraint, its absent nodes as written.
        let Node::Rule { body, .. } = &Justifier::new(&m).tree(vs[2].pred, vs[2].row).nodes[0] else { panic!() };
        assert_eq!(body.len(), 4);
    }

    #[test]
    fn witness_dependent_needs_a_fact_without_a_literal_source() {
        let src = "pred n(int). pred m(int). unknown ?u : int in [0, 5]. n(?u). n(3). m(?u).\n\
                   constraint a(N) :- n(N), N > 2. constraint b(N) :- m(N), N > 2.";
        let r = report(src, "?u = 3.");
        assert_eq!((r[0].0.as_str(), r[0].1), ("a(3)", false));
        assert_eq!((r[1].0.as_str(), r[1].1), ("b(3)", true));
        let view = load_str(src).unwrap();
        let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?u = 3.")), None, DEFAULT_MAX_WORK).unwrap();
        let t = Justifier::new(&m).tree(vs[0].pred, vs[0].row);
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
        let view = load_str(src).unwrap();
        let Checked { model: m, violations: vs, .. } = check(&view, Some(("w", b"?c = 1.")), None, DEFAULT_MAX_WORK).unwrap();
        let t = Justifier::new(&m).tree(vs[0].pred, vs[0].row);
        let Node::Guard { written: (l, op, r, e), .. } = &t.nodes[2] else { panic!() };
        assert_eq!(view.guard_text(l, *op, r, *e), "5 > ?c");
    }

    #[test]
    fn entity_constants_in_guard_text() {
        let src = "sort s. entity alda : s. entity bo : s. pred p(s). p(bo). constraint c(X) :- p(X), X != alda, alda < X.";
        assert_eq!(report(src, "")[0].3, "c(bo)[p(bo),bo != alda,alda < bo]");
    }
}
