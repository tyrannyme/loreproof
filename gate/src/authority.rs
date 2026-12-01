//! Authority (system spec 7): each contribution's class, computed from its content and the canon before it,
//! with a reason per statement. The author cannot declare it, and statement order does not matter: every
//! "new in the same contribution" test is made against the whole contribution first.
use crate::canon::Canon;
use crate::contrib::{Contribution, Section, Src};
use crate::open::{Marking, Settle};
use loreproof_kernel::syntax::{Dom, Lit, Stmt, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Class {
    A,
    B,
    C,
}

impl Class {
    pub fn word(self) -> &'static str {
        match self {
            Class::A => "A",
            Class::B => "B",
            Class::C => "C",
        }
    }
    pub fn needs(self) -> &'static str {
        match self {
            Class::A => "accepted automatically when valid",
            Class::B => "needs approval by a steward who is not the author",
            Class::C => "needs approval by the owner",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reason {
    pub class: Class,
    pub line: usize,
    pub statement: String,
    pub reason: String,
}

fn r(class: Class, src: &Src, reason: impl Into<String>) -> Reason {
    Reason { class, line: src.line, statement: src.text.clone(), reason: reason.into() }
}

/// The class: the highest any reason requires.
pub fn class_of(rs: &[Reason]) -> Class {
    rs.iter().map(|x| x.class).max().unwrap_or(Class::A)
}

/// The party behind an identity: its NAME whatever the role prefix (spec 7), or `owner`.
pub fn party(id: &str) -> &str {
    id.split_once(':').map_or(id, |x| x.1)
}

/// Whether the approvals given are enough for the class (spec 7). The owner's authority covers every class.
pub fn approved(class: Class, author: &str, approvals: &[String]) -> bool {
    match class {
        Class::A => true,
        Class::B => author == "owner" || approvals.iter().any(|a| a == "owner" || (a.starts_with("steward:") && party(a) != party(author))),
        Class::C => author == "owner" || approvals.iter().any(|a| a == "owner"),
    }
}

/// The variables of an atom or guard.
fn vars(l: &Lit) -> BTreeSet<&str> {
    let terms: Vec<&Term> = match l {
        Lit::Pos(a) | Lit::Neg(a) => a.args.iter().collect(),
        Lit::Guard(x, _, y) => x.iter().chain(y).map(|t| &t.1).collect(),
    };
    terms.into_iter().filter_map(|t| if let Term::Var(v) = t { Some(v.as_str()) } else { None }).collect()
}

/// Whether a constraint body is anchored on the given predicates (spec 7): some positive atom over one of them
/// shares a variable with the rest of the body.
fn anchored(body: &[Lit], anchoring: &BTreeSet<String>) -> Option<String> {
    body.iter().enumerate().find_map(|(i, l)| {
        let Lit::Pos(a) = l else { return None };
        let rest: BTreeSet<&str> = body.iter().enumerate().filter(|(k, _)| *k != i).flat_map(|(_, x)| vars(x)).collect();
        (anchoring.contains(&a.pred) && !vars(l).is_disjoint(&rest)).then(|| a.pred.clone())
    })
}

/// What the canon before the contribution already has.
struct Before {
    preds: BTreeMap<String, (String, bool)>,
    sorts: BTreeSet<String>,
    /// Every unknown and choice with its marking.
    marks: BTreeMap<String, Marking>,
    /// Every unknown and choice with its type and domain.
    domains: BTreeMap<String, (String, Dom)>,
}

fn before(canon: &Canon) -> Before {
    let mut b = Before { preds: BTreeMap::new(), sorts: BTreeSet::new(), marks: BTreeMap::new(), domains: BTreeMap::new() };
    for l in crate::canon::prelude() {
        match &l.stmt {
            Stmt::Sort(x) => _ = b.sorts.insert(x.clone()),
            Stmt::Pred(p, _, g) => _ = b.preds.insert(p.clone(), (l.stmt.to_string(), *g)),
            _ => {}
        }
    }
    b.preds.insert("before".into(), (String::new(), false));
    for c in canon.cont_names() {
        for i in canon.stmts_in(&c) {
            let s = &canon.stmts[i].src;
            match &s.stmt {
                Stmt::Pred(p, _, g) => _ = b.preds.insert(p.clone(), (s.text.clone(), *g)),
                Stmt::Sort(x) => _ = b.sorts.insert(x.clone()),
                Stmt::Symbol(u, ty, d, k) => {
                    b.marks.insert(u.clone(), Marking::of_kind(*k));
                    b.domains.insert(u.clone(), (ty.clone(), d.clone()));
                }
                _ => {}
            }
        }
    }
    b
}

/// Every unknown's and choice's marking in the view of the existing continuity `cont`: the unknowns it declares or
/// inherits (spec 4), so that a marking follows its unknown into every continuity below the one that declares it.
pub fn marks_in(canon: &Canon, cont: &str) -> BTreeMap<String, Marking> {
    canon.stmts_in(cont).into_iter().filter_map(|i| Marking::of_stmt(&canon.stmts[i].src.stmt)).map(|(u, m)| (u.to_string(), m)).collect()
}

/// The chain of `cont` (itself, then its ancestors) once the contribution's `@continuity` sections are in: a continuity
/// it creates inherits its parent's view like any other.
fn chain_with(canon: &Canon, c: &Contribution, cont: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let mut cur = Some(cont.to_string());
    while let Some(n) = cur.filter(|n| !out.contains(n)) {
        cur = match canon.cont(&n) {
            Some(x) => x.parent.clone(),
            None => c.sections.iter().find_map(|s| match s {
                Section::Continuity { name, parent, .. } if *name == n => Some(parent.clone()),
                _ => None,
            }),
        };
        out.push(n);
    }
    out
}

/// Whether a statement's text mentions the unknown or choice `u` (`?name`, not as the prefix of a longer name).
fn mentions(text: &str, u: &str) -> bool {
    text.match_indices(u).any(|(i, _)| !text[i + u.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

/// The unknowns and choices among some terms, an offset term `?u + n` counting as `?u` (it hangs on it).
fn unknowns(args: &[Term]) -> Vec<&str> {
    args.iter().filter_map(|t| if let Term::Sym(u) | Term::Off(u, _) = t { Some(u.as_str()) } else { None }).collect()
}

/// Whether a pattern may match a fact (no column separates them, kernel spec 4.2), with entity names read as the
/// representatives `rep` gives them (kernel spec 2.6): `?u + n` and a constant `c` separate when `c - n` is outside
/// `?u`'s domain, two offset terms on one symbol when their offsets differ.
fn may_match(pat: &[Term], fact: &[Term], domains: &BTreeMap<String, (String, Dom)>, rep: &dyn Fn(&str) -> String) -> bool {
    let sym = |t: &Term| match t {
        Term::Sym(u) => Some((u.clone(), 0i64)),
        Term::Off(u, n) => Some((u.clone(), *n)),
        _ => None,
    };
    pat.iter().zip(fact).all(|(c, f)| match (c, f, sym(c), sym(f)) {
        (Term::Any, ..) | (_, Term::Any, ..) => true,
        (.., Some((u, n)), Some((w, m))) => u != w || n == m,
        (k, _, None, Some((u, n))) | (_, k, Some((u, n)), None) => match (domains.get(&u).map(|d| &d.1), k) {
            (Some(Dom::Set(s)), Term::Ent(e)) => s.iter().any(|x| rep(x) == rep(e)),
            (Some(Dom::Range(lo, hi)), Term::Int(c)) => c.checked_sub(n).is_some_and(|v| *lo <= v && v <= *hi),
            _ => true,
        },
        (Term::Ent(a), Term::Ent(b), ..) => rep(a) == rep(b),
        (a, b, ..) => a == b,
    })
}

/// The representative of each entity name under the `same` statements of the canon and of a contribution (kernel spec
/// 2.6), over every continuity at once: reading two names as one where only some views do can only make more facts
/// match, which only raises a class.
fn representatives(canon: &Canon, c: &Contribution) -> BTreeMap<String, String> {
    let own =
        c.sections.iter().filter_map(|s| if let Section::In { stmts, .. } = s { Some(stmts) } else { None }).flatten().map(|s| &s.stmt);
    crate::canon::representatives(canon.live_stmts().chain(own))
}

/// The polarity with which each constraint depends on each base predicate (spec 7, free exemptions): through
/// derived predicates, a negation flips the sign. Returns base predicate -> (constraints that depend on it
/// positively, those that depend on it negatively). Expectation constraints are not world constraints and are left out.
pub fn polarities<'a>(stmts: impl Iterator<Item = &'a Stmt>) -> BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> {
    let mut rules: BTreeMap<&str, Vec<&Vec<Lit>>> = BTreeMap::new();
    let mut constraints: Vec<(&str, &Vec<Lit>)> = vec![];
    let stmts: Vec<&Stmt> = stmts.collect();
    for s in &stmts {
        match s {
            Stmt::Rule(h, b) => rules.entry(h.pred.as_str()).or_default().push(b),
            Stmt::Constraint(n, _, b) if !n.starts_with("expect_") => constraints.push((n.as_str(), b)),
            _ => {}
        }
    }
    // The built-in constraint reads `before` positively (kernel spec 2.5).
    let builtin = vec![Lit::Pos(loreproof_kernel::syntax::Atom { pred: "before".into(), args: vec![] })];
    constraints.push(("before_violated", &builtin));
    let mut out: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> = BTreeMap::new();
    for (name, body) in constraints {
        let mut seen: BTreeSet<(&str, bool)> = BTreeSet::new();
        let mut todo: Vec<(&str, bool)> = body
            .iter()
            .filter_map(|l| match l {
                Lit::Pos(a) => Some((a.pred.as_str(), true)),
                Lit::Neg(a) => Some((a.pred.as_str(), false)),
                Lit::Guard(..) => None,
            })
            .collect();
        while let Some((p, pos)) = todo.pop() {
            if !seen.insert((p, pos)) {
                continue;
            }
            match rules.get(p) {
                Some(rs) => {
                    for b in rs {
                        for l in b.iter() {
                            match l {
                                Lit::Pos(a) => todo.push((a.pred.as_str(), pos)),
                                Lit::Neg(a) => todo.push((a.pred.as_str(), !pos)),
                                Lit::Guard(..) => {}
                            }
                        }
                    }
                }
                None => {
                    let e = out.entry(p.to_string()).or_default();
                    if pos { &mut e.0 } else { &mut e.1 }.insert(name.to_string());
                }
            }
        }
    }
    out
}

/// Free exemption predicates (spec 7): base predicates some constraint depends on negatively and none positively,
/// with the constraints they switch off.
pub fn free_exemptions<'a>(stmts: impl Iterator<Item = &'a Stmt>) -> BTreeMap<String, Vec<String>> {
    polarities(stmts)
        .into_iter()
        .filter(|(_, (pos, neg))| pos.is_empty() && !neg.is_empty())
        .map(|(p, (_, neg))| (p, neg.into_iter().collect()))
        .collect()
}

/// Reasons for every statement of `c`, against the canon `canon` as it was before `c` (entry `n`).
/// `own_free` lowers supersession of the author's own entries to class A (nothing else depends on them).
pub fn classify(canon: &Canon, c: &Contribution, n: u32, author: &str, own_free: bool) -> Vec<Reason> {
    analyse(canon, c, n, author, own_free).0
}

/// What no class allows (spec 5, item 4; spec 7): settling an `unknowable` unknown. Each is (line, message), and the
/// message names the only way out.
pub fn forbidden(canon: &Canon, c: &Contribution, n: u32, author: &str) -> Vec<(usize, String)> {
    analyse(canon, c, n, author, false).1
}

/// The words for settling an unknowable unknown (`what` says how), whether or not this contribution also retracts its
/// marking.
fn never(u: &str, what: &str, retracting: bool) -> String {
    if retracting {
        format!(
            "{what}: this settles {u}, and this contribution also retracts its unknowable marking; a contribution that both retracts the marking and settles the unknown is rejected. Retract the marking in a contribution of its own (class C, the owner's approval), and settle {u} in a later one"
        )
    } else {
        format!(
            "{what}: {u} is unknowable: canon must never state it, and no contribution that settles it is accepted at any class, the owner's included. The only way out is to retract the marking first (retract the declaration and declare it again without unknowable), in a contribution of its own that the owner approves (class C)"
        )
    }
}

/// The unknowns among some terms that settling needs more than class A for (spec 7), with their markings, strictest
/// first.
fn settled<'a>(args: &'a [Term], marks: &BTreeMap<String, Marking>) -> Vec<(&'a str, Marking)> {
    let mut out: Vec<(&str, Marking)> =
        unknowns(args).into_iter().filter_map(|u| marks.get(u).filter(|m| m.settling() != Settle::Free).map(|m| (u, *m))).collect();
    out.sort_by_key(|(u, m)| (std::cmp::Reverse(*m), *u));
    out.dedup();
    out
}

fn analyse(canon: &Canon, c: &Contribution, n: u32, author: &str, own_free: bool) -> (Vec<Reason>, Vec<(usize, String)>) {
    let b = before(canon);
    let mut out = vec![];
    let mut forbid: Vec<(usize, String)> = vec![];
    // Adopted statements are classed as this contribution's own (spec 7, 13), and carried facts as facts added to the
    // merged continuity (spec 17), so that every rule about adding a fact there applies to them; carrying itself needs
    // at least a steward.
    let mut expanded = canon.expand_adoptions(c);
    let mut carried: BTreeMap<usize, (String, String)> = BTreeMap::new();
    for s in c.sections.iter() {
        if let Section::Carry { cont, strand, stmts, line } = s {
            carried.extend(stmts.iter().map(|x| (x.line, (strand.clone(), cont.clone()))));
            expanded.sections.push(Section::In { cont: cont.clone(), stmts: stmts.clone(), excludes: vec![], line: *line });
        }
    }
    let c = &expanded;
    let reps = representatives(canon, c);
    let rep = |x: &str| reps.get(x).cloned().unwrap_or_else(|| x.to_string());
    // Everything new in this contribution, whatever the order of its statements.
    let mut new_preds: BTreeMap<String, bool> = BTreeMap::new();
    let mut domains = b.domains.clone();
    // Unknowns and choices declared here, with their type and domain: an existing name declared again (after its
    // declaration is retracted) changes only its marking or kind when the type and domain are the same.
    let mut declared: BTreeMap<String, (String, Dom, Marking)> = BTreeMap::new();
    for s in &c.sections {
        if let Section::In { stmts, .. } = s {
            for src in stmts {
                match &src.stmt {
                    Stmt::Pred(p, _, g) if !b.preds.contains_key(p) => _ = new_preds.insert(p.clone(), *g),
                    Stmt::Symbol(u, ty, d, k) => {
                        domains.insert(u.clone(), (ty.clone(), d.clone()));
                        declared.insert(u.clone(), (ty.clone(), d.clone(), Marking::of_kind(*k)));
                    }
                    _ => {}
                }
            }
        }
    }
    // Whether this contribution adds, retracts or expects anything that mentions `u` besides its declaration.
    let touches = |u: &str| -> bool {
        let other = |s: &Stmt| !matches!(s, Stmt::Symbol(x, ..) if x == u) && mentions(&s.to_string(), u);
        c.sections.iter().any(|s| match s {
            Section::In { stmts, excludes, .. } => stmts.iter().chain(excludes).any(|x| other(&x.stmt)),
            Section::Retract { stmts, .. } => stmts.iter().any(|x| other(&x.stmt)),
            Section::Supersedes { entry, .. } => {
                canon.stmts.iter().filter(|x| x.owner == *entry && x.retracted.is_none()).any(|x| other(&x.src.stmt))
            }
            Section::Expect { items, .. } => items.iter().any(|e| mentions(&e.atom.to_string(), u)),
            _ => false,
        })
    };
    // An existing unknown whose declaration is retracted and declared again with the same type and domain: only its
    // marking or kind changes (the new marking), which settles nothing (spec 5, item 4). A changed marking counts only
    // when the contribution does nothing else to the unknown; otherwise retracting the declaration is settling.
    let redeclared = |u: &str| -> Option<Marking> {
        let (ty, d) = b.domains.get(u)?;
        declared.get(u).filter(|x| &x.0 == ty && &x.1 == d).map(|x| x.2)
    };
    // A marking changed together with something else that mentions the unknown.
    let not_only = |u: &str| -> bool {
        let old = b.marks.get(u).copied().unwrap_or(Marking::Unmarked);
        redeclared(u).is_some_and(|new| new != old && !new.is_choice() && !old.is_choice()) && touches(u)
    };
    let reshaped = |u: &str| -> Option<Marking> { redeclared(u).filter(|_| !not_only(u)) };
    // The markings in each existing continuity's view before this contribution.
    let view_marks: BTreeMap<&str, BTreeMap<String, Marking>> =
        canon.conts.iter().map(|x| (x.name.as_str(), marks_in(canon, &x.name))).collect();
    let none = BTreeMap::new();
    let marks_of = |cont: &str| view_marks.get(cont).unwrap_or(&none);
    let retracted_decls: BTreeSet<String> = c
        .sections
        .iter()
        .flat_map(|s| match s {
            Section::Retract { stmts, .. } => stmts.iter().map(|x| &x.stmt).collect::<Vec<_>>(),
            Section::Supersedes { entry, .. } => {
                canon.stmts.iter().filter(|x| x.owner == *entry && x.retracted.is_none()).map(|x| &x.src.stmt).collect()
            }
            _ => vec![],
        })
        .filter_map(|st| if let Stmt::Symbol(u, ..) = st { Some(u.clone()) } else { None })
        .collect();
    // Unknowable unknowns whose marking this contribution retracts.
    let unmarking: BTreeSet<String> = retracted_decls
        .iter()
        .filter(|u| b.marks.get(*u) == Some(&Marking::Unknowable) && redeclared(u).is_some_and(|m| m != Marking::Unknowable))
        .cloned()
        .collect();
    // Predicates that anchor a constraint: new base predicates, and new derived ones every rule of which has a positive
    // body atom over an anchoring predicate.
    let rules: Vec<(&String, &Vec<Lit>)> = c
        .sections
        .iter()
        .filter_map(|s| if let Section::In { stmts, .. } = s { Some(stmts) } else { None })
        .flatten()
        .filter_map(|s| if let Stmt::Rule(h, body) = &s.stmt { Some((&h.pred, body)) } else { None })
        .collect();
    let mut anchoring: BTreeSet<String> = new_preds.keys().filter(|p| !rules.iter().any(|r| r.0 == *p)).cloned().collect();
    loop {
        let more: Vec<String> = new_preds
            .keys()
            .filter(|p| !anchoring.contains(*p) && rules.iter().any(|r| r.0 == *p))
            .filter(|p| {
                rules.iter().filter(|r| r.0 == *p).all(|r| r.1.iter().any(|l| matches!(l, Lit::Pos(a) if anchoring.contains(&a.pred))))
            })
            .cloned()
            .collect();
        if more.is_empty() {
            break;
        }
        anchoring.extend(more);
    }
    // Free exemptions, over the rules and constraints in force once this contribution is in.
    let trunk: Vec<&Stmt> = canon.stmts_in("trunk").into_iter().map(|i| &canon.stmts[i].src.stmt).collect();
    let own =
        c.sections.iter().filter_map(|s| if let Section::In { stmts, .. } = s { Some(stmts) } else { None }).flatten().map(|s| &s.stmt);
    let free = free_exemptions(trunk.into_iter().chain(own));
    let guarded = |p: &str| new_preds.get(p).copied().unwrap_or(false) || b.preds.get(p).is_some_and(|x| x.1);
    // Unknowns a fact mentions whose mention needs class B (sealed, unknowable), as `sealed ?x, unknowable ?y`.
    let protected_in = |args: &[Term], marks: &BTreeMap<String, Marking>| {
        let mut v: Vec<String> = unknowns(args)
            .into_iter()
            .filter_map(|u| marks.get(u).filter(|m| m.protected()).map(|m| format!("{} {u}", m.word())))
            .collect();
        v.dedup();
        v.join(", ")
    };
    // The reason for settling an existing unknown (spec 7), or a rejection for an unknowable one.
    let settle = |src: &Src, u: &str, m: Marking, how: String, forbid: &mut Vec<(usize, String)>| -> Option<Reason> {
        match m.settling() {
            Settle::Free => None,
            Settle::Class(class) if m == Marking::Undecided => {
                Some(r(class, src, format!("{how}: settles undecided {u} (an invitation: a steward may approve it)")))
            }
            Settle::Class(class) => Some(r(class, src, format!("{how}: resolves a sealed unknown"))),
            Settle::Never => {
                forbid.push((src.line, never(u, &how, unmarking.contains(u))));
                Some(r(Class::C, src, format!("{how}: settles unknowable {u}, which no class allows")))
            }
        }
    };
    // Retracting a statement of `cont`.
    let retraction = |src: &Src, cont: &str, what: &str, out: &mut Vec<Reason>, forbid: &mut Vec<(usize, String)>, lower: bool| {
        let rev = if lower { Class::A } else { Class::B };
        let lowered = if lower { " (the author's own entry, and nothing else depends on it)" } else { "" };
        if let Stmt::Fact(a) = &src.stmt {
            let st = settled(&a.args, marks_of(cont));
            if !st.is_empty() {
                for (u, m) in st {
                    let said = if m == Marking::Sealed { format!("sealed {u}") } else { u.to_string() };
                    out.extend(settle(src, u, m, format!("{what} a fact that mentions {said}"), forbid));
                }
                return;
            }
        }
        if let Stmt::Symbol(u, ..) = &src.stmt {
            let old = b.marks.get(u).copied().unwrap_or(Marking::Unmarked);
            match reshaped(u) {
                // Only the marking or the kind changes.
                Some(new) if old == Marking::Unknowable && new != old => out.push(r(
                    Class::C,
                    src,
                    format!("{what} the unknowable marking of {u} (a relaxation; nothing may settle {u} in the same contribution)"),
                )),
                Some(new) if old == Marking::Sealed && new != old => {
                    out.push(r(Class::C, src, format!("{what} the sealed marking of {u} (a relaxation)")))
                }
                Some(new) if old.is_choice() != new.is_choice() => out.push(r(
                    Class::B,
                    src,
                    format!("{what} {u} to declare it again as {}", if new.is_choice() { "a choice" } else { "an unknown" }),
                )),
                Some(_) => out.push(r(rev, src, format!("{what} the declaration of {u} to declare it again (a revision){lowered}"))),
                None => match settle(
                    src,
                    u,
                    old,
                    format!(
                        "{what} the declaration of {}{u}{}",
                        if old == Marking::Sealed { "sealed " } else { "" },
                        if not_only(u) {
                            " and declares it again with another marking, while this contribution also adds, retracts or expects something that mentions it (so it does not change the marking alone)"
                        } else {
                            ""
                        }
                    ),
                    forbid,
                ) {
                    Some(x) => out.push(x),
                    None => out.push(r(rev, src, format!("{what} an unknown (a revision){lowered}"))),
                },
            }
            return;
        }
        out.push(match &src.stmt {
            Stmt::Fact(_) => r(rev, src, format!("{what} a fact (a revision){lowered}")),
            Stmt::Entity(..) => r(rev, src, format!("{what} an entity (a revision){lowered}")),
            Stmt::Same(..) => r(rev, src, format!("{what} a same statement: the two names denote two things again (a revision){lowered}")),
            Stmt::Symbol(..) => r(rev, src, format!("{what} an unknown (a revision){lowered}")),
            Stmt::Rule(..) => r(Class::C, src, format!("{what} a rule (a relaxation)")),
            Stmt::Constraint(..) => r(Class::C, src, format!("{what} a constraint (a relaxation)")),
            Stmt::Unreachable(..) => {
                r(Class::C, src, format!("{what} an unreachable statement (it changes which choice combinations are checked)"))
            }
            Stmt::Closed(_) => r(Class::C, src, format!("{what} a closure (a relaxation)")),
            Stmt::Sort(_) | Stmt::Pred(..) => r(Class::C, src, format!("{what} a sort or predicate declaration (a relaxation)")),
        });
    };
    for s in &c.sections {
        match s {
            Section::In { cont, stmts, excludes, .. } => {
                // A continuity this contribution creates has its parent's view: the nearest existing one in its chain.
                let chain = chain_with(canon, c, cont);
                let stmts_of = |cs: &[String]| -> Vec<&Src> {
                    let ix: BTreeSet<usize> = cs.iter().flat_map(|cn| canon.stmts_in(cn)).collect();
                    ix.into_iter().map(|i| &canon.stmts[i].src).collect()
                };
                let closures: Vec<(&String, &Vec<Term>)> = stmts_of(&chain)
                    .into_iter()
                    .filter_map(|s| if let Stmt::Closed(a) = &s.stmt { Some((&a.pred, &a.args)) } else { None })
                    .collect();
                // The markings in this continuity's view before the contribution, inherited ones included, and with the
                // contribution's own declarations in it.
                let inherited = chain.iter().find(|x| canon.cont(x).is_some()).map_or(&none, |x| marks_of(x));
                let mut marks = inherited.clone();
                for s in &c.sections {
                    if let Section::In { cont: k, stmts, .. } = s {
                        if chain.contains(k) {
                            marks.extend(stmts.iter().filter_map(|x| Marking::of_stmt(&x.stmt)).map(|(u, m)| (u.to_string(), m)));
                        }
                    }
                }
                // Existing facts that mention an unknown whose settling needs more than class A, in the views this
                // continuity's facts come from or reach, each with those unknowns as marked in the view that holds it.
                let reach: Vec<String> = chain.iter().cloned().chain(canon.descendants(cont)).collect();
                let mut marked: BTreeMap<usize, Vec<(&str, Marking)>> = BTreeMap::new();
                for r in reach.iter().filter(|r| canon.cont(r).is_some()) {
                    for i in canon.stmts_in(r) {
                        if let Stmt::Fact(a) = &canon.stmts[i].src.stmt {
                            let st = settled(&a.args, marks_of(r));
                            if !st.is_empty() {
                                marked.entry(i).or_insert(st);
                            }
                        }
                    }
                }
                let mut marked_facts: Vec<(&Src, Vec<(&str, Marking)>)> =
                    marked.iter().map(|(&i, st)| (&canon.stmts[i].src, st.clone())).collect();
                // And this contribution's own facts that mention such an unknown, in a continuity whose view this one's
                // facts come from or reach, with the markings of that view once the contribution is in: a fact that may
                // match one of them settles it as surely as if it had been stated earlier (spec 5, item 4).
                for s in &c.sections {
                    let Section::In { cont: k, stmts: ks, .. } = s else { continue };
                    let kchain = chain_with(canon, c, k);
                    if !chain.contains(k) && !kchain.contains(cont) {
                        continue;
                    }
                    let mut kmarks = kchain.iter().find(|x| canon.cont(x).is_some()).map_or(&none, |x| marks_of(x)).clone();
                    for s2 in &c.sections {
                        if let Section::In { cont: k2, stmts: s2s, .. } = s2 {
                            if kchain.contains(k2) {
                                kmarks.extend(s2s.iter().filter_map(|x| Marking::of_stmt(&x.stmt)).map(|(u, m)| (u.to_string(), m)));
                            }
                        }
                    }
                    for f in ks {
                        let Stmt::Fact(a) = &f.stmt else { continue };
                        let st = settled(&a.args, &kmarks);
                        if !st.is_empty() {
                            marked_facts.push((f, st));
                        }
                    }
                }
                for src in stmts {
                    out.push(match &src.stmt {
                        Stmt::Sort(x) if b.sorts.contains(x) => r(Class::A, src, "repeats an existing sort declaration (no effect)"),
                        Stmt::Sort(_) => r(Class::B, src, "new sort"),
                        Stmt::Pred(p, ..) => match b.preds.get(p) {
                            Some((t, _)) if *t == src.text => r(Class::A, src, "repeats an existing predicate declaration (no effect)"),
                            Some(_) => r(Class::C, src, format!("redeclares the existing predicate {p}")),
                            None => r(Class::B, src, format!("new predicate {p}")),
                        },
                        Stmt::Entity(..) => r(Class::A, src, "entity declaration"),
                        Stmt::Same(a, b2) => r(
                            Class::B,
                            src,
                            format!("same statement: {a} and {b2} become one thing, which changes what every existing fact about either name means"),
                        ),
                        Stmt::Symbol(..) => {
                            let (u, m) = Marking::of_stmt(&src.stmt).expect("an unknown declaration");
                            let (class, why) = m.declaration(u);
                            match b.marks.get(u) {
                                Some(old) if old.is_choice() != m.is_choice() && retracted_decls.contains(u) => r(
                                    Class::B,
                                    src,
                                    format!("turns {u} from {} into {}", if old.is_choice() { "a choice" } else { "an unknown" }, if m.is_choice() { "a choice" } else { "an unknown" }),
                                ),
                                _ => r(class, src, why),
                            }
                        }
                        Stmt::Fact(a) => {
                            let sl = protected_in(&a.args, &marks);
                            let closed = closures.iter().find(|(p, pat)| **p == a.pred && may_match(pat, &a.args, &domains, &rep));
                            // A fact never settles anything by matching itself.
                            let answers = marked_facts.iter().filter(|(f, _)| f.text != src.text).find_map(|(f, st)| match &f.stmt {
                                Stmt::Fact(x) if x.pred == a.pred && may_match(&x.args, &a.args, &domains, &rep) => Some((f, st.to_vec())),
                                _ => None,
                            });
                            if let Some((f, st)) = answers {
                                let how = format!("may match {}", f.text.trim_end_matches('.'));
                                let mut rs: Vec<Reason> = st.into_iter().filter_map(|(u, m)| settle(src, u, m, how.clone(), &mut forbid)).collect();
                                rs.sort_by_key(|x| std::cmp::Reverse(x.class));
                                let mut first = rs.swap_remove(0);
                                if first.class == Class::C && !first.reason.contains("unknowable") {
                                    first.reason = format!("{how}, which mentions a sealed unknown: it answers or pre-empts the mystery");
                                }
                                first
                            } else if !sl.is_empty() {
                                r(Class::B, src, format!("mentions {sl}"))
                            } else if let Some(cs) = free.get(&a.pred).filter(|_| !new_preds.contains_key(&a.pred)) {
                                r(Class::B, src, format!(
                                    "fact of {}, a free exemption: constraints depend on it only negatively ({}), so a fact of it can only switch them off and nothing checks it",
                                    a.pred,
                                    cs.join(", ")
                                ))
                            } else if guarded(&a.pred) {
                                r(Class::B, src, format!("fact of the guarded predicate {}", a.pred))
                            } else if let Some((p, pat)) = closed {
                                let pat: Vec<String> = pat.iter().map(|t| t.to_string()).collect();
                                r(Class::B, src, format!("matches the closure closed {p}({})", pat.join(",")))
                            } else if a.pred == "before" {
                                r(Class::A, src, "before fact")
                            } else if new_preds.contains_key(&a.pred) {
                                r(Class::A, src, format!("fact of {} (the predicate itself is new in this contribution)", a.pred))
                            } else {
                                r(Class::A, src, "fact of an existing predicate")
                            }
                        }
                        Stmt::Closed(a) => r(Class::B, src, format!("closure of {}", a.pred)),
                        Stmt::Rule(h, _) if new_preds.contains_key(&h.pred) => {
                            r(Class::B, src, format!("rule for {}, a predicate new in this contribution", h.pred))
                        }
                        Stmt::Rule(h, _) => r(Class::C, src, format!("foundational rule: {} already exists, so this changes what it means", h.pred)),
                        Stmt::Constraint(name, _, body) => match anchored(body, &anchoring) {
                            Some(p) => r(Class::B, src, format!("constraint {name} anchored on {p}, new in this contribution")),
                            None => r(Class::C, src, format!("foundational constraint {name}: not anchored on new vocabulary")),
                        },
                        Stmt::Unreachable(name, ..) => r(
                            Class::C,
                            src,
                            format!("unreachable {name}: it removes choice combinations from checking (a relaxation, the owner's)"),
                        ),
                    });
                }
                // Excluding an inherited fact that mentions a marked unknown settles it there, as retracting it would
                // (spec 5, item 4): the continuity may then state a value.
                for src in excludes {
                    let st = if let Stmt::Fact(a) = &src.stmt { settled(&a.args, inherited) } else { vec![] };
                    if st.is_empty() {
                        out.push(r(Class::B, src, format!("exclusion from {cont}")));
                    }
                    for (u, m) in st {
                        let said = if m == Marking::Sealed { format!("sealed {u}") } else { u.to_string() };
                        out.extend(settle(src, u, m, format!("excludes from {cont} a fact that mentions {said}"), &mut forbid));
                    }
                }
            }
            Section::Continuity { name, parent, merges, line } if merges.is_empty() => out.push(Reason {
                class: Class::B,
                line: *line,
                statement: format!("@continuity {name} from {parent}"),
                reason: "new continuity".into(),
            }),
            Section::Continuity { name, parent, merges, line } => out.push(Reason {
                class: Class::C,
                line: *line,
                statement: format!("@continuity {name} from {parent} merges {}", merges.join(", ")),
                reason: "creates a merged continuity: it declares that incompatible branches are jointly the past (the owner's)".into(),
            }),
            Section::Retract { cont, stmts, .. } => {
                for src in stmts {
                    retraction(src, cont, "retracts", &mut out, &mut forbid, false);
                }
            }
            Section::Proposed { stmts, .. } => {
                for src in stmts {
                    out.push(r(Class::A, src, "proposed: on record, not canon"));
                }
            }
            Section::ProposedRetract { stmts, .. } => {
                for src in stmts {
                    out.push(r(Class::A, src, "proposed removal: on record, nothing is retracted until it is adopted"));
                }
            }
            Section::Adopts { entry, line } => out.push(Reason {
                class: Class::B,
                line: *line,
                statement: format!("@adopts {entry}"),
                reason: "adopts a proposal into canon: at least a steward; the adopted statements are classed as this contribution's own"
                    .into(),
            }),
            Section::Telling { name, line, .. } => out.push(Reason {
                class: Class::C,
                line: *line,
                statement: format!("@telling {name}"),
                reason: if canon.tellings_in_force().iter().any(|t| t.name == *name) {
                    "changes a telling rule (the owner's)".into()
                } else {
                    "adds a telling rule (the owner's)".into()
                },
            }),
            Section::Retire { cont, line } => out.push(Reason {
                class: Class::C,
                line: *line,
                statement: format!("@retire {cont}"),
                reason: "retires a continuity and its descendants".into(),
            }),
            Section::Supersedes { entry, line }
                if (*entry as usize) <= canon.entries.len()
                    && canon.proposals.iter().any(|p| p.owner == *entry)
                    && !canon.stmts.iter().any(|s| s.owner == *entry)
                    && !canon.tellings.iter().any(|t| t.owner == *entry) =>
            {
                let own = party(&canon.entry(*entry).author) == party(author);
                out.push(Reason {
                    class: if own { Class::A } else { Class::B },
                    line: *line,
                    statement: format!("@supersedes {entry}"),
                    reason: if own { "withdraws the author's own proposal".into() } else { "withdraws another author's proposal".into() },
                });
            }
            Section::Supersedes { entry, line } => {
                for t in canon.tellings.iter().filter(|t| t.owner == *entry && (*entry as usize) <= canon.entries.len()) {
                    out.push(Reason {
                        class: Class::C,
                        line: *line,
                        statement: format!("@supersedes {entry}"),
                        reason: format!("removes the telling rule {} (the owner's)", t.name),
                    });
                }
                let own = (*entry as usize) <= canon.entries.len() && party(&canon.entry(*entry).author) == party(author) && *entry != n;
                out.push(Reason {
                    class: if own && own_free { Class::A } else { Class::B },
                    line: *line,
                    statement: format!("@supersedes {entry}"),
                    reason: if own && own_free {
                        "supersedes the author's own entry, and nothing else depends on it".into()
                    } else {
                        "supersession (a revision)".into()
                    },
                });
                for st in canon.stmts.iter().filter(|s| s.owner == *entry && s.retracted.is_none()) {
                    retraction(
                        &Src { line: *line, ..st.src.clone() },
                        &st.cont,
                        &format!("supersession of entry {entry} retracts"),
                        &mut out,
                        &mut forbid,
                        own && own_free,
                    );
                }
            }
            _ => {}
        }
    }
    // A carried fact is classed as a fact added to the merged continuity, and at least B: carrying needs a steward.
    for x in out.iter_mut() {
        if let Some((strand, cont)) = carried.get(&x.line).filter(|_| !x.statement.starts_with('@')) {
            x.reason =
                format!("carried from {strand} into the merged continuity {cont} (at least a steward); as a fact of {cont}: {}", x.reason);
            x.class = x.class.max(Class::B);
        }
    }
    forbid.sort();
    forbid.dedup();
    (out, forbid)
}
