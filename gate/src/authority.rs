//! Authority (system spec 7): each contribution's class, computed from what it changes in the canon (its `Effect`)
//! and the canon before it, with a reason per change. The author cannot declare it, and neither the order of statements
//! nor the directives that made a change matter: the same effect gets the same class whatever its phrasing.
use crate::canon::{Canon, Effect, Index, Route, Status};
use crate::contrib::Src;
use crate::open::{Marking, Settle};
use crate::text::{quoted, Text};
use loreproof_kernel::syntax::{Dom, Kind, Lit, Stmt, Term};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Class {
    #[default]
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

fn at(class: Class, line: usize, statement: String, reason: impl Into<String>) -> Reason {
    Reason { class, line, statement, reason: reason.into() }
}

/// The class: the highest any reason requires.
pub fn class_of(rs: &[Reason]) -> Class {
    rs.iter().map(|x| x.class).max().unwrap_or(Class::A)
}

/// The party behind an identity: its NAME whatever the role prefix (spec 7.1), or `owner`.
pub fn party(id: &str) -> &str {
    id.split_once(':').map_or(id, |x| x.1)
}

/// Whether an identity uses the reserved name `owner` without being the owner (spec 7.1): `agent:owner`,
/// `steward:owner` and `reviewer:owner` are rejected.
pub fn reserved(id: &str) -> bool {
    id != "owner" && party(id) == "owner"
}

/// Whether `id` is an identity (spec 7.1), as `--as` takes it and as records hold it: `owner`, `agent:NAME`,
/// `steward:NAME` and, where a `reviewer` may act, `reviewer:NAME`.
pub fn is_identity(id: &str, reviewer: bool) -> bool {
    let ok_name = |n: &str| !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || "_.-".contains(c));
    let role = |r: &str| id.strip_prefix(r).is_some_and(ok_name);
    !reserved(id) && (id == "owner" || role("agent:") || role("steward:") || (reviewer && role("reviewer:")))
}

/// Why a recorded approval is not one that `review` records for this author's contribution, if it is not.
pub fn approver_problem(by: &str, author: &str) -> Option<String> {
    if !is_identity(by, false) || by.starts_with("agent:") {
        Some(format!("the approval by {} is not by a steward or the owner (spec 7.1)", quoted(by)))
    } else if by != "owner" && party(by) == party(author) {
        Some(format!("the approval by {} is by the same party as the author {}", quoted(by), quoted(author)))
    } else {
        None
    }
}

/// Why a recorded reviewer is not one that `attest` records for an entry by this author, if it is not.
pub fn reviewer_problem(who: &str, author: &str) -> Option<String> {
    if !is_identity(who, true) || who.starts_with("agent:") {
        Some(format!("the attestation by {} is not by a reviewer, a steward or the owner (spec 7.1)", quoted(who)))
    } else if party(who) == party(author) {
        Some(format!("the attestation by {} is by the same party as the author {}", quoted(who), quoted(author)))
    } else {
        None
    }
}

/// Whether the approvals given are enough for the class (spec 7.2). The owner's authority covers every class.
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

/// Whether a constraint body is anchored on the given predicates (spec 7.3): some positive atom over one of them
/// shares a variable with the rest of the body.
fn anchored(body: &[Lit], anchoring: &BTreeSet<String>) -> Option<String> {
    body.iter().enumerate().find_map(|(i, l)| {
        let Lit::Pos(a) = l else { return None };
        let rest: BTreeSet<&str> = body.iter().enumerate().filter(|(k, _)| *k != i).flat_map(|(_, x)| vars(x)).collect();
        (anchoring.contains(&a.pred) && !vars(l).is_disjoint(&rest)).then(|| a.pred.clone())
    })
}

/// What the canon before the contribution already has, over every continuity's view: predicate declarations with
/// their `guarded` flag, sorts, and every unknown's and choice's type and domain.
struct Before {
    preds: BTreeMap<String, (String, bool)>,
    sorts: BTreeSet<String>,
    marks: BTreeMap<String, Marking>,
    domains: BTreeMap<String, (String, Dom)>,
}

fn before(canon: &Canon, ix: &Index) -> Before {
    let mut b = Before { preds: BTreeMap::new(), sorts: BTreeSet::new(), marks: BTreeMap::new(), domains: BTreeMap::new() };
    for l in crate::canon::prelude() {
        match &l.stmt {
            Stmt::Sort(x) => _ = b.sorts.insert(x.clone()),
            Stmt::Pred(p, _, g) => _ = b.preds.insert(p.clone(), (l.stmt.text(), *g)),
            _ => {}
        }
    }
    b.preds.insert("before".into(), (String::new(), false));
    let all: BTreeSet<usize> = ix.views.values().flatten().copied().collect();
    for i in all {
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
    b
}

/// Whether every value of `old` is one of `new`.
fn covers(new: &Dom, old: &Dom) -> bool {
    match (new, old) {
        (Dom::Range(a, b), Dom::Range(c, d)) => a <= c && d <= b,
        (Dom::Set(n), Dom::Set(o)) => o.iter().all(|x| n.contains(x)),
        _ => false,
    }
}

/// How many values a domain has.
fn size(d: &Dom) -> u64 {
    match d {
        Dom::Range(lo, hi) => u64::try_from(i128::from(*hi) - i128::from(*lo) + 1).unwrap_or(u64::MAX),
        Dom::Set(s) => s.len() as u64,
    }
}

/// Every unknown's and choice's marking in a view given as statement indices.
fn marks_of(canon: &Canon, view: impl Iterator<Item = usize>) -> BTreeMap<String, Marking> {
    view.filter_map(|i| Marking::of_stmt(&canon.stmts[i].src.stmt)).map(|(u, m)| (u.to_string(), m)).collect()
}

/// Every unknown's and choice's marking in the view of the existing continuity `cont`: the unknowns it declares or
/// inherits (spec 4.1), so that a marking follows its unknown into every continuity below the one that declares it.
pub fn marks_in(canon: &Canon, cont: &str) -> BTreeMap<String, Marking> {
    marks_of(canon, canon.stmts_in(cont).into_iter())
}

/// The stricter of two markings of one unknown, before and after a contribution (spec 5.3): a contribution that
/// changes a marking is judged under the stricter one. A choice is a choice.
pub fn stricter(old: Option<Marking>, now: Option<Marking>) -> Option<Marking> {
    match (old, now) {
        (Some(o), Some(n)) if !o.is_choice() && !n.is_choice() => Some(o.max(n)),
        (o, n) => n.or(o),
    }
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

/// The polarity with which each constraint depends on each base predicate (spec 7.4): through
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

/// Free exemption predicates (spec 7.4): base predicates some constraint depends on negatively and none positively,
/// with the constraints they switch off.
pub fn free_exemptions<'a>(stmts: impl Iterator<Item = &'a Stmt>) -> BTreeMap<String, Vec<String>> {
    polarities(stmts)
        .into_iter()
        .filter(|(_, (pos, neg))| pos.is_empty() && !neg.is_empty())
        .map(|(p, (_, neg))| (p, neg.into_iter().collect()))
        .collect()
}

/// A fact of a view (its index) with the unknowns in it whose settling needs more than class A, and their markings.
type Marked = (usize, Vec<(String, Marking)>);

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

/// The unknowns among some terms that settling needs more than class A for (spec 7.2), with their markings, strictest
/// first.
fn settled<'a>(args: &'a [Term], marks: &BTreeMap<String, Marking>) -> Vec<(&'a str, Marking)> {
    let mut out: Vec<(&str, Marking)> =
        unknowns(args).into_iter().filter_map(|u| marks.get(u).filter(|m| m.settling() != Settle::Free).map(|m| (u, *m))).collect();
    out.sort_by_key(|(u, m)| (std::cmp::Reverse(*m), *u));
    out.dedup();
    out
}

/// Something that leaves a view because its entry is quarantined (spec 10.1), and the continuity that held it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Leaving {
    pub entry: u32,
    pub continuity: String,
    pub statement: String,
    /// Its index in `Canon::stmts`, for a statement of the language.
    #[serde(skip)]
    pub stmt: Option<usize>,
}

/// What leaves the views because the canon `after` has entries quarantined that `before` has in view: their statements
/// (not one that the view still holds because another entry states it too), exclusions, claim sets and telling rules.
pub fn leaving(before: &Canon, after: &Canon) -> Vec<Leaving> {
    let gone: BTreeSet<u32> =
        (1..=before.head()).filter(|&e| before.status(e).in_view() && after.status(e) == Status::Quarantined).collect();
    if gone.is_empty() {
        return vec![];
    }
    let (bix, aix) = (before.index(), after.index());
    let mut out: Vec<Leaving> = vec![];
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for (c, view) in bix.views.iter().filter(|(c, _)| aix.views.contains_key(*c)) {
        let held: BTreeSet<&str> = aix.view(c).map(|i| after.stmts[i].src.text.as_str()).collect();
        for &i in view {
            let s = &after.stmts[i];
            if gone.contains(&s.owner) && s.retracted.is_none() && !held.contains(s.src.text.as_str()) && seen.insert(i) {
                out.push(Leaving { entry: s.owner, continuity: s.cont.clone(), statement: s.src.text.clone(), stmt: Some(i) });
            }
        }
    }
    let other = |entry: u32, continuity: &str, statement: String| Leaving { entry, continuity: continuity.into(), statement, stmt: None };
    out.extend(
        before.excludes.iter().filter(|x| gone.contains(&x.owner)).map(|x| other(x.owner, &x.cont, format!("@exclude {}", x.src.text))),
    );
    out.extend(before.claimsets.iter().filter(|x| gone.contains(&x.owner)).map(|x| other(x.owner, &x.cont, format!("@claims {}", x.name))));
    let told = before.tellings_in_force().into_iter().filter(|t| gone.contains(&t.owner));
    out.extend(told.map(|t| other(t.owner, "every continuity", format!("@telling {}", t.name))));
    out.sort_by_key(|l| (l.entry, l.stmt.unwrap_or(usize::MAX)));
    out
}

/// The reasons for the effect of contribution `n` by `author` on the canon `before` (spec 7.2), which gave the canon
/// `after`, and what no class allows (spec 5.4: settling an `unknowable` unknown), as (line, message) naming the only
/// way out. `own_free` says that nothing else depends on what the contribution removes (no other entry was quarantined or
/// made stale), which lowers the supersession of the author's own entries to class A. Reasons come in line order.
pub fn classify(before: &Canon, after: &Canon, eff: &Effect, n: u32, author: &str, own_free: bool) -> (Vec<Reason>, Vec<(usize, String)>) {
    let (bix, aix) = (before.index(), after.index());
    let b = self::before(before, &bix);
    let mut out: Vec<Reason> = vec![];
    let mut forbid: Vec<(usize, String)> = vec![];
    let added: Vec<usize> = eff.added.clone();
    let src_of = |i: usize| &after.stmts[i].src;
    // Names joined by `same` in any view, before or after: reading two names as one where only some views do can only
    // make more facts match, which only raises a class.
    let reps = crate::canon::representatives(
        bix.views.values().chain(aix.views.values()).flatten().collect::<BTreeSet<_>>().into_iter().map(|&i| &after.stmts[i].src.stmt),
    );
    let rep = |x: &str| reps.get(x).cloned().unwrap_or_else(|| x.to_string());
    // Everything new in this contribution, whatever the order of its statements.
    let mut new_preds: BTreeMap<String, bool> = BTreeMap::new();
    let mut domains = b.domains.clone();
    // Unknowns and choices declared here, with their type and domain: an existing name declared again (after its
    // declaration is retracted) changes only its marking or kind when the type and domain are the same.
    let mut declared: BTreeMap<String, (String, Dom, Marking)> = BTreeMap::new();
    for &i in &added {
        match &src_of(i).stmt {
            Stmt::Pred(p, _, g) if !b.preds.contains_key(p) => _ = new_preds.insert(p.clone(), *g),
            Stmt::Symbol(u, ty, d, k) => {
                domains.insert(u.clone(), (ty.clone(), d.clone()));
                declared.insert(u.clone(), (ty.clone(), d.clone(), Marking::of_kind(*k)));
            }
            _ => {}
        }
    }
    let retracted_decls: BTreeSet<String> = eff
        .retracted
        .iter()
        .filter_map(|&(i, ..)| if let Stmt::Symbol(u, ..) = &after.stmts[i].src.stmt { Some(u.clone()) } else { None })
        .collect();
    // Whether this contribution adds, retracts, excludes or expects anything that mentions `u` besides its declaration.
    let touches = |u: &str| -> bool {
        let other = |s: &Stmt| !matches!(s, Stmt::Symbol(x, ..) if x == u) && mentions(&s.text(), u);
        added.iter().chain(eff.retracted.iter().map(|r| &r.0)).any(|&i| other(&after.stmts[i].src.stmt))
            || eff.excluded.iter().any(|&i| other(&after.excludes[i].src.stmt))
            || eff.expects.iter().any(|&i| mentions(&after.expects[i].item.atom.text(), u))
    };
    // An existing unknown whose declaration is retracted and declared again with the same type and domain: only its
    // marking or kind changes (the new marking), which settles nothing (spec 5.4). A changed marking counts only
    // when the contribution does nothing else to the unknown; otherwise retracting the declaration is settling.
    let redeclared = |u: &str| -> Option<Marking> {
        let (ty, d) = b.domains.get(u)?;
        declared.get(u).filter(|x| &x.0 == ty && &x.1 == d).map(|x| x.2)
    };
    let not_only = |u: &str| -> bool {
        let old = b.marks.get(u).copied().unwrap_or(Marking::Unmarked);
        redeclared(u).is_some_and(|new| new != old && !new.is_choice() && !old.is_choice()) && touches(u)
    };
    let reshaped = |u: &str| -> Option<Marking> { redeclared(u).filter(|_| !not_only(u)) };
    // Unknowable unknowns whose marking this contribution retracts.
    let unmarking: BTreeSet<String> = retracted_decls
        .iter()
        .filter(|u| b.marks.get(*u) == Some(&Marking::Unknowable) && redeclared(u).is_some_and(|m| m != Marking::Unknowable))
        .cloned()
        .collect();
    // Predicates that anchor a constraint: new base predicates, and new derived ones every rule of which has a positive
    // body atom over an anchoring predicate.
    let rules: Vec<(&String, &Vec<Lit>)> =
        added.iter().filter_map(|&i| if let Stmt::Rule(h, body) = &src_of(i).stmt { Some((&h.pred, body)) } else { None }).collect();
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
    let free = free_exemptions(aix.view("trunk").map(|i| &after.stmts[i].src.stmt));
    let guarded = |p: &str| new_preds.get(p).copied().unwrap_or(false) || b.preds.get(p).is_some_and(|x| x.1);
    // Each continuity's view before the contribution: its own, or for one it creates, its nearest existing ancestor's.
    let base = |c: &str| -> String { after.chain(c).into_iter().find(|x| bix.views.contains_key(x)).unwrap_or_else(|| "trunk".into()) };
    let mut marks_cache: BTreeMap<String, BTreeMap<String, Marking>> = BTreeMap::new();
    // The markings that count in a continuity: for each unknown of its view before or after, the stricter (spec 5.3).
    let mut marks_at = |c: &str| -> BTreeMap<String, Marking> {
        marks_cache
            .entry(c.to_string())
            .or_insert_with(|| {
                let (old, now) = (marks_of(before, bix.view(&base(c))), marks_of(after, aix.view(c)));
                old.keys()
                    .chain(now.keys())
                    .filter_map(|u| stricter(old.get(u).copied(), now.get(u).copied()).map(|m| (u.clone(), m)))
                    .collect()
            })
            .clone()
    };
    // Unknowns a fact mentions whose mention needs class B (sealed, unknowable), as `sealed ?x, unknowable ?y`.
    let protected_in = |args: &[Term], marks: &BTreeMap<String, Marking>| {
        let mut v: Vec<String> = unknowns(args)
            .into_iter()
            .filter_map(|u| marks.get(u).filter(|m| m.protected()).map(|m| format!("{} {u}", m.word())))
            .collect();
        v.dedup();
        v.join(", ")
    };
    // The reason for settling an existing unknown (spec 7.2), or a rejection for an unknowable one.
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
    // Whether entry `e` is the author's own (spec 7.1: the same party).
    let own = |e: u32| e != n && (e as usize) <= before.entries.len() && party(&before.entry(e).author) == party(author);
    let lowered = |route: Route| matches!(route, Route::Supersede(e) if own(e) && own_free);
    // Retracting a statement of `cont`.
    let retraction = |src: &Src, cont: &str, what: &str, out: &mut Vec<Reason>, forbid: &mut Vec<(usize, String)>, lower: bool| {
        let rev = if lower { Class::A } else { Class::B };
        let lowered = if lower { " (the author's own entry, and nothing else depends on it)" } else { "" };
        let marks = marks_of(before, bix.view(&base(cont)));
        if let Stmt::Fact(a) = &src.stmt {
            let st = settled(&a.args, &marks);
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
                // Fewer values of a choice: the combinations with the rest are no longer checked, as with `unreachable`.
                None if old.is_choice() && declared.get(u).is_some_and(|d| d.2.is_choice() && !covers(&d.1, &b.domains[u].1)) => out.push(r(
                    Class::C,
                    src,
                    format!("{what} {u} to declare it again without some of its values: combinations with them are no longer checked (a relaxation)"),
                )),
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
    // Existing facts (and this contribution's own) that mention an unknown whose settling needs more than class A, by
    // continuity: a fact added to a view that holds one of them and that may match it settles the unknown (spec 5.4,
    // item 3), in every continuity whose view would contain the added fact.
    let mut marked_cache: BTreeMap<String, Vec<Marked>> = BTreeMap::new();
    // The most choice combinations of a view that holds statement `i`.
    let combinations = |i: usize| -> u64 {
        let of = |c: &str| {
            let choices = aix.view(c).filter_map(|k| match &after.stmts[k].src.stmt {
                Stmt::Symbol(_, _, d, Kind::Choice) => Some(size(d)),
                _ => None,
            });
            choices.fold(1u64, u64::saturating_mul)
        };
        aix.holding(i).map(of).max().unwrap_or(1)
    };
    for &i in &added {
        let src = src_of(i);
        let cont = after.stmts[i].cont.clone();
        let reason = match &src.stmt {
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
                        format!(
                            "turns {u} from {} into {}",
                            if old.is_choice() { "a choice" } else { "an unknown" },
                            if m.is_choice() { "a choice" } else { "an unknown" }
                        ),
                    ),
                    // Every combination of every choice is checked, so one that leaves too many takes from everyone's checks.
                    _ if m.is_choice() && combinations(i) > crate::just::COMBINATIONS => r(
                        Class::B,
                        src,
                        format!(
                            "declares the choice {u}, which leaves {} choice combinations in a view (more than {}): each is checked at every submission, and what reports say of them is approximate",
                            combinations(i),
                            crate::just::COMBINATIONS
                        ),
                    ),
                    _ => r(class, src, why),
                }
            }
            Stmt::Fact(a) => {
                // Every continuity whose view would contain the fact: its own, and those below it that do not exclude it.
                let reach: Vec<String> = aix.holding(i).map(str::to_string).collect();
                let mut answers: Option<(String, Vec<(String, Marking)>)> = None;
                let mut closed: Option<(String, Vec<Term>, String)> = None;
                for c in &reach {
                    let marks = marks_at(c);
                    let marked = marked_cache.entry(c.clone()).or_insert_with(|| {
                        aix.view(c)
                            .filter_map(|k| match &after.stmts[k].src.stmt {
                                Stmt::Fact(x) => {
                                    let st: Vec<(String, Marking)> =
                                        settled(&x.args, &marks).into_iter().map(|(u, m)| (u.to_string(), m)).collect();
                                    (!st.is_empty()).then_some((k, st))
                                }
                                _ => None,
                            })
                            .collect()
                    });
                    // A fact never settles anything by matching itself.
                    if answers.is_none() {
                        answers = marked.iter().filter(|(k, _)| after.stmts[*k].src.text != src.text).find_map(|(k, st)| {
                            match &after.stmts[*k].src.stmt {
                                Stmt::Fact(x) if x.pred == a.pred && may_match(&x.args, &a.args, &domains, &rep) => {
                                    Some((after.stmts[*k].src.text.clone(), st.clone()))
                                }
                                _ => None,
                            }
                        });
                    }
                    if closed.is_none() {
                        closed = bix.view(&base(c)).find_map(|k| match &before.stmts[k].src.stmt {
                            Stmt::Closed(x) if x.pred == a.pred && may_match(&x.args, &a.args, &domains, &rep) => {
                                Some((x.pred.clone(), x.args.clone(), c.clone()))
                            }
                            _ => None,
                        });
                    }
                }
                let sl = protected_in(&a.args, &marks_at(&cont));
                if let Some((f, st)) = answers {
                    let how = format!("may match {}", f.trim_end_matches('.'));
                    let mut rs: Vec<Reason> = st.iter().filter_map(|(u, m)| settle(src, u, *m, how.clone(), &mut forbid)).collect();
                    rs.sort_by_key(|x| std::cmp::Reverse(x.class));
                    let mut first = rs.swap_remove(0);
                    if first.class == Class::C && !first.reason.contains("unknowable") {
                        first.reason = format!("{how}, which mentions a sealed unknown: it answers or pre-empts the mystery");
                    }
                    first
                } else if !sl.is_empty() {
                    r(Class::B, src, format!("mentions {sl}"))
                } else if let Some(cs) = free.get(&a.pred).filter(|_| !new_preds.contains_key(&a.pred)) {
                    r(
                        Class::B,
                        src,
                        format!(
                            "fact of {}, a free exemption: constraints depend on it only negatively ({}), so a fact of it can only switch them off and nothing checks it",
                            a.pred,
                            cs.join(", ")
                        ),
                    )
                } else if guarded(&a.pred) {
                    r(Class::B, src, format!("fact of the guarded predicate {}", a.pred))
                } else if let Some((p, pat, c)) = closed {
                    let pat: Vec<String> = pat.iter().map(|t| t.text()).collect();
                    let there = if c == cont { String::new() } else { format!(" in {c}, whose view would contain it") };
                    r(Class::B, src, format!("matches the closure closed {p}({}){there}", pat.join(",")))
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
            Stmt::Unreachable(name, ..) => {
                r(Class::C, src, format!("unreachable {name}: it removes choice combinations from checking (a relaxation, the owner's)"))
            }
        };
        // A carried fact is classed as a fact added to the merged continuity, and at least B: carrying needs a steward.
        out.push(match &after.stmts[i].carried {
            Some(strand) => Reason {
                class: reason.class.max(Class::B),
                reason: format!(
                    "carried from {strand} into the merged continuity {cont} (at least a steward); as a fact of {cont}: {}",
                    reason.reason
                ),
                ..reason
            },
            None => reason,
        });
    }
    // Excluding an inherited fact that mentions a marked unknown settles it there, as retracting it would (spec 5.4):
    // the continuity may then state a value.
    for &x in &eff.excluded {
        let (src, cont) = (&after.excludes[x].src, &after.excludes[x].cont);
        let inherited = marks_of(before, bix.view(&base(cont)));
        let st = if let Stmt::Fact(a) = &src.stmt { settled(&a.args, &inherited) } else { vec![] };
        if st.is_empty() {
            out.push(r(Class::B, src, format!("exclusion from {cont}")));
        }
        for (u, m) in st {
            let said = if m == Marking::Sealed { format!("sealed {u}") } else { u.to_string() };
            out.extend(settle(src, u, m, format!("excludes from {cont} a fact that mentions {said}"), &mut forbid));
        }
    }
    for (name, line) in &eff.created {
        let x = after.cont(name).expect("a continuity it created");
        let parent = x.parent.clone().unwrap_or_default();
        out.push(if x.merges.is_empty() {
            at(Class::B, *line, format!("@continuity {name} from {parent}"), "new continuity")
        } else {
            at(
                Class::C,
                *line,
                format!("@continuity {name} from {parent} merges {}", x.merges.join(", ")),
                "creates a merged continuity: it declares that incompatible branches are jointly the past (the owner's)",
            )
        });
    }
    for (cont, line) in &eff.retired {
        out.push(at(Class::C, *line, format!("@retire {cont}"), "retires a continuity and its descendants"));
    }
    for &i in &eff.proposed {
        let p = &after.proposals[i];
        out.push(if p.retract {
            r(Class::A, &p.src, "proposed removal: on record, nothing is retracted until it is adopted")
        } else {
            r(Class::A, &p.src, "proposed: on record, not canon")
        });
    }
    for (e, line) in &eff.adopted {
        out.push(at(
            Class::B,
            *line,
            format!("@adopts {e}"),
            "adopts a proposal into canon: at least a steward; the adopted statements are classed as this contribution's own",
        ));
    }
    for &t in &eff.told {
        let t = &after.tellings[t];
        let changes = before.tellings_in_force().iter().any(|x| x.name == t.name);
        out.push(at(
            Class::C,
            t.line,
            format!("@telling {}", t.name),
            if changes { "changes a telling rule (the owner's)" } else { "adds a telling rule (the owner's)" },
        ));
    }
    // A superseded entry: its telling rules, then the supersession itself, then what leaves with it. Superseding one's
    // own entry is lowered to class A only when nothing else depends on it (spec 7.2): no other entry's facts,
    // expectations, proofs, carried facts or standing rest on anything it stated, excluded or proposed.
    for &(e, line) in &eff.superseded {
        let statement = format!("@supersedes {e}");
        for (t, _) in eff.untold.iter().filter(|(_, l)| *l == line) {
            let t = &after.tellings[*t];
            if t.owner == e {
                out.push(at(Class::C, line, statement.clone(), format!("removes the telling rule {} (the owner's)", t.name)));
            }
        }
        let only_proposals = !after.stmts.iter().any(|s| s.owner == e)
            && !after.tellings.iter().any(|t| t.owner == e)
            && after.proposals.iter().any(|p| p.owner == e);
        let lower = own(e) && own_free;
        let (class, reason) = match (only_proposals, lower) {
            (true, true) => (Class::A, "withdraws the author's own proposal, and nothing else depends on it"),
            (false, true) => (Class::A, "supersedes the author's own entry, and nothing else depends on it"),
            (true, false) if !own(e) => (Class::B, "withdraws another author's proposal"),
            _ => (Class::B, "supersession (a revision)"),
        };
        out.push(at(class, line, statement, reason));
        for &(x, _) in eff.unexcluded.iter().filter(|(x, l)| *l == line && after.excludes[*x].owner == e) {
            let (src, cont) = (&after.excludes[x].src, &after.excludes[x].cont);
            let src = Src { line, ..src.clone() };
            let why = if lower { " (the author's own entry, and nothing else depends on it)" } else { "" };
            out.push(r(
                if lower { Class::A } else { Class::B },
                &src,
                format!("supersession of entry {e} removes the exclusion of this fact from {cont} (a revision){why}"),
            ));
        }
    }
    for &(i, line, route) in &eff.retracted {
        let st = &after.stmts[i];
        let what = match route {
            Route::Retract => "retracts".to_string(),
            Route::Supersede(e) => format!("supersession of entry {e} retracts"),
            Route::Adopt(e) => format!("adopting entry {e}'s proposal retracts"),
        };
        retraction(&Src { line, ..st.src.clone() }, &st.cont, &what, &mut out, &mut forbid, lowered(route));
    }
    // What leaves a view with a quarantined entry is retracted from it (spec 10.1): the class is the effect's.
    for l in leaving(before, after) {
        let what = format!("quarantine of entry {} retracts", l.entry);
        match l.stmt {
            Some(i) => {
                let st = &after.stmts[i];
                retraction(&Src { line: 0, ..st.src.clone() }, &st.cont, &what, &mut out, &mut forbid, false);
            }
            None if l.statement.starts_with("@telling") => {
                let name = l.statement.trim_start_matches("@telling ").to_string();
                out.push(at(
                    Class::C,
                    0,
                    l.statement,
                    format!("quarantine of entry {} removes the telling rule {name} (the owner's)", l.entry),
                ));
            }
            None => out.push(at(Class::B, 0, l.statement, format!("{what} it from {} (a revision)", l.continuity))),
        }
    }
    out.sort_by_key(|x| x.line);
    forbid.sort();
    forbid.dedup();
    (out, forbid)
}
