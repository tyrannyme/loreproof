//! Authority (system spec 7): each contribution's class, computed from its content and the canon before it,
//! with a reason per statement. The author cannot declare it, and statement order does not matter: every
//! "new in the same contribution" test is made against the whole contribution first.
use crate::canon::Canon;
use crate::contrib::{Contribution, Section, Src};
use crate::open::Marking;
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
    sealed: BTreeSet<String>,
    domains: BTreeMap<String, Dom>,
}

fn before(canon: &Canon) -> Before {
    let mut b = Before { preds: BTreeMap::new(), sorts: BTreeSet::new(), sealed: BTreeSet::new(), domains: BTreeMap::new() };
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
                Stmt::Unknown(u, _, d, _) => {
                    if Marking::of_stmt(&s.stmt).is_some_and(|m| m.1.protected()) {
                        b.sealed.insert(u.clone());
                    }
                    b.domains.insert(u.clone(), d.clone());
                }
                _ => {}
            }
        }
    }
    b
}

fn unknowns(args: &[Term]) -> Vec<&str> {
    args.iter().filter_map(|t| if let Term::Unk(u) = t { Some(u.as_str()) } else { None }).collect()
}

/// Whether a closure pattern may match a fact (no column separates them, spec kernel 4.2).
fn may_match(closure: &[Term], fact: &[Term], domains: &BTreeMap<String, Dom>) -> bool {
    closure.iter().zip(fact).all(|(c, f)| match (c, f) {
        (Term::Any, _) => true,
        (Term::Unk(u), k) | (k, Term::Unk(u)) => match (domains.get(u), k) {
            (Some(Dom::Set(s)), Term::Ent(e)) => s.contains(e),
            (Some(Dom::Range(lo, hi)), Term::Int(n)) => lo <= n && n <= hi,
            _ => true,
        },
        (a, b) => a == b,
    })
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
    let b = before(canon);
    let mut out = vec![];
    // Adopted statements are classed as this contribution's own (spec 7, 13).
    let expanded = canon.expand_adoptions(c);
    let c = &expanded;
    // Everything new in this contribution, whatever the order of its statements.
    let mut new_preds: BTreeMap<String, bool> = BTreeMap::new();
    let mut sealed = b.sealed.clone();
    let mut domains = b.domains.clone();
    for s in &c.sections {
        if let Section::In { stmts, .. } = s {
            for src in stmts {
                match &src.stmt {
                    Stmt::Pred(p, _, g) if !b.preds.contains_key(p) => _ = new_preds.insert(p.clone(), *g),
                    Stmt::Unknown(u, _, d, _) => {
                        if Marking::of_stmt(&src.stmt).is_some_and(|m| m.1.protected()) {
                            sealed.insert(u.clone());
                        }
                        domains.insert(u.clone(), d.clone());
                    }
                    _ => {}
                }
            }
        }
    }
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
    let sealed_in = |args: &[Term]| unknowns(args).into_iter().filter(|u| sealed.contains(*u)).map(str::to_string).collect::<Vec<_>>();
    let retraction = |src: &Src, what: &str, out: &mut Vec<Reason>, lower: bool| {
        let rev = if lower { Class::A } else { Class::B };
        let lowered = if lower { " (the author's own entry, and nothing else depends on it)" } else { "" };
        out.push(match &src.stmt {
            Stmt::Fact(a) if !sealed_in(&a.args).is_empty() => {
                r(Class::C, src, format!("{what} a fact that mentions sealed {}: resolves a sealed unknown", sealed_in(&a.args).join(", ")))
            }
            Stmt::Unknown(u, _, _, true) => r(Class::C, src, format!("{what} the declaration of sealed {u}: resolves a sealed unknown")),
            Stmt::Fact(_) => r(rev, src, format!("{what} a fact (a revision){lowered}")),
            Stmt::Entity(..) => r(rev, src, format!("{what} an entity (a revision){lowered}")),
            Stmt::Unknown(..) => r(rev, src, format!("{what} an unknown (a revision){lowered}")),
            Stmt::Rule(..) => r(Class::C, src, format!("{what} a rule (a relaxation)")),
            Stmt::Constraint(..) => r(Class::C, src, format!("{what} a constraint (a relaxation)")),
            Stmt::Closed(_) => r(Class::C, src, format!("{what} a closure (a relaxation)")),
            Stmt::Sort(_) | Stmt::Pred(..) => r(Class::C, src, format!("{what} a sort or predicate declaration (a relaxation)")),
        });
    };
    for s in &c.sections {
        match s {
            Section::In { cont, stmts, excludes, .. } => {
                let chain = canon.chain(cont);
                let stmts_of = |cs: &[String]| -> Vec<&Src> {
                    let ix: BTreeSet<usize> = cs.iter().flat_map(|cn| canon.stmts_in(cn)).collect();
                    ix.into_iter().map(|i| &canon.stmts[i].src).collect()
                };
                let closures: Vec<(&String, &Vec<Term>)> = stmts_of(&chain)
                    .into_iter()
                    .filter_map(|s| if let Stmt::Closed(a) = &s.stmt { Some((&a.pred, &a.args)) } else { None })
                    .collect();
                // Existing facts that mention a sealed unknown, in the views this continuity's facts come from or reach.
                let reach: Vec<String> = chain.iter().cloned().chain(canon.descendants(cont)).collect();
                let sealed_facts: Vec<&Src> = stmts_of(&reach)
                    .into_iter()
                    .filter(|s| matches!(&s.stmt, Stmt::Fact(a) if unknowns(&a.args).iter().any(|u| b.sealed.contains(*u))))
                    .collect();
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
                        Stmt::Unknown(..) => {
                            let (u, m) = Marking::of_stmt(&src.stmt).expect("an unknown declaration");
                            let (class, why) = m.declaration(u);
                            r(class, src, why)
                        }
                        Stmt::Fact(a) => {
                            let sl = sealed_in(&a.args);
                            let closed = closures.iter().find(|(p, pat)| **p == a.pred && may_match(pat, &a.args, &domains));
                            let answers = sealed_facts.iter().find(|f| matches!(&f.stmt, Stmt::Fact(x) if x.pred == a.pred && may_match(&x.args, &a.args, &domains)));
                            if let Some(f) = answers {
                                r(Class::C, src, format!("may match {}, which mentions a sealed unknown: it answers or pre-empts the mystery", f.text.trim_end_matches('.')))
                            } else if !sl.is_empty() {
                                r(Class::B, src, format!("mentions sealed {}", sl.join(", ")))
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
                    });
                }
                for src in excludes {
                    out.push(r(Class::B, src, format!("exclusion from {cont}")));
                }
            }
            Section::Continuity { name, parent, line } => out.push(Reason {
                class: Class::B,
                line: *line,
                statement: format!("@continuity {name} from {parent}"),
                reason: "new continuity".into(),
            }),
            Section::Retract { stmts, .. } => {
                for src in stmts {
                    retraction(src, "retracts", &mut out, false);
                }
            }
            Section::Proposed { stmts, .. } => {
                for src in stmts {
                    out.push(r(Class::A, src, "proposed: on record, not canon"));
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
                        &format!("supersession of entry {entry} retracts"),
                        &mut out,
                        own && own_free,
                    );
                }
            }
            _ => {}
        }
    }
    out
}
