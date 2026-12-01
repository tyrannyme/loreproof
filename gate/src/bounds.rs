//! Witness-free bounds on a view (system spec 5, item 3): what holds under every completion of the unknowns, and
//! what holds under some completion. Read commands answer from these and never look at the stored witness, so no
//! output can depend on a witness value.
//!
//! The view is rewritten into two copies of every predicate and evaluated by the kernel once, with no unknowns:
//! - the *certain* copy keeps the original names: it has the facts without unknowns, and in its rules a negated atom
//!   `not q(..)` becomes `not U(q)(..)`;
//! - the *possible* copy `U(p)` has every fact with each unknown replaced by every value of its domain, and in its
//!   rules a negated atom stays over the certain copy.
//!
//! By induction over the strata, under any witness `certain(p) ⊆ p ⊆ possible(p)`, so a certain row holds in every
//! completion and a row outside the possible copy holds in none. Completions here include those that violate
//! constraints: a row outside `certain` may still hold in every admissible completion, which is what certificates are
//! for. The rewritten statements keep their original positions, so places and statements are reported as written;
//! nothing is rendered as text and parsed again.
use crate::just::settings;
use loreproof_kernel::check::{Dom, Ty, View, T};
use loreproof_kernel::syntax::{Atom, Lit, Located, Pos, Stmt, Term};
use loreproof_kernel::{Justifier, Model, Node};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Most facts the possible copy may expand to; beyond it, reads that need the bounds are refused.
const MAX_EXPANSION: usize = 200_000;

pub struct Bounds {
    pub view: View,
    /// Prefix of the possible copy's predicate names.
    pre: String,
    /// Possible-copy fact text -> whether a fact without unknowns gives it, and the unknowns of those that do not.
    origins: HashMap<String, (bool, BTreeSet<String>)>,
    /// Possible-copy predicate name -> original name.
    back: Vec<(String, String)>,
}

fn ty_name(view: &View, ty: Ty) -> String {
    match ty {
        Ty::Sort(k) => view.sorts[k].clone(),
        Ty::Int => "int".into(),
        Ty::Time => "time".into(),
    }
}

fn values(view: &View, name: &str) -> Vec<String> {
    let Some(u) = view.unk(name) else { return vec![] };
    match &view.unks[u].dom {
        Dom::Range(lo, hi) => (*lo..=*hi).map(|v| v.to_string()).collect(),
        Dom::Set(es) => es.iter().map(|&e| view.ents[e as usize].0.clone()).collect(),
    }
}

fn domain_size(view: &View, name: &str) -> u128 {
    view.unk(name).map_or(0, |u| match &view.unks[u].dom {
        Dom::Range(lo, hi) => (*hi as i128 - *lo as i128 + 1) as u128,
        Dom::Set(es) => es.len() as u128,
    })
}

fn unknowns_of(a: &Atom) -> Vec<String> {
    let mut out: Vec<String> = a.args.iter().filter_map(|t| if let Term::Unk(u) = t { Some(u.clone()) } else { None }).collect();
    out.dedup();
    out
}

impl Bounds {
    /// Builds the bounds of a view. Constraints are dropped except those for which `keep` holds, which are kept in
    /// both copies (the possible copy named with the prefix).
    pub fn build(view: &View, keep: &dyn Fn(&str) -> bool) -> Result<Bounds, String> {
        let names: BTreeSet<String> = view.preds.iter().map(|p| p.name.clone()).collect();
        let mut pre = "lpu_".to_string();
        while names.iter().any(|n| n.starts_with(&pre)) {
            pre.insert(3, 'u');
        }
        let u = |p: &str| format!("{pre}{p}");
        let mut kept_stmts: Vec<Located> = vec![];
        let mut extra: Vec<Stmt> = vec![];
        let mut origins: HashMap<String, (bool, BTreeSet<String>)> = HashMap::new();
        let mut back: Vec<(String, String)> = vec![(u("before"), "before".into())];
        extra.push(Stmt::Pred(u("before"), vec!["time".into(), "time".into(), "int".into()], false));
        let mut expanded = 0usize;
        let mut doms: BTreeMap<String, String> = BTreeMap::new();
        let rename = |a: &Atom, to_u: bool| Atom { pred: if to_u { u(&a.pred) } else { a.pred.clone() }, args: a.args.clone() };
        for l in &view.stmts {
            let st = &l.stmt;
            let kept = match st {
                Stmt::Sort(_) | Stmt::Entity(..) => Some(st.clone()),
                Stmt::Pred(p, cols, _) => {
                    extra.push(Stmt::Pred(u(p), cols.clone(), false));
                    back.push((u(p), p.clone()));
                    Some(st.clone())
                }
                Stmt::Closed(a) => {
                    extra.push(Stmt::Closed(rename(a, true)));
                    Some(st.clone())
                }
                Stmt::Unknown(..) => None,
                Stmt::Fact(a) => {
                    let unks = unknowns_of(a);
                    if unks.is_empty() {
                        let t = rename(a, true);
                        origins.entry(t.to_string()).or_default().0 = true;
                        extra.push(Stmt::Fact(t));
                        Some(st.clone())
                    } else {
                        let size: u128 = unks.iter().map(|n| domain_size(view, n)).product();
                        expanded = expanded.saturating_add(usize::try_from(size).unwrap_or(usize::MAX));
                        if expanded > MAX_EXPANSION {
                            return Err(format!(
                                "the unknowns of {} have too many possible values ({size}) to bound what holds in every completion",
                                a
                            ));
                        }
                        let mut rows: Vec<Vec<Term>> = vec![vec![]];
                        for t in &a.args {
                            let opts: Vec<Term> = match t {
                                Term::Unk(n) => {
                                    values(view, n).into_iter().map(|v| v.parse::<i64>().map_or(Term::Ent(v.clone()), Term::Int)).collect()
                                }
                                other => vec![other.clone()],
                            };
                            rows = rows.iter().flat_map(|r| opts.iter().map(move |o| [r.clone(), vec![o.clone()]].concat())).collect();
                        }
                        for r in rows {
                            let t = Atom { pred: u(&a.pred), args: r };
                            origins.entry(t.to_string()).or_default().1.extend(unks.iter().cloned());
                            extra.push(Stmt::Fact(t));
                        }
                        None
                    }
                }
                Stmt::Rule(h, body) => {
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    let p: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                    extra.push(Stmt::Rule(rename(h, true), p));
                    Some(Stmt::Rule(h.clone(), c))
                }
                Stmt::Constraint(name, vars, body) if keep(name) => {
                    // An unknown in a constraint body becomes a variable ranging over a domain predicate that has
                    // no certain facts and every value of the domain as possible facts.
                    let mut body = body.clone();
                    let mut map: BTreeMap<String, String> = BTreeMap::new();
                    let fresh = |k: usize| format!("LpU{k}x");
                    let sub = |t: &Term, map: &mut BTreeMap<String, String>| match t {
                        Term::Unk(n) => {
                            let k = map.len();
                            Term::Var(map.entry(n.clone()).or_insert_with(|| fresh(k)).clone())
                        }
                        other => other.clone(),
                    };
                    for l in body.iter_mut() {
                        match l {
                            Lit::Pos(a) | Lit::Neg(a) => a.args = a.args.iter().map(|t| sub(t, &mut map)).collect(),
                            Lit::Guard(x, _, y) => {
                                for s in x.iter_mut().chain(y.iter_mut()) {
                                    s.1 = sub(&s.1, &mut map);
                                }
                            }
                        }
                    }
                    for (n, v) in &map {
                        let k = view.unk(n).ok_or(format!("{n} is not an unknown of this view"))?;
                        let d = doms.len();
                        let dp = doms.entry(n.clone()).or_insert_with(|| format!("{pre}dom{d}")).clone();
                        if !extra.iter().any(|x| matches!(x, Stmt::Pred(p, ..) if *p == dp)) {
                            let t = ty_name(view, view.unks[k].ty);
                            extra.push(Stmt::Pred(dp.clone(), vec![t.clone()], false));
                            extra.push(Stmt::Pred(u(&dp), vec![t], false));
                            for val in values(view, n) {
                                let f = Atom { pred: u(&dp), args: vec![val.parse::<i64>().map_or(Term::Ent(val.clone()), Term::Int)] };
                                origins.entry(f.to_string()).or_default().1.insert(n.clone());
                                extra.push(Stmt::Fact(f));
                            }
                        }
                        body.push(Lit::Pos(Atom { pred: dp, args: vec![Term::Var(v.clone())] }));
                    }
                    let c: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Neg(a) = l { Lit::Neg(rename(a, true)) } else { l.clone() }).collect();
                    let p: Vec<Lit> =
                        body.iter().map(|l| if let Lit::Pos(a) = l { Lit::Pos(rename(a, true)) } else { l.clone() }).collect();
                    extra.push(Stmt::Constraint(u(name), vars.clone(), p));
                    Some(Stmt::Constraint(name.clone(), vars.clone(), c))
                }
                Stmt::Constraint(..) => None,
            };
            if let Some(stmt) = kept {
                kept_stmts.push(Located { stmt, at: l.at.clone() });
            }
        }
        let file: std::sync::Arc<str> = format!("{pre}copy").into();
        kept_stmts.extend(extra.into_iter().enumerate().map(|(i, stmt)| Located { stmt, at: Pos { file: file.clone(), line: i + 1 } }));
        let view = crate::canon::kernel_view(kept_stmts).map_err(|e| format!("{} error while bounding the view: {}", e.code, e.msg))?;
        Ok(Bounds { view, pre, origins, back })
    }

    /// The model of both copies: no unknowns, so no witness.
    pub fn model(&self) -> Result<Model<'_>, String> {
        loreproof_kernel::check(&self.view, None, settings::max_work()).map(|m| m.0).map_err(|e| match e.code {
            "resource" => "too expensive to evaluate: the work budget ran out".to_string(),
            c => format!("{c} error: {}", e.msg),
        })
    }

    /// The possible copy's name of a predicate or kept constraint.
    pub fn upred(&self, p: &str) -> String {
        format!("{}{p}", self.pre)
    }

    /// Text with possible-copy names replaced by the original ones.
    pub fn plain(&self, s: &str) -> String {
        if !s.contains(&self.pre) {
            return s.to_string();
        }
        let mut out = s.to_string();
        let mut back = self.back.clone();
        back.sort_by_key(|b| std::cmp::Reverse(b.0.len()));
        for (u, o) in &back {
            out = out.replace(&format!("{u}("), &format!("{o}("));
        }
        out
    }

    /// Rows of the certain and the possible copy of `p`, as argument texts, sorted.
    pub fn rows(&self, m: &Model, p: &str) -> (Vec<Vec<String>>, Vec<Vec<String>>) {
        let mut c = m.facts(p);
        let mut u = m.facts(&self.upred(p));
        c.sort();
        u.sort();
        (c, u)
    }

    /// The unknowns a possible row hangs on: those of the possible facts in its derivation that no fact without
    /// unknowns gives, followed through negated atoms whose truth may vary. Witness-free and deterministic.
    pub fn hangs(&self, m: &Model, p: &str, args: &[String]) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut seen: BTreeSet<(usize, u32)> = BTreeSet::new();
        let refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let mut todo: Vec<(usize, u32)> = m.lookup(&self.upred(p), &refs).into_iter().collect();
        while let Some((pi, row)) = todo.pop() {
            if !seen.insert((pi, row)) || seen.len() > 400 {
                continue;
            }
            let tree = Justifier::new(m).tree(pi, row);
            for n in &tree.nodes {
                match n {
                    Node::Fact { atom, .. } => {
                        if let Some((false, us)) = self.origins.get(&m.view.atom(atom)) {
                            out.extend(us.iter().cloned());
                        }
                    }
                    Node::Absent { pattern, .. } if !m.view.preds[pattern.pred].name.starts_with(&self.pre) => {
                        let name = &m.view.preds[pattern.pred].name;
                        let want: Vec<String> = pattern
                            .args
                            .iter()
                            .zip(&m.view.preds[pattern.pred].cols)
                            .map(|(t, ty)| if let T::Const(c) = t { m.view.val(*ty, *c) } else { "_".into() })
                            .collect();
                        let up = self.upred(name);
                        let Some(upi) = m.view.pred(&up) else { continue };
                        for (r, row) in m.facts(&up).iter().enumerate().filter(|(_, r)| matches(r, &want)).take(8) {
                            let _ = row;
                            todo.push((upi, r as u32));
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// The certain rows' values of a predicate's column, as integers (the years at which a state is evaluated).
    pub fn column_values(&self, m: &Model, p: &str, col: usize) -> BTreeSet<i64> {
        let (c, u) = self.rows(m, p);
        let src = if c.is_empty() { u } else { c };
        src.iter().filter_map(|r| r.get(col)?.parse().ok()).collect()
    }
}

/// Whether a row matches a pattern of argument texts, `_` matching anything.
pub fn matches(row: &[String], want: &[String]) -> bool {
    row.len() == want.len() && row.iter().zip(want).all(|(r, w)| w == "_" || r == w)
}

/// "the nearest years at which P is evaluated": the closest values below and above `t`.
pub fn nearest(years: &BTreeSet<i64>, t: i64) -> Vec<i64> {
    let below = years.range(..t).next_back().copied();
    let above = years.range(t + 1..).next().copied();
    below.into_iter().chain(above).collect()
}
