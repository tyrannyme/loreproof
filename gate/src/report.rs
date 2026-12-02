//! Diagnostics (system spec 13.5): everything an author needs to fix a contribution, in text and JSON.
//! Every term is shown as written: unknowns by name, never their witness values. A justification that could reveal a
//! witness value (it joins an unknown to a constant, or relies on a guard or an absence that holds only under the
//! witness) is withheld: the report names the unknowns it hangs on and shows only what does not depend on them
//! (system spec 13.1).
//!
//! A justification is output as a flat list of nodes linked by id, so its size is linear in the justification, which
//! shares repeated sub-derivations as `seen` nodes; text output indents up to a fixed depth and shares derivations
//! across the whole output, as the kernel does (kernel spec 3.4).
use crate::canon::{Built, Canon, Origin};
use crate::just::{justify, subst, Just, Sym};
use crate::prover::Certifier;
use crate::text::quoted;
use loreproof_explain::Node;
use loreproof_kernel::syntax::Op;
use loreproof_kernel::{Model, Violation};
use loreproof_kernel::{RAtom, RLit, View, T};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};

/// A choice assignment in words: `?a=1, ?b=x`.
pub fn assignment_text(a: &BTreeMap<String, String>) -> String {
    a.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ")
}

/// Nodes of a justification shown by default in diagnostics and `explain`.
pub const NODE_LIMIT: usize = 200;
/// Indentation levels shown in text before lines carry their depth instead.
const MAX_INDENT: usize = 24;

/// A source fact and where it was stated.
#[derive(Clone, Debug, Serialize)]
pub struct FactRef {
    pub fact: String,
    /// `entry N line L`, `this contribution, line L`, `system prelude`, ...
    pub stated: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct VDiag {
    pub continuity: String,
    pub constraint: String,
    pub violation: String,
    pub message: String,
    /// Where the message was written, when a contributor wrote it (spec 3.3): it is then that entry's text, not the gate's.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message_from: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expectation: Option<String>,
    /// `contradiction` or `missing`.
    pub kind: String,
    /// `proved` or `checked`.
    pub assurance: String,
    /// No witness was found within the search budget and no certificate either: `checked: unresolved`.
    pub unresolved: bool,
    pub witness_dependent: bool,
    /// In a view with choices: whether the violation depends on the choice assignment (kernel spec 3.5).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub choice_dependent: Option<bool>,
    /// The choice assignment its justification is under, when it does not occur under every reachable one. Choice
    /// values are not secrets (spec 5.5).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub choices: Option<BTreeMap<String, String>>,
    /// In a view with choices: the reachable combinations it occurs under (spec 13.4).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub occurs: Option<Occurs>,
    /// With `proved`: the one choice assignment the certificate is for, when it is not for every one (kernel spec 4.4).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proved_under: Option<BTreeMap<String, String>>,
    /// The violated constraint's row as the kernel shows it, values applied: what identifies it across assignments.
    #[serde(skip)]
    pub atom: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub hangs_on: Vec<String>,
    /// The justification is withheld because it would reveal a witness value; `hangs_on` names the unknowns.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub withheld: bool,
    pub justification: Value,
    #[serde(skip)]
    pub tree: Vec<String>,
    pub yours: Vec<FactRef>,
    pub canon: Vec<FactRef>,
    pub open_absences: Vec<String>,
    pub bounds: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub certificate: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub hints: Vec<String>,
    /// The `same` statements behind the names this violation is about: which names were joined, and where.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub joined: Vec<String>,
}

/// For each entity named in `texts` (canonical atoms with representatives) that `same` joins with other names: which
/// names, by which `same` statements, and where each was stated (kernel spec 2.6).
pub fn joined(canon: &Canon, built: &Built, view: &View, texts: &[String], me: u32) -> Vec<String> {
    let named = |r: &str| texts.iter().any(|t| args_of(t).iter().any(|a| a == r));
    let mut out = vec![];
    for r in built.aka.keys() {
        if !named(r) {
            continue;
        }
        let by: Vec<String> = view
            .statements()
            .iter()
            .filter_map(|l| match &l.stmt {
                loreproof_kernel::syntax::Stmt::Same(a, b) if built.rep(a) == r => {
                    Some(format!("same {a} = {b} ({})", place(canon, built, &l.at.file, l.at.line, me)))
                }
                _ => None,
            })
            .collect();
        let names = built.names_of(r);
        out.push(format!(
            "{} and {} are one: {}; every fact written about any of these names is about one thing, shown as {}",
            names[0],
            names[1..].join(", "),
            by.join("; "),
            names[0]
        ));
    }
    out
}

/// The argument texts of a canonical atom.
fn args_of(a: &str) -> Vec<String> {
    let inner = a.split_once('(').map_or("", |x| x.1).trim_end_matches('.').trim_end_matches(')');
    if inner.is_empty() {
        vec![]
    } else {
        inner.split(',').map(str::to_string).collect()
    }
}

/// The choice combinations a violation occurs under (spec 13.4).
#[derive(Clone, Debug, Serialize)]
pub struct Occurs {
    /// Under every reachable combination.
    pub every: bool,
    /// How many reachable combinations it occurs under, and how many are reachable; absent when approximate.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub count: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reachable: Option<u64>,
    /// The first combinations it occurs under (at most `LISTED`), in the kernel's order.
    pub under: Vec<BTreeMap<String, String>>,
    /// More than `just::exact()` combinations: decided by the kernel's `choice_dependent` flag, and a violation that
    /// depends on the choices is listed under the one combination it was found under.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub approximate: bool,
}

/// Combinations listed with a violation that does not occur under every reachable one.
const LISTED: usize = 5;

impl Occurs {
    /// From the reachable combinations a violation occurs under, and how many are reachable.
    pub fn exact(under: &[crate::just::Assignment], reachable: u64) -> Occurs {
        Occurs {
            every: under.len() as u64 == reachable,
            count: Some(under.len() as u64),
            reachable: Some(reachable),
            under: under.iter().take(LISTED).map(|a| a.iter().cloned().collect()).collect(),
            approximate: false,
        }
    }
    /// From the kernel's flag alone: a violation that does not depend on the choices occurs under every combination;
    /// one that does is known to occur under the one it was found under.
    pub fn flagged(d: &VDiag) -> Occurs {
        let every = d.choice_dependent == Some(false);
        Occurs {
            every,
            count: None,
            reachable: None,
            under: if every { vec![] } else { d.choices.clone().into_iter().collect() },
            approximate: true,
        }
    }
    /// In words: "under every reachable choice combination (12)", "under 2 of 12 reachable choice combinations: ...".
    pub fn text(&self) -> String {
        let list = |xs: &[BTreeMap<String, String>]| xs.iter().map(assignment_text).collect::<Vec<_>>().join("; ");
        match (self.every, self.count, self.reachable) {
            (true, _, Some(r)) => format!("under every reachable choice combination ({r})"),
            (true, ..) => "under every choice combination".into(),
            (false, Some(n), Some(r)) => {
                let more = if n as usize > self.under.len() { format!("; and {} more", n as usize - self.under.len()) } else { String::new() };
                format!("under {n} of {r} reachable choice combinations: {}{more}", list(&self.under))
            }
            (false, ..) => format!(
                "under the choices {} (approximate: more than {} combinations, so the gate does not list every combination it occurs under)",
                list(&self.under),
                crate::just::exact()
            ),
        }
    }
}

impl VDiag {
    /// The message as text output shows it: a contributor's is quoted and attributed to the entry that wrote it.
    pub fn message_text(&self) -> String {
        match &self.message_from {
            Some(from) => format!("message ({from}): {}", quoted(&self.message)),
            None => self.message.clone(),
        }
    }
    /// The combinations it occurs under, as a clause to add to a one-line report (empty without choices).
    pub fn under_text(&self) -> String {
        self.occurs
            .as_ref()
            .map(|o| format!(", {}", o.text()))
            .or_else(|| self.choices.as_ref().map(|a| format!(", under the choices {}", assignment_text(a))))
            .unwrap_or_default()
    }
}

/// A certificate of a violation under the one choice assignment of `model`, which a certificate with the choices left
/// opaque cannot give when the violation arises for particular values (kernel spec 4.4): the violation is justified
/// in the view with that assignment's values put in, a certificate is built for that view, and it counts only when
/// the kernel's proof checker accepts it under the assignment (`verify_under`), against the view itself.
fn certificate_under(model: &Model, v: &Violation) -> Option<String> {
    let view = model.view();
    let a = model.choices();
    let fixed = crate::just::fixed_view(view, &a).ok()?;
    let w: BTreeMap<String, String> =
        crate::open::unknowns(view).map(|k| (view.syms()[k].name.clone(), view.val(view.syms()[k].ty, model.values()[k]))).collect();
    let (m, vs) = crate::just::check(&fixed, &w).ok()?;
    let fv = vs.iter().find(|x| x.atom == v.atom)?;
    let j = justify(&m, fv.pred, fv.row);
    let Sym::Atom(goal) = &j.sym[0] else { return None };
    let c = Certifier::new(&fixed);
    let text = c.for_just(&j, goal, true, "contradiction").or_else(|| c.search(goal, true, "contradiction"))?;
    let choices: String = a.iter().map(|(k, x)| format!("{k} = {x}.\n")).collect();
    let (_, verdicts) = loreproof_kernel::verify_under(view, ("choices", choices.as_bytes()), "proof", text.as_bytes()).ok()?;
    (!verdicts.is_empty() && verdicts.iter().all(|(_, r)| r.is_ok())).then_some(text)
}

/// Whether a violation arises under every choice assignment, reachable or not, under the witness of `model`, each time
/// with a justification that holds as written for every completion and whose root, as written, is `root` (the same
/// violation whatever the values): then it arises whatever the witness, under whichever assignments it makes reachable.
fn arises_everywhere(model: &Model, cert: &Certifier, v: &Violation, root: &str) -> bool {
    let view = model.view();
    let w: BTreeMap<String, String> =
        crate::open::unknowns(view).map(|k| (view.syms()[k].name.clone(), view.val(view.syms()[k].ty, model.values()[k]))).collect();
    let mut all = true;
    let r = crate::just::each(view, &w, &mut |_, m, _| {
        let m = &m;
        let m = &m;
        if all {
            let found = crate::just::violations(m).into_iter().find(|x| x.atom == v.atom);
            all = found.is_some_and(|x| {
                !crate::just::flags(m, x.pred, x.row).witness_dependent || {
                    let j = justify(m, x.pred, x.row);
                    j.root(view) == root && crate::every::everywhere(cert, &j)
                }
            });
        }
        Ok(())
    });
    r.is_ok() && all
}

/// Where a kernel position (a generated file and line) came from, in contribution terms.
pub fn place(canon: &Canon, built: &Built, file: &str, line: usize, me: u32) -> String {
    match built.locate(file, line) {
        Some(Origin::Stmt(i)) => {
            let s = &canon.stmts[i];
            if s.owner == me {
                format!("this contribution, line {}{}", s.src.line, carried(canon, i))
            } else {
                format!("entry {} line {}{}", s.owner, s.src.line, carried(canon, i))
            }
        }
        Some(Origin::Claim(i)) => format!("claim set {} (entry {})", canon.claimsets[i].name, canon.claimsets[i].owner),
        Some(Origin::Expect(i)) => {
            let e = &canon.expects[i];
            format!("expectation {}.{} (entry {} line {})", e.owner, e.index, e.owner, e.item.line)
        }
        Some(Origin::Extra(i)) => built.labels.get(i).cloned().unwrap_or_else(|| "the fact being tested".into()),
        Some(Origin::System) => "system prelude".into(),
        None => "built-in".into(),
    }
}

/// Where a statement was stated, with who it is attributed to (spec 12): `entry N line L, attributed to NAME on DATE`;
/// for this contribution's own statements, the attribution only when it has an `@by`.
pub fn place_attr(canon: &Canon, built: &Built, file: &str, line: usize, me: u32) -> String {
    match built.locate(file, line) {
        Some(Origin::Stmt(i)) => stmt_place(canon, i, me),
        _ => place(canon, built, file, line, me),
    }
}

fn stmt_place(canon: &Canon, i: usize, me: u32) -> String {
    let s = &canon.stmts[i];
    let from = carried(canon, i);
    if s.owner == me {
        match &s.src.by {
            Some(_) => format!("this contribution, line {}{from}, {}", s.src.line, canon.attribution(i)),
            None => format!("this contribution, line {}{from}", s.src.line),
        }
    } else {
        format!("entry {} line {}{from}, {}", s.owner, s.src.line, canon.attribution(i))
    }
}

/// `, carried from E` for a fact carried into a merged continuity (spec 4.4), else nothing.
fn carried(canon: &Canon, i: usize) -> String {
    canon.stmts[i].carried.as_ref().map(|e| format!(", carried from {e}")).unwrap_or_default()
}

/// Where a fact (canonical atom as written) was stated, with its attribution, and whether by entry `me`.
pub fn stated(canon: &Canon, built: &Built, atom: &str, me: u32) -> (Vec<String>, bool) {
    let mut out = vec![];
    let mut mine = false;
    for o in built.facts.get(atom).into_iter().flatten() {
        out.push(match o {
            Origin::Stmt(i) => {
                mine |= canon.stmts[*i].owner == me;
                // Under `same`, a fact is found by its text with representatives and shown under the names first
                // declared: say how it was written when that differs from how it is shown.
                let written = canon.stmts[*i].src.text.trim_end_matches('.');
                let p = stmt_place(canon, *i, me);
                if written == built.shown(atom) {
                    p
                } else {
                    format!("{p}, written {written}")
                }
            }
            Origin::Claim(i) => {
                mine |= canon.claimsets[*i].owner == me;
                format!("claim set {} (entry {})", canon.claimsets[*i].name, canon.claimsets[*i].owner)
            }
            Origin::Extra(i) => {
                mine = true;
                built.labels.get(*i).cloned().unwrap_or_else(|| "the fact being tested".into())
            }
            _ => "system".into(),
        });
    }
    (out, mine)
}

/// What a justification reveals about the witness: for each node, whether it was selected only through the witness
/// (a join of an unknown with a constant in it or above it); for each variable of each rule node, whether its value
/// comes from such a node; and whether anything in it holds only under the witness (`revealing`).
pub struct Taint {
    pub revealing: bool,
    selected: Vec<bool>,
    vars: Vec<Vec<bool>>,
}

impl Taint {
    pub fn of(cert: &Certifier, j: &Just) -> Taint {
        let view = cert.view;
        let nodes = &j.tree.nodes;
        let n = nodes.len();
        let mut t = Taint { revealing: false, selected: vec![false; n], vars: vec![vec![]; n] };
        if !j.flags.witness_dependent {
            return t;
        }
        let unknown_facts: Vec<&RAtom> = view.facts().iter().filter(|f| crate::just::has_unknown(view, f)).collect();
        // Only an unknown can reveal the witness; a choice's value is shown with the assignment.
        let unknown = |t: &T| matches!(t, T::Sym(k, _) if !crate::open::is_choice(view, *k));
        // Children have larger indices than their parent, so a forward pass sees every parent first.
        for i in 0..n {
            match (&nodes[i], &j.sym[i]) {
                (Node::Rule { rule, body, .. }, _) => {
                    let r = &view.rules()[*rule];
                    let env = &j.env[i];
                    let mut vars = vec![false; r.vars.len()];
                    for (lit, &c) in r.body.iter().zip(body) {
                        let (RLit::Pos(a), Sym::Atom(got)) = (lit, &j.sym[c]) else { continue };
                        let want = subst(a, env);
                        let mismatch = want.args.iter().zip(&got.args).any(|(w, g)| *w != T::Any && w != g && (unknown(w) || unknown(g)));
                        t.revealing |= mismatch;
                        t.selected[c] |= t.selected[i] || mismatch;
                        if t.selected[c] {
                            for x in a.args.iter().filter_map(|x| if let T::Var(v) = x { Some(*v) } else { None }) {
                                vars[x] |= !matches!(env[x], T::Sym(..));
                            }
                        }
                    }
                    t.vars[i] = vars;
                }
                (Node::Guard { .. }, Sym::Guard(g)) => {
                    if g.0.iter().chain(&g.2).any(|x| unknown(&x.1)) && !cert.certain(g) {
                        t.revealing = true;
                    }
                }
                (Node::Absent { pattern, .. }, Sym::Absent(p))
                    if !view.preds()[pattern.pred].derived
                        && (unknown_facts.iter().any(|f| view.may_match(f, p))
                            || (crate::just::has_unknown(view, p) && view.facts().iter().any(|f| view.may_match(f, p)))) =>
                {
                    t.revealing = true;
                }
                _ => {}
            }
            if let Node::Rule { body, .. } = &nodes[i] {
                for &c in body {
                    t.selected[c] |= t.selected[i];
                }
            }
        }
        // A variable bound through a selected child taints the rule's head column, and so the parent's variable.
        for i in (0..n).rev() {
            let Node::Rule { rule, body, .. } = &nodes[i] else { continue };
            let r = &view.rules()[*rule];
            for (lit, &c) in r.body.iter().zip(body) {
                let (RLit::Pos(a), Node::Rule { rule: cr, .. }) = (lit, &nodes[c]) else { continue };
                let head = &view.rules()[*cr].head;
                for (k, x) in a.args.iter().enumerate() {
                    if let (T::Var(v), T::Var(hv)) = (x, head.args[k]) {
                        if t.vars[c].get(hv).copied().unwrap_or(false) && !matches!(j.env[i][*v], T::Sym(..)) {
                            t.vars[i][*v] = true;
                        }
                    }
                }
            }
        }
        t
    }
    /// Whether variable `x` of rule node `i` must not be shown.
    fn hidden(&self, i: usize, x: usize) -> bool {
        self.vars.get(i).and_then(|v| v.get(x)).copied().unwrap_or(false)
    }
}

/// The root of a justification as written, with every argument that would reveal a witness value shown as `_`.
pub fn shown_root(view: &View, j: &Just, t: &Taint) -> String {
    let Node::Rule { rule, .. } = &j.tree.nodes[0] else { return j.root(view) };
    if !t.revealing {
        return j.root(view);
    }
    let r = &view.rules()[*rule];
    let args: Vec<String> = r
        .head
        .args
        .iter()
        .zip(&view.preds()[r.head.pred].cols)
        .map(|(h, ty)| match h {
            T::Var(x) if t.hidden(0, *x) => "_".to_string(),
            T::Var(x) => view.term(*ty, j.env[0][*x]),
            other => view.term(*ty, *other),
        })
        .collect();
    format!("{}({})", view.preds()[r.head.pred].name, args.join(","))
}

/// A justification as a flat list of nodes, at most `limit` of them (0: no limit), with where each rule and fact
/// comes from: `{"root": 0, "nodes": [...], "truncated": N}`. Seen nodes name the node that expands their atom.
pub fn flat(canon: &Canon, built: &Built, view: &View, j: &Just, me: u32, limit: usize, plain: &dyn Fn(String) -> String) -> Value {
    let nodes = &j.tree.nodes;
    let mut id: Vec<Option<usize>> = vec![None; nodes.len()];
    let mut order = vec![];
    let mut stack = vec![0usize];
    while let Some(i) = stack.pop() {
        if id[i].is_some() || (limit > 0 && order.len() >= limit) {
            continue;
        }
        id[i] = Some(order.len());
        order.push(i);
        if let Node::Rule { body, .. } = &nodes[i] {
            stack.extend(body.iter().rev());
        }
    }
    let expanded: HashMap<&RAtom, usize> =
        nodes.iter().enumerate().filter_map(|(i, x)| if let Node::Rule { atom, .. } = x { Some((atom, i)) } else { None }).collect();
    let mut out = vec![];
    for (k, &i) in order.iter().enumerate() {
        // Found by its text with representatives; shown under the names first declared (spec 13.2).
        let raw = plain(j.text(view, i));
        let text = built.shown(&raw);
        out.push(match &nodes[i] {
            Node::Rule { rule, body, .. } => {
                let r = &view.rules()[*rule];
                let b: serde_json::Map<String, Value> =
                    j.binding(view, i).into_iter().map(|(k, v)| (k, Value::String(built.shown(&plain(v))))).collect();
                let kids: Vec<Value> = body.iter().map(|&c| id[c].map_or(Value::Null, |x| json!(x))).collect();
                let kind = if view.preds()[r.head.pred].constraint { "constraint" } else { "rule" };
                json!({"id": k, "kind": kind, "atom": text, "binding": b, "body": kids, "at": place_attr(canon, built, &r.at.file, r.at.line, me)})
            }
            // Only the source the justification uses (a literal one when there is one): listing a literal source
            // beside one with unknowns that the witness maps to the same fact would reveal the witness.
            Node::Fact { sources, .. } => {
                json!({"id": k, "kind": "fact", "atom": text, "sources": [text.clone()], "stated": stated(canon, built, &raw, me).0, "witness_dependent": sources.iter().all(|s| crate::just::has_unknown(view, s))})
            }
            Node::Absent { closed, .. } => json!({"id": k, "kind": "absent", "pattern": text, "closed": closed}),
            Node::Guard { .. } => json!({"id": k, "kind": "guard", "text": text}),
            Node::Seen { atom } => json!({"id": k, "kind": "seen", "atom": text, "of": expanded.get(atom).and_then(|&t| id[t])}),
        });
    }
    let mut v = json!({"root": 0, "nodes": out});
    if order.len() < nodes.len() {
        v["truncated"] = json!(nodes.len() - order.len());
    }
    v
}

/// Text lines of a flat justification, indented, with where each rule and fact comes from. A rule whose atom was
/// already expanded earlier in the same output (`shared`) is not expanded again.
pub fn lines(flat: &Value, shared: &mut HashSet<String>) -> Vec<String> {
    let Some(nodes) = flat["nodes"].as_array() else {
        return flat["text"].as_str().map(|t| vec![format!("  {t}")]).unwrap_or_default();
    };
    let mut out = vec![];
    let mut stack = vec![(0usize, 0usize)];
    let s = |v: &Value, k: &str| v[k].as_str().unwrap_or("").to_string();
    while let Some((i, d)) = stack.pop() {
        let Some(n) = nodes.get(i) else { continue };
        let pad = "  ".repeat(d.min(MAX_INDENT) + 1);
        let pad = if d > MAX_INDENT { format!("{pad}[depth {d}] ") } else { pad };
        out.push(match n["kind"].as_str().unwrap_or("") {
            kind @ ("rule" | "constraint") => {
                let atom = s(n, "atom");
                if !shared.insert(atom.clone()) && kind == "rule" {
                    format!("{pad}{atom}    [derived above]")
                } else {
                    let kids: Vec<usize> =
                        n["body"].as_array().into_iter().flatten().filter_map(|x| x.as_u64()).map(|x| x as usize).collect();
                    stack.extend(kids.iter().rev().map(|&c| (c, d + 1)));
                    format!("{pad}{atom}    [{kind} at {}]", s(n, "at"))
                }
            }
            "fact" => {
                let stated: Vec<&str> = n["stated"].as_array().into_iter().flatten().filter_map(|x| x.as_str()).collect();
                let dep = if n["witness_dependent"] == true { "; witness-dependent" } else { "" };
                format!("{pad}{}    [fact: {}{dep}]", s(n, "atom"), stated.join("; "))
            }
            "absent" => format!(
                "{pad}not {}    [{}]",
                s(n, "pattern"),
                if n["closed"] == true { "absent; closed: absence is knowledge" } else { "absent; open: nothing recorded" }
            ),
            "guard" => format!("{pad}{}    [guard]", s(n, "text")),
            _ => format!("{pad}{}    [derived above]", s(n, "atom")),
        });
    }
    if let Some(k) = flat["truncated"].as_u64() {
        out.push(format!("  ... truncated, {k} more node(s) (raise or lift the limit with --limit N; --limit 0 shows all)"));
    }
    out
}

/// The fact and column a node's argument was read from, following rule heads and seen nodes.
fn origin(view: &View, j: &Just, mut i: usize, mut col: usize) -> Option<(RAtom, usize)> {
    loop {
        match &j.tree.nodes[i] {
            Node::Fact { .. } => return if let Sym::Atom(a) = &j.sym[i] { Some((a.clone(), col)) } else { None },
            Node::Seen { atom } => i = j.tree.nodes.iter().position(|x| matches!(x, Node::Rule { atom: a, .. } if a == atom))?,
            Node::Rule { rule, body, .. } => {
                let r = &view.rules()[*rule];
                let T::Var(x) = r.head.args[col] else { return None };
                (i, col) = var_origin(r, body, x)?;
            }
            _ => return None,
        }
    }
}

/// The body child and column that bind variable `x` of a rule instance.
fn var_origin(r: &loreproof_kernel::Rule, body: &[usize], x: usize) -> Option<(usize, usize)> {
    r.body.iter().zip(body).find_map(|(l, &c)| match l {
        RLit::Pos(a) => a.args.iter().position(|t| *t == T::Var(x)).map(|k| (c, k)),
        _ => None,
    })
}

fn negate(op: Op) -> &'static str {
    match op {
        Op::Lt => ">=",
        Op::Le => ">",
        Op::Gt => "<=",
        Op::Ge => "<",
        Op::Eq => "!=",
        Op::Ne => "=",
    }
}

fn flip(op: &str) -> &'static str {
    match op {
        ">=" => "<=",
        ">" => "<",
        "<=" => ">=",
        "<" => ">",
        "!=" => "!=",
        _ => "=",
    }
}

/// For each guard of the violated constraint whose terms are all constants and exactly one of them was read from the
/// contribution's own fact, the bound that value would need to satisfy.
fn bounds(canon: &Canon, built: &Built, view: &View, j: &Just, me: u32) -> Vec<String> {
    let mut out = vec![];
    let Node::Rule { rule, body, .. } = &j.tree.nodes[0] else { return out };
    let r = &view.rules()[*rule];
    for (lit, &c) in r.body.iter().zip(body) {
        let (RLit::Guard(wl, op, wr, false), Sym::Guard((l, _, rr, _))) = (lit, &j.sym[c]) else { continue };
        let written: Vec<T> = wl.iter().chain(wr).map(|x| x.1).collect();
        let terms: Vec<(i128, T)> = l.iter().map(|x| (x.0.coef(), x.1)).chain(rr.iter().map(|x| (-x.0.coef(), x.1))).collect();
        if terms.iter().any(|t| !matches!(t.1, T::Const(_))) {
            continue;
        }
        for (k, &(sk, vk)) in terms.iter().enumerate() {
            let T::Var(x) = written[k] else { continue };
            let Some((src, col)) = var_origin(r, body, x).and_then(|(c, k)| origin(view, j, c, k)) else { continue };
            let src = view.atom(&src);
            let (where_, mine) = stated(canon, built, &src, me);
            if !mine {
                continue;
            }
            let rest: i128 =
                terms.iter().enumerate().filter(|e| e.0 != k).map(|(_, (s, t))| if let T::Const(v) = t { s * *v as i128 } else { 0 }).sum();
            // The guard holds: sk * v + rest  op  0. It must fail.
            let (rel, bound) = if sk > 0 { (negate(*op), -rest) } else { (flip(negate(*op)), rest) };
            let T::Const(v) = vk else { continue };
            out.push(format!("the value {v} (argument {} of {src}, {}) would need to be {rel} {bound}", col + 1, where_.join("; ")));
        }
    }
    out
}

/// A full diagnostic for one violation in continuity `cont`, whose loaded view and model are given; `cert` is the
/// certifier of that view.
pub fn diagnose(canon: &Canon, cont: &str, built: &Built, model: &Model, cert: &Certifier, v: &Violation, me: u32) -> VDiag {
    let view = model.view();
    let j = justify(model, v.pred, v.row);
    let Sym::Atom(goal) = &j.sym[0] else { unreachable!("a violation's root is its constraint") };
    let certificate = cert.for_just(&j, goal, true, "contradiction").or_else(|| cert.search(goal, true, "contradiction"));
    // Which choice assignments are reachable may hang on unknowns (an `unreachable` statement depends on one): a
    // violation that arises only under some assignments may then vanish under another witness, which makes them
    // unreachable, even when the kernel's flag (about one assignment) says it does not hang on the witness.
    // It is safe from that when it arises under every combination, reachable or not, as written for every completion,
    // or has a certificate with the choices left opaque.
    let reach: Vec<usize> = if certificate.is_some() { vec![] } else { crate::just::reach_unknowns(view) };
    let reach: Vec<usize> = if reach.is_empty() || arises_everywhere(model, cert, v, &j.root(view)) { vec![] } else { reach };
    // A contradiction that arises for particular choice values is proved under that combination, or not at all; a
    // certificate under one combination says nothing when that combination may be unreachable under another witness.
    let (certificate, proved_under) = match certificate {
        None if j.flags.choice_dependent && reach.is_empty() => match certificate_under(model, v) {
            Some(c) => (Some(c), Some(model.choices().into_iter().collect::<BTreeMap<String, String>>())),
            None => (None, None),
        },
        c => (c, None),
    };
    let taint = Taint::of(cert, &j);
    // The kernel's justification is built under the stored witness; if it would reveal it, it is withheld. With a
    // certificate the violation itself holds in every completion, so its atom is shown, and the certificate with it.
    let withheld = taint.revealing;
    let proved = certificate.is_some();
    let (mut yours, mut theirs) = (vec![], vec![]);
    for (i, n) in j.tree.nodes.iter().enumerate() {
        let (Node::Fact { .. }, Sym::Atom(f)) = (n, &j.sym[i]) else { continue };
        if withheld && taint.selected[i] {
            continue;
        }
        let f = view.atom(f);
        let (s, mine) = stated(canon, built, &f, me);
        let list = if mine { &mut yours } else { &mut theirs };
        if !list.iter().any(|x: &FactRef| x.fact == f) {
            list.push(FactRef { fact: f, stated: s });
        }
    }
    let all_open = j.open_absences(view);
    let open: Vec<String> = if withheld {
        // Only the absences whose pattern takes nothing from a node selected through the witness.
        let mut o = vec![];
        for (i, n) in j.tree.nodes.iter().enumerate() {
            if let (Node::Absent { closed: false, .. }, false) = (n, taint.selected[i]) {
                let t = j.text(view, i);
                let parent = j.tree.nodes.iter().position(|x| matches!(x, Node::Rule { body, .. } if body.contains(&i)));
                let clean = parent.is_none_or(|p| {
                    let Node::Rule { rule, body, .. } = &j.tree.nodes[p] else { return true };
                    let k = body.iter().position(|&c| c == i).unwrap_or(0);
                    let RLit::Neg(a) = &view.rules()[*rule].body[k] else { return true };
                    !a.args.iter().any(|x| matches!(x, T::Var(v) if taint.hidden(p, *v)))
                });
                if clean && !o.contains(&t) {
                    o.push(t);
                }
            }
        }
        o
    } else {
        all_open.clone()
    };
    let expectation = canon.expects.iter().find(|e| e.name() == v.constraint);
    let mut message_from = None;
    let message = match expectation {
        Some(e) => format!(
            "expectation {}.{} ({}, line {}) does not hold in {}: {}",
            e.owner,
            e.index,
            if e.owner == me { "this contribution".to_string() } else { format!("entry {}", e.owner) },
            e.item.line,
            e.cont,
            e.item.text
        ),
        None => {
            // The message of the violated statement itself: one that another entry wrote is never shown for it (spec 3.1).
            let stmt = match &j.tree.nodes[0] {
                Node::Rule { rule, .. } => built.locate(&view.rules()[*rule].at.file, view.rules()[*rule].at.line),
                _ => None,
            };
            let msg = match stmt {
                Some(Origin::Stmt(i)) => {
                    let s = &canon.stmts[i];
                    message_from = s.src.msg.as_ref().map(|_| match s.adopted_from {
                        Some(p) => format!("entry {p} line {}", s.src.line),
                        None if s.owner == me => format!("this contribution, line {}", s.src.line),
                        None => format!("entry {} line {}", s.owner, s.src.line),
                    });
                    s.src.msg.clone()
                }
                _ => crate::canon::PRELUDE_MESSAGES.iter().find(|m| m.0 == v.constraint).map(|m| m.1.to_string()),
            };
            let binding: Vec<(String, String)> = match &j.tree.nodes[0] {
                Node::Rule { rule, .. } if withheld && !proved => {
                    let vars = &view.rules()[*rule].vars;
                    let mut b: Vec<(String, String)> = vars
                        .iter()
                        .enumerate()
                        .map(|(x, (n, ty))| {
                            (n.clone(), if taint.hidden(0, x) { "_".into() } else { built.shown(&view.term(*ty, j.env[0][x])) })
                        })
                        .collect();
                    b.sort();
                    b
                }
                _ => j.binding(view, 0).into_iter().map(|(k, v)| (k, built.shown(&v))).collect(),
            };
            match msg {
                Some(m) => binding.iter().fold(m.clone(), |s, (k, x)| s.replace(&format!("{{{k}}}"), x)),
                None => format!("constraint {} is violated", v.constraint),
            }
        }
    };
    // The kernel's flag is coarse: a justification that holds as written for every completion does not hang on the
    // witness, even when an open absence leaves it without a certificate (spec 5.7).
    let wd = (j.flags.witness_dependent && (certificate.is_some() || !crate::every::everywhere(cert, &j)))
        || (!reach.is_empty() && certificate.is_none());
    let hangs_on: Vec<String> = if wd {
        let mut h: Vec<String> =
            j.hangs_on(view).into_iter().filter(|n| view.sym(n).is_some_and(|k| !crate::open::is_choice(view, k))).collect();
        if certificate.is_none() {
            h.extend(reach.iter().map(|&k| view.syms()[k].name.clone()));
        }
        h.sort();
        h.dedup();
        h
    } else {
        vec![]
    };
    let has_choices = !view.choices().is_empty();
    let cd = j.flags.choice_dependent;
    let mut hints = vec![];
    if !all_open.is_empty() {
        hints.push("missing: recording one of the open absences, or a fact that derives it, may resolve this".into());
    }
    if !reach.is_empty() && certificate.is_none() {
        let names: Vec<&str> = reach.iter().map(|&k| view.syms()[k].name.as_str()).collect();
        hints.push(format!(
            "which choice combinations are reachable depends on {} (an unreachable statement depends on it), and this violation does not arise under every combination: under other values the combinations it arises under may be unreachable",
            names.join(", ")
        ));
    }
    let justification = if withheld {
        let unknowns = if hangs_on.is_empty() { "the unknowns".to_string() } else { hangs_on.join(", ") };
        let text = if proved {
            format!("justification withheld: the one found under the witness checked would reveal the values it gives {unknowns}; the certificate proves the violation for every value")
        } else {
            format!("justification withheld: it holds only under the values the witness checked gives {unknowns}, and its facts would reveal them")
        };
        json!({"withheld": true, "hangs_on": hangs_on, "text": text})
    } else {
        flat(canon, built, view, &j, me, NODE_LIMIT, &|s| s)
    };
    let mut named: Vec<String> = yours.iter().chain(&theirs).map(|f| f.fact.clone()).collect();
    named.push(if proved { j.root(view) } else { shown_root(view, &j, &taint) });
    let joined = joined(canon, built, view, &named, me);
    for f in yours.iter_mut().chain(theirs.iter_mut()) {
        f.fact = built.shown(&f.fact);
    }
    VDiag {
        joined,
        continuity: cont.to_string(),
        constraint: v.constraint.clone(),
        violation: built.shown(&if proved { j.root(view) } else { shown_root(view, &j, &taint) }),
        message,
        message_from,
        expectation: expectation.map(|e| e.item.text.clone()),
        kind: if all_open.is_empty() { "contradiction" } else { "missing" }.into(),
        assurance: if certificate.is_some() { "proved" } else { "checked" }.into(),
        unresolved: wd && certificate.is_none(),
        witness_dependent: wd,
        choice_dependent: has_choices.then_some(cd),
        choices: (has_choices && cd).then(|| model.choices().into_iter().collect()),
        occurs: None,
        proved_under,
        atom: v.atom.clone(),
        hangs_on,
        withheld,
        tree: lines(&justification, &mut HashSet::new()),
        justification,
        yours,
        canon: theirs,
        open_absences: open,
        bounds: if withheld { vec![] } else { bounds(canon, built, view, &j, me) },
        certificate,
        hints,
    }
}

/// Text rendering of a diagnostic; `shared` holds the derived atoms already expanded earlier in the same output.
pub fn render(d: &VDiag, shared: &mut HashSet<String>) -> String {
    let mut s =
        format!("  {} in {}: {}\n", if d.expectation.is_some() { "expectation failure" } else { "violation" }, d.continuity, d.violation);
    s += &format!("    {}\n", d.message_text());
    let under = d.proved_under.as_ref().map(|a| format!("{} under {}", d.assurance, assignment_text(a)));
    let assurance = if d.unresolved {
        "checked: unresolved (no witness found within the search budget; not a proof of inconsistency)"
    } else {
        under.as_deref().unwrap_or(&d.assurance)
    };
    s += &format!(
        "    kind: {}   assurance: {}   witness_dependent: {}\n",
        d.kind,
        assurance,
        if d.witness_dependent { "yes" } else { "no" }
    );
    if let Some(cd) = d.choice_dependent {
        let flag = if cd { "yes" } else { "no" };
        s += &match (&d.occurs, &d.choices) {
            (Some(o), _) => format!("    {}   choice_dependent: {flag}\n", o.text()),
            (None, Some(a)) if cd => format!("    under the choices {}   choice_dependent: yes\n", assignment_text(a)),
            _ => format!("    under every choice assignment   choice_dependent: {flag}\n"),
        };
    }
    if !d.hangs_on.is_empty() {
        s += &format!("    hangs on: {}\n", d.hangs_on.join(", "));
    }
    s += "    justification:\n";
    for l in lines(&d.justification, shared) {
        s += &format!("    {l}\n");
    }
    for (name, fs) in [("your facts", &d.yours), ("canon facts", &d.canon)] {
        s += &format!("    {name}:{}\n", if fs.is_empty() { " none" } else { "" });
        for f in fs {
            s += &format!("      {}    [{}]\n", f.fact, f.stated.join("; "));
        }
    }
    s += &format!("    open absences: {}\n", if d.open_absences.is_empty() { "none".into() } else { d.open_absences.join(", ") });
    for b in &d.bounds {
        s += &format!("    bound: {b}\n");
    }
    for h in &d.hints {
        s += &format!("    hint: {h}\n");
    }
    for n in &d.joined {
        s += &format!("    names joined: {n}\n");
    }
    if let Some(c) = &d.certificate {
        s += &match &d.proved_under {
            Some(a) => format!("    certificate (accepted by the kernel's proof checker under the choices {}):\n", assignment_text(a)),
            None => "    certificate (accepted by the kernel's proof checker):\n".to_string(),
        };
        for l in c.lines() {
            s += &format!("      {l}\n");
        }
    }
    s
}
