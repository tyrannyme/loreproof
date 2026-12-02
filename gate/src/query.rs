//! Queries (system spec 14): `query`, `explain`, `why-not`, `brief`, `prove`. Every answer comes from the witness-free
//! bounds (`bounds.rs`): what holds in every completion of the unknowns is shown, with terms as written; what holds in
//! some completions and not others is left out, counted, with the unknowns it hangs on. The stored witness is never
//! read here, so no output depends on it (spec 13.1). Claim-set content appears only when asked for, attributed
//! and with its computed status.
use crate::bounds::{self, Bounds, Reading};
use crate::canon::{Built, Canon};
use crate::every::{Every, Holds};
use crate::just;
use crate::pipeline::{kernel_message, World};
use crate::prover::Certifier;
use crate::report;
use crate::text::Text;
use loreproof_kernel::syntax::{self, Atom, Lit, Stmt, Term};
use loreproof_kernel::{RAtom, RLit, Rule, Sign, Ty, View, T};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

/// Variables of a rule body, in order of first appearance.
fn body_vars(body: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let b = body.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'?' || c.is_ascii_lowercase() || c.is_ascii_digit() {
            // Skip names, unknowns and numbers whole, so that only words starting with a capital count.
            i += 1;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
        } else if c.is_ascii_uppercase() {
            let s = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let v = &body[s..i];
            if !out.iter().any(|x| x == v) {
                out.push(v.to_string());
            }
        } else {
            i += 1;
        }
    }
    out
}

/// A continuity's view without expectations, loaded, with `extra` statements (given as text) added; no witness.
pub fn open_plain(world: &World, cont: &str, extra: &[String]) -> Result<(Built, View), String> {
    if world.canon.cont(cont).is_none() {
        return Err(format!("continuity {cont} does not exist"));
    }
    let mut built = world.canon.build(cont, false, &BTreeSet::new());
    built.add_text(extra).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let view = built.view().map_err(|e| kernel_message(&world.canon, &built, &e, 0))?;
    Ok((built, view))
}

/// A ground atom of `view` from a predicate name and argument texts.
pub fn ground(view: &View, pred: &str, args: &[String]) -> Option<RAtom> {
    let a = Atom { pred: pred.into(), args: args.iter().map(|x| x.parse::<i64>().map_or(Term::Ent(x.clone()), Term::Int)).collect() };
    just::resolve(view, &a)
}

#[derive(Serialize)]
pub struct Answer {
    pub bindings: BTreeMap<String, String>,
    pub assurance: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub relies_on_absence: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub certificate: Option<String>,
}

/// What a read leaves out (spec 13.3): answers established to hold for some completions of the unknowns (or some choice
/// combinations) and not others, counted; and candidate answers for which that was not decided, counted apart.
#[derive(Serialize, Default)]
pub struct LeftOut {
    pub count: usize,
    pub hangs_on: Vec<String>,
    /// Those of `hangs_on` that are choices.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub choices: Vec<String>,
    /// Whether an answer counted names an unknown (`T = ?u`): it counts once however many values it may take.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub symbolic: bool,
    /// Candidate answers of which it was not decided whether they hold for every completion, for some, or for none.
    #[serde(skip_serializing_if = "is_zero")]
    pub not_decided: usize,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

/// The choices among some names of a view.
pub fn choices_among(view: &View, names: &[String]) -> Vec<String> {
    names.iter().filter(|n| view.sym(n).is_some_and(|k| crate::open::is_choice(view, k))).cloned().collect()
}

/// "values of the unknowns", or "of the unknowns or choices" when choices are among what it hangs on.
fn values_of(choices: &[String]) -> &'static str {
    if choices.is_empty() {
        "values of the unknowns"
    } else {
        "values of the unknowns or choices"
    }
}

/// What a row hangs on, in words.
fn hangs_words(hangs: &[String], choices: &[String]) -> String {
    if hangs.is_empty() {
        "unknowns canon leaves open".into()
    } else {
        crate::open::hangs_words(hangs, &|n| choices.iter().any(|c| c == n))
    }
}

impl LeftOut {
    /// The lines that say what was left out and what was not decided (none when there is neither).
    pub fn text(&self, what: &str) -> String {
        let mut out = String::new();
        if self.count > 0 {
            out += &format!(
                "left out: {} {what} that hold under some {} and not others{} (they hang on {})\n",
                self.count,
                values_of(&self.choices),
                if self.symbolic { "; an answer that names an unknown counts once, however many values it may take" } else { "" },
                hangs_words(&self.hangs_on, &self.choices)
            );
        }
        if self.not_decided > 0 {
            out += &format!(
                "not decided: {} {what} of which it was not established whether they hold for every completion, for some, or for none (they may hang on {})\n",
                self.not_decided,
                hangs_words(&self.hangs_on, &self.choices)
            );
        }
        out
    }
}

#[derive(Serialize)]
pub struct QueryOut {
    pub continuity: String,
    pub variables: Vec<String>,
    pub answers: Vec<Answer>,
    pub left_out: LeftOut,
    /// Facts with unknowns that may match a single-atom query, as written.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub recorded_with_unknowns: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

const QNAME: &str = "lp_query_answer";
const FIND: &str = "lp_find_atom";

/// The bounds' rows for `name`: rows certain under every combination, and rows possible under some that are not.
type Split = (Vec<Vec<String>>, Vec<Vec<String>>);

fn split(r: &Reading, name: &str) -> Split {
    split_where(r, name, &|_| true)
}

/// `split`, only the rows for which `keep` holds (read one at a time, so that only those are held).
fn split_where(r: &Reading, name: &str, keep: &dyn Fn(&[String]) -> bool) -> Split {
    let (c, u) = r.rows_where(name, keep);
    let cs: BTreeSet<&Vec<String>> = c.iter().collect();
    let left = u.iter().filter(|r| !cs.contains(r)).cloned().collect();
    (c, left)
}

/// `query`: answers to a rule body in a continuity.
pub fn query(world: &World, cont: &str, body: &str, prove: bool) -> Result<QueryOut, String> {
    query_with(world, cont, body, prove, &[])
}

/// `query` in a continuity's view with statements added, each with what it is (`suppose --query`: a hypothesis view,
/// spec 6.4).
pub fn query_with(world: &World, cont: &str, body: &str, prove: bool, added: &[(String, String)]) -> Result<QueryOut, String> {
    let vars = body_vars(body);
    let body = body.trim().trim_end_matches('.');
    let line = format!("constraint {QNAME}({}) :- {body}.", vars.join(","));
    if world.canon.cont(cont).is_none() {
        return Err(format!("continuity {cont} does not exist"));
    }
    let mut built = world.canon.build(cont, false, &BTreeSet::new());
    built.labels = added.iter().map(|a| a.1.clone()).collect();
    let mut lines: Vec<String> = added.iter().map(|a| a.0.clone()).collect();
    lines.push(line);
    built.add_text(&lines).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    let view = built.view().map_err(|e| kernel_message(&world.canon, &built, &e, 0))?;
    let lits = query_atoms(body);
    let mut read: Vec<&str> = vec![QNAME];
    read.extend(lits.iter().map(|a| a.pred.as_str()));
    let b = Bounds::build(&view, &|n| n == QNAME, &|_| false, &read, &|_| true)?;
    let r = b.read(&read)?;
    let m = &r.model;
    let certain = split(&r, QNAME).0;
    let cert = Certifier::new(&view);
    let every = Every::new(&view, &cert, &b, &r);
    let plain = |t: String| b.plain(&t);
    let mut out = QueryOut {
        continuity: cont.into(),
        variables: vars.clone(),
        answers: vec![],
        left_out: LeftOut::default(),
        recorded_with_unknowns: vec![],
        notes: vec![],
    };
    // Shown under the names first declared (spec 13.2), an unknown's marker as its term.
    let shown = |v: &str| b.marker(v).map_or_else(|| built.shown(v), |m| m.0.clone());
    let bind = |row: &[String]| vars.iter().cloned().zip(row.iter().map(|v| shown(v))).collect::<BTreeMap<String, String>>();
    // A justification is built for an answer only when one is asked for (spec 13.3): with `--prove`, for its certificate
    // and for what it relies on that nothing records.
    for row in &certain {
        let (certificate, relies) = if prove {
            let refs: Vec<&str> = row.iter().map(String::as_str).collect();
            let j = loreproof_explain::text::lookup(m, QNAME, &refs).map(|(p, r)| just::justify(m, p, r));
            let relies = j.as_ref().map(|j| j.open_absences(&b.view)).unwrap_or_default();
            let goal = format!("{QNAME}({})", row.join(","));
            let c = j
                .as_ref()
                .and_then(|j| cert.for_foreign(&b.view, j, &plain, &goal, true, "answer"))
                .or_else(|| ground(&view, QNAME, row).and_then(|g| cert.search(&g, true, "answer")));
            (c, relies)
        } else {
            (None, vec![])
        };
        out.answers.push(Answer {
            bindings: bind(row),
            assurance: if certificate.is_some() { "proved" } else { "checked" }.into(),
            relies_on_absence: relies.iter().map(|x| b.plain(x)).collect(),
            certificate,
        });
    }
    // Answers that hold for every completion beyond the bounds' certain rows, which may name unknowns, and what is left
    // out or not decided: one routine for every read command, from the one notion of `every.rs` (spec 13.3).
    let qp = view.pred(QNAME).ok_or("the query does not resolve")?;
    let pat = RAtom { pred: qp, args: vec![T::Any; vars.len()] };
    let more = beyond_certain(&every, QNAME, &[pat], prove, &|_| true);
    out.left_out = more.left_out(&view);
    for (row, c) in more.shown {
        out.answers.push(Answer {
            bindings: bind(&row),
            assurance: if c.is_some() { "proved" } else { "checked" }.into(),
            relies_on_absence: vec![],
            certificate: c.filter(|_| prove),
        });
    }
    out.answers.sort_by(|a, b| a.bindings.cmp(&b.bindings));
    // A single atom: its facts with unknowns, as written.
    if let [a] = lits.as_slice() {
        if let Some(ra) = pattern(&view, a) {
            out.recorded_with_unknowns =
                view.facts().iter().filter(|f| just::has_sym(f) && view.may_match(f, &ra)).map(|f| built.shown(&view.atom(f))).collect();
        }
    }
    if out.answers.is_empty() {
        for a in &lits {
            out.notes.extend(moment_note(&view, &b, &r, a));
        }
    }
    out.notes.extend(reading_notes(&b, &r));
    Ok(out)
}

/// What every read over choices says about them (spec 5.5, 13.3): how many combinations were read, or that the read
/// is approximate.
pub fn reading_notes(b: &Bounds, r: &Reading) -> Vec<String> {
    if b.approximate {
        vec![approximate_note()]
    } else if r.combinations > 1 {
        vec![combinations_note(r.combinations)]
    } else {
        vec![]
    }
}

/// What holds beyond a predicate's certain rows in a reading (spec 13.3), the same for every read command: answers
/// shown because they hold for every completion (`every.rs`: a certificate, or a justification as written), each as
/// argument texts with its certificate when there is one; the number of distinct answers established to hold for some
/// completions and not others; and the number of those not decided, with what they hang on.
pub struct Beyond {
    pub shown: Vec<(Vec<String>, Option<String>)>,
    pub left: usize,
    pub open: usize,
    pub symbolic: bool,
    pub hangs: BTreeSet<String>,
}

impl Beyond {
    pub fn left_out(&self, view: &View) -> LeftOut {
        let hangs_on: Vec<String> = self.hangs.iter().cloned().collect();
        LeftOut { count: self.left, choices: choices_among(view, &hangs_on), hangs_on, symbolic: self.symbolic, not_decided: self.open }
    }
}

/// How many candidate answers beyond the certain rows are decided one by one; the rest are not decided.
fn max_tried() -> usize {
    just::settings::limit(32, 2)
}

/// `Beyond` for the rows of `pred` for which `keep` holds; `pats` are the patterns the certificate search instantiates
/// for answers that name unknowns.
pub fn beyond_certain(e: &Every, pred: &str, pats: &[RAtom], prove: bool, keep: &dyn Fn(&[String]) -> bool) -> Beyond {
    let (view, b, r) = (e.view, e.bounds, e.reading);
    let (certain, left) = split_where(r, pred, keep);
    let certain: BTreeSet<Vec<String>> = certain.into_iter().collect();
    let mut out = Beyond { shown: vec![], left: 0, open: 0, symbolic: false, hangs: BTreeSet::new() };
    let Some(p) = view.pred(pred) else { return out };
    let cols = &view.preds()[p].cols;
    let violation = view.preds()[p].constraint;
    let name = if violation { "answer" } else { "derived" };
    // Instances the certificate search proves, which may name unknowns: the domain's size never matters. Looked for only
    // when something beneath the predicate has an unknown or a choice (otherwise every answer is a certain row).
    let mut symbolic: Vec<RAtom> = vec![];
    if !crate::every::derived_symbols(view, p).is_empty() || !view.preds()[p].derived {
        for pat in pats {
            for (g, c) in e.cert.instances(pat, violation, name, 256) {
                if !just::has_sym(&g) {
                    continue;
                }
                let row: Vec<String> = g.args.iter().zip(cols).map(|(t, ty)| view.term(*ty, *t)).collect();
                if certain.contains(&row) || !keep(&row) || symbolic.contains(&g) {
                    continue;
                }
                out.shown.push((row, Some(c)));
                symbolic.push(g);
            }
        }
    }
    if left.is_empty() {
        return out;
    }
    // A row is one of a shown instance's when each column is the instance's term: equal, a marker standing for that
    // term, or a value in the term's range.
    let covered = |row: &[String], symbolic: &[RAtom]| {
        symbolic.iter().any(|g| {
            g.args.iter().zip(row).zip(cols).all(|((t, v), ty)| match t {
                T::Sym(u, n) => match &view.syms()[*u].dom {
                    _ if b.marker(v).is_some_and(|m| m.0 == view.term(*ty, *t)) => true,
                    // `?u + n` takes the values of `?u`'s range shifted by `n`.
                    loreproof_kernel::Dom::Range(lo, hi) => {
                        v.parse::<i64>().is_ok_and(|x| x.checked_sub(*n).is_some_and(|x| *lo <= x && x <= *hi))
                    }
                    loreproof_kernel::Dom::Set(es) => view.ent(v).is_some_and(|e| es.contains(&(e as i64))),
                },
                t => view.term(*ty, *t) == *v,
            })
        })
    };
    let rest: Vec<&Vec<String>> = left.iter().filter(|x| !covered(x, &symbolic)).collect();
    let mut tried = 0;
    let distinct = b.distinct(r, pred, &rest);
    // Answers that name unknowns first, so that the rows they cover are not decided again.
    let (marked, plain): (Vec<&Vec<String>>, Vec<&Vec<String>>) =
        distinct.into_iter().partition(|row| row.iter().any(|v| b.marker(v).is_some()));
    for row in marked.into_iter().chain(plain) {
        if !row.iter().any(|v| b.marker(v).is_some()) && covered(row, &symbolic) {
            continue;
        }
        let goal = b.answer(view, p, row);
        let h = match goal.as_ref().filter(|_| tried < max_tried()) {
            Some(g) => {
                tried += 1;
                e.holds_row(g, prove, Some(row))
            }
            None => Holds::Open(b.hangs(r, pred, row).into_iter().collect()),
        };
        match h {
            Holds::Every(c) => {
                let g = goal.expect("an answer that was decided");
                let shown: Vec<String> = g.args.iter().zip(cols).map(|(t, ty)| view.term(*ty, *t)).collect();
                if just::has_sym(&g) {
                    symbolic.push(g);
                }
                out.shown.push((shown, c));
            }
            Holds::Varies(hs) => {
                out.left += 1;
                out.symbolic |= goal.as_ref().is_some_and(just::has_sym);
                out.hangs.extend(hs);
            }
            Holds::No => {}
            Holds::Open(hs) => {
                out.open += 1;
                out.hangs.extend(hs);
            }
        }
    }
    out
}

/// `strands M 'BODY'` (spec 4.4): the body answered in merged continuity `M` and in each continuity it merges, side by
/// side, each under the read commands' rules: a cell shows an answer only when it holds there for every completion of
/// the unknowns and every choice; what is left out is counted. No witness is read.
pub fn strands(world: &World, merged: &str, body: &str) -> Result<(String, Value), String> {
    let c = world.canon.cont(merged).ok_or(format!("continuity {merged} does not exist"))?;
    if c.merges.is_empty() {
        return Err(format!("{merged} is not a merged continuity: it merges nothing (spec 4.4)"));
    }
    let mut cols: Vec<(String, &str)> = vec![(merged.to_string(), "merged")];
    cols.extend(c.merges.iter().map(|e| (e.clone(), "strand")));
    let mut s = format!(
        "{body} in {merged} (from {}) and in each continuity it merges; each column shows only what holds there in every completion of the unknowns:\n",
        c.parent.clone().unwrap_or_default()
    );
    let (mut rows, mut results, mut tail) = (BTreeSet::new(), vec![], String::new());
    let mut got: Vec<Option<QueryOut>> = vec![];
    for (k, role) in &cols {
        if world.canon.retired(k) {
            tail += &format!("{k} is retired: no longer evaluated\n");
            results.push(json!({"continuity": k, "role": role, "retired": true}));
            got.push(None);
            continue;
        }
        match query(world, k, body, false) {
            Ok(q) => {
                rows.extend(q.answers.iter().map(|a| a.bindings.clone()));
                for l in q.left_out.text("answer(s)").lines() {
                    tail += &format!("{k}: {l}\n");
                }
                for n in &q.notes {
                    tail += &format!("note ({k}): {n}\n");
                }
                results.push(json!({"continuity": k, "role": role, "query": q}));
                got.push(Some(q));
            }
            Err(e) => {
                tail += &format!("not answerable in {k}: {e}\n");
                results.push(json!({"continuity": k, "role": role, "error": e}));
                got.push(None);
            }
        }
    }
    let label = |b: &BTreeMap<String, String>| {
        if b.is_empty() {
            "yes".to_string()
        } else {
            b.iter().map(|(v, x)| format!("{v} = {x}")).collect::<Vec<_>>().join(", ")
        }
    };
    let cells: Vec<(String, Vec<String>)> = rows
        .iter()
        .map(|r| {
            let cs = got
                .iter()
                .map(|q| {
                    q.as_ref().and_then(|q| q.answers.iter().find(|a| &a.bindings == r)).map_or("-".to_string(), |a| a.assurance.clone())
                })
                .collect();
            (label(r), cs)
        })
        .collect();
    let w0 = cells.iter().map(|c| c.0.len()).max().unwrap_or(0).max(3);
    let widths: Vec<usize> = cols.iter().map(|(k, _)| k.len().max(7)).collect();
    let line = |first: &str, xs: &[String]| {
        let mut l = format!("  {first:w0$}");
        for (x, w) in xs.iter().zip(&widths) {
            l += &format!("  {x:w$}");
        }
        l.trim_end().to_string() + "\n"
    };
    s += &line("", &cols.iter().map(|c| c.0.clone()).collect::<Vec<_>>());
    for (l, cs) in &cells {
        s += &line(l, cs);
    }
    if cells.is_empty() {
        s += "  no answer holds in any of them for every completion\n";
    }
    s += &tail;
    s += &format!(
        "{merged} holds only what it states, inherits from {} and carries; the strands stay as they were\n",
        c.parent.clone().unwrap_or_default()
    );
    Ok((s, json!({"merged": merged, "base": c.parent, "strands": c.merges, "body": body, "results": results})))
}

/// The positive atoms of a query body (for a single-atom query, that atom).
fn query_atoms(body: &str) -> Vec<Atom> {
    let Ok(stmts) = syntax::parse_view("q", format!("constraint q() :- {body}.").as_bytes()) else { return vec![] };
    match stmts.first().map(|l| &l.stmt) {
        Some(Stmt::Constraint(_, _, lits)) => {
            lits.iter().filter_map(|l| if let Lit::Pos(a) = l { Some(a.clone()) } else { None }).collect()
        }
        _ => vec![],
    }
}

/// What a read over choices says it covered (spec 5.5).
fn combinations_note(n: u64) -> String {
    format!(
        "read over every combination of choice values that is not ruled out as unreachable ({n}); what is shown holds under each of them"
    )
}

/// What a read over too many choice combinations says (spec 5.5).
fn approximate_note() -> String {
    format!(
        "approximate: the choices have more than {} combinations, so they are read as unknowns are: an answer that holds under every reachable combination may not be shown, and whether one holds under some and not others is not decided",
        just::exact()
    )
}

/// An atom as a pattern: variables and `_` become `_`.
fn pattern(view: &View, a: &Atom) -> Option<RAtom> {
    let b = Atom { pred: a.pred.clone(), args: a.args.iter().map(|t| if let Term::Var(_) = t { Term::Any } else { t.clone() }).collect() };
    let p = view.pred(&b.pred)?;
    let cols = &view.preds()[p].cols;
    if cols.len() != b.args.len() {
        return None;
    }
    let args = b.args.iter().zip(cols).map(|(t, ty)| match t {
        Term::Any => Some(T::Any),
        Term::Ent(e) if !ty.numeric() => view.ent(e).map(|x| T::Const(x as i64)),
        Term::Int(n) if ty.numeric() => Some(T::Const(*n)),
        Term::Sym(u) => view.sym(u).map(|k| T::Sym(k, 0)),
        Term::Off(u, n) if ty.numeric() => view.sym(u).map(|k| T::Sym(k, *n)),
        _ => None,
    });
    Some(RAtom { pred: p, args: args.collect::<Option<_>>()? })
}

/// For a derived atom with a year in a time column at which its predicate has no certain row at all: the note that
/// states are evaluated only at years some fact mentions, with the nearest years at which this one is.
pub fn moment_note(view: &View, b: &Bounds, r: &Reading, a: &Atom) -> Option<String> {
    let p = view.pred(&a.pred)?;
    let pred = &view.preds()[p];
    if !pred.derived || pred.constraint || pred.cols.len() != a.args.len() {
        return None;
    }
    for (col, (t, ty)) in a.args.iter().zip(&pred.cols).enumerate() {
        let (Term::Int(year), Ty::Time) = (t, ty) else { continue };
        let years = b.column_values(r, &a.pred, col);
        if !years.contains(year) {
            let near: Vec<String> = bounds::nearest(&years, *year).iter().map(|y| y.to_string()).collect();
            return Some(format!(
                "{year} is not a year at which {} is evaluated in every completion of the unknowns: rules cannot invent values, so a state is evaluated only at years some fact mentions{}",
                a.pred,
                if near.is_empty() { String::new() } else { format!("; the nearest years at which {} is evaluated are {}", a.pred, near.join(" and ")) }
            ));
        }
    }
    None
}

/// Parses one atom given on the command line.
pub fn parse_atom(text: &str) -> Result<Atom, String> {
    let src = format!("constraint lp_atom() :- {}.", text.trim().trim_end_matches('.'));
    let stmts = syntax::parse_view("argument", src.as_bytes()).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
    match stmts.first().map(|l| &l.stmt) {
        Some(Stmt::Constraint(_, _, b)) if b.len() == 1 => match &b[0] {
            Lit::Pos(a) => Ok(a.clone()),
            _ => Err("expected a single atom".into()),
        },
        _ => Err("expected a single atom".into()),
    }
}

/// An atom with each entity read as its representative under the view's `same` statements (kernel spec 2.6).
pub fn read_names(built: &Built, a: Atom) -> Atom {
    let args = a.args.into_iter().map(|t| if let Term::Ent(e) = &t { Term::Ent(built.rep(e).to_string()) } else { t }).collect();
    Atom { pred: a.pred, args }
}

/// Names in an atom that the view does not declare: a missing entity, unknown or predicate, said plainly.
fn missing_names(view: &View, a: &Atom, cont: &str) -> Option<String> {
    let Some(p) = view.pred(&a.pred) else { return Some(format!("{} is not a predicate of {cont} (loreproof vocab lists them)", a.pred)) };
    if view.preds()[p].constraint {
        return Some(format!("{} is a constraint, not a predicate", a.pred));
    }
    if view.preds()[p].cols.len() != a.args.len() {
        return Some(format!("{} takes {} argument(s)", a.pred, view.preds()[p].cols.len()));
    }
    for t in &a.args {
        match t {
            Term::Ent(e) if view.ent(e).is_none() => {
                return Some(format!("{e} is not an entity of {cont}: nothing is recorded about it (it may be alleged inside a claim set)"))
            }
            Term::Sym(u) | Term::Off(u, _) if view.sym(u).is_none() => return Some(format!("{u} is not an unknown of {cont}")),
            Term::Var(_) | Term::Any => return Some("the atom must be ground: entities, integers and unknowns only".into()),
            _ => {}
        }
    }
    if just::resolve(view, a).is_none() {
        return Some(format!("{a} does not fit the column types of {}", a.pred, a = a.text()));
    }
    None
}

/// What a read finds about one atom.
pub enum Found {
    /// Holds in every completion; with its justification (in the bounds' certain copy, or as written), or a certificate.
    Holds { assurance: String, lines: Vec<String>, json: Value, certificate: Option<String>, notes: Vec<String> },
    /// Holds in some completions (or choice assignments) and not others, as was established; `choices` are those of
    /// `hangs_on` that are choices.
    LeftOut { hangs_on: Vec<String>, choices: Vec<String>, notes: Vec<String> },
    /// Not decided: neither shown to hold in every completion nor shown to vary.
    NotDecided { hangs_on: Vec<String>, choices: Vec<String>, notes: Vec<String> },
    /// Holds in no completion.
    No { why_not: Vec<String>, notes: Vec<String> },
    /// Its predicate is not declared: a name that does not exist (spec 14).
    Undeclared(String),
    /// Names something else the view does not have, so that it does not hold.
    Missing(String),
}

impl Found {
    pub fn left_out_text(atom: &str, hangs: &[String], choices: &[String]) -> String {
        format!(
            "{atom}: left out: it holds under some {} and not others (it hangs on {}); canon leaves that open",
            values_of(choices),
            hangs_words(hangs, choices)
        )
    }
    pub fn not_decided_text(atom: &str, hangs: &[String], choices: &[String]) -> String {
        format!(
            "{atom}: not decided: it was not established whether it holds for every completion of the unknowns, for some, or for none (it may hang on {})",
            hangs_words(hangs, choices)
        )
    }
}

/// `explain`, `prove` and `why-not` share this: where a ground atom stands, decided as claim statuses decide it
/// (`every.rs`), witness-free. `limit` is the most justification nodes shown (0: all).
pub fn find(world: &World, cont: &str, atom: &str, prove: bool, limit: usize) -> Result<Found, String> {
    let (built, view) = open_plain(world, cont, &[])?;
    // Every entity given is read through the view's `same` statements: one answer under any of a thing's names
    // (spec 13.2).
    let a = read_names(&built, parse_atom(atom)?);
    let atom = &a.text();
    if let Some(msg) = missing_names(&view, &a, cont) {
        return Ok(if view.pred(&a.pred).is_none() { Found::Undeclared(msg) } else { Found::Missing(msg) });
    }
    // The atom is written into the view as a constraint, so that its values are among the bounds' points.
    let (built, view) = open_plain(world, cont, &[format!("constraint {FIND}() :- {a}.", a = a.text())])?;
    if let Some(msg) = missing_names(&view, &a, cont) {
        return Ok(Found::Missing(msg));
    }
    let goal = just::resolve(&view, &a).ok_or("the atom does not fit the vocabulary")?;
    let b = Bounds::build(&view, &|_| false, &|p| p == a.pred, &[&a.pred], &|_| true)?;
    let r = b.read(&[&a.pred])?;
    let certifier = Certifier::new(&view);
    let every = Every::new(&view, &certifier, &b, &r);
    let notes = reading_notes(&b, &r).into_iter().filter(|_| b.approximate).collect::<Vec<_>>();
    let plain = |t: String| b.plain(&t);
    match every.holds(&goal, true) {
        Holds::Every(certificate) => {
            // The justification shown: from the bounds' certain copy, else the one taken as written.
            let shown = every.certain_just(&goal).map(|j| (j, true)).or_else(|| every.everywhere_just(&goal).map(|j| (j, false)));
            if prove && certificate.is_none() {
                let why = shown.as_ref().map_or("the search found no certificate within its budget".to_string(), |(j, foreign)| {
                    if *foreign {
                        b.plain(&certifier.obstacle(&b.view, j))
                    } else {
                        certifier.obstacle(&view, j)
                    }
                });
                return Err(format!("no certificate: {why}"));
            }
            // A certificate is what shows it when its justification comes from no certain copy: shown in its place.
            let shown = shown.filter(|(_, foreign)| *foreign || certificate.is_none());
            let (mut lines, json) = match &shown {
                Some((j, true)) => {
                    let json = report::flat(&world.canon, &built, &b.view, j, 0, limit, &plain);
                    (report::lines(&json, &mut std::collections::HashSet::new()), json)
                }
                Some((j, false)) => {
                    let json = report::flat(&world.canon, &built, &view, j, 0, limit, &|t| t);
                    (report::lines(&json, &mut std::collections::HashSet::new()), json)
                }
                None => (vec![], Value::Null),
            };
            if let Some((j, _)) = &shown {
                if j.flags.choice_dependent {
                    lines.insert(0, "  (it holds under every reachable combination of choice values)".to_string());
                }
            }
            Ok(Found::Holds { assurance: if certificate.is_some() { "proved" } else { "checked" }.into(), lines, json, certificate, notes })
        }
        Holds::Varies(hangs) => Ok(Found::LeftOut { choices: choices_among(&view, &hangs), hangs_on: hangs, notes }),
        Holds::Open(hangs) => Ok(Found::NotDecided { choices: choices_among(&view, &hangs), hangs_on: hangs, notes }),
        Holds::No => Ok(Found::No { why_not: why_not_lines(&world.canon, &built, &view, atom), notes }),
    }
}

fn term_text(view: &View, rule: &Rule, t: T, ty: Ty, sub: &[Option<String>]) -> String {
    match t {
        T::Var(x) => sub[x].clone().unwrap_or_else(|| rule.vars[x].0.clone()),
        T::Const(c) => view.val(ty, c),
        T::Sym(..) => view.term(ty, t),
        T::Any => "_".into(),
    }
}

fn lit_text(view: &View, rule: &Rule, l: &RLit, sub: &[Option<String>]) -> String {
    let atom = |a: &loreproof_kernel::RAtom| {
        let cols = &view.preds()[a.pred].cols;
        let args: Vec<String> = a.args.iter().zip(cols).map(|(t, ty)| term_text(view, rule, *t, *ty, sub)).collect();
        format!("{}({})", view.preds()[a.pred].name, args.join(","))
    };
    match l {
        RLit::Pos(a) => atom(a),
        RLit::Neg(a) => format!("not {}", atom(a)),
        RLit::Guard(lhs, op, rhs, ent) => {
            let side = |s: &[(Sign, T)]| {
                let mut o = String::new();
                for (i, (k, t)) in s.iter().enumerate() {
                    if i > 0 {
                        o += if *k == Sign::Plus { " + " } else { " - " };
                    }
                    let ty = match t {
                        T::Var(x) => rule.vars[*x].1,
                        T::Sym(u, _) => view.syms()[*u].ty,
                        T::Const(c) if *ent => Ty::Sort(view.entities()[*c as usize].1),
                        _ => Ty::Int,
                    };
                    o += &term_text(view, rule, *t, ty, sub);
                }
                o
            };
            format!("{} {} {}", side(lhs), op.text(), side(rhs))
        }
    }
}

fn vars_of(l: &RLit) -> Vec<usize> {
    let ts: Vec<T> = match l {
        RLit::Pos(a) | RLit::Neg(a) => a.args.clone(),
        RLit::Guard(x, _, y, _) => x.iter().chain(y).map(|p| p.1).collect(),
    };
    ts.into_iter().filter_map(|t| if let T::Var(v) = t { Some(v) } else { None }).collect()
}

/// `why-not`: for each rule that could derive the atom, the first literal that fails in every completion of the
/// unknowns (witness-free: the prefixes are evaluated in the bounds' possible copy).
pub fn why_not_lines(canon: &Canon, built: &Built, view: &View, atom: &str) -> Vec<String> {
    let a = match parse_atom(atom) {
        Ok(a) => a,
        Err(e) => return vec![e],
    };
    let Some(p) = view.pred(&a.pred) else { return vec![format!("{} is not a predicate of this view", a.pred)] };
    let pred = &view.preds()[p];
    if pred.cols.len() != a.args.len() {
        return vec![format!("{} takes {} arguments", a.pred, pred.cols.len())];
    }
    let args: Vec<String> = a.args.iter().map(|t| t.text()).collect();
    if !pred.derived {
        let mut out = vec![format!("{} is a base predicate: {} is not recorded", a.pred, a.text())];
        for x in a.args.iter().filter_map(|t| if let Term::Ent(e) = t { view.ent(e).is_none().then_some(e) } else { None }) {
            out.push(format!("  {x} is not an entity of this continuity (it may be alleged inside a claim set)"));
        }
        let Some(ra) = just::resolve(view, &a) else { return out };
        for f in view.facts().iter().filter(|f| just::has_sym(f) && view.may_match(f, &ra)) {
            out.push(format!("  {} may match it in some completion of the unknowns", view.atom(f)));
        }
        let covering: Vec<String> = view.closures().iter().filter(|c| View::covers(c, &ra)).map(|c| view.atom(c)).collect();
        out.push(match covering.first() {
            Some(c) => format!("  closed {c} covers it: its absence is knowledge, and proofs may rely on it"),
            None => "  no closure covers it: canon is silent, not negative".into(),
        });
        return out;
    }
    let mut lines = vec![];
    let mut checks: Vec<(usize, usize, String, String)> = vec![];
    for (ri, rule) in view.rules().iter().enumerate().filter(|(_, r)| r.head.pred == p) {
        let mut sub: Vec<Option<String>> = vec![None; rule.vars.len()];
        let mut ok = true;
        for (t, (want, ty)) in rule.head.args.iter().zip(args.iter().zip(&pred.cols)) {
            match t {
                T::Var(x) => match &sub[*x] {
                    Some(s) if s != want => ok = false,
                    _ => sub[*x] = Some(want.clone()),
                },
                T::Const(c) => ok &= &view.val(*ty, *c) == want,
                _ => {}
            }
        }
        if !ok {
            lines.push(format!(
                "rule at {}: its head does not match {a}",
                report::place(canon, built, &rule.at.file, rule.at.line, 0),
                a = a.text()
            ));
            continue;
        }
        // Literals in an order that keeps every prefix safe: positives as written, the rest once bound.
        let mut bound: Vec<bool> = sub.iter().map(|s| s.is_some()).collect();
        let mut order: Vec<usize> = vec![];
        let mut waiting: Vec<usize> = vec![];
        for (j, l) in rule.body.iter().enumerate() {
            if let RLit::Pos(_) = l {
                order.push(j);
                for v in vars_of(l) {
                    bound[v] = true;
                }
            } else {
                waiting.push(j);
            }
            waiting.retain(|&w| {
                let ready = vars_of(&rule.body[w]).iter().all(|&v| bound[v]);
                if ready {
                    order.push(w);
                }
                !ready
            });
        }
        order.extend(waiting);
        for k in 1..=order.len() {
            let body: Vec<String> = order[..k].iter().map(|&j| lit_text(view, rule, &rule.body[j], &sub)).collect();
            let name = format!("lp_why_{ri}_{k}");
            checks.push((ri, k, name.clone(), format!("constraint {name}() :- {}.", body.join(", "))));
        }
    }
    if checks.is_empty() {
        return lines;
    }
    let mut stmts = view.statements().to_vec();
    for c in &checks {
        match syntax::parse_view("whynot", c.3.as_bytes()) {
            Ok(ls) => stmts.extend(ls),
            Err(e) => return vec![format!("why-not could not run: {} error: {}", e.code, e.msg)],
        }
    }
    let names: BTreeSet<String> = checks.iter().map(|c| c.2.clone()).collect();
    let sat: Result<(BTreeSet<String>, Option<String>), String> =
        View::new(stmts).map_err(|e| format!("{} error: {}", e.code, e.msg)).and_then(|v| {
            let mut read: Vec<&str> = names.iter().map(String::as_str).collect();
            read.push(&a.pred);
            let b = Bounds::build(&v, &|n| names.contains(n), &|_| false, &read, &|_| true)?;
            let r = b.read(&read)?;
            Ok((names.iter().filter(|n| !r.rows(n).1.is_empty()).cloned().collect(), moment_note(&v, &b, &r, &a)))
        });
    let (sat, note) = match sat {
        Ok(s) => s,
        Err(e) => return vec![format!("why-not could not run: {e}")],
    };
    for (ri, rule) in view.rules().iter().enumerate().filter(|(_, r)| r.head.pred == p) {
        let mine: Vec<&(usize, usize, String, String)> = checks.iter().filter(|c| c.0 == ri).collect();
        if mine.is_empty() {
            continue;
        }
        let at = report::place(canon, built, &rule.at.file, rule.at.line, 0);
        match mine.iter().find(|c| !sat.contains(&c.2)) {
            None => lines.push(format!("rule at {at}: every literal can be satisfied in some completion")),
            Some(c) => {
                let text = c.3.split(":- ").nth(1).unwrap_or("").trim_end_matches('.');
                let failing = text.rsplit(", ").next().unwrap_or(text);
                let mut l = format!("rule at {at}: fails at `{failing}`");
                if c.1 > 1 {
                    l += &format!(" (after `{}` held)", text.rsplit_once(", ").map_or("", |x| x.0));
                }
                lines.push(l);
            }
        }
    }
    lines.extend(note);
    lines
}

/// The argument texts of a canonical atom.
fn args_of(a: &str) -> Vec<String> {
    let inner = a.split_once('(').map_or("", |x| x.1).trim_end_matches(')');
    if inner.is_empty() {
        vec![]
    } else {
        inner.split(',').map(str::to_string).collect()
    }
}

#[derive(Serialize)]
pub struct Brief {
    pub entity: String,
    pub continuity: String,
    pub sort: Option<String>,
    pub declared: Vec<String>,
    pub recorded: Vec<Value>,
    pub derived: Vec<Value>,
    pub left_out: Vec<Value>,
    pub candidate_of: Vec<Value>,
    pub claim_sets: Vec<Value>,
    /// The entity's other names under `same` (kernel spec 2.6).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub also_known_as: Vec<String>,
    /// With other names: the one facts are shown under, the name the entity was first declared with (spec 13.2).
    #[serde(skip_serializing_if = "String::is_empty")]
    pub shown_as: String,
    pub note: String,
    /// That the read is approximate, when the choices have too many combinations (spec 13.3).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

/// "e is also known as x, y" for each entity of an atom that `same` gives other names, in a continuity's view.
pub fn aka_lines(world: &World, cont: &str, atom: &str) -> Vec<String> {
    let (Ok(a), Ok((built, _))) = (parse_atom(atom), open_plain(world, cont, &[])) else { return vec![] };
    let mut out: Vec<String> = vec![];
    for t in &a.args {
        let Term::Ent(e) = t else { continue };
        let k = built.known_as(e);
        if k != *e && !out.contains(&k) {
            out.push(k);
        }
    }
    out
}

/// `brief`: everything recorded and derived about an entity.
pub fn brief(world: &World, cont: &str, entity: &str, at: Option<&str>, with_claims: bool) -> Result<Brief, String> {
    let (built, view) = open_plain(world, cont, &[])?;
    let mut b = Brief {
        entity: entity.into(),
        continuity: cont.into(),
        sort: None,
        declared: vec![],
        recorded: vec![],
        derived: vec![],
        left_out: vec![],
        candidate_of: vec![],
        claim_sets: vec![],
        also_known_as: vec![],
        shown_as: String::new(),
        notes: vec![],
        note: "Base facts are shown as written, unknowns unsubstituted. Derived facts are shown when they hold in every completion of the unknowns and every choice assignment; those that hold in some and not others are left out and counted.".into(),
    };
    if view.ent(entity).is_none() {
        let inside: Vec<&str> =
            world.canon.claimsets.iter().filter(|c| c.entities.iter().any(|e| e.0 == entity)).map(|c| c.name.as_str()).collect();
        if inside.is_empty() {
            return Err(format!("{entity} is not an entity of {cont}"));
        }
        b.note = format!("{entity} is alleged: declared only inside claim set(s) {}; canon has no such thing", inside.join(", "));
        return Ok(b);
    }
    let id = view.ent(entity).unwrap_or_default();
    b.sort = Some(view.sorts()[view.entities()[id].1].clone());
    // Under `same`, the view names the entity by its representative, and every name of it is the entity.
    let rep = built.rep(entity).to_string();
    b.also_known_as = built.names_of(entity).into_iter().filter(|n| n != entity).collect();
    if !b.also_known_as.is_empty() {
        b.shown_as = built.shown_name(entity).to_string();
    }
    let entity = rep.as_str();
    let named = |e: &str| built.rep(e) == entity;
    for (i, s) in world.canon.stmts.iter().enumerate() {
        if let Stmt::Entity(e, _) = &s.src.stmt {
            if named(e) {
                if let Some((file, line)) = built.position(i) {
                    b.declared.push(report::place_attr(&world.canon, &built, &file, line, 0));
                }
            }
        }
    }
    let mentions = |args: &[String]| args.iter().any(|x| x == entity);
    for f in view.facts() {
        let text = view.atom(f);
        if mentions(&args_of(&text)) {
            let (stated, _) = report::stated(&world.canon, &built, &text, 0);
            b.recorded.push(json!({"fact": built.shown(&text), "stated": stated}));
        }
    }
    let derived: Vec<&str> = view.preds().iter().filter(|p| p.derived && !p.constraint).map(|p| p.name.as_str()).collect();
    let bnd = Bounds::build(&view, &|_| false, &|_| false, &derived, &|row| row.iter().any(|x| x == entity))?;
    let r = bnd.read(&derived)?;
    let cert = Certifier::new(&view);
    let every = Every::new(&view, &cert, &bnd, &r);
    let mut certified: BTreeSet<String> = BTreeSet::new();
    // Derived facts about the entity, grouped over their last time column.
    let mut groups: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut order: Vec<String> = vec![];
    let mut left: BTreeMap<String, Beyond> = BTreeMap::new();
    for pred in view.preds().iter().filter(|p| p.derived && !p.constraint) {
        let tcol = pred.cols.iter().rposition(|t| *t == Ty::Time);
        let keep = |args: &Vec<String>| {
            mentions(args)
                && match (at, tcol) {
                    (Some(want), Some(c)) => args[c] == want,
                    _ => true,
                }
        };
        let certain = split_where(&r, &pred.name, &|a: &[String]| keep(&a.to_vec())).0;
        for args in &certain {
            let key = match tcol {
                Some(c) if at.is_none() => {
                    let mut k = args.clone();
                    k[c] = "T".into();
                    format!("{}({})", pred.name, k.join(","))
                }
                _ => format!("{}({})", pred.name, args.join(",")),
            };
            let g = groups.entry(key.clone()).or_insert_with(|| {
                order.push(key.clone());
                vec![]
            });
            if let (None, Some(c)) = (at, tcol) {
                g.push(args[c].clone());
            }
        }
        // What holds beyond the certain rows, as `query` finds it: proved instances, which may name unknowns, and the
        // distinct answers left out (spec 13.3: the read commands agree).
        let Some(pi) = view.pred(&pred.name) else { continue };
        let pats: Vec<RAtom> = pred
            .cols
            .iter()
            .enumerate()
            .filter(|(_, ty)| **ty == Ty::Sort(view.entities()[id].1))
            .map(|(c, _)| RAtom {
                pred: pi,
                args: (0..pred.cols.len()).map(|k| if k == c { T::Const(id as i64) } else { T::Any }).collect(),
            })
            .collect();
        let more = beyond_certain(&every, &pred.name, &pats, false, &|a: &[String]| keep(&a.to_vec()));
        for (args, c) in &more.shown {
            let fact = format!("{}({})", pred.name, args.join(","));
            if !order.contains(&fact) {
                order.push(fact.clone());
                groups.insert(fact.clone(), vec![]);
                if c.is_some() {
                    certified.insert(fact);
                }
            }
        }
        if more.left > 0 || more.open > 0 {
            left.insert(pred.name.clone(), more);
        }
    }
    for k in order {
        let times = &groups[&k];
        let mut v = json!({"fact": built.shown(&k)});
        if certified.contains(&k) {
            v["assurance"] = json!("proved");
        }
        if !times.is_empty() {
            let mut consts: Vec<i64> = times.iter().filter_map(|t| t.parse().ok()).collect();
            consts.sort();
            consts.dedup();
            v["T"] = Value::String(if consts.len() <= 6 {
                consts.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(", ")
            } else {
                format!("{}, {}, ..., {} ({} years)", consts[0], consts[1], consts[consts.len() - 1], consts.len())
            });
        }
        b.derived.push(v);
    }
    for (p, more) in left {
        let mut v = serde_json::to_value(more.left_out(&view)).unwrap_or_default();
        v["predicate"] = json!(p);
        b.left_out.push(v);
    }
    b.notes = reading_notes(&bnd, &r).into_iter().filter(|_| bnd.approximate).collect();
    for (u, sealed) in crate::claims::candidate_of(&view, entity) {
        let feasible = world.derived.feasible.get(cont).and_then(|m| m.get(&u)).map(|f| f.iter().any(|x| named(x)));
        let open = world.derived.undecided.get(cont).and_then(|m| m.get(&u)).is_some_and(|f| f.iter().any(|x| named(x)));
        let still: Value = if open { json!("not decided") } else { json!(feasible) };
        b.candidate_of.push(json!({"unknown": u, "sealed": sealed, "still_feasible": still}));
    }
    for r in world.derived.claims.iter().filter(|r| r.continuity == cont) {
        let about: Vec<_> =
            r.facts.iter().filter(|f| f.fact.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).any(&named)).collect();
        if about.is_empty() {
            continue;
        }
        if with_claims {
            b.claim_sets.push(json!({"claim_set": r.claim_set, "entry": r.entry, "standing": r.standing, "content": about}));
        } else {
            b.claim_sets
                .push(json!({"claim_set": r.claim_set, "entry": r.entry, "mentions": about.len(), "content": "not shown; use --claims"}));
        }
    }
    Ok(b)
}
