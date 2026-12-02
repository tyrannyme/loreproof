//! Material for people: the review packet (system spec 7.6) and the repair plan (spec 10.2).
use crate::authority::Class;
use crate::canon::{Canon, Status};
use crate::contrib::{self, Section};
use crate::pipeline::{self, check_view, open_view, Input, World};
use crate::prover::Certifier;
use crate::report;
use crate::store::Store;
use crate::text::{quoted, Text};
use loreproof_kernel::syntax::{Lit, Stmt, Term};
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashSet};

fn similar(a: &str, b: &str) -> bool {
    let words = |s: &str| s.split('_').filter(|w| w.len() >= 4).map(str::to_string).collect::<BTreeSet<_>>();
    if a.contains(b) || b.contains(a) || !words(a).is_disjoint(&words(b)) {
        return true;
    }
    crate::text::distance(a, b) <= 2
}

/// `review-packet ID`.
pub fn packet(store: &Store, world: &World, id: &str) -> Result<(String, Value), String> {
    let meta = store.read_meta(id)?;
    let file = store.pending_dir().join(id).join("contribution.lore");
    let bytes = std::fs::read(&file).map_err(|e| e.to_string())?;
    let c = contrib::parse("contribution.lore", &bytes).map_err(|e| e.to_string())?;
    crate::store::same_author(&meta, &c)?;
    let arts = crate::store::read_artifacts(&c, &file)?;
    let today = crate::store::today();
    let mut world = world.clone();
    if c.sections.iter().any(|s| matches!(s, Section::Telling { .. })) && world.canon.texts.is_empty() {
        store.load_texts(&mut world)?;
    }
    let world = &world;
    let out = pipeline::run(
        world,
        Input {
            contrib: &c,
            author: &meta.author,
            approvals: &meta.approvals,
            artifacts: arts.iter().map(|a| a.0.clone()).collect(),
            replay: None,
            date: &today,
            texts: crate::store::texts_of(&arts),
        },
    );
    let mut s = format!(
        "review packet {id}: {} by {} (state {}, submitted at head {}, current head {})\n",
        quoted(&meta.title),
        meta.author,
        meta.state,
        meta.submitted_at_head,
        world.canon.head()
    );
    // A reviewer approves the text a contribution adds as much as its statements (spec 7.6).
    s += &format!("summary by {}: {}\n", meta.author, quoted(&c.summary));
    let mut msgs_j = vec![];
    let adopted = |e: u32| world.canon.proposals.iter().filter(move |p| p.owner == e && p.adopted.is_none()).map(|p| &p.src);
    for sec in &c.sections {
        let stmts: Vec<&contrib::Src> = match sec {
            Section::In { stmts, .. } | Section::Proposed { stmts, .. } => stmts.iter().collect(),
            Section::Adopts { entry, .. } => adopted(*entry).collect(),
            _ => vec![],
        };
        let from = if let Section::Adopts { entry, .. } = sec { format!("entry {entry} ") } else { String::new() };
        for x in &stmts {
            if let (Stmt::Constraint(n, ..), Some(m)) = (&x.stmt, &x.msg) {
                s += &format!("message of constraint {n} ({from}line {}): {}\n", x.line, quoted(m));
                msgs_j.push(json!({"constraint": n, "line": x.line, "message": m}));
            }
        }
        let mut notes: Vec<&contrib::Attr> = stmts.iter().filter_map(|x| x.by.as_ref()).collect();
        if let Section::Claims { lines, .. } = sec {
            notes.extend(lines.iter().filter_map(|l| l.by.as_ref()));
        }
        notes.dedup();
        for a in notes.into_iter().filter(|a| !a.note.is_empty()) {
            s += &format!("note of @by {} ({from}line {}): {}\n", a.name, a.line, quoted(&a.note));
        }
        if let Section::Telling { name, text, forbid, line } = sec {
            let forbid: Vec<String> = forbid.iter().map(|p| quoted(p)).collect();
            let forbids = if forbid.is_empty() { String::new() } else { format!("; forbids {}", forbid.join(", ")) };
            s += &format!("telling rule {name} (line {line}): {}{forbids}\n", quoted(text));
        }
    }
    s += &format!("class {} now: {}\n", out.class.word(), out.class.needs());
    s += &format!("verification against the current head: {:?}\n", out.decision);
    for cls in [Class::C, Class::B, Class::A] {
        let rs: Vec<_> = out.class_reasons.iter().filter(|r| r.class == cls).collect();
        if !rs.is_empty() {
            s += &format!("class {} statements:\n", cls.word());
            for r in rs {
                s += &format!("  line {}: {}    [{}]\n", r.line, r.statement, r.reason);
            }
        }
    }
    // The canon before it, read without its stored witness (spec 13.1).
    let (_, view) = crate::query::open_plain(world, "trunk", &[])?;
    let mut preds_j = vec![];
    let mut cons_j = vec![];
    let mut clos_j = vec![];
    for sec in &c.sections {
        let Section::In { cont, stmts, .. } = sec else { continue };
        for src in stmts {
            match &src.stmt {
                Stmt::Pred(p, cols, _) if view.pred(p).is_none() => {
                    let sig = cols.join(",");
                    let alike: Vec<String> = view
                        .preds()
                        .iter()
                        .filter(|q| !q.constraint && q.name != "before")
                        .filter(|q| {
                            let qs: Vec<String> = q.cols.iter().map(|t| match t {
                                loreproof_kernel::Ty::Sort(k) => view.sorts()[*k].clone(),
                                loreproof_kernel::Ty::Int => "int".into(),
                                loreproof_kernel::Ty::Time => "time".into(),
                            }).collect();
                            qs.join(",") == sig || similar(&q.name, p)
                        })
                        .map(|q| {
                            let constrained = view.rules().iter().any(|r| view.preds()[r.head.pred].constraint && r.body.iter().any(|l| matches!(l, loreproof_kernel::RLit::Pos(a) | loreproof_kernel::RLit::Neg(a) if a.pred == view.pred(&q.name).unwrap_or(usize::MAX))));
                            format!("{}{}", q.name, if constrained { " (constrained)" } else { "" })
                        })
                        .collect();
                    s += &format!(
                        "new predicate {p}({sig}): existing predicates of the same signature or a similar name: {}\n",
                        if alike.is_empty() { "none".into() } else { alike.join(", ") }
                    );
                    preds_j.push(json!({"predicate": p, "signature": sig, "alike": alike}));
                }
                Stmt::Constraint(name, _, body) => {
                    let mentioned: BTreeSet<String> =
                        body.iter().filter_map(|l| if let Lit::Pos(a) | Lit::Neg(a) = l { Some(a.pred.clone()) } else { None }).collect();
                    let (touched, more) = touched(&view, &mentioned)?;
                    s += &format!(
                        "new constraint {name}: mentions {}; {touched} current facts of those predicates in trunk{}\n",
                        mentioned.iter().cloned().collect::<Vec<_>>().join(", "),
                        if more { ", and more that hold in some completions of the unknowns only" } else { "" }
                    );
                    cons_j.push(
                        json!({"constraint": name, "mentions": mentioned, "facts_touched": touched, "more_in_some_completions": more}),
                    );
                }
                Stmt::Closed(pat) => {
                    // The facts it would freeze, in the canon as it would be with this contribution.
                    let mut cand: Canon = world.canon.clone();
                    let _ = cand.apply(world.canon.head() + 1, &meta.author, &c);
                    let w2 = World { canon: cand, derived: world.derived.clone() };
                    let cv = match open_view(&w2, cont, false) {
                        Ok((_, v, _)) => v,
                        Err(_) => view.clone(),
                    };
                    let frozen: Vec<String> = cv
                        .facts()
                        .iter()
                        .filter(|f| cv.preds()[f.pred].name == pat.pred)
                        .map(|f| cv.atom(f))
                        .filter(|f| {
                            let args = f.split_once('(').map_or("", |x| x.1).trim_end_matches(')').split(',');
                            args.zip(&pat.args).all(|(x, t)| matches!(t, Term::Any) || t.text() == x || x.starts_with('?'))
                        })
                        .collect();
                    s += &format!("closure {} in {cont} would freeze {} fact(s) as the complete list:\n", src.text, frozen.len());
                    for f in frozen.iter().take(30) {
                        s += &format!("  {f}\n");
                    }
                    clos_j.push(json!({"closure": src.text, "continuity": cont, "frozen": frozen}));
                }
                _ => {}
            }
        }
    }
    for q in &out.quarantined {
        s += &format!("would quarantine entry {} ({}): {}\n", q.entry, q.continuity, q.reason);
        for l in out.leaving.iter().filter(|l| l.entry == q.entry) {
            s += &format!("  would leave: {}    [in {}]\n", l.statement, l.continuity);
        }
    }
    for st in &out.stale {
        s += &format!("would make entry {} stale ({}): {}\n", st.entry, st.continuity, st.reason);
    }
    for nw in &out.narrowing {
        s += &format!("narrows {} {} in {}: {:?} -> {:?}\n", nw.marking(), nw.unknown, nw.continuity, nw.before, nw.after);
    }
    let mut shared = HashSet::new();
    for v in &out.violations {
        s += &report::render(v, &mut shared);
    }
    for p in out.problems.iter().map(|p| &p.message).chain(&out.notes) {
        s += &format!("note: {p}\n");
    }
    s += "a steward's approval is an attested judgement and is recorded as such\n";
    let j = json!({"id": id, "meta": meta, "summary": c.summary, "messages": msgs_j, "outcome": out, "new_predicates": preds_j, "new_constraints": cons_j, "closures": clos_j});
    Ok((s, j))
}

/// How many current facts of some predicates there are, never counted under the stored witness (spec 13.1): the facts
/// of a base predicate as written (unknowns unsubstituted), and the rows of a derived predicate that hold in every
/// completion of the unknowns; and whether a derived predicate has rows that hold in some completions only.
fn touched(view: &loreproof_kernel::View, preds: &BTreeSet<String>) -> Result<(usize, bool), String> {
    let mut n = 0;
    let derived: Vec<&str> = preds.iter().map(String::as_str).filter(|p| view.pred(p).is_some_and(|k| view.preds()[k].derived)).collect();
    for p in preds.iter().filter(|p| !derived.contains(&p.as_str())) {
        n += view.pred(p).map_or(0, |k| view.facts().iter().filter(|f| f.pred == k).count());
    }
    if derived.is_empty() {
        return Ok((n, false));
    }
    let b = crate::bounds::Bounds::build(view, &|_| false, &|_| false, &derived, &|_| true)?;
    let r = b.read(&derived)?;
    let mut more = false;
    for p in derived {
        let (c, u) = r.rows(p);
        n += c.len();
        more |= u.len() > c.len();
    }
    Ok((n, more))
}

/// The witness a repair plan is computed under: one found from nothing for the view, never the stored one (spec 13.1:
/// no repair plan is computed from the model under the stored witness).
fn from_nothing(view: &loreproof_kernel::View) -> std::collections::BTreeMap<String, String> {
    crate::search::from_nothing(view, &Default::default(), &crate::just::is_world, crate::just::settings::search_budget())
        .map(|f| f.witness)
        .ok()
        .filter(|w| !w.is_empty() || crate::open::unknowns(view).next().is_none())
        .or_else(|| crate::search::canonical(view, false))
        .unwrap_or_default()
}

/// `repair-plan N`.
pub fn repair_plan(world: &World, n: u32) -> Result<(String, Value), String> {
    if n == 0 || n > world.canon.head() {
        return Err(format!("entry {n} does not exist"));
    }
    let status = world.canon.status(n);
    let mut s = format!("repair plan for entry {n} {} ({})\n", quoted(&world.canon.entry(n).contrib.title), status.word());
    let mut items = vec![];
    let mut shared = HashSet::new();
    match status {
        Status::Active | Status::Superseded | Status::Retired => {
            s += "nothing to repair\n";
            return Ok((s, json!({"entry": n, "status": status, "items": items})));
        }
        Status::Stale => {
            for e in world.derived.expectations.iter().filter(|e| e.entry == n && !e.holds) {
                let (built, view, _) = open_view(world, &e.continuity, true)?;
                let w = from_nothing(&view);
                let (model, vs) = check_view(world, &built, &view, &w)?;
                let cert = Certifier::new(&view);
                let name = format!("expect_{n}_{}", e.index);
                match vs.iter().find(|v| v.constraint == name) {
                    Some(v) => {
                        let mut d = report::diagnose(&world.canon, &e.continuity, &built, &model, &cert, v, n);
                        let exp = world.canon.expects.iter().find(|x| x.owner == n && x.index == e.index);
                        if let Some(x) = exp.filter(|x| !x.item.neg) {
                            d.hints.extend(crate::query::why_not_lines(&world.canon, &built, &view, &x.item.atom.text()));
                        }
                        s += &report::render(&d, &mut shared);
                        items.push(serde_json::to_value(&d).unwrap_or_default());
                    }
                    None => {
                        s += &format!("  expectation {n}.{} {}: {}\n", e.index, e.expectation, e.note);
                        items.push(json!({"expectation": e.expectation, "note": e.note}));
                    }
                }
            }
            for r in world.derived.claims.iter().filter(|r| r.entry == n && r.declared_in == r.continuity && !r.standing_holds) {
                s += &format!("  claim set {} is declared {} but its statuses are:\n", r.claim_set, r.standing.word());
                for f in &r.facts {
                    s += &format!("    {}  {}  [{}]\n", f.fact, f.word(), f.note);
                }
                items.push(serde_json::to_value(r).unwrap_or_default());
            }
            for r in world.derived.reasons_of(n).iter().filter(|r| r.contains("stored proof")) {
                s += &format!("  {r}\n");
                items.push(json!({"proof": r}));
            }
        }
        Status::Quarantined => {
            let mut canon: Canon = world.canon.clone();
            canon.entries[n as usize - 1].status = Status::Active;
            let w2 = World { canon, derived: world.derived.clone() };
            // A fact it carried into a merged continuity that its strand no longer holds (spec 4.4).
            for (i, why) in w2.canon.broken_carries().into_iter().filter(|(i, _)| w2.canon.stmts[*i].owner == n) {
                s += &format!("  in {}, line {}: {why}\n", w2.canon.stmts[i].cont, w2.canon.stmts[i].src.line);
                items.push(json!({"continuity": w2.canon.stmts[i].cont, "carried": why}));
            }
            let conts: BTreeSet<String> = w2.canon.stmts.iter().filter(|x| x.owner == n).map(|x| x.cont.clone()).collect();
            for cont in conts {
                for c2 in w2.canon.descendants(&cont) {
                    match open_view(&w2, &c2, true) {
                        Ok((built, view, _)) => {
                            let w = from_nothing(&view);
                            let (model, vs) = check_view(&w2, &built, &view, &w)?;
                            let cert = Certifier::new(&view);
                            for v in vs
                                .iter()
                                .filter(|v| !v.constraint.starts_with("expect_") || v.constraint.starts_with(&format!("expect_{n}_")))
                            {
                                let d = report::diagnose(&w2.canon, &c2, &built, &model, &cert, v, n);
                                if (d.yours.is_empty() && !d.withheld) && d.expectation.is_none() {
                                    continue;
                                }
                                s += &report::render(&d, &mut shared);
                                items.push(serde_json::to_value(&d).unwrap_or_default());
                            }
                        }
                        Err(e) => {
                            s += &format!("  in {c2}, restoring it does not even load: {e}\n");
                            items.push(json!({"continuity": c2, "error": e}));
                        }
                    }
                }
            }
        }
    }
    s += "mechanical repair (a new witness, or a new proof for an expectation that still holds) is done automatically on every accepted contribution;\n";
    s += &format!("anything that changes asserted content needs a new contribution with @supersedes {n}, which goes through the gate like any other\n");
    Ok((s, json!({"entry": n, "status": status, "items": items})))
}
