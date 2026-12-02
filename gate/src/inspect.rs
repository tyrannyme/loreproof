//! Read commands about the vocabulary and the shape of canon (system spec 14): `vocab`, `unknowns`, `diff` and
//! `coverage`. None of them evaluates anything under a witness; `unknowns` never shows a witness value.
use crate::authority;
use crate::canon::Canon;
use crate::pipeline::World;
use crate::query::open_plain;
use crate::report;
use crate::store::Store;
use crate::text::{quoted, Text};
use loreproof_kernel::syntax::{Atom, Lit, Op, Stmt, Term};
use loreproof_kernel::{Dom, Ty, T};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

/// The rules in force, at the level of statements: sorts, predicates with their column types and markings, rules and
/// constraints (the built-in `before` and the prelude included).
struct Rules {
    sorts: Vec<String>,
    preds: BTreeMap<String, (Vec<String>, bool)>,
    rules: Vec<(Atom, Vec<Lit>)>,
    constraints: Vec<(String, Vec<Lit>)>,
    closures: Vec<Atom>,
}

fn rules_of(canon: &Canon) -> Rules {
    let mut r = Rules { sorts: vec![], preds: BTreeMap::new(), rules: vec![], constraints: vec![], closures: vec![] };
    r.preds.insert("before".into(), (vec!["time".into(), "time".into(), "int".into()], false));
    for l in crate::canon::prelude() {
        match &l.stmt {
            Stmt::Sort(s) => r.sorts.push(s.clone()),
            Stmt::Pred(p, cols, g) => _ = r.preds.insert(p.clone(), (cols.clone(), *g)),
            Stmt::Constraint(n, _, b) => r.constraints.push((n.clone(), b.clone())),
            _ => {}
        }
    }
    let v = |n: &str| Term::Var(n.into());
    let before = Atom { pred: "before".into(), args: vec![v("A"), v("B"), v("G")] };
    r.constraints
        .push(("before_violated".into(), vec![Lit::Pos(before), Lit::Guard(vec![(1, v("A")), (1, v("G"))], Op::Gt, vec![(1, v("B"))])]));
    for i in canon.stmts_in("trunk") {
        match &canon.stmts[i].src.stmt {
            Stmt::Sort(s) => r.sorts.push(s.clone()),
            Stmt::Pred(p, cols, g) => _ = r.preds.insert(p.clone(), (cols.clone(), *g)),
            Stmt::Rule(h, b) => r.rules.push((h.clone(), b.clone())),
            Stmt::Constraint(n, _, b) => r.constraints.push((n.clone(), b.clone())),
            Stmt::Closed(a) => r.closures.push(a.clone()),
            _ => {}
        }
    }
    r
}

impl Rules {
    fn derived(&self, p: &str) -> bool {
        self.rules.iter().any(|r| r.0.pred == p)
    }
    fn stmts(&self) -> Vec<Stmt> {
        self.rules
            .iter()
            .map(|(h, b)| Stmt::Rule(h.clone(), b.clone()))
            .chain(self.constraints.iter().map(|(n, b)| Stmt::Constraint(n.clone(), vec![], b.clone())))
            .collect()
    }
}

/// The trailing `%` comment on a statement's line in its contribution file, if any.
fn comment(store: &Store, entry: u32, line: usize) -> Option<String> {
    let bytes = std::fs::read(store.dir.join("log").join(format!("{entry:06}")).join("contribution.lore")).ok()?;
    let text = String::from_utf8(bytes).ok()?;
    let l = text.lines().nth(line.checked_sub(1)?)?;
    let c = l.split_once('%')?.1.trim();
    (!c.is_empty() && !c.starts_with('!')).then(|| c.to_string())
}

fn mentions(lits: &[Lit], name: &str) -> bool {
    lits.iter().any(|l| match l {
        Lit::Pos(a) | Lit::Neg(a) => a.pred == name || a.args.iter().any(|t| matches!(t, Term::Ent(e) if e == name)),
        Lit::Guard(x, _, y) => x.iter().chain(y).any(|t| matches!(&t.1, Term::Ent(e) if e == name)),
    })
}

/// `vocab [NAME]`.
pub fn vocab(world: &World, store: &Store, name: Option<&str>) -> Result<(String, Value), String> {
    let canon = &world.canon;
    let r = rules_of(canon);
    let (built, view) = open_plain(world, "trunk", &[])?;
    if let Some(name) = name {
        return Ok(mentions_of(world, &r, name));
    }
    let free = authority::free_exemptions(r.stmts().iter());
    let mut s = String::new();
    let mut sorts = vec![];
    s += "sorts (entities in trunk):\n";
    for so in &r.sorts {
        let n = view.sorts().iter().position(|x| x == so).map_or(0, |k| view.entities().iter().filter(|e| e.1 == k).count());
        s += &format!("  {so} ({n})\n");
        sorts.push(json!({"sort": so, "entities": n}));
    }
    s += "predicates (base: facts in trunk; derived: rules):\n";
    let mut preds = vec![];
    for (p, (cols, guarded)) in &r.preds {
        let derived = r.derived(p);
        let mut marks: Vec<String> = vec![];
        if derived {
            marks.push(format!("derived, {} rule(s)", r.rules.iter().filter(|x| x.0.pred == *p).count()));
        } else {
            let n = view.pred(p).map_or(0, |k| view.facts().iter().filter(|f| f.pred == k).count());
            marks.push(format!("base, {n} fact(s)"));
        }
        if *guarded {
            marks.push("guarded".into());
        }
        let closed: Vec<String> = r.closures.iter().filter(|c| c.pred == *p).map(|c| format!("closed {c}", c = c.text())).collect();
        marks.extend(closed.iter().cloned());
        if let Some(cs) = free.get(p) {
            marks.push(format!("free exemption: only switches off {}", cs.join(", ")));
        }
        let decl = canon.stmts_in("trunk").into_iter().find(|&i| matches!(&canon.stmts[i].src.stmt, Stmt::Pred(q, ..) if q == p));
        let note = decl.and_then(|i| Some((comment(store, canon.stmts[i].owner, canon.stmts[i].src.line)?, canon.stmts[i].owner)));
        s += &format!(
            "  {p}({})    {}{}\n",
            cols.join(", "),
            marks.join("; "),
            note.as_ref().map(|(n, e)| format!("    % {} (entry {e})", quoted(n))).unwrap_or_default()
        );
        preds.push(json!({"predicate": p, "columns": cols, "derived": derived, "guarded": guarded, "closures": closed, "free_exemption": free.get(p), "comment": note.as_ref().map(|n| &n.0), "comment_from": note.as_ref().map(|n| n.1)}));
    }
    // Entities known by several names (`same`, kernel spec 2.6), with the statements that join them.
    let mut aka = vec![];
    if !built.aka.is_empty() {
        s += "entities known by several names in trunk (same):\n";
        for (r, others) in &built.aka {
            let by: Vec<String> = view
                .statements()
                .iter()
                .filter_map(|l| match &l.stmt {
                    Stmt::Same(a, b) if built.rep(a) == r => {
                        Some(format!("same {a} = {b} [{}]", report::place(canon, &built, &l.at.file, l.at.line, 0)))
                    }
                    _ => None,
                })
                .collect();
            s += &format!("  {r}, also known as {}    ({})\n", others.join(", "), by.join("; "));
            aka.push(json!({"entity": r, "also_known_as": others, "by": by}));
        }
    }
    s += "predicates are open: a fact that is not stated is unknown, not false. Constraint messages: loreproof vocab WORLD CONSTRAINT\n";
    Ok((s, json!({"sorts": sorts, "predicates": preds, "aliases": aka})))
}

/// `vocab NAME`: what NAME is (a predicate's columns and markings, a sort), and the rules and constraints that mention
/// it, each with its message; not the whole vocabulary.
fn mentions_of(world: &World, r: &Rules, name: &str) -> (String, Value) {
    let canon = &world.canon;
    let mut s = String::new();
    let mut what = Value::Null;
    if let Some((cols, guarded)) = r.preds.get(name) {
        let kind = if r.derived(name) { "derived" } else { "base" };
        let closed: Vec<String> = r.closures.iter().filter(|c| c.pred == name).map(|c| format!("closed {}", c.text())).collect();
        let free = authority::free_exemptions(r.stmts().iter());
        let exempt = free.get(name).map(|cs| format!("; free exemption: only switches off {}", cs.join(", "))).unwrap_or_default();
        s += &format!(
            "{name}({}): {kind}{}{}{exempt}\n",
            cols.join(", "),
            if *guarded { ", guarded" } else { "" },
            closed.iter().map(|c| format!("; {c}")).collect::<String>()
        );
        what = json!({"predicate": name, "columns": cols, "derived": r.derived(name), "guarded": guarded, "closures": closed, "free_exemption": free.get(name)});
    } else if r.sorts.iter().any(|x| x == name) {
        s += &format!("{name}: a sort\n");
        what = json!({"sort": name});
    }
    s += &format!("rules and constraints that mention {name}:\n");
    let mut about = vec![];
    for i in canon.stmts_in("trunk") {
        let st = &canon.stmts[i];
        let hit = match &st.src.stmt {
            Stmt::Rule(h, b) => h.pred == name || mentions(b, name),
            Stmt::Constraint(n, _, b) | Stmt::Unreachable(n, _, b) => n == name || mentions(b, name),
            _ => false,
        };
        if hit {
            let at = format!("entry {} line {}", st.owner, st.src.line);
            let msg = match &st.src.stmt {
                Stmt::Constraint(..) => st.src.msg.clone(),
                _ => None,
            };
            s += &format!(
                "  {}    [{at}]{}\n",
                st.src.text,
                msg.as_ref().map(|m| format!("\n      message ({at}): {}", quoted(m))).unwrap_or_default()
            );
            about.push(json!({"statement": st.src.text, "at": at, "message": msg}));
        }
    }
    if about.is_empty() {
        s += "  none\n";
    }
    (s, json!({"name": name, "is": what, "mentions": about}))
}

/// `blind N` (spec 11.2): what a blind reviewer of entry N's artifacts needs and nothing more: each artifact's path and
/// stance, the entity names and sorts the entry declares, and the vocabulary (sorts, and predicates with their column
/// types). No fact, expectation, claim line or proposal of the entry is shown.
pub fn blind(world: &World, store: &Store, n: u32) -> Result<(String, Value), String> {
    let canon = &world.canon;
    if n == 0 || n > canon.head() {
        return Err(format!("entry {n} does not exist"));
    }
    let (_, verdict) = store.read_entry(n)?;
    let e = canon.entry(n);
    let mut s = format!(
        "blind review of entry {n} {}: what a reviewer needs before reading its artifacts, and nothing of its content\n",
        quoted(&e.contrib.title)
    );
    s += "artifacts:\n";
    // The paths are the contribution's own, whatever its verdict records.
    let has = |x: &str| e.contrib.sections.iter().any(|s| matches!(s, crate::contrib::Section::Artifact { path, .. } if path == x));
    let recorded: Vec<_> = verdict.artifacts.iter().filter(|a| has(&a.path)).collect();
    let arts: Vec<Value> = recorded.iter().map(|a| json!({"path": a.path, "stance": a.stance})).collect();
    for a in &recorded {
        s += &format!("  {}    [{}]\n", a.path, a.stance);
    }
    if arts.is_empty() {
        s += "  none\n";
    }
    s += "entities it declares:\n";
    let mut ents = vec![];
    for sec in &e.contrib.sections {
        if let crate::contrib::Section::In { cont, stmts, .. } = sec {
            for src in stmts {
                if let Stmt::Entity(x, sort) = &src.stmt {
                    s += &format!("  {x} : {sort}    [in {cont}]\n");
                    ents.push(json!({"entity": x, "sort": sort, "continuity": cont}));
                }
            }
        }
    }
    if ents.is_empty() {
        s += "  none\n";
    }
    let r = rules_of(canon);
    s += "vocabulary:\n";
    let mut preds = vec![];
    for so in &r.sorts {
        s += &format!("  sort {so}\n");
    }
    for (p, (cols, _)) in &r.preds {
        let derived = r.derived(p);
        s += &format!("  {p}({}){}\n", cols.join(", "), if derived { "    (derived: not stated as a fact)" } else { "" });
        preds.push(json!({"predicate": p, "columns": cols, "derived": derived}));
    }
    s += "write the facts the artifact asserts as ground facts over this vocabulary, one per line, without reading the entry's own sections; then: loreproof attest WORLD N --artifact PATH --claims FILE --as reviewer:NAME\n";
    Ok((s, json!({"entry": n, "artifacts": arts, "entities": ents, "sorts": r.sorts, "predicates": preds})))
}

/// `unknowns [--in C]`: every unknown and choice with its domain, marking, and the facts that mention it; never a
/// witness value.
pub fn unknowns(world: &World, cont: &str) -> Result<(String, Value), String> {
    let (built, view) = open_plain(world, cont, &[])?;
    let canon = &world.canon;
    let mut s = format!("unknowns in {cont} (a value exists and is not known; the stored witness is never shown):\n");
    let mut chosen = format!("choices in {cont} (every constraint and expectation must hold for every value):\n");
    let (mut out, mut choices) = (vec![], vec![]);
    let mut order: Vec<usize> = (0..view.syms().len()).collect();
    order.sort_by(|a, b| view.syms()[*a].name.cmp(&view.syms()[*b].name));
    for k in order {
        let u = &view.syms()[k];
        let ty = match u.ty {
            Ty::Sort(x) => view.sorts()[x].clone(),
            Ty::Int => "int".into(),
            Ty::Time => "time".into(),
        };
        let dom = match &u.dom {
            Dom::Range(lo, hi) => format!("[{lo}, {hi}]"),
            Dom::Set(es) => format!("{{{}}}", es.iter().map(|&e| view.entities()[e as usize].0.clone()).collect::<Vec<_>>().join(", ")),
        };
        let decl = canon.stmts_in(cont).into_iter().find(|&i| matches!(&canon.stmts[i].src.stmt, Stmt::Symbol(n, ..) if *n == u.name));
        let at = decl.map(|i| format!("entry {} line {}", canon.stmts[i].owner, canon.stmts[i].src.line)).unwrap_or_default();
        let facts: Vec<String> = view.facts().iter().filter(|f| f.args.iter().any(|t| on(t, k))).map(|f| view.atom(f)).collect();
        let feasible = world.derived.feasible.get(cont).and_then(|m| m.get(&u.name)).cloned();
        let m = crate::open::Marking::of(u);
        let text = if m.is_choice() { &mut chosen } else { &mut s };
        let mark = if m.is_choice() { "" } else { m.word() };
        *text += &format!("  {} : {ty} in {dom}{}{mark}    [{at}]\n", u.name, if mark.is_empty() { "" } else { " " });
        // The range the domains and `before` facts of the view entail, beside the declared one: computed from the
        // declarations and facts, never from the witness.
        let entailed = match u.dom {
            Dom::Range(lo, hi) if !m.is_choice() => crate::search::range(&view, k).filter(|r| *r != (lo, hi)),
            _ => None,
        };
        if let Some((lo, hi)) = entailed {
            *text += &format!("    by the domains and before facts: in [{lo}, {hi}]\n");
        }
        let open = world.derived.undecided.get(cont).and_then(|m| m.get(&u.name)).cloned().unwrap_or_default();
        if let Some(f) = &feasible {
            let shown: Vec<&String> = f.iter().filter(|c| !open.contains(c)).collect();
            *text += &format!(
                "    candidates still feasible: {}\n",
                if shown.is_empty() { "none shown".into() } else { shown.iter().map(|c| c.as_str()).collect::<Vec<_>>().join(", ") }
            );
            if !open.is_empty() {
                *text += &format!("    not decided (counted as feasible): {}\n", open.join(", "));
            }
        }
        for f in &facts {
            let (st, _) = report::stated(canon, &built, f, 0);
            *text += &format!("    {f}    [{}]\n", st.join("; "));
        }
        let mut j = json!({"type": ty, "domain": dom, "declared": at, "feasible": feasible, "facts": facts});
        if let Some((lo, hi)) = entailed {
            j["entailed_range"] = json!([lo, hi]);
        }
        if !open.is_empty() {
            j["not_decided"] = json!(open);
        }
        if m.is_choice() {
            j["choice"] = json!(u.name);
            choices.push(j);
        } else {
            j["unknown"] = json!(u.name);
            j["sealed"] = json!(m == crate::open::Marking::Sealed);
            if !mark.is_empty() {
                j["marking"] = json!(mark);
            }
            out.push(j);
        }
    }
    if out.is_empty() {
        s += "  none\n";
    }
    let mut j = json!({"continuity": cont, "unknowns": out});
    if !choices.is_empty() {
        s += &chosen;
        j["choices"] = json!(choices);
    }
    // The combinations that cannot occur (spec 5.5): every constraint must hold only for the others.
    let unreachable: Vec<String> = canon
        .stmts_in(cont)
        .into_iter()
        .filter(|&i| matches!(canon.stmts[i].src.stmt, Stmt::Unreachable(..)))
        .map(|i| format!("{}    [entry {} line {}]", canon.stmts[i].src.text, canon.stmts[i].owner, canon.stmts[i].src.line))
        .collect();
    if !unreachable.is_empty() {
        s += "choice combinations ruled out as unreachable (constraints and expectations need not hold for them):\n";
        for u in &unreachable {
            s += &format!("  {u}\n");
        }
        j["unreachable"] = json!(unreachable);
    }
    Ok((s, j))
}

/// `proposals`: every open proposal with its computed status (spec 9), and the diagnostics of a conflicting one.
pub fn proposals(world: &World) -> (String, Value) {
    let canon = &world.canon;
    let mut s = String::new();
    let mut out = vec![];
    let mut shared = std::collections::HashSet::new();
    for (entry, idx) in canon.open_proposals() {
        let e = canon.entry(entry);
        let st = world.derived.proposals.iter().find(|p| p.entry == entry).cloned().unwrap_or_default();
        s += &format!(
            "entry {entry} {} by {}: {}\n",
            quoted(&e.contrib.title),
            e.author,
            if st.status.is_empty() { "not evaluated" } else { &st.status }
        );
        let mut stmts = vec![];
        for i in idx {
            let p = &canon.proposals[i];
            let (name, date, _) = canon.decided(p.owner, &p.src, None);
            let when = if date.is_empty() { String::new() } else { format!(" on {date}") };
            let what = if p.retract { "retract " } else { "" };
            s += &format!("  {what}{}  in {}    [line {}, attributed to {name}{when}]\n", p.src.text, p.cont, p.src.line);
            stmts.push(json!({"statement": p.src.text, "continuity": p.cont, "line": p.src.line, "attributed_to": name, "date": date, "retract": p.retract}));
        }
        let mut diags = vec![];
        if st.status == "conflicts" || st.status == "not decided" {
            let (_, ds) = crate::statuses::proposal_status(canon, &world.derived.feasible, entry);
            for d in &ds {
                s += &report::render(d, &mut shared);
            }
            for c in st.conflicts.iter().filter(|_| ds.is_empty()) {
                s += &format!("  would cause: {c}\n");
            }
            diags = ds.iter().map(|d| serde_json::to_value(d).unwrap_or_default()).collect();
        }
        out.push(json!({"entry": entry, "title": e.contrib.title, "author": e.author, "status": st.status, "conflicts": st.conflicts, "statements": stmts, "violations": diags}));
    }
    if out.is_empty() {
        s += "no open proposals\n";
    }
    s += "proposals are not canon: no rule, constraint or expectation reads them; adopt one with @adopts N (at least a steward), withdraw it with @supersedes N\n";
    (s, json!({"proposals": out}))
}

/// `diff C`: what continuity `C` excludes from and adds to its parent; for a merged continuity, also what it carries
/// from each continuity it merges (spec 4.4).
pub fn diff(world: &World, cont: &str) -> Result<(String, Value), String> {
    let canon = &world.canon;
    let c = canon.cont(cont).ok_or(format!("continuity {cont} does not exist"))?;
    let Some(parent) = c.parent.clone() else { return Err(format!("{cont} is the trunk: it has no parent to differ from")) };
    let live = |o: u32| canon.status(o).in_view();
    let merging = if c.merges.is_empty() { String::new() } else { format!(", merging {}", c.merges.join(", ")) };
    let mut s = format!("{cont}, from {parent}{merging} (created by entry {})\n", c.owner);
    let excl: Vec<(String, String)> = canon
        .excludes
        .iter()
        .filter(|e| e.cont == cont && live(e.owner))
        .map(|e| (e.src.text.clone(), format!("entry {} line {}", e.owner, e.src.line)))
        .collect();
    let adds: Vec<(String, String)> = canon
        .stmts
        .iter()
        .filter(|x| x.cont == cont && x.retracted.is_none() && live(x.owner) && x.carried.is_none())
        .map(|x| (x.src.text.clone(), format!("entry {} line {}", x.owner, x.src.line)))
        .collect();
    let carries: Vec<(String, Vec<(String, String)>)> = c
        .merges
        .iter()
        .map(|e| {
            let xs = canon
                .stmts
                .iter()
                .filter(|x| x.cont == cont && x.retracted.is_none() && live(x.owner) && x.carried.as_ref() == Some(e))
                .map(|x| (x.src.text.clone(), format!("entry {} line {}", x.owner, x.src.line)))
                .collect();
            (e.clone(), xs)
        })
        .collect();
    let sets: Vec<(String, String)> = canon
        .claimsets
        .iter()
        .filter(|x| x.cont == cont && live(x.owner))
        .map(|x| (x.name.clone(), format!("entry {}, declared {}", x.owner, x.standing.word())))
        .collect();
    let exps: Vec<(String, String)> = canon
        .expects
        .iter()
        .filter(|x| x.cont == cont && live(x.owner))
        .map(|x| (x.item.text.clone(), format!("expectation {}.{}", x.owner, x.index)))
        .collect();
    let mut sections = vec![(format!("excludes from {parent}"), &excl), ("adds".to_string(), &adds)];
    sections.extend(carries.iter().map(|(e, xs)| (format!("carries from {e}"), xs)));
    sections.push(("claim sets declared here".to_string(), &sets));
    sections.push(("expectations about it".to_string(), &exps));
    for (title, xs) in sections {
        s += &format!("{title} ({}):\n", xs.len());
        for (t, at) in xs.iter() {
            s += &format!("  {t}    [{at}]\n");
        }
    }
    s += &format!("everything else in {parent}'s view, and in its ancestors', is inherited\n");
    if !c.merges.is_empty() {
        s += "nothing else in the continuities it merges is: what is not carried stays in its strand\n";
    }
    let j = |xs: &Vec<(String, String)>| xs.iter().map(|(t, a)| json!({"statement": t, "at": a})).collect::<Vec<_>>();
    let mut out = json!({"continuity": cont, "parent": parent, "created_by": c.owner, "excludes": j(&excl), "adds": j(&adds), "claim_sets": j(&sets), "expectations": j(&exps)});
    if !c.merges.is_empty() {
        out["merges"] = json!(c.merges);
        out["carries"] = carries.iter().map(|(e, xs)| json!({"from": e, "facts": j(xs)})).collect();
    }
    Ok((s, out))
}

// ------------------------------------------------------------------------------------------------ coverage

/// (constraint, fires): `fires` when the constraint depends on the predicate positively, so a fact can make it fire;
/// otherwise a fact can only switch it off.
type Hit = (String, bool);

struct Reach {
    /// Base predicate -> constraints that reach it at all.
    reached: BTreeMap<String, BTreeSet<Hit>>,
    /// (base predicate, column) -> constraints that read the column (join it, compare it or match it to a constant).
    read: BTreeMap<(String, usize), BTreeSet<Hit>>,
}

/// With `strict`, only paths on which the predicate stays positive count: what a constraint can fire on and checks
/// against something else, as opposed to what it merely exempts.
fn reach(r: &Rules, strict: bool) -> Reach {
    let mut out = Reach { reached: BTreeMap::new(), read: BTreeMap::new() };
    for (c, body) in &r.constraints {
        let mut memo: BTreeSet<(String, Vec<bool>, bool)> = BTreeSet::new();
        let mut todo: Vec<(Vec<Lit>, BTreeSet<String>, bool)> = vec![(body.clone(), BTreeSet::new(), true)];
        while let Some((body, head_rel, pos)) = todo.pop() {
            let mut count: BTreeMap<&str, usize> = BTreeMap::new();
            for l in &body {
                let ts: Vec<&Term> = match l {
                    Lit::Pos(a) | Lit::Neg(a) => a.args.iter().collect(),
                    Lit::Guard(x, _, y) => x.iter().chain(y).map(|t| &t.1).collect(),
                };
                for t in ts {
                    if let Term::Var(v) = t {
                        *count.entry(v.as_str()).or_default() += 1;
                    }
                }
            }
            for l in &body {
                let (a, p) = match l {
                    Lit::Pos(a) => (a, pos),
                    Lit::Neg(_) if strict => continue,
                    Lit::Neg(a) => (a, !pos),
                    Lit::Guard(..) => continue,
                };
                let rel: Vec<bool> = a
                    .args
                    .iter()
                    .map(|t| match t {
                        Term::Var(v) => head_rel.contains(v) || count.get(v.as_str()).copied().unwrap_or(0) >= 2,
                        Term::Any => false,
                        _ => true,
                    })
                    .collect();
                if !memo.insert((a.pred.clone(), rel.clone(), p)) {
                    continue;
                }
                if r.derived(&a.pred) {
                    for (h, b) in r.rules.iter().filter(|x| x.0.pred == a.pred) {
                        let hr: BTreeSet<String> = h
                            .args
                            .iter()
                            .zip(&rel)
                            .filter_map(|(t, on)| if let (Term::Var(v), true) = (t, on) { Some(v.clone()) } else { None })
                            .collect();
                        todo.push((b.clone(), hr, p));
                    }
                } else {
                    out.reached.entry(a.pred.clone()).or_default().insert((c.clone(), p));
                    for (k, on) in rel.iter().enumerate() {
                        if *on {
                            out.read.entry((a.pred.clone(), k)).or_default().insert((c.clone(), p));
                        }
                    }
                }
            }
        }
    }
    out
}

/// Substitution for unfolding: variable -> term, followed to the end.
fn deref(t: &Term, s: &BTreeMap<String, Term>) -> Term {
    let mut t = t.clone();
    while let Term::Var(v) = &t {
        match s.get(v) {
            Some(x) => t = x.clone(),
            None => break,
        }
    }
    t
}

fn unify(a: &Term, b: &Term, s: &mut BTreeMap<String, Term>) -> bool {
    let (a, b) = (deref(a, s), deref(b, s));
    match (&a, &b) {
        _ if a == b => true,
        (Term::Var(v), x) | (x, Term::Var(v)) => {
            s.insert(v.clone(), x.clone());
            true
        }
        (Term::Any, _) | (_, Term::Any) => true,
        _ => false,
    }
}

/// A literal with its variables renamed apart by `tag`; each `_` becomes a variable of its own.
fn rename_lit(l: &Lit, tag: usize) -> Lit {
    let mut n = 0;
    let mut t = |x: &Term| match x {
        Term::Var(v) => Term::Var(format!("{v}#{tag}")),
        Term::Any => {
            n += 1;
            Term::Var(format!("_{n}#{tag}"))
        }
        o => o.clone(),
    };
    match l {
        Lit::Pos(a) => Lit::Pos(Atom { pred: a.pred.clone(), args: a.args.iter().map(&mut t).collect() }),
        Lit::Neg(a) => Lit::Neg(a.clone()),
        Lit::Guard(x, op, y) => {
            let x2 = x.iter().map(|(k, v)| (*k, t(v))).collect();
            let y2 = y.iter().map(|(k, v)| (*k, t(v))).collect();
            Lit::Guard(x2, *op, y2)
        }
    }
}

/// A constraint body with positive derived atoms replaced by rule bodies, a few levels deep: the conjunctions of
/// base atoms and guards under which it fires (negated atoms are dropped: assumed satisfiable).
fn unfold(r: &Rules, body: &[Lit]) -> Vec<(Vec<Lit>, BTreeMap<String, Term>)> {
    let start: Vec<Lit> = body.iter().map(|l| rename_lit(l, 0)).filter(|l| !matches!(l, Lit::Neg(_))).collect();
    let mut done = vec![];
    let mut todo = vec![(start, BTreeMap::new(), 0usize)];
    let mut tag = 1;
    while let Some((b, s, depth)) = todo.pop() {
        let at = b.iter().position(|l| matches!(l, Lit::Pos(a) if r.derived(&a.pred)));
        match at {
            Some(i) if depth < 4 && done.len() + todo.len() < 64 => {
                let Lit::Pos(a) = &b[i] else { continue };
                for (h, rb) in r.rules.iter().filter(|x| x.0.pred == a.pred) {
                    tag += 1;
                    let Lit::Pos(hh) = rename_lit(&Lit::Pos(h.clone()), tag) else { continue };
                    let mut s2 = s.clone();
                    if !hh.args.iter().zip(&a.args).all(|(x, y)| unify(x, y, &mut s2)) {
                        continue;
                    }
                    let mut nb: Vec<Lit> = b.iter().enumerate().filter(|(k, _)| *k != i).map(|(_, l)| l.clone()).collect();
                    nb.extend(rb.iter().map(|l| rename_lit(l, tag)).filter(|l| !matches!(l, Lit::Neg(_))));
                    todo.push((nb, s2, depth + 1));
                }
            }
            _ => done.push((b, s)),
        }
    }
    done
}

/// Columns of base predicates that some constraint keeps unique: it fires on two facts that differ only there.
fn unique_columns(r: &Rules) -> BTreeMap<(String, usize), BTreeSet<String>> {
    let mut out: BTreeMap<(String, usize), BTreeSet<String>> = BTreeMap::new();
    for (c, body) in &r.constraints {
        for (b, s) in unfold(r, body) {
            let guards: Vec<(Term, Op, Term)> = b
                .iter()
                .filter_map(|l| match l {
                    Lit::Guard(x, op, y) if x.len() == 1 && y.len() == 1 => Some((deref(&x[0].1, &s), *op, deref(&y[0].1, &s))),
                    _ => None,
                })
                .collect();
            let distinct = |x: &Term, y: &Term| {
                matches!((x, y), (Term::Ent(_) | Term::Int(_), Term::Ent(_) | Term::Int(_)) if x != y)
                    || guards
                        .iter()
                        .any(|(g1, op, g2)| matches!(op, Op::Ne | Op::Lt | Op::Gt) && ((g1 == x && g2 == y) || (g1 == y && g2 == x)))
            };
            let atoms: Vec<Atom> = b
                .iter()
                .filter_map(|l| {
                    if let Lit::Pos(a) = l {
                        Some(Atom { pred: a.pred.clone(), args: a.args.iter().map(|t| deref(t, &s)).collect() })
                    } else {
                        None
                    }
                })
                .filter(|a| !r.derived(&a.pred))
                .collect();
            for (i, a1) in atoms.iter().enumerate() {
                for a2 in &atoms[i + 1..] {
                    if a1.pred != a2.pred {
                        continue;
                    }
                    for k in 0..a1.args.len() {
                        let others_can_equal =
                            (0..a1.args.len()).filter(|&j| j != k).all(|j| a1.args[j] == a2.args[j] || !distinct(&a1.args[j], &a2.args[j]));
                        if others_can_equal && distinct(&a1.args[k], &a2.args[k]) {
                            out.entry((a1.pred.clone(), k)).or_default().insert(c.clone());
                        }
                    }
                }
            }
        }
    }
    out
}

/// `coverage`: where the rules leave canon unprotected; a list of questions, not a verdict.
pub fn coverage(world: &World) -> Result<(String, Value), String> {
    let r = rules_of(&world.canon);
    let rc = reach(&r, false);
    let related = reach(&r, true);
    let uniq = unique_columns(&r);
    let base: Vec<(&String, &Vec<String>)> = r.preds.iter().filter(|(p, _)| !r.derived(p)).map(|(p, (c, _))| (p, c)).collect();
    let hits = |h: &BTreeSet<Hit>| h.iter().map(|(c, f)| format!("{}{c}", if *f { "+" } else { "-" })).collect::<Vec<_>>().join(" ");
    let mut s =
        String::from("coverage of the rules (they apply to every continuity): a list of questions for whoever owns them, not a verdict.\n");
    s += "The kernel guarantees only that no stated constraint is violated: whatever no constraint reaches is accepted without question.\n\n";
    s += "constraints a fact of each base predicate reaches, by column (+c: the fact can make c fire; -c: it can only switch c off;\n";
    s += "a column is listed under c when c joins it, compares it or matches it against a constant):\n";
    let mut per = vec![];
    for (p, cols) in &base {
        let reached = rc.reached.get(*p).cloned().unwrap_or_default();
        s += &format!("  {p}({}){}\n", cols.join(", "), if reached.is_empty() { ": no constraint" } else { "" });
        let mut cj = vec![];
        for (k, ty) in cols.iter().enumerate() {
            let h = rc.read.get(&((*p).clone(), k)).cloned().unwrap_or_default();
            if !reached.is_empty() {
                s += &format!("    {} {ty}: {}\n", k + 1, if h.is_empty() { "read by no constraint".into() } else { hits(&h) });
            }
            cj.push(json!({"column": k + 1, "type": ty, "constraints": h.iter().map(|(c, f)| json!({"constraint": c, "fires": f})).collect::<Vec<_>>()}));
        }
        per.push(json!({"predicate": p, "reached_by": reached.iter().map(|(c, f)| json!({"constraint": c, "fires": f})).collect::<Vec<_>>(), "columns": cj}));
    }
    let unreached: Vec<&String> = base.iter().filter(|(p, _)| !rc.reached.contains_key(*p)).map(|x| x.0).collect();
    s += &format!(
        "\npredicates no constraint reaches at all ({}): {}\n",
        unreached.len(),
        unreached.iter().map(|x| x.as_str()).collect::<Vec<_>>().join(", ")
    );
    let free = authority::free_exemptions(r.stmts().iter());
    s += &format!("free exemptions: a fact can only switch constraints off, and nothing checks it ({}):\n", free.len());
    for (p, cs) in &free {
        s += &format!("  {p}: switches off {}\n", cs.join(", "));
    }
    let readers = crate::reach::readers(&world.canon);
    s += &format!(
        "predicates read by an unreachable statement: a fact of one may make choice combinations unreachable, under which nothing is checked ({}):\n",
        readers.len()
    );
    for (p, us) in &readers {
        s += &format!("  {p}: read by {}\n", us.join(", "));
    }
    // A time column and an entity column of the same predicate that no constraint reads together.
    let mut unrelated = vec![];
    s += "time and entity columns of a fact that no constraint able to fire on that fact reads together:\n";
    s += "does any rule tie that time to what else is known about that entity?\n";
    for (p, cols) in &base {
        for (t, tt) in cols.iter().enumerate().filter(|(_, ty)| *ty == "time") {
            for (e, et) in cols.iter().enumerate().filter(|(_, ty)| *ty != "time" && *ty != "int") {
                let at = related.read.get(&((*p).clone(), t)).cloned().unwrap_or_default();
                let ae = related.read.get(&((*p).clone(), e)).cloned().unwrap_or_default();
                let both: Vec<&Hit> = at.intersection(&ae).collect();
                if both.is_empty() {
                    s += &format!("  {p}: column {} ({et}) and column {} ({tt})\n", e + 1, t + 1);
                    unrelated.push(json!({"predicate": p, "entity_column": e + 1, "time_column": t + 1}));
                }
            }
        }
    }
    if unrelated.is_empty() {
        s += "  none\n";
    }
    let mut nonunique = vec![];
    s += "no constraint forbids two facts that differ only in this column (a missing uniqueness rule is the commonest gap):\n";
    for (p, cols) in base.iter().filter(|(_, c)| c.len() >= 2) {
        let open: Vec<String> =
            (0..cols.len()).filter(|k| !uniq.contains_key(&((*p).clone(), *k))).map(|k| format!("{} ({})", k + 1, cols[k])).collect();
        let kept: Vec<String> = (0..cols.len())
            .filter_map(|k| {
                uniq.get(&((*p).clone(), k)).map(|cs| format!("{} by {}", k + 1, cs.iter().cloned().collect::<Vec<_>>().join(", ")))
            })
            .collect();
        if !open.is_empty() {
            s += &format!(
                "  {p}: column {}{}\n",
                open.join(", "),
                if kept.is_empty() { String::new() } else { format!("  (kept unique: column {})", kept.join("; ")) }
            );
            nonunique.push(json!({"predicate": p, "columns": open, "kept_unique": kept}));
        }
    }
    // Unknowns no constraint mentions: in no `before` fact, no constraint body, and only in columns no constraint reads.
    let mut loose = vec![];
    let mut seen = BTreeSet::new();
    for cont in world.canon.cont_names() {
        let Ok((_, view)) = open_plain(world, &cont, &[]) else { continue };
        for (k, u) in view.syms().iter().enumerate() {
            if !seen.insert(u.name.clone()) {
                continue;
            }
            let facts: Vec<_> = view.facts().iter().filter(|f| f.args.iter().any(|t| on(t, k))).collect();
            let in_rule = view.rules().iter().any(|ru| ru.body.iter().any(|l| lit_has_unknown(l, k)));
            let read = facts.iter().any(|f| {
                let name = &view.preds()[f.pred].name;
                name == "before" || f.args.iter().enumerate().any(|(c, t)| on(t, k) && rc.read.contains_key(&(name.clone(), c)))
            });
            if !in_rule && !read {
                let fs: Vec<String> = facts.iter().map(|f| view.atom(f)).collect();
                loose.push(json!({"unknown": u.name, "facts": fs}));
            }
        }
    }
    s += &format!("unknowns no constraint mentions ({}):\n", loose.len());
    for l in &loose {
        s += &format!(
            "  {}: {}\n",
            l["unknown"].as_str().unwrap_or(""),
            l["facts"].as_array().map(|x| x.iter().filter_map(|y| y.as_str()).collect::<Vec<_>>().join(", ")).unwrap_or_default()
        );
    }
    s += "coverage cannot see an entity that duplicates another under a new name, nor a rule that is present but too weak; it shows where the rules are silent, not that they are adequate.\n";
    let j = json!({
        "predicates": per,
        "unreached": unreached,
        "free_exemptions": free,
        "read_by_unreachable": readers,
        "time_entity_unrelated": unrelated,
        "not_unique": nonunique,
        "unconstrained_unknowns": loose,
    });
    Ok((s, j))
}

fn lit_has_unknown(l: &loreproof_kernel::RLit, k: usize) -> bool {
    use loreproof_kernel::RLit;
    match l {
        RLit::Pos(a) | RLit::Neg(a) => a.args.iter().any(|t| on(t, k)),
        RLit::Guard(x, _, y, _) => x.iter().chain(y).any(|t| on(&t.1, k)),
    }
}

/// Whether a term is symbol `k`, with or without an offset (`?u + n` hangs on `?u`).
fn on(t: &T, k: usize) -> bool {
    matches!(t, T::Sym(x, _) if *x == k)
}
