//! Provenance (system spec 12): who decided each statement and when. Attributions are asserted, not authenticated,
//! and are always shown as "attributed to".
use crate::authority::party;
use crate::canon::{Canon, Problem, Status};
use crate::contrib::{Attr, Contribution, Section};
use crate::pipeline::World;
use crate::text::quoted;
use loreproof_kernel::syntax::{Atom, Dom, Stmt, Term};
use serde_json::{json, Value};

/// The `@by` attributions of a contribution that its author may not make: an author may attribute statements only to
/// themselves; the owner may attribute to anyone (spec 12).
pub fn misattributions(c: &Contribution, author: &str) -> Vec<Problem> {
    if author == "owner" {
        return vec![];
    }
    let mut attrs: Vec<&Attr> = vec![];
    for s in &c.sections {
        match s {
            Section::In { stmts, .. } | Section::Proposed { stmts, .. } => attrs.extend(stmts.iter().filter_map(|x| x.by.as_ref())),
            Section::Claims { lines, .. } => attrs.extend(lines.iter().filter_map(|x| x.by.as_ref())),
            _ => {}
        }
    }
    attrs.sort_by_key(|a| a.line);
    attrs.dedup_by_key(|a| a.line);
    attrs
        .into_iter()
        .filter(|a| party(&a.name) != party(author))
        .map(|a| Problem {
            line: a.line,
            message: format!(
                "@by {}: an author may attribute statements only to themselves ({author}); only the owner may attribute them to someone else",
                a.name
            ),
        })
        .collect()
}

/// "NAME on DATE" or "NAME" when no date is recorded.
fn who(name: &str, date: &str) -> String {
    if date.is_empty() {
        name.to_string()
    } else {
        format!("{name} on {date}")
    }
}

/// Whether a statement is about the atom pattern (variables and `_` match anything) or mentions the entity, names read
/// through `same` (`rep`: a name's representative), so that the history of one name is that of the thing it names.
fn about(stmt: &Stmt, atom: Option<&Atom>, entity: &str, rep: &dyn Fn(&str) -> String) -> bool {
    let same = |t: &Term, u: &Term| match (t, u) {
        (Term::Ent(a), Term::Ent(b)) => rep(a) == rep(b),
        _ => t == u,
    };
    let is = |e: &str| rep(e) == rep(entity);
    match (stmt, atom) {
        (Stmt::Fact(f), Some(a)) => {
            f.pred == a.pred
                && f.args.len() == a.args.len()
                && f.args.iter().zip(&a.args).all(|(x, y)| matches!(y, Term::Var(_) | Term::Any) || same(x, y))
        }
        (_, Some(_)) => false,
        (Stmt::Fact(f), None) => f.args.iter().any(|t| matches!(t, Term::Ent(e) if is(e))),
        (Stmt::Entity(e, _), None) => is(e),
        (Stmt::Same(a, b), None) => is(a) || is(b),
        (Stmt::Symbol(_, _, Dom::Set(es), _), None) => es.iter().any(|e| is(e)),
        _ => false,
    }
}

/// What happened to a statement retracted by entry `k`: superseded or retracted, by whom and when.
fn undone(canon: &Canon, owner: u32, k: u32) -> String {
    let e = canon.entry(k);
    let sup = e.contrib.sections.iter().any(|s| matches!(s, Section::Supersedes { entry, .. } if *entry == owner));
    format!("{} by entry {k}, attributed to {}", if sup { "superseded" } else { "retracted" }, who(&e.author, &e.date))
}

/// `loreproof history WORLD 'ATOM' | ENTITY`.
pub fn history(world: &World, arg: &str) -> Result<(String, Value), String> {
    let canon = &world.canon;
    let atom = if arg.contains('(') { Some(crate::query::parse_atom(arg)?) } else { None };
    if atom.is_none() && !crate::contrib::is_ident(arg) {
        return Err(format!("{arg} is neither an atom nor an entity name"));
    }
    // Names joined by any `same` statement ever made, retracted ones included: the history of a name covers every
    // statement that was, at some point, about the thing it names.
    let reps = crate::canon::representatives(canon.stmts.iter().map(|s| &s.src.stmt));
    let rep = |x: &str| reps.get(x).cloned().unwrap_or_else(|| x.to_string());
    let mut s = String::new();
    let mut out = vec![];
    let names: Vec<&String> = reps.iter().filter(|(n, r)| atom.is_none() && **r == rep(arg) && n.as_str() != arg).map(|x| x.0).collect();
    if !names.is_empty() {
        s += &format!(
            "{arg} is also known as {} (by same statements, retracted ones included); their history is shown together\n",
            names.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(", ")
        );
    }
    for (i, st) in canon.stmts.iter().enumerate() {
        if !about(&st.src.stmt, atom.as_ref(), arg, &rep) {
            continue;
        }
        let (name, date, note) = canon.decided(st.owner, &st.src, st.adopted_from);
        let note_text = if note.is_empty() { String::new() } else { format!(", with the note {}", quoted(&note)) };
        let mut events = vec![format!("attributed to {} (entry {} line {}){note_text}", who(&name, &date), st.owner, st.src.line)];
        if let Some(p) = st.adopted_from {
            let ae = canon.entry(st.owner);
            events[0] = format!("attributed to {} (proposed in entry {p} line {}){note_text}", who(&name, &date), st.src.line);
            events.push(format!("adopted into canon by entry {}, attributed to {}", st.owner, who(&ae.author, &ae.date)));
        }
        if let Some(e) = &st.carried {
            events.push(format!(
                "carried from {e} into the merged continuity {}: it stays in canon there only while {e}'s view holds it",
                st.cont
            ));
        }
        if let Some(k) = st.retracted {
            events.push(undone(canon, st.owner, k));
        }
        match canon.status(st.owner) {
            Status::Quarantined => events.push(format!("entry {} is quarantined: its statements are out of every view", st.owner)),
            Status::Retired => events.push(format!("entry {} is retired with its continuity", st.owner)),
            _ => {}
        }
        if canon.retired(&st.cont) && canon.status(st.owner) != Status::Retired {
            events.push(format!("continuity {} is retired", st.cont));
        }
        let state = if st.retracted.is_some() || !canon.status(st.owner).in_view() || canon.retired(&st.cont) {
            "not in canon"
        } else {
            "in canon"
        };
        s += &format!("{}  in {} ({state})\n", st.src.text, st.cont);
        for e in &events {
            s += &format!("  {e}\n");
        }
        let _ = i;
        out.push(json!({"statement": st.src.text, "continuity": st.cont, "entry": st.owner, "line": st.src.line,
            "attributed_to": name, "date": date, "note": note, "adopted_from": st.adopted_from, "in_canon": state == "in canon", "events": events}));
    }
    for p in canon.proposals.iter().filter(|p| p.adopted.is_none() && about(&p.src.stmt, atom.as_ref(), arg, &rep)) {
        let (name, date, _) = canon.decided(p.owner, &p.src, None);
        let status = match canon.status(p.owner) {
            Status::Superseded => "withdrawn".to_string(),
            st if !st.in_view() => st.word().to_string(),
            _ => world.derived.proposals.iter().find(|x| x.entry == p.owner).map_or("open".into(), |x| x.status.clone()),
        };
        let what = if p.retract { "proposed for removal, still canon" } else { "proposed, not canon" };
        s += &format!("{}  in {} ({what})\n", p.src.text, p.cont);
        s += &format!("  proposed, attributed to {} (entry {} line {}); {status}\n", who(&name, &date), p.owner, p.src.line);
        out.push(json!({"statement": p.src.text, "continuity": p.cont, "entry": p.owner, "line": p.src.line,
            "attributed_to": name, "date": date, "proposal": status}));
    }
    if out.is_empty() {
        s += &format!("no statement in the log is about {arg}\n");
    }
    s += "attributions are asserted by contributors, not authenticated\n";
    Ok((s, json!({"about": arg, "also_known_as": names, "statements": out})))
}
