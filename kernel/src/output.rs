//! Text and JSON output of `check` and `verify-proof`, and exit statuses (spec 5).
use crate::justify::{Justifier, Node, Tree};
use crate::proof::Verdict;
use crate::{one_line, Checked, Error, Proved, View};

type R<'v> = Result<Checked<'v>, Error>;

fn status(r: &R) -> &'static str {
    match r {
        Err(_) => "error",
        Ok(c) if !c.unreachable.is_empty() => "unreachable",
        Ok(c) if c.violations.is_empty() => "consistent",
        Ok(_) => "violations",
    }
}

/// The assignment of the `choices` line (spec 5.2): `None` for a view without choices, empty for `all`.
fn choices(c: &Checked) -> Option<Vec<(String, String)>> {
    let a = c.model.choices();
    (!a.is_empty()).then(|| if c.all { vec![] } else { a })
}

/// The reachable and total assignment counts of the `reachable` line (spec 5.2): after `choices all`, in a view with
/// an `unreachable` statement.
fn reachable(c: &Checked) -> Option<(u64, u64)> {
    let any = c.model.view.preds.iter().any(|p| p.unreachable);
    (any && choices(c).is_some_and(|a| a.is_empty())).then_some((c.reachable, c.assignments))
}

/// Exit status of `check`: 0 consistent or unreachable (a single assignment that cannot occur violates nothing),
/// 1 violations, 2 error.
pub fn check_exit(r: &R) -> i32 {
    match status(r) {
        "consistent" | "unreachable" => 0,
        "violations" => 1,
        _ => 2,
    }
}

/// The text output of `check` (spec 5.2), with every fact of the model when `dump` is set.
pub fn check_text(r: &R, dump: bool) -> String {
    let mut out = format!("status {}\n", status(r));
    match r {
        Err(e) => out += &format!("error {} {}\n", e.code, e.msg),
        Ok(c) => {
            match choices(c) {
                Some(a) if a.is_empty() => out += "choices all\n",
                Some(a) => out += &format!("choices {}\n", a.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",")),
                None => {}
            }
            if let Some((n, m)) = reachable(c) {
                out += &format!("reachable {n} of {m}\n");
            }
            for u in &c.unreachable {
                out += &format!("unreachable {}\n", u.atom);
            }
            for v in &c.violations {
                out += &format!("violation {}\n", v.atom);
            }
            for f in dump.then(|| c.model.dump()).into_iter().flatten() {
                out += &format!("fact {f}\n");
            }
        }
    }
    out
}

fn q(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            c if (c as u32) < 0x20 => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}

fn list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(", "))
}

/// Appends a justification tree as JSON, with an explicit stack in place of recursion.
fn tree(view: &View, t: &Tree, out: &mut String) {
    enum Item {
        Node(usize),
        Text(&'static str),
    }
    let mut todo = vec![Item::Node(0)];
    while let Some(item) = todo.pop() {
        let i = match item {
            Item::Text(s) => {
                *out += s;
                continue;
            }
            Item::Node(i) => i,
        };
        let (n, text) = (&t.nodes[i], q(&t.nodes[i].text(view)));
        *out += &match n {
            Node::Rule { atom, binding, body, .. } => {
                let kind = q(if view.preds[atom.pred].constraint { "constraint" } else { "rule" });
                let binding: Vec<String> = binding.iter().map(|(k, v)| format!("{}: {}", q(k), q(v))).collect();
                todo.push(Item::Text("]}"));
                for (k, &c) in body.iter().enumerate().rev() {
                    todo.push(Item::Node(c));
                    if k > 0 {
                        todo.push(Item::Text(", "));
                    }
                }
                format!("{{\"kind\": {kind}, \"atom\": {text}, \"binding\": {{{}}}, \"body\": [", binding.join(", "))
            }
            Node::Fact { sources, .. } => {
                format!("{{\"kind\": \"fact\", \"atom\": {text}, \"sources\": {}}}", list(sources.iter().map(|s| q(&view.atom(s)))))
            }
            Node::Absent { closed, .. } => format!("{{\"kind\": \"absent\", \"pattern\": {text}, \"closed\": {closed}}}"),
            Node::Guard { .. } => format!("{{\"kind\": \"guard\", \"text\": {text}}}"),
            Node::Seen { .. } => format!("{{\"kind\": \"seen\", \"atom\": {text}}}"),
        };
    }
}

/// The JSON output of `check` (spec 5.3), one object on one line. Justifications share `seen` nodes across the output.
pub fn check_json(r: &R, dump: bool) -> String {
    let mut out = format!("{{\"status\": {}, ", q(status(r)));
    match r.as_ref().ok().and_then(choices) {
        Some(a) if a.is_empty() => out += "\"choices\": \"all\", ",
        Some(a) => {
            out += &format!("\"choices\": {{{}}}, ", a.iter().map(|(k, v)| format!("{}: {}", q(k), q(v))).collect::<Vec<_>>().join(", "))
        }
        None => {}
    }
    if let Some((n, m)) = r.as_ref().ok().and_then(reachable) {
        out += &format!("\"reachable\": \"{n}\", \"assignments\": \"{m}\", ");
    }
    if let Some(c) = r.as_ref().ok().filter(|c| !c.unreachable.is_empty()) {
        out += &format!("\"unreachable\": {}, ", list(c.unreachable.iter().map(|u| q(&u.atom))));
    }
    out += "\"errors\": ";
    match r {
        Err(e) => out += &format!("[{{\"code\": {}, \"message\": {}}}], \"violations\": []", q(e.code), q(&e.msg)),
        Ok(Checked { model: m, violations: vs, .. }) => {
            out += "[], \"violations\": [";
            let mut j = Justifier::new(m);
            for (i, v) in vs.iter().enumerate() {
                let flags = j.flags(v.pred, v.row);
                let open = list(flags.open_absences.iter().map(|o| q(&m.view.atom(&o.0))));
                out += &format!(
                    "{}{{\"constraint\": {}, \"args\": {}, \"atom\": {}, \"witness_dependent\": {}, \"choice_dependent\": {}, \"open_absences\": {open}, \"why\": ",
                    if i > 0 { ", " } else { "" },
                    q(&v.constraint),
                    list(v.args.iter().map(|a| q(a))),
                    q(&v.atom),
                    flags.witness_dependent,
                    flags.choice_dependent,
                );
                tree(m.view, &j.tree(v.pred, v.row), &mut out);
                out += "}";
            }
            out += "]";
        }
    }
    if dump {
        let facts = if let Ok(c) = r { c.model.dump() } else { vec![] };
        out += &format!(", \"facts\": {}", list(facts.iter().map(|s| q(s))));
    }
    out + "}\n"
}

/// The output of `verify-proof` (spec 5.4): a `choices` line when an assignment was given for a view with choices.
pub fn proofs_text(r: &Result<Proved, Error>) -> String {
    match r {
        Err(e) => format!("status error\nerror {} {}\n", e.code, e.msg),
        Ok((a, ps)) => {
            let line = a.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",");
            let head = if a.is_empty() { String::new() } else { format!("choices {line}\n") };
            let proofs = ps.iter().map(|(name, v): &(String, Verdict)| match v {
                Ok(()) => format!("proof {name} ok\n"),
                Err((n, why)) => format!("proof {name} invalid step {n}: {}\n", one_line(why)),
            });
            head + &proofs.collect::<String>()
        }
    }
}

/// Exit status of `verify-proof`: 0 all valid, 1 some invalid, 2 error.
pub fn proofs_exit(r: &Result<Proved, Error>) -> i32 {
    match r {
        Err(_) => 2,
        Ok((_, ps)) => ps.iter().any(|p| p.1.is_err()) as i32,
    }
}
