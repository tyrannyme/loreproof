//! The JSON output of `lpx check --json` (explain spec 3). Status, choices, counts and facts are the kernel's own, as
//! `lpk check` prints them; each violation's flags and justification come from one `Justifier`, so `seen` nodes are
//! shared across the whole output.
use crate::justify::{Justifier, Node, Tree};
use loreproof_kernel::output::{check_exit, choices, reachable, status};
use loreproof_kernel::{Checked, Error, View};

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
                let kind = q(if view.preds()[atom.pred].constraint { "constraint" } else { "rule" });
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

/// The violations of a check with their flags and justifications, as the JSON array of explain spec 3; searching for
/// derivations examines at most `max_work` candidate rows.
fn violations(c: &Checked, max_work: u64) -> Result<String, Error> {
    let (m, mut out) = (&c.model, String::from("["));
    let mut j = Justifier::new(m, max_work);
    for (i, v) in c.violations.iter().enumerate() {
        let flags = j.flags(v.pred, v.row)?;
        let open = list(flags.open_absences.iter().map(|o| q(&m.view().atom(&o.0))));
        out += &format!(
            "{}{{\"constraint\": {}, \"args\": {}, \"atom\": {}, \"witness_dependent\": {}, \"choice_dependent\": {}, \"open_absences\": {open}, \"why\": ",
            if i > 0 { ", " } else { "" },
            q(&v.constraint),
            list(v.args.iter().map(|a| q(a))),
            q(&v.atom),
            flags.witness_dependent,
            flags.choice_dependent,
        );
        tree(m.view(), &j.tree(v.pred, v.row)?, &mut out);
        out += "}";
    }
    Ok(out + "]")
}

/// The JSON output of a check (explain spec 3), one object on one line, and its exit status. When explaining exceeds
/// the budget, the output is that of the error `resource`, on which no two implementations are compared (kernel spec
/// 5.2).
pub fn check_json(r: &Result<Checked, Error>, dump: bool, max_work: u64) -> (String, i32) {
    let explained = match r {
        Ok(c) => violations(c, max_work).map(|v| (c, v)),
        Err(e) => Err(e.clone()),
    };
    let r = explained.as_ref().map(|x| x.0);
    let mut out = format!("{{\"status\": {}, ", q(status(r)));
    match r.ok().and_then(choices) {
        Some(a) if a.is_empty() => out += "\"choices\": \"all\", ",
        Some(a) => {
            out += &format!("\"choices\": {{{}}}, ", a.iter().map(|(k, v)| format!("{}: {}", q(k), q(v))).collect::<Vec<_>>().join(", "))
        }
        None => {}
    }
    if let Some((n, m)) = r.ok().and_then(reachable) {
        out += &format!("\"reachable\": \"{n}\", \"assignments\": \"{m}\", ");
    }
    if let Some(c) = r.ok().filter(|c| !c.unreachable.is_empty()) {
        out += &format!("\"unreachable\": {}, ", list(c.unreachable.iter().map(|u| q(&u.atom))));
    }
    out += "\"errors\": ";
    match &explained {
        Err(e) => out += &format!("[{{\"code\": {}, \"message\": {}}}], \"violations\": []", q(e.code), q(&e.msg)),
        Ok((_, v)) => out += &format!("[], \"violations\": {v}"),
    }
    if dump {
        let facts = r.map(|c| c.model.dump()).unwrap_or_default();
        out += &format!(", \"facts\": {}", list(facts.iter().map(|s| q(s))));
    }
    (out + "}\n", check_exit(r))
}
