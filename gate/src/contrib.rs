//! Contribution files (system spec 3): directives handled here, kernel text handed to the kernel's parser unchanged.
use loreproof_kernel::syntax::{self, Atom, Lit, Stmt, Term};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// A kernel statement with its canonical text and its line in the contribution file.
#[derive(Clone, Debug)]
pub struct Src {
    pub stmt: Stmt,
    pub text: String,
    pub line: usize,
}

/// A claim set's declared standing (spec 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, PartialOrd, Ord)]
#[serde(rename_all = "lowercase")]
pub enum Standing {
    Accurate,
    Mistaken,
    Unsettled,
}

impl Standing {
    pub fn word(self) -> &'static str {
        match self {
            Standing::Accurate => "accurate",
            Standing::Mistaken => "mistaken",
            Standing::Unsettled => "unsettled",
        }
    }
}

/// One expectation line: `atom.` or `not atom.` (spec 3, 8).
#[derive(Clone, Debug)]
pub struct Expect {
    pub neg: bool,
    pub atom: Atom,
    /// Canonical text of the line, e.g. `not culprit(ev_burning,_).`
    pub text: String,
    pub line: usize,
}

/// An artifact's stance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stance {
    Narration,
    InWorld(String),
}

/// A directive section.
#[derive(Clone, Debug)]
pub enum Section {
    In { cont: String, stmts: Vec<Src>, excludes: Vec<Src>, line: usize },
    Continuity { name: String, parent: String, line: usize },
    Retract { cont: String, stmts: Vec<Src> },
    Supersedes { entry: u32, line: usize },
    Expect { cont: String, items: Vec<Expect>, line: usize },
    Claims { set: String, cont: String, standing: Standing, entities: Vec<(String, String, usize)>, facts: Vec<Src>, line: usize },
    Witness { cont: String, values: Vec<(String, String)>, line: usize },
    Proof { cont: String, text: String, goals: Vec<(String, String)>, line: usize },
    Artifact { path: String, stance: Stance, line: usize },
}

/// A parsed contribution.
#[derive(Clone, Debug)]
pub struct Contribution {
    pub title: String,
    pub author: String,
    pub base: u32,
    pub summary: String,
    pub sections: Vec<Section>,
    /// `%!` messages by constraint name.
    pub messages: BTreeMap<String, String>,
}

/// A malformed contribution: line (0 when none) and message.
#[derive(Clone, Debug)]
pub struct Malformed {
    pub line: usize,
    pub msg: String,
}

impl fmt::Display for Malformed {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.line > 0 {
            write!(f, "line {}: {}", self.line, self.msg)
        } else {
            f.write_str(&self.msg)
        }
    }
}

fn bad<X>(line: usize, msg: impl Into<String>) -> Result<X, Malformed> {
    Err(Malformed { line, msg: msg.into() })
}

const RESERVED: &str = "sort pred entity unknown closed constraint not in int time guarded sealed \
    proof fact absent derive with from using violation qed";

/// Whether `s` is a kernel `ident` that is not reserved.
pub fn is_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && b[0].is_ascii_lowercase()
        && b.iter().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'_')
        && !RESERVED.split_whitespace().any(|r| r == s)
}

fn ident(line: usize, s: &str, what: &str) -> Result<String, Malformed> {
    if is_ident(s) {
        Ok(s.to_string())
    } else {
        bad(line, format!("'{s}' is not a valid {what} name"))
    }
}

/// Kernel text of a block, padded with blank lines so that kernel line numbers are contribution line numbers.
fn padded(first: usize, lines: &[&str]) -> Vec<u8> {
    let mut s = "\n".repeat(first.saturating_sub(1));
    for l in lines {
        s.push_str(l);
        s.push('\n');
    }
    s.into_bytes()
}

fn kernel_err(e: loreproof_kernel::Error) -> Malformed {
    // Kernel messages already start with `file:line:`.
    Malformed { line: 0, msg: format!("{} error: {}", e.code, e.msg) }
}

fn view_block(file: &str, first: usize, lines: &[&str]) -> Result<Vec<Src>, Malformed> {
    let stmts = syntax::parse_view(file, &padded(first, lines)).map_err(kernel_err)?;
    Ok(stmts.into_iter().map(|l| Src { text: l.stmt.to_string(), line: l.at.line, stmt: l.stmt }).collect())
}

/// Splits an expectation block into `(line, text)` statements ending at `.`; `%` comments are dropped.
fn split_statements(first: usize, lines: &[&str]) -> Result<Vec<(usize, String)>, Malformed> {
    let mut out = vec![];
    let mut cur = String::new();
    let mut start = 0;
    for (i, l) in lines.iter().enumerate() {
        let l = l.split('%').next().unwrap_or("");
        for c in l.chars() {
            if cur.trim().is_empty() && !c.is_whitespace() {
                start = first + i;
            }
            if c == '.' {
                out.push((start, cur.trim().to_string()));
                cur.clear();
            } else {
                cur.push(c);
            }
        }
        cur.push(' ');
    }
    if !cur.trim().is_empty() {
        return bad(start, "expectation is missing its final '.'");
    }
    Ok(out)
}

fn expect_block(file: &str, first: usize, lines: &[&str]) -> Result<Vec<Expect>, Malformed> {
    let mut out = vec![];
    for (line, text) in split_statements(first, lines)? {
        let (neg, body) = match text.strip_prefix("not") {
            Some(rest) if rest.starts_with(char::is_whitespace) => (true, rest.trim()),
            _ => (false, text.as_str()),
        };
        let src = format!("{}constraint expect_line() :- {body}.\n", "\n".repeat(line.saturating_sub(1)));
        let stmts = syntax::parse_view(file, src.as_bytes()).map_err(kernel_err)?;
        let atom = match stmts.as_slice() {
            [l] => match &l.stmt {
                Stmt::Constraint(_, _, b) => match b.as_slice() {
                    [Lit::Pos(a)] => a.clone(),
                    _ => return bad(line, "an expectation is a single atom, optionally preceded by not"),
                },
                _ => return bad(line, "an expectation is a single atom"),
            },
            _ => return bad(line, "an expectation is a single atom"),
        };
        for t in &atom.args {
            match t {
                Term::Var(v) => return bad(line, format!("variable {v} in an expectation: use constants, unknowns, or _ in not lines")),
                Term::Any if !neg => return bad(line, "_ is allowed only in not expectations"),
                _ => {}
            }
        }
        let text = format!("{}{atom}.", if neg { "not " } else { "" });
        out.push(Expect { neg, atom, text, line });
    }
    Ok(out)
}

fn term_text(t: &Term) -> String {
    t.to_string()
}

/// Parses a contribution file. `file` names it in kernel messages.
pub fn parse(file: &str, bytes: &[u8]) -> Result<Contribution, Malformed> {
    let text = std::str::from_utf8(bytes).map_err(|_| Malformed { line: 0, msg: "the file is not UTF-8".into() })?;
    let lines: Vec<&str> = text.split('\n').map(|l| l.strip_suffix('\r').unwrap_or(l)).collect();
    // Directive positions.
    let dirs: Vec<usize> = (0..lines.len()).filter(|&i| lines[i].starts_with('@')).collect();
    if let Some(i) = (0..dirs.first().copied().unwrap_or(lines.len())).find(|&i| {
        let t = lines[i].trim();
        !t.is_empty() && !t.starts_with('%')
    }) {
        return bad(i + 1, "text before @contribution");
    }
    let Some(&first) = dirs.first() else { return bad(0, "missing @contribution header") };
    if lines[first].split_whitespace().collect::<Vec<_>>() != ["@contribution"] {
        return bad(first + 1, "the first directive must be @contribution");
    }
    let mut c = Contribution {
        title: String::new(),
        author: String::new(),
        base: 0,
        summary: String::new(),
        sections: vec![],
        messages: BTreeMap::new(),
    };
    let mut seen_keys = vec![];
    for (k, &d) in dirs.iter().enumerate() {
        let end = dirs.get(k + 1).copied().unwrap_or(lines.len());
        let body = &lines[d + 1..end];
        let line = d + 1;
        let toks: Vec<&str> = lines[d].split_whitespace().collect();
        let blank_body = || body.iter().all(|l| l.trim().is_empty() || l.trim().starts_with('%'));
        match toks[0] {
            "@contribution" if k == 0 => {
                for (j, l) in body.iter().enumerate() {
                    let t = l.trim();
                    if t.is_empty() || t.starts_with('%') {
                        continue;
                    }
                    let Some((key, val)) = t.split_once(':') else { return bad(line + 1 + j, "expected 'key: value'") };
                    let (key, val) = (key.trim(), val.trim().to_string());
                    if seen_keys.contains(&key.to_string()) {
                        return bad(line + 1 + j, format!("{key} given twice"));
                    }
                    seen_keys.push(key.to_string());
                    match key {
                        "title" => c.title = val,
                        "author" => c.author = val,
                        "summary" => c.summary = val,
                        "base" => {
                            c.base =
                                val.parse().map_err(|_| Malformed { line: line + 1 + j, msg: "base must be an entry number".into() })?
                        }
                        _ => return bad(line + 1 + j, format!("unknown header key '{key}'")),
                    }
                }
                for req in ["title", "author", "base"] {
                    if !seen_keys.iter().any(|k| k == req) {
                        return bad(line, format!("@contribution needs '{req}:'"));
                    }
                }
            }
            "@contribution" => return bad(line, "@contribution appears twice"),
            "@in" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                let stmts = view_block(file, line + 1, body)?;
                // `%!` messages immediately before constraints.
                let mut pending: Vec<&str> = vec![];
                for l in body {
                    let t = l.trim();
                    if let Some(m) = t.strip_prefix("%!") {
                        pending.push(m.trim());
                    } else if let Some(rest) = t.strip_prefix("constraint") {
                        if !pending.is_empty() {
                            let name: String =
                                rest.trim_start().chars().take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_').collect();
                            c.messages.insert(name, pending.join(" "));
                        }
                        pending.clear();
                    } else if !t.is_empty() {
                        pending.clear();
                    }
                }
                c.sections.push(Section::In { cont, stmts, excludes: vec![], line });
            }
            "@exclude" if toks.len() == 1 => {
                let ex = view_block(file, line + 1, body)?;
                if let Some(s) = ex.iter().find(|s| !matches!(s.stmt, Stmt::Fact(_))) {
                    return bad(s.line, "@exclude lists facts only");
                }
                match c.sections.last_mut() {
                    Some(Section::In { cont, excludes, .. }) if cont != "trunk" && excludes.is_empty() => *excludes = ex,
                    _ => return bad(line, "@exclude must directly follow an @in section for a continuity other than trunk"),
                }
            }
            "@continuity" if toks.len() == 4 && toks[2] == "from" => {
                if !blank_body() {
                    return bad(line, "@continuity takes no body");
                }
                let name = ident(line, toks[1], "continuity")?;
                let parent = ident(line, toks[3], "continuity")?;
                c.sections.push(Section::Continuity { name, parent, line });
            }
            "@retract" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                c.sections.push(Section::Retract { cont, stmts: view_block(file, line + 1, body)? });
            }
            "@supersedes" if toks.len() == 2 => {
                if !blank_body() {
                    return bad(line, "@supersedes takes no body");
                }
                let entry = toks[1].parse::<u32>().ok().filter(|&n| n > 0);
                let Some(entry) = entry else { return bad(line, "@supersedes needs an entry number") };
                c.sections.push(Section::Supersedes { entry, line });
            }
            "@expect" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                c.sections.push(Section::Expect { cont, items: expect_block(file, line + 1, body)?, line });
            }
            "@claims" if (toks.len() == 4 || toks.len() == 6) && toks[2] == "in" => {
                let set = ident(line, toks[1], "claim set")?;
                let cont = ident(line, toks[3], "continuity")?;
                let standing = match toks.get(4..6) {
                    None => Standing::Unsettled,
                    Some(["standing", "accurate"]) => Standing::Accurate,
                    Some(["standing", "mistaken"]) => Standing::Mistaken,
                    Some(["standing", "unsettled"]) => Standing::Unsettled,
                    _ => return bad(line, "standing is accurate, mistaken or unsettled"),
                };
                let mut entities = vec![];
                let mut facts = vec![];
                for s in view_block(file, line + 1, body)? {
                    match &s.stmt {
                        Stmt::Entity(e, sort) => entities.push((e.clone(), sort.clone(), s.line)),
                        Stmt::Fact(a) if a.args.iter().all(|t| matches!(t, Term::Ent(_) | Term::Int(_))) => facts.push(s),
                        Stmt::Fact(_) => return bad(s.line, "claim-set facts are ground: no unknowns"),
                        _ => return bad(s.line, "a claim set holds entity declarations and ground facts only"),
                    }
                }
                c.sections.push(Section::Claims { set, cont, standing, entities, facts, line });
            }
            "@witness" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                let ws = syntax::parse_witness(file, &padded(line + 1, body)).map_err(kernel_err)?;
                let mut values = vec![];
                for (u, v, at) in ws {
                    if values.iter().any(|(x, _)| x == &u) {
                        return bad(0, format!("{at}: {u} is given twice"));
                    }
                    values.push((u, term_text(&v)));
                }
                c.sections.push(Section::Witness { cont, values, line });
            }
            "@proof" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                let src = padded(line + 1, body);
                let proofs = syntax::parse_proofs(file, &src).map_err(kernel_err)?;
                let goals =
                    proofs.iter().map(|p| (p.name.clone(), format!("{}{}", if p.violation { "violation " } else { "" }, p.goal))).collect();
                c.sections.push(Section::Proof { cont, text: String::from_utf8(src).unwrap_or_default(), goals, line });
            }
            "@artifact" if toks.len() >= 4 && toks[2] == "stance" => {
                if !blank_body() {
                    return bad(line, "@artifact takes no body");
                }
                let path = toks[1].to_string();
                if path.starts_with('/') || path.split('/').any(|p| p == ".." || p.is_empty()) {
                    return bad(line, "artifact paths are relative and stay inside artifacts/");
                }
                let stance = match &toks[3..] {
                    ["narration"] => Stance::Narration,
                    ["in-world", s] => Stance::InWorld(ident(line, s, "claim set")?),
                    _ => return bad(line, "stance is 'narration' or 'in-world S'"),
                };
                c.sections.push(Section::Artifact { path, stance, line });
            }
            _ => return bad(line, format!("unknown or malformed directive '{}'", lines[d].trim())),
        }
    }
    Ok(c)
}

impl Contribution {
    /// Witness proposals for a continuity.
    pub fn witness_for(&self, cont: &str) -> Vec<(String, String)> {
        self.sections
            .iter()
            .filter_map(|s| match s {
                Section::Witness { cont: c, values, .. } if c == cont => Some(values.clone()),
                _ => None,
            })
            .flatten()
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_sections_and_messages() {
        let src = "@contribution\ntitle: T\nauthor: agent:a\nbase: 3\n\n@in trunk\n%! {X} is bad.\nconstraint c(X) :- p(X).\np(a).\n\
                   @expect trunk\nq(a).\nnot r(_, ?u).\n@claims s in trunk standing mistaken\nentity z : thing.\np(z).\n";
        let c = parse("t", src.as_bytes()).unwrap();
        assert_eq!(c.base, 3);
        assert_eq!(c.messages["c"], "{X} is bad.");
        let Section::In { stmts, .. } = &c.sections[0] else { panic!() };
        assert_eq!(stmts[1].text, "p(a).");
        assert_eq!(stmts[1].line, 9);
        let Section::Expect { items, .. } = &c.sections[1] else { panic!() };
        assert_eq!(items[1].text, "not r(_,?u).");
        assert_eq!(items[1].line, 12);
        let Section::Claims { standing, entities, .. } = &c.sections[2] else { panic!() };
        assert_eq!(*standing, Standing::Mistaken);
        assert_eq!(entities[0].0, "z");
    }

    #[test]
    fn rejects_malformed() {
        let e = |s: &str| parse("t", s.as_bytes()).unwrap_err().to_string();
        assert!(e("@in trunk\n").contains("first directive"));
        assert!(e("@contribution\ntitle: x\n").contains("author"));
        assert!(e("@contribution\ntitle: x\nauthor: a\nbase: 1\n@expect trunk\nq(_).\n").contains("_ is allowed only"));
        assert!(e("@contribution\ntitle: x\nauthor: a\nbase: 1\n@in trunk\n@exclude\np(a).\n").contains("@exclude"));
        assert!(e("@contribution\ntitle: x\nauthor: a\nbase: 1\n@bogus\n").contains("unknown"));
    }
}
