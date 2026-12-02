//! Contribution files (system spec 3): directives handled here, kernel text handed to the kernel's parser unchanged.
use crate::text::Text;
use loreproof_kernel::syntax::{self, Atom, Lit, Stmt, Term};
use serde::{Deserialize, Serialize};
use std::fmt;

/// A kernel statement with its canonical text and its line in the contribution file.
#[derive(Clone, Debug)]
pub struct Src {
    pub stmt: Stmt,
    pub text: String,
    pub line: usize,
    /// The `@by` attribution in force at this statement (spec 12), if any.
    pub by: Option<Attr>,
    /// For a constraint, its `%!` message (spec 3.1): it belongs to this statement, never to a name.
    pub msg: Option<String>,
}

/// An attribution, `@by NAME on DATE note` (spec 12): who decided the statements that follow it, and when.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Attr {
    pub name: String,
    pub date: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub note: String,
    pub line: usize,
}

/// One claim line (spec 6.2): a fact, a negative belief, a disjunction, or a conditional (material implication).
#[derive(Clone, Debug)]
pub enum Claim {
    Atom(Atom),
    Not(Atom),
    Or(Vec<Atom>),
    /// Conclusion, and conditions `(negated, atom)`.
    If(Atom, Vec<(bool, Atom)>),
    /// `same e1 = e2.`: the source takes two names for one being (spec 6.2).
    Same(String, String),
    /// `not same e1 = e2.`: the source denies that two names are one being (spec 6.2).
    NotSame(String, String),
}

/// A claim line with its canonical text (no final `.`), its line, and its attribution.
#[derive(Clone, Debug)]
pub struct ClaimLine {
    pub claim: Claim,
    pub text: String,
    pub line: usize,
    pub by: Option<Attr>,
}

/// A claim set's declared standing (spec 6.3).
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
    In {
        cont: String,
        stmts: Vec<Src>,
        excludes: Vec<Src>,
        line: usize,
    },
    /// `@proposed C`: statements offered for `C`, not canon (spec 9).
    Proposed {
        cont: String,
        stmts: Vec<Src>,
        line: usize,
    },
    /// `@proposed-retract C`: statements of `C` that adopting the proposal would retract; nothing is retracted until
    /// then (spec 3, 9).
    ProposedRetract {
        cont: String,
        stmts: Vec<Src>,
        line: usize,
    },
    /// `@adopts N`: entry `N`'s proposed statements become canon as this contribution's own (spec 9).
    Adopts {
        entry: u32,
        line: usize,
    },
    /// `@telling NAME`: a rule about how the world is told (spec 11.1).
    Telling {
        name: String,
        text: String,
        forbid: Vec<String>,
        line: usize,
    },
    /// `@retire C`: retires `C` and its descendants (spec 4.3).
    Retire {
        cont: String,
        line: usize,
    },
    /// `@continuity C from P`, or `@continuity M from B merges E1, E2, ...` with the strands it merges (spec 4.4).
    Continuity {
        name: String,
        parent: String,
        merges: Vec<String>,
        line: usize,
    },
    /// `@carry E` after an `@in M` section: facts of strand `E`'s view that hold in the merged continuity `M` (spec 4.4).
    Carry {
        cont: String,
        strand: String,
        stmts: Vec<Src>,
        line: usize,
    },
    Retract {
        cont: String,
        stmts: Vec<Src>,
        line: usize,
    },
    Supersedes {
        entry: u32,
        line: usize,
    },
    Expect {
        cont: String,
        items: Vec<Expect>,
        line: usize,
    },
    Claims {
        set: String,
        cont: String,
        standing: Standing,
        entities: Vec<(String, String, usize)>,
        lines: Vec<ClaimLine>,
        line: usize,
    },
    Witness {
        cont: String,
        values: Vec<(String, String)>,
        line: usize,
    },
    Proof {
        cont: String,
        text: String,
        goals: Vec<(String, String)>,
        line: usize,
    },
    Artifact {
        path: String,
        stance: Stance,
        line: usize,
    },
}

/// A parsed contribution.
#[derive(Clone, Debug)]
pub struct Contribution {
    pub title: String,
    pub author: String,
    pub base: u32,
    pub summary: String,
    /// `date:` (`YYYY-MM-DD`), when the content was decided, if not when it was submitted (spec 12); empty if absent.
    pub date: String,
    pub sections: Vec<Section>,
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

const RESERVED: &str = "sort pred entity unknown choice same closed constraint unreachable not in int time guarded sealed \
    undecided unknowable proof fact absent derive with from using violation qed";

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
    Ok(stmts.into_iter().map(|l| Src { text: l.stmt.text(), line: l.at.line, stmt: l.stmt, by: None, msg: None }).collect())
}

/// Whether `s` is a date `YYYY-MM-DD`.
pub fn is_date(s: &str) -> bool {
    let p: Vec<&str> = s.split('-').collect();
    let num = |x: &str, n: usize| x.len() == n && x.bytes().all(|b| b.is_ascii_digit());
    matches!(p.as_slice(), [y, m, d] if num(y, 4) && num(m, 2) && num(d, 2)
        && (1..=12).contains(&m.parse::<u32>().unwrap_or(0)) && (1..=31).contains(&d.parse::<u32>().unwrap_or(0)))
}

/// Takes the `@by` lines out of a section body (blanking them, so that line numbers stay) and parses them.
fn take_by(first: usize, body: &[&str]) -> Result<(Vec<String>, Vec<Attr>), Malformed> {
    let mut lines = vec![];
    let mut attrs = vec![];
    for (i, l) in body.iter().enumerate() {
        let line = first + i;
        if !l.starts_with("@by") {
            lines.push(l.to_string());
            continue;
        }
        let toks: Vec<&str> = l.split_whitespace().collect();
        let ok_name = |n: &str| !n.is_empty() && n.chars().all(|c| c.is_ascii_alphanumeric() || "_.-:".contains(c));
        match toks.as_slice() {
            ["@by", name, "on", date, rest @ ..] if ok_name(name) && is_date(date) => {
                attrs.push(Attr { name: name.to_string(), date: date.to_string(), note: rest.join(" "), line })
            }
            _ => return bad(line, "@by takes NAME on YYYY-MM-DD, optionally followed by free text"),
        }
        lines.push(String::new());
    }
    Ok((lines, attrs))
}

/// The attribution in force at `line`: the last `@by` before it.
fn attr_at(attrs: &[Attr], line: usize) -> Option<Attr> {
    attrs.iter().rev().find(|a| a.line < line).cloned()
}

/// Splits `s` at top level (outside parentheses) on the keyword `word` (a whole word not followed by `(`), or on
/// commas when `word` is `,`.
fn split_top<'a>(s: &'a str, word: &str) -> Vec<&'a str> {
    let b = s.as_bytes();
    let (mut out, mut depth, mut start, mut i) = (vec![], 0i32, 0, 0);
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'?';
    while i < b.len() {
        match b[i] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b',' if word == "," && depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ if depth == 0 && word != "," && s[i..].starts_with(word) && (i == 0 || !ident(b[i - 1])) => {
                let end = i + word.len();
                let next = s[end..].trim_start();
                if (end == b.len() || !ident(b[end])) && !next.starts_with('(') {
                    out.push(&s[start..i]);
                    start = end;
                    i = end;
                    continue;
                }
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&s[start..]);
    out
}

/// One literal of a claim line: `atom` or `not atom`, ground.
fn claim_lit(file: &str, line: usize, text: &str) -> Result<(bool, Atom), Malformed> {
    let text = text.trim();
    if text.is_empty() {
        return bad(line, "an empty part in a claim line");
    }
    let src = format!("{}constraint lp_claim() :- {text}.\n", "\n".repeat(line.saturating_sub(1)));
    let stmts = syntax::parse_view(file, src.as_bytes()).map_err(kernel_err)?;
    let (neg, a) = match stmts.as_slice() {
        [l] => match &l.stmt {
            Stmt::Constraint(_, _, b) => match b.as_slice() {
                [Lit::Pos(a)] => (false, a.clone()),
                [Lit::Neg(a)] => (true, a.clone()),
                _ => return bad(line, format!("`{text}` is not an atom")),
            },
            _ => return bad(line, format!("`{text}` is not an atom")),
        },
        _ => return bad(line, format!("`{text}` is not an atom")),
    };
    if !a.args.iter().all(|t| matches!(t, Term::Ent(_) | Term::Int(_) | Term::Sym(_) | Term::Off(..))) {
        return bad(
            line,
            "claim lines are ground: entities, integers, and unknowns or choices the continuity declares (with an offset), no variables or _",
        );
    }
    Ok((neg, a))
}

/// A claim line: `atom.`, `not atom.`, `atom or atom.`, `atom if atom, not atom.` (spec 6.2).
fn claim_line(file: &str, line: usize, text: &str) -> Result<Claim, Malformed> {
    let pos = |t: &str| -> Result<Atom, Malformed> {
        match claim_lit(file, line, t)? {
            (false, a) => Ok(a),
            (true, _) => bad(line, "only conditions after `if` may be negated inside a line"),
        }
    };
    let cond = split_top(text, "if");
    if cond.len() > 2 {
        return bad(line, "a claim line has at most one `if`");
    }
    if let [concl, conds] = cond.as_slice() {
        let conds = split_top(conds, ",").into_iter().map(|c| claim_lit(file, line, c)).collect::<Result<Vec<_>, _>>()?;
        return Ok(Claim::If(pos(concl)?, conds));
    }
    let alts = split_top(text, "or");
    if alts.len() > 1 {
        return Ok(Claim::Or(alts.into_iter().map(pos).collect::<Result<_, _>>()?));
    }
    Ok(match claim_lit(file, line, text)? {
        (true, a) => Claim::Not(a),
        (false, a) => Claim::Atom(a),
    })
}

/// Canonical text of a claim (no final `.`).
pub fn claim_text(c: &Claim) -> String {
    match c {
        Claim::Atom(a) => a.text(),
        Claim::Not(a) => format!("not {a}", a = a.text()),
        Claim::Or(xs) => xs.iter().map(|a| a.text()).collect::<Vec<_>>().join(" or "),
        Claim::If(c, conds) => {
            format!(
                "{c} if {}",
                conds.iter().map(|(n, a)| format!("{}{a}", if *n { "not " } else { "" }, a = a.text())).collect::<Vec<_>>().join(", "),
                c = c.text()
            )
        }
        Claim::Same(a, b) => format!("same {a} = {b}"),
        Claim::NotSame(a, b) => format!("not same {a} = {b}"),
    }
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
        let text = format!("{}{atom}.", if neg { "not " } else { "" }, atom = atom.text());
        out.push(Expect { neg, atom, text, line });
    }
    Ok(out)
}

/// The text of a contribution file (spec 3.3): UTF-8, with a byte-order mark at its start ignored, and no control
/// characters but newline (or carriage return and newline) and tab.
fn decode(bytes: &[u8]) -> Result<&str, Malformed> {
    let bytes = bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes);
    let utf8 = "contributions are UTF-8 text: save the file as UTF-8 (in Windows PowerShell 5.1, -Encoding utf8)";
    if bytes.starts_with(b"\xff\xfe") || bytes.starts_with(b"\xfe\xff") {
        return bad(0, format!("the file is UTF-16, not UTF-8; {utf8}"));
    }
    let line = |at: usize| 1 + bytes[..at].iter().filter(|b| **b == b'\n').count();
    let text = std::str::from_utf8(bytes).map_err(|e| Malformed {
        line: line(e.valid_up_to()),
        msg: format!(
            "the file is not UTF-8 (byte 0x{:02x} here); it was probably saved in a Windows code page; {utf8}",
            bytes[e.valid_up_to()]
        ),
    })?;
    for (i, c) in text.char_indices().filter(|(_, c)| crate::text::control(*c)) {
        if c == '\r' && bytes.get(i + 1) == Some(&b'\n') {
            continue;
        }
        let nul = if c == '\0' { " (a file saved as UTF-16 is full of them; contributions are UTF-8)" } else { "" };
        let kind = if c.is_control() { "control" } else { "invisible" };
        return bad(
            line(i),
            format!("{kind} character U+{:04X}{nul}: of these, only newline and tab may appear in a contribution", c as u32),
        );
    }
    Ok(text)
}

/// Attaches `%!` messages to the constraints directly after them (spec 3.1): a message belongs to a constraint parsed from
/// this section, the first statement of the line after it, and to nothing else; a message before anything else is an
/// error.
fn attach_messages(first: usize, body: &[&str], stmts: &mut [Src]) -> Result<(), Malformed> {
    let mut pending: Vec<&str> = vec![];
    let mut at = 0;
    for (i, l) in body.iter().enumerate() {
        let t = l.trim();
        if let Some(m) = t.strip_prefix("%!") {
            at = first + i;
            pending.push(m.trim());
        } else if !t.is_empty() && !pending.is_empty() {
            match stmts.iter_mut().find(|s| s.line == first + i) {
                Some(s) if matches!(s.stmt, Stmt::Constraint(..)) => s.msg = Some(pending.join(" ")),
                _ => break,
            }
            pending.clear();
        }
    }
    if pending.is_empty() {
        Ok(())
    } else {
        bad(at, "a %! message must be directly before the constraint of this contribution that it belongs to")
    }
}

/// Checks an artifact path (spec 3.4): relative, inside `artifacts/`, and of a small portable alphabet, so that it names
/// the same file on every platform and is never a file that a program reads as its own (`.gitattributes`, `.git/config`).
fn artifact_path(line: usize, path: &str) -> Result<(), Malformed> {
    let device = |p: &str| {
        let stem = p.split('.').next().unwrap_or(p).to_ascii_uppercase();
        let numbered = |n: &str| stem.strip_prefix(n).is_some_and(|d| matches!(d.as_bytes(), [b'1'..=b'9']));
        matches!(stem.as_str(), "CON" | "PRN" | "AUX" | "NUL") || numbered("COM") || numbered("LPT")
    };
    let why = if path.starts_with('/') {
        Some("is absolute")
    } else if !path.chars().all(|c| c.is_ascii_alphanumeric() || "-_./".contains(c)) {
        Some("contains a character other than ASCII letters, digits, - _ . and /")
    } else {
        path.split('/').find_map(|p| match p {
            "" => Some("has an empty component"),
            "." | ".." => Some("has a . or .. component"),
            p if p.starts_with('.') || p.ends_with('.') => Some("has a component that begins or ends with a dot"),
            // A name that begins with a hyphen reads as an option to a program given the file names.
            p if p.starts_with('-') => Some("has a component that begins with a hyphen"),
            p if device(p) => Some("has a component that is a device name on Windows"),
            _ => None,
        })
    };
    match why {
        Some(w) => bad(
            line,
            format!(
                "artifact path {} {w}: artifact paths are relative, stay inside artifacts/, and name the same file on every platform",
                crate::text::quoted(path)
            ),
        ),
        None => Ok(()),
    }
}

fn term_text(t: &Term) -> String {
    t.text()
}

/// Parses a contribution file. `file` names it in kernel messages.
pub fn parse(file: &str, bytes: &[u8]) -> Result<Contribution, Malformed> {
    let text = decode(bytes)?;
    let lines: Vec<&str> = text.split('\n').map(|l| l.strip_suffix('\r').unwrap_or(l)).collect();
    // Directive positions.
    // `@by` lines belong to the section they are in (spec 3).
    let dirs: Vec<usize> = (0..lines.len()).filter(|&i| lines[i].starts_with('@') && !lines[i].starts_with("@by")).collect();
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
        date: String::new(),
        sections: vec![],
    };
    let mut seen_keys = vec![];
    for (k, &d) in dirs.iter().enumerate() {
        let end = dirs.get(k + 1).copied().unwrap_or(lines.len());
        let body = &lines[d + 1..end];
        let line = d + 1;
        let attributable = matches!(lines[d].split_whitespace().next(), Some("@in" | "@proposed" | "@claims"));
        if let Some(j) = body.iter().position(|l| l.starts_with("@by")).filter(|_| !attributable) {
            return bad(line + 1 + j, "@by is allowed only inside @in, @proposed and @claims sections");
        }
        let (by_body, attrs) = if attributable { take_by(line + 1, body)? } else { (vec![], vec![]) };
        let by_lines: Vec<&str> = by_body.iter().map(String::as_str).collect();
        let attribute = |mut v: Vec<Src>| {
            for s in v.iter_mut() {
                s.by = attr_at(&attrs, s.line);
            }
            v
        };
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
                        "date" if is_date(&val) => c.date = val,
                        "date" => return bad(line + 1 + j, "date must be YYYY-MM-DD"),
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
            "@in" | "@proposed" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                let mut stmts = attribute(view_block(file, line + 1, &by_lines)?);
                attach_messages(line + 1, &by_lines, &mut stmts)?;
                c.sections.push(if toks[0] == "@in" {
                    Section::In { cont, stmts, excludes: vec![], line }
                } else {
                    Section::Proposed { cont, stmts, line }
                });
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
            "@continuity" if toks.len() >= 4 && toks[2] == "from" && (toks.len() == 4 || toks[4] == "merges") => {
                if !blank_body() {
                    return bad(line, "@continuity takes no body");
                }
                let name = ident(line, toks[1], "continuity")?;
                let parent = ident(line, toks[3], "continuity")?;
                let mut merges = vec![];
                if toks.len() > 4 {
                    for e in toks[5..].join(" ").split(',').map(str::trim) {
                        merges.push(ident(line, e, "continuity")?);
                    }
                }
                c.sections.push(Section::Continuity { name, parent, merges, line });
            }
            "@carry" if toks.len() == 2 => {
                let strand = ident(line, toks[1], "continuity")?;
                let cont = match c.sections.last() {
                    Some(Section::In { cont, .. } | Section::Carry { cont, .. }) => cont.clone(),
                    _ => return bad(line, "@carry must follow the @in section of the merged continuity it carries into"),
                };
                let stmts = view_block(file, line + 1, body)?;
                if let Some(s) = stmts.iter().find(|s| !matches!(s.stmt, Stmt::Fact(_))) {
                    return bad(s.line, "@carry lists facts only");
                }
                c.sections.push(Section::Carry { cont, strand, stmts, line });
            }
            "@proposed-retract" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                c.sections.push(Section::ProposedRetract { cont, stmts: view_block(file, line + 1, body)?, line });
            }
            "@retract" if toks.len() == 2 => {
                let cont = ident(line, toks[1], "continuity")?;
                c.sections.push(Section::Retract { cont, stmts: view_block(file, line + 1, body)?, line });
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
                let mut claims = vec![];
                for (l, text) in split_statements(line + 1, &by_lines)? {
                    if text.starts_with("entity ") || text.starts_with("entity\t") {
                        let src = format!("{}{text}.\n", "\n".repeat(l.saturating_sub(1)));
                        match syntax::parse_view(file, src.as_bytes()).map_err(kernel_err)?.as_slice() {
                            [x] => match &x.stmt {
                                Stmt::Entity(e, sort) => entities.push((e.clone(), sort.clone(), l)),
                                _ => return bad(l, "expected an entity declaration"),
                            },
                            _ => return bad(l, "expected one entity declaration"),
                        }
                        continue;
                    }
                    let denied = text.strip_prefix("not").filter(|r| r.starts_with(char::is_whitespace)).map(str::trim_start);
                    let identity = denied.unwrap_or(&text);
                    let claim = if identity.starts_with("same ") || identity.starts_with("same\t") {
                        let src = format!("{}{identity}.\n", "\n".repeat(l.saturating_sub(1)));
                        match syntax::parse_view(file, src.as_bytes()).map_err(kernel_err)?.as_slice() {
                            [x] => match &x.stmt {
                                Stmt::Same(a, b) if denied.is_some() => Claim::NotSame(a.clone(), b.clone()),
                                Stmt::Same(a, b) => Claim::Same(a.clone(), b.clone()),
                                _ => return bad(l, "expected an identity line, same e1 = e2 or not same e1 = e2"),
                            },
                            _ => return bad(l, "expected one identity line, same e1 = e2 or not same e1 = e2"),
                        }
                    } else {
                        claim_line(file, l, &text)?
                    };
                    claims.push(ClaimLine { text: claim_text(&claim), claim, line: l, by: attr_at(&attrs, l) });
                }
                c.sections.push(Section::Claims { set, cont, standing, entities, lines: claims, line });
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
                let goals = proofs
                    .iter()
                    .map(|p| (p.name.clone(), format!("{}{}", if p.violation { "violation " } else { "" }, p.goal.text())))
                    .collect();
                c.sections.push(Section::Proof { cont, text: String::from_utf8(src).unwrap_or_default(), goals, line });
            }
            "@artifact" if toks.len() >= 4 && toks[2] == "stance" => {
                if !blank_body() {
                    return bad(line, "@artifact takes no body");
                }
                let path = toks[1].to_string();
                artifact_path(line, &path)?;
                let same = |s: &Section| matches!(s, Section::Artifact { path: p, .. } if p.to_lowercase() == path.to_lowercase());
                if c.sections.iter().any(same) {
                    return bad(line, format!("artifact path {path} is listed twice, or differs from another only by case"));
                }
                let stance = match &toks[3..] {
                    ["narration"] => Stance::Narration,
                    ["in-world", s] => Stance::InWorld(ident(line, s, "claim set")?),
                    _ => return bad(line, "stance is 'narration' or 'in-world S'"),
                };
                c.sections.push(Section::Artifact { path, stance, line });
            }
            "@adopts" if toks.len() == 2 => {
                if !blank_body() {
                    return bad(line, "@adopts takes no body");
                }
                let Some(entry) = toks[1].parse::<u32>().ok().filter(|&n| n > 0) else { return bad(line, "@adopts needs an entry number") };
                c.sections.push(Section::Adopts { entry, line });
            }
            "@retire" if toks.len() == 2 => {
                if !blank_body() {
                    return bad(line, "@retire takes no body");
                }
                c.sections.push(Section::Retire { cont: ident(line, toks[1], "continuity")?, line });
            }
            "@telling" if toks.len() == 2 => {
                let name = ident(line, toks[1], "telling rule")?;
                let (mut text, mut forbid) = (None, vec![]);
                for (j, l) in body.iter().enumerate() {
                    let t = l.trim();
                    if t.is_empty() || t.starts_with('%') {
                        continue;
                    }
                    match t.split_once(':').map(|(k, v)| (k.trim(), v.trim())) {
                        Some(("text", v)) if text.is_none() && !v.is_empty() => text = Some(v.to_string()),
                        Some(("forbid", v)) => {
                            let v = v.strip_prefix('"').and_then(|x| x.strip_suffix('"')).unwrap_or(v).trim();
                            if v.is_empty() || !v.chars().any(|ch| ch.is_alphanumeric()) {
                                return bad(line + 1 + j, "forbid: needs a phrase with at least one letter or digit");
                            }
                            forbid.push(v.to_string());
                        }
                        _ => return bad(line + 1 + j, "a telling rule has one 'text:' line and any number of 'forbid:' lines"),
                    }
                }
                let Some(text) = text else { return bad(line, "@telling needs a 'text:' line") };
                c.sections.push(Section::Telling { name, text, forbid, line });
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
        let Section::In { stmts, .. } = &c.sections[0] else { panic!() };
        assert_eq!(stmts[0].msg.as_deref(), Some("{X} is bad."));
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
    fn parses_claim_lines_attributions_and_new_directives() {
        let src = "@contribution\ntitle: T\nauthor: agent:a\nbase: 3\ndate: 2019-03-02\n\n@claims s in trunk\n@by agent:a on 2019-04-01 at the table\n\
                   not p(a).\np(a) or q(b) or r(c).\np(a) if q(b), not r(c).\nor(a).\n@in trunk\np(a).\n@by agent:a on 2020-01-01\nq(b).\n\
                   @proposed trunk\nr(c).\n@adopts 2\n@retire unburnt\n@telling no_name\ntext: Nobody names the bell.\nforbid: Bell of Ommer\n";
        let c = parse("t", src.as_bytes()).unwrap();
        assert_eq!(c.date, "2019-03-02");
        let Section::Claims { lines, .. } = &c.sections[0] else { panic!() };
        let texts: Vec<&str> = lines.iter().map(|l| l.text.as_str()).collect();
        assert_eq!(texts, ["not p(a)", "p(a) or q(b) or r(c)", "p(a) if q(b), not r(c)", "or(a)"]);
        assert_eq!(lines[0].by.as_ref().unwrap().note, "at the table");
        let Section::In { stmts, .. } = &c.sections[1] else { panic!() };
        assert!(stmts[0].by.is_none());
        assert_eq!(stmts[1].by.as_ref().unwrap().date, "2020-01-01");
        assert!(matches!(&c.sections[2], Section::Proposed { stmts, .. } if stmts.len() == 1));
        assert!(matches!(&c.sections[3], Section::Adopts { entry: 2, .. }));
        assert!(matches!(&c.sections[4], Section::Retire { cont, .. } if cont == "unburnt"));
        assert!(matches!(&c.sections[5], Section::Telling { forbid, .. } if forbid == &["Bell of Ommer"]));
        let e = |s: &str| parse("t", s.as_bytes()).unwrap_err().to_string();
        let h = "@contribution\ntitle: x\nauthor: a\nbase: 1\n";
        assert!(e(&format!("{h}@claims s in trunk\np(X).\n")).contains("ground"));
        assert!(e(&format!("{h}@claims s in trunk\nnot p(a) or q(b).\n")).contains("negated"));
        assert!(e(&format!("{h}@expect trunk\n@by a on 2020-01-01\np(a).\n")).contains("@by is allowed only"));
        assert!(e(&format!("{h}@in trunk\n@by a on 2020-13-01\np(a).\n")).contains("@by takes"));
        assert!(e(&format!("{h}date: yesterday\n")).contains("date"));
        assert!(e(&format!("{h}@telling t\nforbid: x\n")).contains("text:"));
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
