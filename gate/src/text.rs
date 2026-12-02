//! The canonical text of statements as written (kernel spec 5.1), which the kernel no longer prints: the printer is
//! the explainer's (`loreproof_explain::text`), and this trait lets the gate call it as a method.
//!
//! Also how the gate shows text that a contributor wrote (spec 3.3), and how it names a name that was mistyped.
use loreproof_kernel::syntax::{Atom, Lit, Stmt, Term};

/// Whether a character has no place in a contributor's text (spec 3.3): a control character other than newline and tab,
/// a line or paragraph separator, or a format character, which shows as nothing or reorders the text around it.
pub fn control(c: char) -> bool {
    (c.is_control() && c != '\n' && c != '\t')
        || matches!(c, '\u{ad}' | '\u{61c}' | '\u{180e}' | '\u{200b}'..='\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2060}'..='\u{2064}')
        || matches!(c, '\u{2066}'..='\u{206f}' | '\u{feff}' | '\u{fff9}'..='\u{fffb}' | '\u{e0000}'..='\u{e007f}')
}

/// Text that a contributor wrote (a title, message, summary or note), as the gate shows it: in double quotes, with
/// quotes, backslashes and control characters escaped, so that it can be neither mistaken for the gate's own words nor
/// end early.
pub fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            c if c.is_control() || control(c) => out.extend(c.escape_default()),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The edit distance between two names.
pub fn distance(a: &str, b: &str) -> usize {
    let (x, y): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut d: Vec<usize> = (0..=y.len()).collect();
    for i in 1..=x.len() {
        let mut prev = d[0];
        d[0] = i;
        for j in 1..=y.len() {
            let t = d[j];
            d[j] = (d[j] + 1).min(d[j - 1] + 1).min(prev + usize::from(x[i - 1] != y[j - 1]));
            prev = t;
        }
    }
    d[y.len()]
}

/// " (did you mean X?)" for the declared name nearest to a mistyped one: at most two edits away, and fewer edits than
/// half its length, the first in order on a tie; otherwise nothing.
pub fn did_you_mean<'a>(name: &str, declared: impl Iterator<Item = &'a str>) -> String {
    let near = declared.map(|d| (distance(name, d), d)).filter(|(n, _)| *n <= 2 && 2 * n < name.chars().count()).min();
    near.map(|(_, d)| format!(" (did you mean {d}?)")).unwrap_or_default()
}

pub trait Text {
    fn text(&self) -> String;
}

impl Text for Atom {
    fn text(&self) -> String {
        loreproof_explain::text::atom(self)
    }
}

impl Text for Term {
    fn text(&self) -> String {
        loreproof_explain::text::term(self)
    }
}

impl Text for Stmt {
    fn text(&self) -> String {
        loreproof_explain::text::stmt(self)
    }
}

impl Text for Lit {
    fn text(&self) -> String {
        loreproof_explain::text::lit(self)
    }
}
