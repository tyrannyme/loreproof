//! Loreproof kernel: checks a world view for constraint violations under a witness, and verifies proof
//! certificates, as specified in `docs/kernel-spec.md`. Standard library only.
#![forbid(unsafe_code)]

pub mod check;
pub mod eval;
pub mod justify;
pub mod output;
pub mod proof;
pub mod syntax;
pub mod witness;

pub use check::View;
pub use eval::Model;
pub use justify::{Flags, Justifier, Node, Tree, Violation};
pub use proof::Verdict;

/// The version of `docs/kernel-spec.md` that this kernel implements.
pub const VERSION: &str = "1.2";

/// The default work budget of `check` (spec 5.2, `--max-work`).
pub const DEFAULT_MAX_WORK: u64 = 2_000_000_000;

/// An error: its code (spec 5.2), the file and line it was found at (empty and 0 when unknown), and a one-line message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub code: &'static str,
    pub file: String,
    pub line: usize,
    pub msg: String,
}

/// The text with every control character replaced by `?`, so that it fits on one line (spec 5.2).
pub(crate) fn one_line(s: &str) -> String {
    s.chars().map(|c| if c.is_control() { '?' } else { c }).collect()
}

impl Error {
    /// An error with no position.
    pub fn new(code: &'static str, msg: String) -> Error {
        Error { code, file: String::new(), line: 0, msg: one_line(&msg) }
    }
    /// An error at a file and line (0: the whole file); the message is prefixed with them.
    pub fn at(code: &'static str, file: &str, line: usize, what: String) -> Error {
        let msg = if line > 0 { format!("{file}:{line}: {what}") } else { format!("{file}: {what}") };
        Error { code, file: file.to_string(), line, msg: one_line(&msg) }
    }
}

/// Parses and statically checks `(file name, contents)` pairs, concatenated, into a well-formed view.
pub fn load(files: &[(String, Vec<u8>)]) -> Result<View, Error> {
    let mut stmts = syntax::parse_view("<builtin>", check::PRELUDE.as_bytes())?;
    let builtin = stmts.len();
    for (name, src) in files {
        stmts.extend(syntax::parse_view(name, src)?);
    }
    check::check(stmts, builtin)
}

/// Checks a view under a witness file `(name, contents)`, or none, within a work budget; returns the model and its
/// violations, sorted. No justification is built: use a `Justifier` on the model for that.
pub fn check<'v>(view: &'v View, witness: Option<(&str, &[u8])>, max_work: u64) -> Result<(Model<'v>, Vec<Violation>), Error> {
    let (name, src) = witness.unwrap_or(("(no witness file)", b""));
    let model = eval::evaluate(view, witness::assign(view, name, src)?, max_work)?;
    let violations = justify::violations(&model);
    Ok((model, violations))
}

/// Parses a proof file and verifies each of its proofs against the view, in file order.
pub fn verify(view: &View, file: &str, src: &[u8]) -> Result<Vec<(String, Verdict)>, Error> {
    Ok(proof::verify(view, &syntax::parse_proofs(file, src)?))
}

#[cfg(test)]
pub(crate) fn load_str(src: &str) -> Result<View, Error> {
    load(&[("t.lore".into(), src.as_bytes().to_vec())])
}

#[cfg(test)]
pub(crate) fn verify_str(view: &str, proofs: &str) -> Result<Vec<(String, Verdict)>, Error> {
    verify(&load_str(view)?, "p", proofs.as_bytes())
}
