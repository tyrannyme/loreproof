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

pub use check::{Symbol, View};
pub use eval::Model;
pub use justify::{Flags, Justifier, Node, Tree, Violation};
pub use proof::Verdict;
pub use syntax::{Kind, Marking};

/// The version of `docs/kernel-spec.md` that this kernel implements.
pub const VERSION: &str = "1.3";

/// The default work budget of `check` (spec 5.2, `--max-work`).
pub const DEFAULT_MAX_WORK: u64 = 2_000_000_000;

/// The most choice assignments a check enumerates; more is the error `resource` (spec 3.5).
pub const MAX_ASSIGNMENTS: u64 = 1_000_000;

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

/// What a check reports (spec 3.5, 5.2): the model and violations under one choice assignment, and whether that
/// result stands for every assignment.
pub struct Checked<'v> {
    /// The model under the witness and the reported choice assignment, which `Model::choices` gives.
    pub model: Model<'v>,
    /// The violations under that assignment, sorted. No justification is built: use a `Justifier` on the model.
    pub violations: Vec<Violation>,
    /// Every choice assignment was checked and none yields a violation (`choices all`). The model is then that of the
    /// last assignment, which for a view without choices is its only one.
    pub all: bool,
}

/// Checks a view under a witness file `(name, contents)`, or none (spec 3). Without a choices file, every choice
/// assignment is evaluated in the order of spec 3.5 until the first that yields a violation; with one, only the
/// assignment it gives. Errors end the check. The work budget is shared by all the assignments evaluated.
pub fn check<'v>(
    view: &'v View,
    witness: Option<(&str, &[u8])>,
    choices: Option<(&str, &[u8])>,
    max_work: u64,
) -> Result<Checked<'v>, Error> {
    let (name, src) = witness.unwrap_or(("(no witness file)", b""));
    let mut vals: Vec<check::Val> = witness::assign(view, name, src, false)?.into_iter().map(Option::unwrap_or_default).collect();
    let order = view.choices();
    // The values that each choice takes, in order: the one given, or its whole domain.
    let doms: Vec<Vec<check::Val>> = match choices {
        Some((name, src)) => {
            let given = witness::assign(view, name, src, true)?;
            order.iter().map(|&c| vec![given[c].expect("a valid choices file assigns every choice")]).collect()
        }
        None => {
            let count = order.iter().try_fold(1, |n: u64, &c| n.checked_mul(view.syms[c].dom.size()).filter(|&n| n <= MAX_ASSIGNMENTS));
            if count.is_none() {
                return Err(Error::new("resource", format!("more than {MAX_ASSIGNMENTS} choice assignments")));
            }
            order.iter().map(|&c| view.syms[c].dom.values()).collect()
        }
    };
    // An odometer over `doms`: the last choice varies fastest, so assignments come in lexicographic order.
    let (mut at, mut work) = (vec![0; order.len()], max_work);
    loop {
        for (j, &c) in order.iter().enumerate() {
            vals[c] = doms[j][at[j]];
        }
        // Each assignment evaluated costs one unit of work besides what evaluation counts, so the budget bounds the
        // enumeration even when no rule does any work (spec 3.5). An error names the assignment it arose under; the
        // status and code are those of spec 3.5 all the same.
        let model = budget(&mut work).and_then(|()| eval::evaluate(view, vals.clone(), &mut work)).map_err(|e| {
            if order.is_empty() {
                return e;
            }
            let a: Vec<String> = view.assignment(&vals).iter().map(|(k, v)| format!("{k}={v}")).collect();
            Error { msg: format!("{} (choices {})", e.msg, a.join(",")), ..e }
        })?;
        let violations = justify::violations(&model);
        let next = (0..order.len()).rev().find(|&j| at[j] + 1 < doms[j].len());
        match next {
            Some(j) if violations.is_empty() => {
                at[j] += 1;
                at[j + 1..].fill(0);
            }
            _ => return Ok(Checked { model, all: violations.is_empty() && choices.is_none(), violations }),
        }
    }
}

/// Takes the unit of work that an assignment costs (spec 3.5), or fails with `resource` when none is left.
fn budget(work: &mut u64) -> Result<(), Error> {
    *work = work.checked_sub(1).ok_or_else(|| Error::new("resource", "work budget exceeded (see --max-work)".into()))?;
    Ok(())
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
