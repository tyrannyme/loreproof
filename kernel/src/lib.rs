//! Loreproof kernel: checks a world view for constraint violations under a witness, and verifies proof
//! certificates, as specified in `docs/kernel-spec.md`. Standard library only. Explanations are not made here; the
//! model and the view give what an explainer needs to rebuild them (`docs/explain-spec.md`).
#![forbid(unsafe_code)]

mod check;
mod eval;
pub mod output;
mod proof;
pub mod syntax;
pub mod witness;

pub use check::{sum, Dom, Pred, RAtom, RLit, Rule, Side, Sign, Symbol, Ty, Val, View, ON_CHOICE, ON_UNKNOWN, T};
pub use eval::Model;
pub use proof::Verdict;
pub use syntax::{Kind, Marking};

/// The version of `docs/kernel-spec.md` that this kernel implements.
pub const VERSION: &str = "2.0";

/// The default work budget of `check` (spec 5.2, `--max-work`).
pub const DEFAULT_MAX_WORK: u64 = 2_000_000_000;

/// The facts a check holds at once may count as at most its work budget divided by this (spec 5.2).
const HELD: u64 = 5;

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
    let mut stmts = vec![];
    for (name, src) in files {
        stmts.extend(syntax::parse_view(name, src)?);
    }
    View::new(stmts)
}

/// A violated constraint, or a satisfied `unreachable` statement: its name, its arguments and atom as canonical texts,
/// and its predicate and row in the model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub constraint: String,
    pub args: Vec<String>,
    pub atom: String,
    pub pred: usize,
    pub row: u32,
}

/// What a check reports (spec 3.5, 5.2): the model and violations under one choice assignment, and whether that
/// result stands for every assignment.
pub struct Checked<'v> {
    /// The model under the witness and the reported choice assignment, which `Model::choices` gives.
    pub model: Model<'v>,
    /// The violations under that assignment, sorted by atom.
    pub violations: Vec<Violation>,
    /// Every choice assignment was checked and no reachable one yields a violation (`choices all`). The model is then
    /// that of the last assignment, which for a view without choices is its only one.
    pub all: bool,
    /// The `unreachable` heads satisfied under the reported assignment, sorted. Not empty only when a choices file gives
    /// an assignment that is not reachable (status `unreachable`); `violations` is then empty.
    pub unreachable: Vec<Violation>,
    /// How many of the assignments evaluated are reachable (spec 3.5): all of them in a view without choices.
    pub reachable: u64,
    /// How many assignments the check covers: the product of the choices' domain sizes, or 1 with a choices file.
    pub assignments: u64,
}

/// How a check evaluates choice assignments; both give the same result (spec 3.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// Evaluates once what no choice can affect, and the rest under each assignment.
    Reuse,
    /// Evaluates everything afresh under each assignment.
    Afresh,
}

/// Checks a view under a witness file `(name, contents)`, or none (spec 3), with `Strategy::Reuse`.
pub fn check<'v>(
    view: &'v View,
    witness: Option<(&str, &[u8])>,
    choices: Option<(&str, &[u8])>,
    max_work: u64,
) -> Result<Checked<'v>, Error> {
    check_with(view, witness, choices, max_work, Strategy::Reuse)
}

/// Checks a view under a witness file `(name, contents)`, or none (spec 3). Without a choices file, every choice
/// assignment is evaluated in the order of spec 3.5 until the first reachable one that yields a violation; with one,
/// only the assignment it gives. Errors end the check. The work budget is shared by all the assignments evaluated.
pub fn check_with<'v>(
    view: &'v View,
    witness: Option<(&str, &[u8])>,
    choices: Option<(&str, &[u8])>,
    max_work: u64,
    strategy: Strategy,
) -> Result<Checked<'v>, Error> {
    let (name, src) = witness.unwrap_or(("(no witness file)", b""));
    let mut vals: Vec<Val> = witness::assign(view, name, src, false)?.into_iter().map(Option::unwrap_or_default).collect();
    let order = view.choices();
    // The values that each choice takes, in order: the one given, or its whole domain.
    let (doms, assignments): (Vec<Vec<Val>>, u64) = match choices {
        Some((name, src)) => {
            let given = witness::assign(view, name, src, true)?;
            (order.iter().map(|&c| given[c].into_iter().collect()).collect(), 1)
        }
        None => {
            let count = order.iter().try_fold(1, |n: u64, &c| n.checked_mul(view.syms()[c].dom.size()).filter(|&n| n <= MAX_ASSIGNMENTS));
            let Some(count) = count else { return Err(Error::new("resource", format!("more than {MAX_ASSIGNMENTS} choice assignments"))) };
            (order.iter().map(|&c| view.syms()[c].dom.values().collect()).collect(), count)
        }
    };
    // What no choice affects is evaluated once with `Reuse` (spec 3.5), and its constraints read once.
    let vary = |p: usize| strategy == Strategy::Afresh || view.depends(p) & ON_CHOICE != 0;
    let (fixed, varying) = (eval::Part::new(view, |p| !vary(p)), eval::Part::new(view, vary));
    // An odometer over `doms`: the last choice varies fastest, so assignments come in lexicographic order.
    let (mut fixed_heads, mut at, mut work, mut prev, mut reachable) = (None, vec![0; order.len()], max_work, None, 0);
    loop {
        for (j, &c) in order.iter().enumerate() {
            vals[c] = doms[j][at[j]];
        }
        // Each assignment evaluated costs one unit of work besides what evaluation counts, so the budget bounds the
        // enumeration even when no rule does any work (spec 3.5). An error names the assignment it arose under; the
        // status and code are those of spec 3.5 all the same. It is reported whether or not the assignment is reachable.
        let (model, mut heads) = eval::spend(&mut work, 1)
            .and_then(|()| eval::evaluate(view, prev.take(), &vals, &fixed, &varying, &mut work, max_work / HELD))
            .and_then(|model| {
                let mut room = model.room();
                let mut heads = model.heads(&varying.heads, &mut room)?;
                if fixed_heads.is_none() {
                    fixed_heads = Some(model.heads(&fixed.heads, &mut room)?);
                }
                heads.extend(fixed_heads.iter().flatten().cloned());
                Ok((model, heads))
            })
            .map_err(|e| {
                if order.is_empty() {
                    return e;
                }
                let a: Vec<String> = view.assignment(&vals).iter().map(|(k, v)| format!("{k}={v}")).collect();
                Error { msg: format!("{} (choices {})", e.msg, a.join(",")), ..e }
            })?;
        heads.sort_by(|a, b| a.atom.cmp(&b.atom));
        // An assignment under which an `unreachable` body holds is skipped; in a view without choices such a
        // statement is never evaluated (spec 2.3, 3.5).
        let (unreachable, mut violations): (Vec<Violation>, _) = heads.into_iter().partition(|v| view.preds()[v.pred].unreachable);
        if !unreachable.is_empty() {
            violations.clear();
        }
        reachable += u64::from(unreachable.is_empty());
        let next = (0..order.len()).rev().find(|&j| at[j] + 1 < doms[j].len());
        match next {
            Some(j) if violations.is_empty() => {
                at[j] += 1;
                at[j + 1..].fill(0);
                prev = Some(model);
            }
            _ if !violations.is_empty() || choices.is_some() => {
                return Ok(Checked { model, violations, all: false, unreachable, reachable, assignments })
            }
            _ if reachable == 0 => return Err(Error::new("unreachable", "no choice assignment is reachable".into())),
            _ => return Ok(Checked { model, violations, all: true, unreachable: vec![], reachable, assignments }),
        }
    }
}

/// Parses a proof file and verifies each of its proofs against the view, in file order.
pub fn verify(view: &View, file: &str, src: &[u8]) -> Result<Vec<(String, Verdict)>, Error> {
    Ok(proof::verify(view, &syntax::parse_proofs(file, src)?))
}

/// Verifies a proof file under the one choice assignment of a choices file `(name, contents)` (spec 4.4): each choice,
/// in the view and in the proofs, is replaced by its value, and the proofs are verified against the resulting view.
/// Returns the assignment, as `Model::choices` gives it, and each proof's verdict in file order.
pub fn verify_under(view: &View, choices: (&str, &[u8]), file: &str, src: &[u8]) -> Result<Proved, Error> {
    let given = witness::assign(view, choices.0, choices.1, true)?;
    let fixed = View::new(witness::fix_view(view, &given)?)?;
    let proofs =
        syntax::parse_proofs(file, src)?.iter().map(|p| witness::fix_proof(view, &given, p, file)).collect::<Result<Vec<_>, _>>()?;
    let vals: Vec<Val> = given.into_iter().map(Option::unwrap_or_default).collect();
    Ok((view.assignment(&vals), proof::verify(&fixed, &proofs)))
}

/// The result of `verify-proof`: the choice assignment given (empty without one), and each proof's name and verdict.
pub type Proved = (Vec<(String, String)>, Vec<(String, Verdict)>);

#[cfg(test)]
pub(crate) fn load_str(src: &str) -> Result<View, Error> {
    load(&[("t.lore".into(), src.as_bytes().to_vec())])
}

#[cfg(test)]
pub(crate) fn verify_str(view: &str, proofs: &str) -> Result<Vec<(String, Verdict)>, Error> {
    verify(&load_str(view)?, "p", proofs.as_bytes())
}

#[cfg(test)]
mod reuse_tests;
