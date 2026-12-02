//! Text output of `check` and `verify-proof`, and exit statuses (spec 5).
use crate::proof::Verdict;
use crate::{one_line, Checked, Error, Proved};

/// The result of a check, borrowed.
type R<'a, 'v> = Result<&'a Checked<'v>, &'a Error>;

/// The status of `check` (spec 5.2): `consistent`, `violations`, `unreachable` or `error`.
pub fn status(r: R) -> &'static str {
    match r {
        Err(_) => "error",
        Ok(c) if !c.unreachable.is_empty() => "unreachable",
        Ok(c) if c.violations.is_empty() => "consistent",
        Ok(_) => "violations",
    }
}

/// The assignment of the `choices` line (spec 5.2): `None` for a view without choices, empty for `all`.
pub fn choices(c: &Checked) -> Option<Vec<(String, String)>> {
    let a = c.model.choices();
    (!a.is_empty()).then(|| if c.all { vec![] } else { a })
}

/// The reachable and total assignment counts of the `reachable` line (spec 5.2): after `choices all`, in a view with
/// an `unreachable` statement.
pub fn reachable(c: &Checked) -> Option<(u64, u64)> {
    let any = c.model.view().preds().iter().any(|p| p.unreachable);
    (any && choices(c).is_some_and(|a| a.is_empty())).then_some((c.reachable, c.assignments))
}

/// Exit status of `check`: 0 consistent or unreachable (a single assignment that cannot occur violates nothing),
/// 1 violations, 2 error.
pub fn check_exit(r: R) -> i32 {
    match status(r) {
        "consistent" | "unreachable" => 0,
        "violations" => 1,
        _ => 2,
    }
}

/// The text output of `check` (spec 5.2), with every fact of the model when `dump` is set.
pub fn check_text(r: R, dump: bool) -> String {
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
