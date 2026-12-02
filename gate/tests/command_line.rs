//! The command line (system spec 14): help, versions, exit statuses, and arguments that are refused rather than ignored.
mod common;
use common::*;
use std::process::Command;

#[test]
fn help_prints_the_usage_and_exits_0() {
    for a in [&["--help"][..], &["-h"], &["help"], &["submit", "--help"]] {
        let o = lp(a);
        assert_eq!(o.code, 0, "{a:?}");
        assert!(o.stdout.starts_with("usage:") && o.stderr.is_empty(), "{a:?}: {}{}", o.stdout, o.stderr);
    }
    let o = lp(&["--help"]);
    assert!(o.has("exit status"), "{}", o.stdout);
    assert!(!o.has("small-limits"));
    // No command is still a usage error.
    assert_eq!(lp(&[]).code, 2);
}

#[test]
fn exit_statuses_tell_a_missing_world_and_a_locked_one_apart() {
    let (s, w) = tiny("exit_codes", TINY);
    let f = contribution(&s, "ok", "agent:m", "@in trunk\nentity dee : person.\n");
    let none = s.join("nowhere");
    let none = none.to_str().unwrap();
    for a in [
        &["status", none][..],
        &["check", none, &f],
        &["submit", none, &f, "--as", "agent:m"],
        &["query", none, "died(P, T)"],
        &["replay", none],
        &["replay", none, "--write"],
        &["attest", none, "1", "--artifact", "x", "--telling", "y", "--as", "reviewer:r"],
        &["review", none, "p1", "--as", "owner", "approve"],
    ] {
        assert_eq!(lp(a).code, 4, "{a:?}: {}", lp(a).stderr);
    }
    let lock = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(format!("{w}/.lock")).unwrap();
    lock.lock().unwrap();
    let o = lp(&["submit", &w, &f, "--as", "agent:m", "--lock-wait", "0"]);
    assert_eq!(o.code, 5, "{}{}", o.stdout, o.stderr);
    assert_eq!(lp(&["replay", &w, "--write", "--lock-wait", "0"]).code, 5);
    drop(lock);
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m", "--lock-wait", "0"]).code, 0);
}

#[test]
fn arguments_that_cannot_be_used_are_usage_errors() {
    let (_, w) = tiny("bad_arguments", TINY);
    let max = u64::MAX.to_string();
    for a in [
        &["replay", &w, "--write", "--lock-wait", &max][..],
        &["status", &w, "--lock-wait", &max],
        &["brief", &w, "ann", "--at", "99999999999999999999"],
        &["brief", &w, "ann", "--at", "soon"],
        &["status", &w, "--in", "nosuch"],
        &["status", &w, "--prove"],
        &["query", &w, "died(P, T)", "--as", "owner"],
        &["explain", &w, "x("],
        &["why-not", &w, "x("],
        &["prove", &w, "x("],
        &["query", &w, "x("],
        &["explain", &w, "nope(ann)"],
        &["why-not", &w, "nope(ann)"],
        &["prove", &w, "nope(ann)"],
        &["explain", &w, "died(ann, 3)", "--in", "nosuch"],
        &["query", &w, "died(P, T)", "--in", "nosuch"],
    ] {
        let o = lp(a);
        assert_eq!(o.code, 2, "{a:?}: {}{}", o.stdout, o.stderr);
    }
    assert_eq!(lp(&["brief", &w, "ann", "--at", "-5"]).code, 0);
    // A declared predicate and an entity that nobody declared: an answer, not an error.
    assert_eq!(lp(&["why-not", &w, "died(nobody, 3)"]).code, 0);
    assert_eq!(lp(&["explain", &w, "died(nobody, 3)"]).code, 1);
}

#[cfg(unix)]
#[test]
fn an_argument_that_is_not_utf8_is_a_usage_error() {
    use std::os::unix::ffi::OsStrExt;
    let o = Command::new(env!("CARGO_BIN_EXE_loreproof")).arg("status").arg(std::ffi::OsStr::from_bytes(b"w\xff")).output().unwrap();
    assert_eq!(o.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&o.stderr).contains("not valid UTF-8"));
}
