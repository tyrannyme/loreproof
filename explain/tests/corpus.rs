//! Runs every case in `tests/cases` through `lpx check --json` and compares its output, whole, with `expected.txt`.
//!
//! A case is a directory with `.lore` files (passed in name order), an optional `witness`, an optional `choices` file,
//! optional extra `args` and `expected.txt`. `check` runs with `--dump` when the expected output has a `facts` key. The
//! exit status must follow from the status. Which derivation a justification reports is unspecified (explain spec 2);
//! the cases are small enough to have one, or the one the explainer finds first.
use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases");
    let mut cases: Vec<_> = fs::read_dir(&root).unwrap().map(|e| e.unwrap().path()).collect();
    cases.sort();
    let mut failures = vec![];
    for case in &cases {
        let mut lore: Vec<_> =
            fs::read_dir(case).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "lore")).collect();
        lore.sort();
        let want = fs::read_to_string(case.join("expected.txt")).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_lpx"));
        cmd.args(["check", "--json"]);
        for opt in ["witness", "choices"] {
            if case.join(opt).exists() {
                cmd.arg(format!("--{opt}")).arg(case.join(opt));
            }
        }
        if want.contains("\"facts\": ") {
            cmd.arg("--dump");
        }
        if let Ok(args) = fs::read_to_string(case.join("args")) {
            cmd.args(args.split_whitespace());
        }
        let out = cmd.args(&lore).output().unwrap();
        let got = String::from_utf8_lossy(&out.stdout).into_owned();
        let status = |s: &str| want.contains(&format!("\"status\": \"{s}\""));
        let code = if status("error") {
            2
        } else if status("violations") {
            1
        } else {
            0
        };
        if got != want || out.status.code() != Some(code) {
            failures.push(format!("{}: exit {:?}, expected {code}\n--- got\n{got}--- expected\n{want}", case.display(), out.status.code()));
        }
    }
    assert!(failures.is_empty(), "{} of {} cases failed:\n{}", failures.len(), cases.len(), failures.join("\n"));
    assert!(cases.len() >= 20, "the corpus has only {} cases", cases.len());
}

/// Usage errors print to standard error only and exit with status 2; without `--json`, `lpx check` prints what
/// `lpk check` prints.
#[test]
fn usage_and_text() {
    let case = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/json_seen_nodes/view.lore");
    let v = case.to_str().unwrap();
    for args in [&[][..], &["check"], &["verify-proof", "--proof", v, v], &["check", "--bogus", v], &["check", v, "--max-work"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_lpx")).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty() && !out.stderr.is_empty(), "{args:?}");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_lpx")).args(["check", "--dump", v]).output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text, "status violations\nviolation c(3)\nfact e(1,2)\nfact e(2,3)\nfact t(1,2)\nfact t(1,3)\nfact t(2,3)\n");
}

/// Help and versions go to standard output and exit with status 0; an argument that is not UTF-8 is a usage error.
#[test]
fn help_version_and_arguments() {
    for a in ["--help", "-h", "help"] {
        let out = Command::new(env!("CARGO_BIN_EXE_lpx")).arg(a).output().unwrap();
        assert!(out.status.success() && out.stdout.starts_with(b"usage: lpx") && out.stderr.is_empty(), "{a}");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_lpx")).arg("--version").output().unwrap();
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("explain specification"));
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let name = std::ffi::OsStr::from_bytes(b"v\xff.lore");
        let out = Command::new(env!("CARGO_BIN_EXE_lpx")).arg("check").arg(name).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
    }
}
