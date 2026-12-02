//! Runs every case in `tests/cases` through `lpk` and compares its output with `expected.txt`.
//!
//! A case is a directory with `.lore` files (passed in name order), an optional `witness`, an optional `choices`
//! file, an optional `proof` (then `verify-proof` runs instead of `check`, with the `choices` file if there is one),
//! optional extra `args` and `expected.txt`. `check` runs with `--dump` when the expected output lists facts.
//! Messages are free text (spec 5.2, 5.4), so `error` lines compare by code and `invalid step` lines up to the step
//! number. The exit status must follow from the output. JSON output, with explanations, is the explainer's
//! (`explain/tests/cases`).
use std::fs;
use std::path::Path;
use std::process::Command;

fn normalize(s: &str) -> Vec<String> {
    s.lines()
        .map(|l| {
            if l.starts_with("error ") {
                l.split(' ').take(2).collect::<Vec<_>>().join(" ")
            } else if l.contains(" invalid step ") {
                l.split(':').next().unwrap_or(l).to_string()
            } else {
                l.to_string()
            }
        })
        .collect()
}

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
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_lpk"));
        if case.join("proof").exists() {
            cmd.arg("verify-proof").arg("--proof").arg(case.join("proof"));
            if case.join("choices").exists() {
                cmd.arg("--choices").arg(case.join("choices"));
            }
        } else {
            cmd.arg("check");
            for opt in ["witness", "choices"] {
                if case.join(opt).exists() {
                    cmd.arg(format!("--{opt}")).arg(case.join(opt));
                }
            }
            if want.lines().any(|l| l.starts_with("fact ")) {
                cmd.arg("--dump");
            }
            if let Ok(args) = fs::read_to_string(case.join("args")) {
                cmd.args(args.split_whitespace());
            }
        }
        let out = cmd.args(&lore).output().unwrap();
        let got = String::from_utf8_lossy(&out.stdout).into_owned();
        let want_status = |s: &str| want.contains(&format!("status {s}"));
        let code = if want_status("error") {
            2
        } else if want_status("violations") || want.contains(" invalid step ") {
            1
        } else {
            0
        };
        if normalize(&got) != normalize(&want) || out.status.code() != Some(code) {
            failures.push(format!("{}: exit {:?}, expected {code}\n--- got\n{got}--- expected\n{want}", case.display(), out.status.code()));
        }
    }
    assert!(failures.is_empty(), "{} of {} cases failed:\n{}", failures.len(), cases.len(), failures.join("\n"));
    assert!(cases.len() >= 60, "the corpus has only {} cases", cases.len());
}

/// Usage errors print to standard error only and exit with status 2 (spec 5.2).
#[test]
fn usage_errors() {
    let cases = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases");
    let (view, chosen) = (cases.join("ok_empty_view/view.lore"), cases.join("choices_file_dump"));
    let v = view.to_str().unwrap();
    let (cv, cf) = (chosen.join("view.lore"), chosen.join("choices"));
    let (cv, cf) = (cv.to_str().unwrap(), cf.to_str().unwrap());
    // `--dump` on a view with choices needs `--choices` (spec 5.2); with it, the case passes in `corpus`.
    let bad: [&[&str]; 14] = [
        &[],
        &["check"],
        &["frob", v],
        &["check", "--bogus", v],
        &["check", v, "--witness"],
        &["check", "--proof", v, v],
        &["verify-proof", v],
        &["verify-proof", "--proof", v, "--json", v],
        &["check", v, "--choices"],
        &["check", "--dump", cv],
        &["check", "--dump", "--json", "--witness", cf, cv],
        &["verify-proof", "--proof", v, "--witness", cf, v],
        &["verify-proof", "--proof", v, v, "--choices"],
        // JSON output is the explainer's since kernel specification 2.0.
        &["check", "--json", v],
    ];
    for args in bad {
        let out = Command::new(env!("CARGO_BIN_EXE_lpk")).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty() && !out.stderr.is_empty(), "{args:?}");
    }
}

/// Help and versions go to standard output and exit with status 0; an argument that is not UTF-8 is a usage error.
#[test]
fn help_version_and_arguments() {
    for a in ["--help", "-h", "help"] {
        let out = Command::new(env!("CARGO_BIN_EXE_lpk")).arg(a).output().unwrap();
        assert!(out.status.success() && out.stdout.starts_with(b"usage: lpk") && out.stderr.is_empty(), "{a}");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_lpk")).arg("--version").output().unwrap();
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("kernel specification"));
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let name = std::ffi::OsStr::from_bytes(b"v\xff.lore");
        let out = Command::new(env!("CARGO_BIN_EXE_lpk")).arg("check").arg(name).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
    }
}
