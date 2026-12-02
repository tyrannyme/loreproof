//! SETUP.md, every recipe in recipes/ and the contributor skill run as written, against the built `loreproof`.
//!
//! Each document runs in an empty scratch directory (the skill's after recipes/start-your-own-world.md) under `runs/gate-tests/recipes/`, top to bottom:
//! - `<!-- requires PATH -->` runs that document (a path from the repository root) first, in the same directory;
//! - `<!-- file NAME -->` before a fenced block writes the block to `NAME`;
//! - every ```sh block is run one command at a time with `bash`, the binary's directory first on `PATH`; a command is
//!   one line, or a line with a here-document up to its terminator. `# exit N` at the end of a command's first line is
//!   the exit status it must have (default 0); `<!-- not run -->` before a block skips it (downloads and builds);
//! - a ```text block that directly follows a ```sh block is that block's output, trimmed: each of its lines other
//!   than `...` must be a line of the output, in the same order.
//!
//! Run it with `cargo test --release -p loreproof --test recipes`; `RECIPES_ONLY=owner` runs only the documents whose
//! path contains `owner`. It runs on Linux and macOS; on Windows it is ignored, with the reason in the test output.
mod common;
use common::*;
use std::path::{Path, PathBuf};
use std::process::Command;

fn docs() -> Vec<PathBuf> {
    let r = root();
    let mut v = vec![r.join("SETUP.md")];
    let mut recipes: Vec<PathBuf> = std::fs::read_dir(r.join("recipes"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .collect();
    recipes.sort();
    v.extend(recipes);
    let skill = r.join("skills/loreproof-contributor");
    v.push(skill.join("SKILL.md"));
    v.push(skill.join("reference.md"));
    v
}

/// The fence that closes the block opened at line `open`.
fn close(lines: &[&str], open: usize) -> usize {
    (open + 1..lines.len()).find(|&j| lines[j] == "```").unwrap_or_else(|| panic!("unclosed fence at line {}", open + 1))
}

/// Splits an sh block into commands: one line each, or a line with `<<'EOF'` up to the line `EOF`.
fn commands(body: &[&str]) -> Vec<String> {
    let mut out = vec![];
    let mut i = 0;
    while i < body.len() {
        let l = body[i];
        if l.trim().is_empty() || l.trim_start().starts_with('#') {
            i += 1;
            continue;
        }
        if let Some(tag) = l.split("<<'").nth(1).and_then(|t| t.split('\'').next()) {
            let end = (i + 1..body.len()).find(|&j| body[j] == tag).expect("unterminated here-document");
            out.push(body[i..=end].join("\n"));
            i = end + 1;
        } else {
            out.push(l.to_string());
            i += 1;
        }
    }
    out
}

fn expected_status(cmd: &str) -> i32 {
    let first = cmd.lines().next().unwrap();
    first.rsplit_once("# exit ").map_or(0, |(_, n)| n.split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap())
}

fn run_doc(doc: &Path, dir: &Path, path_var: &str, counts: &mut (usize, usize)) {
    let text = std::fs::read_to_string(doc).unwrap_or_else(|e| panic!("{}: {e}", doc.display()));
    let name = doc.strip_prefix(root()).unwrap().display().to_string();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    let mut skip_next = false;
    while i < lines.len() {
        let l = lines[i];
        if let Some(req) = l.strip_prefix("<!-- requires ").and_then(|r| r.strip_suffix(" -->")) {
            run_doc(&root().join(req), dir, path_var, counts);
        } else if l == "<!-- not run -->" {
            skip_next = true;
        } else if let Some(file) = l.strip_prefix("<!-- file ").and_then(|r| r.strip_suffix(" -->")) {
            assert!(lines[i + 1].starts_with("```"), "{name}:{}: a file marker must precede a fence", i + 1);
            let end = close(&lines, i + 1);
            let p = dir.join(file);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, lines[i + 2..end].join("\n") + "\n").unwrap();
            i = end;
        } else if l == "```sh" {
            let end = close(&lines, i);
            if std::mem::take(&mut skip_next) {
                i = end + 1;
                continue;
            }
            let mut output = String::new();
            for cmd in commands(&lines[i + 1..end]) {
                let o = Command::new("bash").arg("-c").arg(&cmd).current_dir(dir).env("PATH", path_var).output().unwrap();
                let (code, out) = (
                    o.status.code().unwrap_or(-1),
                    format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)),
                );
                assert_eq!(code, expected_status(&cmd), "{name}:{}: {cmd}\n{out}", i + 1);
                output.push_str(&out);
                counts.0 += 1;
            }
            // The output shown after the block.
            let mut k = end + 1;
            while k < lines.len() && lines[k].trim().is_empty() {
                k += 1;
            }
            if k < lines.len() && lines[k] == "```text" {
                let tend = close(&lines, k);
                let got: Vec<&str> = output.lines().map(str::trim_end).collect();
                let mut at = 0;
                for want in &lines[k + 1..tend] {
                    if want.trim() == "..." {
                        continue;
                    }
                    let found = (at..got.len()).find(|&j| got[j] == want.trim_end());
                    let Some(j) = found else {
                        panic!("{name}:{}: shown output line not found in order: {want:?}\nactual output:\n{output}", k + 1)
                    };
                    at = j + 1;
                    counts.1 += 1;
                }
                i = tend;
            } else {
                i = end;
            }
        }
        i += 1;
    }
}

// The documents' commands are written for a Unix shell (here-documents, `sed`, `grep`, `cp -R`), which Windows does
// not provide; the README's PowerShell section covers the quick start there instead.
#[test]
#[cfg_attr(windows, ignore = "the recipes are commands for a Unix shell, which Windows does not provide")]
fn the_setup_guide_recipes_and_skill_run_as_written() {
    let bin = Path::new(env!("CARGO_BIN_EXE_loreproof")).parent().unwrap().to_path_buf();
    let path_var = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap_or_default());
    let mut total = (0, 0);
    let only = std::env::var("RECIPES_ONLY").unwrap_or_default();
    for doc in docs().into_iter().filter(|d| d.display().to_string().contains(&only)) {
        let stem = doc.strip_prefix(root()).unwrap().display().to_string().replace(['/', '.'], "-");
        let dir = scratch(&format!("recipes/{stem}"));
        let mut counts = (0, 0);
        // The skill is installed into other projects, so it carries no markers of its own: its examples run in the
        // world that the first recipe builds.
        if doc.starts_with(root().join("skills")) {
            run_doc(&root().join("recipes/start-your-own-world.md"), &dir, &path_var, &mut counts);
        }
        run_doc(&doc, &dir, &path_var, &mut counts);
        total.0 += counts.0;
        total.1 += counts.1;
    }
    assert!(!only.is_empty() || total.0 >= 60, "{} commands run, {} output lines matched", total.0, total.1);
}
