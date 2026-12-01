//! `lpk`, the kernel's command line (spec 5).
#![forbid(unsafe_code)]
use loreproof_kernel::{check, load, output, verify, Error, DEFAULT_MAX_WORK};
use std::io::Write;

const USAGE: &str =
    "usage: lpk check [--witness FILE] [--dump] [--json] [--max-work N] FILE...\n       lpk verify-proof --proof FILE FILE...";

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2)
}

fn read(path: &str) -> Result<(String, Vec<u8>), Error> {
    std::fs::read(path).map(|b| (path.to_string(), b)).map_err(|e| Error::at("io", path, 0, e.to_string()))
}

fn read_all(paths: &[String]) -> Result<Vec<(String, Vec<u8>)>, Error> {
    paths.iter().map(|p| read(p)).collect()
}

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1).map(|a| a.to_string_lossy().into_owned()).collect();
    let cmd = args.first().map_or("", |s| s.as_str());
    let (mut files, mut witness, mut proof, mut dump, mut json) = (vec![], None, None, false, false);
    let mut max_work = DEFAULT_MAX_WORK;
    let mut it = args.iter().skip(1);
    while let Some(a) = it.next() {
        match (cmd, a.as_str()) {
            ("check", "--witness") => witness = Some(it.next().unwrap_or_else(|| usage()).clone()),
            ("check", "--dump") => dump = true,
            ("check", "--json") => json = true,
            ("check", "--max-work") => max_work = it.next().and_then(|n| n.parse().ok()).unwrap_or_else(|| usage()),
            ("verify-proof", "--proof") => proof = Some(it.next().unwrap_or_else(|| usage()).clone()),
            (_, s) if s.starts_with("--") => usage(),
            _ => files.push(a.clone()),
        }
    }
    if files.is_empty() || !["check", "verify-proof"].contains(&cmd) || (cmd == "verify-proof") != proof.is_some() {
        usage();
    }
    let (text, code) = if cmd == "check" {
        let view = read_all(&files).and_then(|f| load(&f));
        let r = view.as_ref().map_err(Error::clone).and_then(|view| {
            let w = witness.as_deref().map(read).transpose()?;
            check(view, w.as_ref().map(|(n, b)| (n.as_str(), b.as_slice())), max_work)
        });
        (if json { output::check_json(&r, dump) } else { output::check_text(&r, dump) }, output::check_exit(&r))
    } else {
        let r = (|| {
            let view = load(&read_all(&files)?)?;
            let (name, src) = read(proof.as_deref().unwrap_or_default())?;
            verify(&view, &name, &src)
        })();
        (output::proofs_text(&r), output::proofs_exit(&r))
    };
    let _ = std::io::stdout().write_all(text.as_bytes());
    std::process::exit(code)
}
