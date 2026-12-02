//! `lpk`, the kernel's command line (spec 5).
#![forbid(unsafe_code)]
use loreproof_kernel::{check, load, output, verify, verify_under, Error, DEFAULT_MAX_WORK};
use std::io::Write;

const USAGE: &str =
    "usage: lpk check [--witness FILE] [--choices FILE] [--dump] [--max-work N] FILE...\n       lpk verify-proof --proof FILE [--choices FILE] FILE...\n       lpk --version\n       lpk --help";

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

fn borrow(f: &Option<(String, Vec<u8>)>) -> Option<(&str, &[u8])> {
    f.as_ref().map(|(n, b)| (n.as_str(), b.as_slice()))
}

fn main() {
    let args: Result<Vec<String>, _> = std::env::args_os().skip(1).map(std::ffi::OsString::into_string).collect();
    let Ok(args) = args else {
        eprintln!("an argument is not valid UTF-8");
        usage()
    };
    match args.first().map(String::as_str) {
        Some("--help" | "-h" | "help") => {
            println!("{USAGE}");
            return;
        }
        Some("--version") => {
            println!("lpk {} (kernel specification {})", env!("CARGO_PKG_VERSION"), loreproof_kernel::VERSION);
            return;
        }
        _ => {}
    }
    let cmd = args.first().map_or("", |s| s.as_str());
    let (mut files, mut witness, mut choices, mut proof, mut dump) = (vec![], None, None, None, false);
    let mut max_work = DEFAULT_MAX_WORK;
    let mut it = args.iter().skip(1);
    while let Some(a) = it.next() {
        match (cmd, a.as_str()) {
            ("check", "--witness") => witness = Some(it.next().unwrap_or_else(|| usage()).clone()),
            ("check" | "verify-proof", "--choices") => choices = Some(it.next().unwrap_or_else(|| usage()).clone()),
            ("check", "--dump") => dump = true,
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
        // On a view with choices, `--dump` needs `--choices`: the facts are those of one assignment (spec 5.2).
        if dump && choices.is_none() && view.as_ref().is_ok_and(|v| !v.choices().is_empty()) {
            usage();
        }
        let r = view.as_ref().map_err(Error::clone).and_then(|view| {
            let (w, c) = (witness.as_deref().map(read).transpose()?, choices.as_deref().map(read).transpose()?);
            check(view, borrow(&w), borrow(&c), max_work)
        });
        (output::check_text(r.as_ref(), dump), output::check_exit(r.as_ref()))
    } else {
        let r = (|| {
            let view = load(&read_all(&files)?)?;
            let c = choices.as_deref().map(read).transpose()?;
            let (name, src) = read(proof.as_deref().unwrap_or_default())?;
            match borrow(&c) {
                Some(c) => verify_under(&view, c, &name, &src),
                None => Ok((vec![], verify(&view, &name, &src)?)),
            }
        })();
        (output::proofs_text(&r), output::proofs_exit(&r))
    };
    let _ = std::io::stdout().write_all(text.as_bytes());
    std::process::exit(code)
}
