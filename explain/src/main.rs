//! `lpx`, the explainer's command line: `lpk check` with the same files and options, plus `--json` (explain spec 1).
#![forbid(unsafe_code)]
use loreproof_explain::check_json;
use loreproof_kernel::{check, load, output, Error, DEFAULT_MAX_WORK};
use std::io::Write;

const USAGE: &str =
    "usage: lpx check [--witness FILE] [--choices FILE] [--dump] [--json] [--max-work N] FILE...\n       lpx --version\n       lpx --help";

fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2)
}

fn read(path: &str) -> Result<(String, Vec<u8>), Error> {
    std::fs::read(path).map(|b| (path.to_string(), b)).map_err(|e| Error::at("io", path, 0, e.to_string()))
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
            println!(
                "lpx {} (explain specification {}, kernel specification {})",
                env!("CARGO_PKG_VERSION"),
                loreproof_explain::VERSION,
                loreproof_kernel::VERSION
            );
            return;
        }
        _ => {}
    }
    if args.first().map(String::as_str) != Some("check") {
        usage();
    }
    let (mut files, mut witness, mut choices, mut dump, mut json, mut max_work) = (vec![], None, None, false, false, DEFAULT_MAX_WORK);
    let mut it = args.iter().skip(1);
    while let Some(a) = it.next() {
        match a.as_str() {
            "--witness" => witness = Some(it.next().unwrap_or_else(|| usage()).clone()),
            "--choices" => choices = Some(it.next().unwrap_or_else(|| usage()).clone()),
            "--dump" => dump = true,
            "--json" => json = true,
            "--max-work" => max_work = it.next().and_then(|n| n.parse().ok()).unwrap_or_else(|| usage()),
            s if s.starts_with("--") => usage(),
            _ => files.push(a.clone()),
        }
    }
    if files.is_empty() {
        usage();
    }
    let view = files.iter().map(|p| read(p)).collect::<Result<Vec<_>, _>>().and_then(|f| load(&f));
    // On a view with choices, `--dump` needs `--choices`: the facts are those of one assignment (kernel spec 5.2).
    if dump && choices.is_none() && view.as_ref().is_ok_and(|v| !v.choices().is_empty()) {
        usage();
    }
    let r = view.as_ref().map_err(Error::clone).and_then(|view| {
        let (w, c) = (witness.as_deref().map(read).transpose()?, choices.as_deref().map(read).transpose()?);
        check(view, borrow(&w), borrow(&c), max_work)
    });
    let (text, code) =
        if json { check_json(&r, dump, max_work) } else { (output::check_text(r.as_ref(), dump), output::check_exit(r.as_ref())) };
    let _ = std::io::stdout().write_all(text.as_bytes());
    std::process::exit(code)
}
