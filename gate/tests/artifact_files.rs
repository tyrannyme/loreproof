//! Artifact files (system spec 3.4, 11.1): names that mean the same on every platform, no symbolic links, and telling
//! rules that never call a text checked which they could not read.
mod common;
use common::*;

const WORLD: &str = "@contribution
title: W
author: owner
base: 0
summary: A world.

@in trunk
sort person.
entity al : person.
";

fn with(s: &std::path::Path, name: &str, path: &str, bytes: &[u8]) -> String {
    let d = s.join("artifacts");
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join(path), bytes).unwrap();
    contribution(s, name, "agent:m", &format!("@artifact {path} stance narration\n"))
}

#[test]
fn names_that_mean_something_else_on_some_platform_are_refused_on_every_one() {
    let (s, w) = tiny("artifact_names", WORLD);
    for (k, p) in [
        r"..\..\x",
        r"C:\x.md",
        "C:x.md",
        "a:b",
        "/etc/x",
        "../x",
        "a/../x",
        "./x",
        "a//b",
        "a/",
        "q?.md",
        "a*b",
        "a<b",
        "a>b",
        "a|b",
        "a\"b",
        "CON",
        "con.md",
        "Aux.tar.gz",
        "x/NUL",
        "nul.",
        "prn",
        "COM1",
        "com9.txt",
        "LPT3.md",
        "conin$",
        "trail.",
        "d./x",
        ".hidden",
        "-rf",
        "x/-n.md",
        ".git/config",
        ".gitignore",
        ".gitattributes",
        "x/.gitattributes",
        "git~1/config",
        "caf\u{e9}.md",
        "cafe\u{301}.md",
        "a%20b.md",
    ]
    .iter()
    .enumerate()
    {
        let f = contribution(&s, &format!("n{k}"), "agent:m", &format!("@artifact {p} stance narration\n"));
        let o = lp(&["check", &w, &f]);
        assert_eq!(o.code, 2, "{p}: {}{}", o.stdout, o.stderr);
        assert!(o.has("artifact path"), "{p}: {}", o.stderr);
    }
    for (k, p) in ["stories/a.md", "console.md", "com10.txt", "a.b.c", "Tale_2-b.md"].iter().enumerate() {
        std::fs::create_dir_all(s.join("artifacts/stories")).unwrap();
        let f = with(&s, &format!("g{k}"), p, b"text");
        let o = lp(&["submit", &w, &f, "--as", "agent:m"]);
        assert_eq!(o.code, 0, "{p}: {}{}", o.stdout, o.stderr);
    }
}

#[test]
fn two_paths_that_differ_only_by_case_are_refused() {
    let (s, w) = tiny("artifact_case", WORLD);
    let f = with(&s, "one", "Tale.md", b"text");
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m"]).code, 0);
    // The same path in a later entry is another file of that entry.
    let f = with(&s, "two", "Tale.md", b"text");
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m"]).code, 0);
    let f = with(&s, "three", "tale.md", b"text");
    let o = lp(&["submit", &w, &f, "--as", "agent:m"]);
    assert_eq!(o.code, 1, "{}{}", o.stdout, o.stderr);
    assert!(o.has("tale.md") && o.has("Tale.md") && o.has("only by case"), "{}", o.stdout);
    let f = contribution(&s, "four", "agent:m", "@artifact x.md stance narration\n@artifact X.md stance narration\n");
    assert_eq!(lp(&["check", &w, &f]).code, 2);
}

#[cfg(unix)]
#[test]
fn symbolic_links_are_not_followed() {
    use std::os::unix::fs::symlink;
    let (s, w) = tiny("artifact_links", WORLD);
    std::fs::create_dir_all(s.join("outside")).unwrap();
    std::fs::write(s.join("outside/secret.txt"), "secret").unwrap();
    std::fs::create_dir_all(s.join("artifacts")).unwrap();
    symlink(s.join("outside/secret.txt"), s.join("artifacts/link.md")).unwrap();
    symlink(s.join("outside"), s.join("artifacts/dir")).unwrap();
    for p in ["link.md", "dir/secret.txt"] {
        let f = contribution(&s, "l", "agent:m", &format!("@artifact {p} stance narration\n"));
        let o = lp(&["submit", &w, &f, "--as", "agent:m"]);
        assert_eq!(o.code, 2, "{p}: {}{}", o.stdout, o.stderr);
        assert!(o.has("symbolic link"), "{}", o.stderr);
    }
    let f = contribution(&s, "d", "agent:m", "@artifact stories stance narration\n");
    std::fs::create_dir_all(s.join("artifacts/stories")).unwrap();
    assert!(lp(&["check", &w, &f]).has("not a regular file"));
    // In the log, a replaced artifact is refused too.
    let f = with(&s, "ok", "real.md", b"secret");
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m"]).code, 0);
    let p = format!("{w}/log/000002/artifacts/real.md");
    std::fs::remove_file(&p).unwrap();
    symlink(s.join("outside/secret.txt"), &p).unwrap();
    let o = lp(&["replay", &w]);
    assert!(o.code != 0 && o.has("symbolic link"), "{}{}", o.stdout, o.stderr);
}

#[test]
fn a_telling_rule_never_calls_checked_what_it_could_not_read() {
    let g = format!("{WORLD}@telling hush\ntext: Nobody names the bell.\nforbid: Bell of Ommer\n");
    let (s, w) = tiny("telling_unread", &g);
    let text = "The Bell of Ommer rang.";
    let utf16: Vec<u8> = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
    let mut bom16 = vec![0xff, 0xfe];
    bom16.extend(&utf16);
    let latin1 = b"The caf\xe9 was shut.".to_vec();
    for (n, b) in [("utf16", utf16), ("bom16", bom16), ("latin1", latin1)] {
        let f = with(&s, n, &format!("{n}.md"), &b);
        let o = lp(&["check", &w, &f]);
        assert_eq!(o.code, 1, "{n}: {}{}", o.stdout, o.stderr);
        assert!(o.has(&format!("artifact {n}.md")) && o.has("not UTF-8 text") && !o.has("(checked)"), "{n}: {}", o.stdout);
    }
    let f = with(&s, "hit", "hit.md", text.as_bytes());
    assert_eq!(lp(&["check", &w, &f]).code, 1);
    // What the comparison does not see is said where the result is said.
    let f = with(&s, "ok", "ok.md", "Quiet.".as_bytes());
    let o = lp(&["check", &w, &f]);
    assert!(o.code == 0 && o.has("(checked)") && o.has("Unicode normal form"), "{}", o.stdout);
    // A rule without phrases checks nothing, so it needs nothing read; a later rule with phrases makes the entry stale.
    let g = format!("{WORLD}@telling mild\ntext: Be kind.\n");
    let (s, w) = tiny("telling_unread_later", &g);
    let f = with(&s, "l", "l.md", b"caf\xe9");
    assert_eq!(lp(&["submit", &w, &f, "--as", "agent:m"]).code, 0);
    let f = contribution(&s, "rule", "owner", "@telling hush\ntext: Nobody names the bell.\nforbid: Bell of Ommer\n");
    let o = lp(&["submit", &w, &f, "--as", "owner"]);
    assert_eq!(o.code, 0, "{}{}", o.stdout, o.stderr);
    assert!(o.has("made stale entry 2") && o.has("not UTF-8 text"), "{}", o.stdout);
    assert_eq!(status_of(&w, 2), "stale");
    assert_eq!(lp(&["replay", &w]).code, 0);
}
