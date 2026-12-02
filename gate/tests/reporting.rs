//! The reporting side (system spec 2.1, sections 5.4, 6, 11.1, 13): every finding of the second review of what the gate
//! reports, each with the world that reproduced it, and the byte-identical test: stores that differ only in the stored
//! witness give the same output for every command and option. `LP_REPORTING_BIN` runs these against another build
//! (an earlier one, to see them fail).
mod common;
use common::*;
use std::path::Path;
use std::time::Instant;

fn bin() -> String {
    std::env::var("LP_REPORTING_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_loreproof").to_string())
}

fn run(args: &[&str]) -> Out {
    let o = std::process::Command::new(bin()).args(args).output().expect("run loreproof");
    Out {
        code: o.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&o.stdout).into(),
        stderr: String::from_utf8_lossy(&o.stderr).into(),
    }
}

/// A world from a genesis body (after the header), in a fresh scratch directory.
fn world(name: &str, body: &str) -> String {
    let s = scratch(name);
    let g = s.join("genesis.lore");
    std::fs::write(&g, format!("@contribution\ntitle: G\nauthor: owner\nbase: 0\nsummary: s\n\n{body}\n")).unwrap();
    let w = s.join("world");
    let o = run(&["init", w.to_str().unwrap(), g.to_str().unwrap()]);
    assert_eq!(o.code, 0, "genesis rejected:\n{}{}", o.stdout, o.stderr);
    w.to_str().unwrap().to_string()
}

fn file(dir: &Path, name: &str, author: &str, body: &str) -> String {
    let p = dir.join(format!("{name}.lore"));
    std::fs::write(&p, format!("@contribution\ntitle: {name}\nauthor: {author}\nbase: 1\nsummary: s\n\n{body}")).unwrap();
    p.to_str().unwrap().to_string()
}

/// `entity c1 : p.` ... `entity cN : p.`
fn entities(n: usize) -> String {
    (1..=n).map(|i| format!("entity c{i} : p.\n")).collect()
}

fn names(from: usize, to: usize) -> String {
    (from..=to).map(|i| format!("c{i}")).collect::<Vec<_>>().join(", ")
}

/// Finding 1: a 16-check witness search that ran out made a claim line `refuted`, and which way it went followed the
/// stored witness. 30 candidates, the culprit unknown; a rumour names the one candidate nobody is accused of.
fn finding_1(w: &str) -> String {
    let accused: String = (2..=29).map(|i| format!("accused(c{i}).\n")).collect();
    format!(
        "@in trunk\nsort p.\npred culprit(p).\npred accused(p).\n{}unknown ?k : p in {{{}}} sealed.\nculprit(?k).\n{accused}constraint clash(P) :- culprit(P), accused(P).\n@claims rumor in trunk\naccused(c1).\n@witness trunk\n?k = {w}.",
        entities(30),
        names(1, 30)
    )
}

/// Finding 4: "candidates still feasible" came from 12 checks from the stored witness.
fn finding_4(t: u32) -> String {
    let slots: String = (1..=30).map(|i| format!("unknown ?t{i} : time in [0, 100].\nslot({i}, ?t{i}).\n")).collect();
    let wit: String = (1..=30).map(|i| format!("?t{i} = {t}.\n")).collect();
    format!("@in trunk\nsort p.\nentity a : p.\nentity b : p.\nentity c : p.\npred culprit(p).\npred slot(int, time).\nunknown ?k : p in {{a, b, c}} sealed.\nculprit(?k).\n{slots}constraint bad(I) :- culprit(c), slot(I, T), T < 50.\n@witness trunk\n?k = a.\n{wit}")
}

/// Finding 5: the wording of an `open` claim line followed the stored witness.
fn finding_5(w: &str) -> String {
    format!("@in trunk\nsort p.\npred culprit(p).\npred accused(p).\n{}unknown ?k : p in {{c1, c2, c3}} sealed.\nculprit(?k).\naccused(c2).\nconstraint clash(P) :- culprit(P), accused(P).\n@claims rumor in trunk\naccused(c1).\nnot accused(c1).\naccused(c1) or accused(c3).\n@witness trunk\n?k = {w}.", entities(3))
}

/// Finding 6: the review packet counted facts in the model under the stored witness.
fn finding_6(u: u32) -> String {
    format!("@in trunk\npred mark(time).\nunknown ?u : time in [1, 5] sealed.\nmark(?u).\nmark(3).\n@witness trunk\n?u = {u}.")
}

/// Finding 10: a proposal's status and its conflict line followed the stored witness, and said "contradiction, checked"
/// of something unresolved.
fn finding_10(w: &str) -> String {
    let accused: String = (2..=119).map(|i| format!("accused(c{i}).\n")).collect();
    format!(
        "@in trunk\nsort p.\npred culprit(p).\npred accused(p).\n{}unknown ?k : p in {{{}}}.\nculprit(?k).\n{accused}constraint clash(P) :- culprit(P), accused(P).\n@proposed trunk\naccused(c1).\n@witness trunk\n?k = {w}.",
        entities(120),
        names(1, 120)
    )
}

/// Text with the world's path and every hash replaced (the genesis files differ in their witness line).
fn normalize(text: &str, world: &str) -> String {
    let out = text.replace(world, "WORLD");
    let b: Vec<char> = out.chars().collect();
    let (mut s, mut i) = (String::new(), 0);
    while i < b.len() {
        let run = b[i..].iter().take_while(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()).count();
        if run >= 16 {
            s.push_str("HASH");
            i += run;
        } else {
            s.push(b[i]);
            i += 1;
        }
    }
    s
}

/// Every command and option that reads a world, for a world whose entities, predicates and claim sets are given.
fn commands(ents: &[&str], atoms: &[&str], bodies: &[&str], sets: &[&str]) -> Vec<Vec<String>> {
    let mut cmds: Vec<Vec<String>> = vec![];
    let v = |x: &[&str]| x.iter().map(|y| y.to_string()).collect::<Vec<String>>();
    for j in [false, true] {
        let mut add = |mut c: Vec<String>| {
            if j {
                c.push("--json".into());
            }
            cmds.push(c);
        };
        add(v(&["status", "W"]));
        add(v(&["pending", "W"]));
        add(v(&["review-packet", "W", "p1"]));
        add(v(&["vocab", "W"]));
        add(v(&["vocab", "W", "culprit"]));
        add(v(&["blind", "W", "1"]));
        add(v(&["unknowns", "W"]));
        add(v(&["unknowns", "W", "--in", "trunk"]));
        add(v(&["proposals", "W"]));
        add(v(&["accounts", "W"]));
        add(v(&["accounts", "W", "--in", "trunk"]));
        add(v(&["telling", "W"]));
        add(v(&["coverage", "W"]));
        add(v(&["repair-plan", "W", "1"]));
        add(v(&["replay", "W"]));
        add(v(&["--version"]));
        for s in sets {
            add(v(&["suppose", "W", s]));
            for b in bodies {
                add(v(&["suppose", "W", s, "--query", b]));
                add(v(&["suppose", "W", s, "--query", b, "--prove"]));
            }
        }
        for e in ents {
            add(v(&["brief", "W", e]));
            add(v(&["brief", "W", e, "--claims"]));
            add(v(&["brief", "W", e, "--at", "3"]));
            add(v(&["history", "W", e]));
        }
        for b in bodies {
            add(v(&["query", "W", b]));
            add(v(&["query", "W", b, "--prove"]));
            add(v(&["query", "W", b, "--in", "trunk"]));
            add(v(&["history", "W", b]));
        }
        for a in atoms {
            for c in ["explain", "why-not", "prove"] {
                add(v(&[c, "W", a]));
            }
            add(v(&["explain", "W", a, "--limit", "3"]));
        }
    }
    cmds
}

/// Runs `cmds` against each world (after `prepare`) and returns, for each command, the outputs that differ.
fn differences(worlds: &[(String, String)], cmds: &[Vec<String>], prepare: &dyn Fn(&str)) -> Vec<String> {
    let mut first: Option<Vec<String>> = None;
    let mut bad = vec![];
    for (label, w) in worlds {
        prepare(w);
        let outs: Vec<String> = cmds
            .iter()
            .map(|cmd| {
                let args: Vec<&str> = cmd.iter().map(|x| if x == "W" { w.as_str() } else { x.as_str() }).collect();
                let o = run(&args);
                format!("$ {}\nexit {}\n{}{}", cmd.join(" "), o.code, normalize(&o.stdout, w), normalize(&o.stderr, w))
            })
            .collect();
        for (o, cmd) in outs.iter().zip(cmds) {
            assert!(!o.contains("\"witness\":"), "{cmd:?} prints a witness:\n{o}");
        }
        match &first {
            None => first = Some(outs),
            Some(f) => {
                for (a, b) in f.iter().zip(&outs) {
                    if a != b {
                        let d: Vec<String> = a
                            .lines()
                            .zip(b.lines())
                            .filter(|(x, y)| x != y)
                            .take(4)
                            .map(|(x, y)| format!("    < {x}\n    > {y}"))
                            .collect();
                        bad.push(format!("{} (stored witness {label}):\n{}", a.lines().next().unwrap_or(""), d.join("\n")));
                    }
                }
            }
        }
    }
    bad
}

/// Stores that differ only in the stored witness give the same output, byte for byte, for every command and option
/// that exists (spec 13.1), in worlds that reproduce findings 1, 4, 5, 6 and 10 of the review. Each of those made the
/// 0.9.0 build print something else for each witness.
#[test]
fn every_command_is_the_same_whichever_witness_is_stored() {
    type Case = (&'static str, Vec<String>, Vec<&'static str>, Vec<&'static str>, Vec<&'static str>, Vec<&'static str>);
    let cases: Vec<Case> = vec![
        (
            "f1",
            ["c1", "c30"].iter().map(|w| finding_1(w)).collect(),
            vec!["c1", "c30"],
            vec!["accused(c1)", "culprit(c1)"],
            vec!["accused(P)", "culprit(P)"],
            vec!["rumor"],
        ),
        ("f4", [0, 60].iter().map(|t| finding_4(*t)).collect(), vec!["a", "c"], vec!["culprit(c)"], vec!["slot(I, T)"], vec![]),
        (
            "f5",
            ["c1", "c3"].iter().map(|w| finding_5(w)).collect(),
            vec!["c1", "c2"],
            vec!["accused(c1)", "culprit(c2)"],
            vec!["accused(P)"],
            vec!["rumor"],
        ),
        ("f6", [3, 4].iter().map(|u| finding_6(*u)).collect(), vec![], vec!["mark(3)", "mark(4)"], vec!["mark(T)"], vec![]),
        ("f10", ["c1", "c120"].iter().map(|w| finding_10(w)).collect(), vec!["c1"], vec!["accused(c1)"], vec!["accused(c1)"], vec![]),
    ];
    let mut bad = vec![];
    for (name, genesis, ents, atoms, bodies, sets) in &cases {
        let worlds: Vec<(String, String)> =
            genesis.iter().enumerate().map(|(k, g)| (format!("{name}-{k}"), world(&format!("rep_same_{name}_{k}"), g))).collect();
        let cmds = commands(ents, atoms, bodies, sets);
        // A pending contribution (a new constraint, class B) for `pending` and `review-packet`; probes for `check`.
        let prepare = |w: &str| {
            let dir = Path::new(w).parent().unwrap().to_path_buf();
            let c = match *name {
                "f6" => "constraint big(T) :- mark(T), T > 100.",
                "f4" => "constraint big(I) :- slot(I, T), T > 1000.",
                _ => "constraint big(P) :- accused(P), culprit(P), P != P.",
            };
            let p = file(&dir, "pending", "agent:ann", &format!("@in trunk\n{c}\n"));
            let o = run(&["submit", w, &p, "--as", "agent:ann"]);
            assert!(o.code == 3 || o.code == 1, "{}{}", o.stdout, o.stderr);
        };
        bad.extend(differences(&worlds, &cmds, &prepare));
        // `check` of contributions that read what the witness may give, and their verdicts.
        let probes = [
            format!("@expect trunk\n{}.\n", atoms[0]),
            format!("@claims probe in trunk\n{}.\nnot {}.\n", atoms[0], atoms[0]),
            format!("@proposed trunk\n{}.\n", atoms[0]),
        ];
        let cmds: Vec<Vec<String>> = probes
            .iter()
            .enumerate()
            .flat_map(|(k, p)| {
                let f = file(&scratch(&format!("rep_probe_{name}_{k}")), &format!("probe{k}"), "agent:tobi", p);
                [vec!["check".to_string(), "W".into(), f.clone()], vec!["check".into(), "W".into(), f, "--json".into()]]
            })
            .collect();
        bad.extend(differences(&worlds, &cmds, &|_| {}));
    }
    assert!(bad.is_empty(), "outputs that depend on the stored witness:\n{}", bad.join("\n"));
}

/// Finding 2 (11 in the notes): a pair of accounts that contradict each other was reported compatible, depending on the
/// entity names, because the kind (contradiction or missing) was read from the one justification the explainer picked.
#[test]
fn a_contradiction_is_found_whichever_match_the_explainer_picks() {
    for (name, q, sa, sb) in [("a", "a", "p(a).\np(b).\nr(b).", "r(a)."), ("b", "b", "p(b).\np(a).\nr(a).", "r(b).")] {
        let w = world(
            &format!("rep_kind_{name}"),
            &format!("@in trunk\nsort s.\nentity a : s.\nentity b : s.\npred p(s).\npred r(s).\npred q(s).\nclosed q({q}).\nconstraint c() :- p(X), r(X), not q(X).\n@claims sa in trunk\n{sa}\n@claims sb in trunk\n{sb}"),
        );
        let o = run(&["accounts", &w, "--json"]);
        let v = o.json();
        let pairs = v["pairs"].as_array().unwrap();
        assert_eq!(pairs.len(), 1, "{}", o.stdout);
        assert_eq!(pairs[0]["status"], "untenable", "{}", o.stdout);
    }
}

/// Finding 3 (4 and 5 in the notes): a hypothesis that cannot be true was reported tenable, because a constraint was set
/// aside once it looked merely missing under the first choice combination; and above 4,096 combinations with no note.
#[test]
fn kind_is_decided_over_every_combination_and_above_the_limit_nothing_is_evaluated() {
    let w = world(
        "rep_kind_cases",
        "@in trunk\nsort p.\nentity a : p.\nentity b : p.\npred pick(time).\npred ok(time).\npred flag().\npred culprit(p).\nchoice ?c : time in [1, 3].\nunknown ?k : p in {a, b}.\npick(?c).\nculprit(?k).\nclosed ok(_).\nok(3).\nconstraint x() :- flag(), culprit(a).\nconstraint y(T) :- flag(), culprit(b), pick(T), not ok(T).\n@claims s in trunk\nflag().",
    );
    let o = run(&["suppose", &w, "s", "--json"]);
    assert_eq!(o.json()["hypothesis"]["status"], "untenable", "{}", o.stdout);
    let w = world(
        "rep_kind_many",
        "@in trunk\npred pick(time).\npred ok(time).\npred flag().\nchoice ?c : time in [1, 5000].\npick(?c).\nclosed ok(_).\nok(5).\nconstraint need(T) :- flag(), pick(T), not ok(T).\n@claims s in trunk\nflag().",
    );
    for cmd in [vec!["suppose", &w, "s"], vec!["accounts", &w]] {
        let o = run(&cmd);
        assert!(o.has("not evaluated") && o.has("4096"), "{}", o.stdout);
        assert!(!o.has("s: tenable"), "{}", o.stdout);
    }
}

/// Finding 7 (1, 9 and 13 in the notes): "left out: holds under some values and not others" was said of answers that
/// hold for none and of answers that hold for all; read commands disagreed with claim status and with each other; above
/// 4,096 combinations three commands gave no approximation note.
#[test]
fn left_out_is_said_only_of_what_was_shown_to_vary_and_reads_agree_with_claim_status() {
    // d() holds in no completion: ?u + 1 <= ?v makes T >= S impossible.
    let w = world("rep_left_none", "@in trunk\nsort p.\nentity a : p.\nentity b : p.\npred at(p, time).\npred d().\nunknown ?u : time in [1, 5].\nunknown ?v : time in [1, 5].\nat(a, ?u).\nat(b, ?v).\nbefore(?u, ?v, 1).\nd() :- at(a, T), at(b, S), T >= S.");
    for cmd in ["query", "explain", "why-not"] {
        let o = run(&[cmd, &w, "d()"]);
        assert!(!o.has("hold under some") && !o.has("holds under some"), "{cmd}: {}", o.stdout);
    }
    // d(a) holds for every ?u: claim status, explain, query and brief all say so.
    let w = world("rep_left_all", "@in trunk\nsort p.\nentity a : p.\npred at(p, time).\npred q(p).\npred d(p).\nunknown ?u : time in [1, 5].\nat(a, ?u).\nd(P) :- at(P, T), T < 10, not q(P).\n@claims s in trunk\nd(a).");
    assert_eq!(state(&w)["claims"][0]["facts"][0]["status"], "entailed");
    assert!(run(&["explain", &w, "d(a)"]).has("d(a) holds in trunk"));
    assert!(run(&["query", &w, "d(X)"]).has("X = a"));
    assert!(run(&["brief", &w, "a"]).stdout.contains("\n  d(a)"));
    // Above the exact limit every read command says it is approximate.
    let w = world("rep_left_many", "@in trunk\nsort p.\nentity a : p.\npred pick(time).\npred d(p).\nchoice ?c : time in [1, 5000].\npick(?c).\nunreachable late(T) :- pick(T), T > 1.\nd(a) :- pick(1).");
    for cmd in [vec!["query", &w, "d(X)"], vec!["explain", &w, "d(a)"], vec!["why-not", &w, "d(a)"], vec!["brief", &w, "a"]] {
        let o = run(&cmd);
        assert!(o.has("approximate"), "{cmd:?}: {}", o.stdout);
        assert!(!o.has("left out: it holds under some"), "{cmd:?}: {}", o.stdout);
    }
}

/// Finding 8: the telling filter said a forbidden phrase was absent when it was present (`Corin's`; a phrase split
/// across a line break).
#[test]
fn forbidden_phrases_match_on_words_across_lines_and_punctuation() {
    let w = world(
        "rep_telling",
        "@in trunk\nsort p.\nentity corin : p.\n@telling no_corin\ntext: nobody names Corin\nforbid: corin\nforbid: bell of ommer",
    );
    let dir = Path::new(&w).parent().unwrap().to_path_buf();
    for (k, text) in
        ["Corin's hands were cold.\n", "They rang the Bell of\nOmmer at dusk.\n", "the bell-of-ommer rang.\n"].iter().enumerate()
    {
        std::fs::create_dir_all(dir.join("artifacts")).unwrap();
        std::fs::write(dir.join("artifacts").join(format!("s{k}.md")), text).unwrap();
        let f = file(&dir, &format!("story{k}"), "agent:ann", &format!("@artifact s{k}.md stance narration\n"));
        let o = run(&["check", &w, &f]);
        assert_eq!(o.code, 1, "{}{}", o.stdout, o.stderr);
        assert!(o.has("telling rule no_corin forbids"), "{}", o.stdout);
    }
    std::fs::write(dir.join("artifacts").join("ok.md"), "Corinth is far.\n").unwrap();
    let f = file(&dir, "ok", "agent:ann", "@artifact ok.md stance narration\n");
    assert_eq!(run(&["check", &w, &f]).code, 0);
}

/// Finding 9 (12 in the notes): `accounts` listed a pair that was never evaluated among the pairs that cannot be true
/// together, and made it a dispute.
#[test]
fn a_pair_not_evaluated_is_listed_apart() {
    let w = world("rep_pair_apart", "@in trunk\npred m(int).\n@claims sa in trunk\nm(1) or m(2) or m(3).\nm(4) or m(5) or m(6).\nm(7) or m(8) or m(9).\n@claims sb in trunk\nm(1) or m(2) or m(3).\nm(4) or m(5) or m(6).");
    let v = run(&["accounts", &w, "--json"]).json();
    assert!(v["pairs"].as_array().unwrap().is_empty());
    assert!(v["disputes"].as_array().unwrap().is_empty());
    assert_eq!(v["undecided"].as_array().unwrap().len(), 1);
}

/// Finding 11 (10 in the notes): `query` was cubic in a chain's length, and output to a closed pipe panicked.
#[test]
fn a_chain_query_is_near_linear_and_a_closed_pipe_ends_quietly() {
    let mut body = String::from("@in trunk\nsort p.\npred next(p, p).\npred reach(p, p).\n");
    let n = 300;
    for i in 0..=n {
        body += &format!("entity n{i} : p.\n");
    }
    for i in 1..=n {
        body += &format!("next(n{}, n{i}).\n", i - 1);
    }
    body += "reach(X, Y) :- next(X, Y).\nreach(X, Z) :- reach(X, Y), next(Y, Z).\n";
    let w = world("rep_chain", &body);
    let t = Instant::now();
    let o = run(&["query", &w, "reach(X, Y)"]);
    assert_eq!(o.code, 0);
    assert!(o.has(&format!("{} answer(s)", n * (n + 1) / 2)));
    let limit = if cfg!(debug_assertions) { 600 } else { 60 };
    assert!(t.elapsed().as_secs() < limit, "query took {:?}", t.elapsed());
    // A closed pipe: the reader goes away after the first bytes.
    let mut child = std::process::Command::new(bin())
        .args(["query", &w, "reach(X, Y)"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    assert!(!String::from_utf8_lossy(&out.stderr).contains("panicked"), "{}", String::from_utf8_lossy(&out.stderr));
    assert_ne!(out.status.code(), Some(101));
}

/// Finding 12 (15 in the notes): `accounts` was exponential within its stated exact limit: 16 claim sets, every pair
/// compatible and every triple not. It now judges at most 4,096 hypotheses and falls back to singles and pairs.
#[test]
fn accounts_judges_a_bounded_number_of_hypotheses() {
    let mut body = String::from("@in trunk\nsort p.\npred said(p).\n");
    body += &entities(16);
    body += "constraint three(P, Q, R) :- said(P), said(Q), said(R), P < Q, Q < R.\n";
    for i in 1..=16 {
        body += &format!("@claims s{i:02} in trunk\nsaid(c{i}).\n");
    }
    let w = world("rep_accounts_bound", &body);
    let t = Instant::now();
    let o = run(&["accounts", &w, "--json"]);
    assert_eq!(o.code, 0, "{}", o.stderr);
    let v = o.json();
    assert!(v["hypotheses_judged"].as_u64().unwrap() <= 4096);
    assert!(v["notes"].as_array().unwrap().iter().any(|n| n.as_str().unwrap().contains("singles and pairs")), "{}", o.stdout);
    // Seconds in a release build; an unoptimized build (`cargo test` without `--release`) is about ten times slower.
    let limit = if cfg!(debug_assertions) { 1200 } else { 120 };
    assert!(t.elapsed().as_secs() < limit, "accounts took {:?}", t.elapsed());
}

/// Finding 13: the "written" note was on the wrong fact under `same`; a proved `X = ?w` was left out.
#[test]
fn written_notes_follow_the_name_written_and_proved_symbolic_answers_are_shown() {
    let w = world(
        "rep_written",
        "@in trunk\nsort p.\nentity zed : p.\nentity alda : p.\nsame zed = alda.\npred at(p, time).\nat(zed, 5).\nat(alda, 7).",
    );
    let o = run(&["brief", &w, "zed"]);
    let line = |n: &str| o.stdout.lines().find(|l| l.contains(n)).unwrap_or("").to_string();
    assert!(line(",7)").contains("written at(alda,7)"), "{}", o.stdout);
    assert!(!line(",5)").contains("written"), "{}", o.stdout);
    let w = world(
        "rep_symbolic",
        "@in trunk\nsort p.\nentity a : p.\nentity b : p.\npred won(p).\nunknown ?w : p in {a, b}.\nwon(?w).\nwon(a).\nwon(b).",
    );
    let o = run(&["query", &w, "won(X)"]);
    assert!(o.has("X = ?w"), "{}", o.stdout);
}

/// From writing recipes: an expectation that relies on someone else's unknown was accepted because only the ends of
/// its range were tried; a blind reviewer could not learn an entry's names without its facts; `unknowns` showed only the
/// declared range; `vocab NAME` reprinted the vocabulary; `brief --claims` printed JSON; only the first undeclared name
/// was reported.
#[test]
fn the_smaller_things_found_writing_recipes() {
    let w = world("rep_recipes", "@in trunk\nsort person.\nsort event.\nentity ivo_teague : person.\nentity ev_flood : event.\npred died(person, time).\npred happened(event, time).\nunknown ?d : time in [100, 110].\ndied(ivo_teague, ?d).\nhappened(ev_flood, 103).\nbefore(103, ?d, 1).\n@claims tale in trunk\ndied(ivo_teague, 105).");
    let dir = Path::new(&w).parent().unwrap().to_path_buf();
    let f = file(&dir, "exp", "agent:ann", "@expect trunk\nnot died(ivo_teague, 104).\n");
    let o = run(&["check", &w, &f]);
    assert_eq!(o.code, 1, "an expectation on another's unknown at a value inside its range: {}", o.stdout);
    let o = run(&["unknowns", &w]);
    assert!(o.has("[100, 110]") && o.has("by the domains and before facts: in [104, 110]"), "{}", o.stdout);
    let o = run(&["vocab", &w, "died"]);
    assert!(o.has("died(person, time)") && !o.has("happened(event, time)"), "{}", o.stdout);
    let o = run(&["brief", &w, "ivo_teague", "--claims"]);
    assert!(o.has("claim set tale") && !o.has("{\""), "{}", o.stdout);
    let o = run(&["blind", &w, "1"]);
    assert!(o.has("ivo_teague : person") && o.has("died(person, time)") && !o.has("died(ivo_teague"), "{}", o.stdout);
    let f = file(&dir, "names", "agent:ann", "@in trunk\nborn(ann, 3).\ndied(bob, 4).\nentity x : place.\n");
    let o = run(&["check", &w, &f]);
    assert!(o.has("born") && o.has("ann") && o.has("bob") && o.has("place"), "{}", o.stdout);
}

/// A rejection reports the candidate state's violations under one coherent witness and never blames canon for a
/// violation it does not have (the benchmark's rejection, eval/bench/RESULTS.md section 1): three unknowns whose lowest
/// values violate a constraint that the stored witness repairs, in two continuities, and a contribution whose own
/// contradiction does not depend on the witness. Exactly the contribution's violations are listed, in text and JSON,
/// whatever the number of threads, one of them witness-dependent (it holds under every completion of canon, but not
/// under the unknowns' lowest values); and when the search runs out instead, canon's own violations under the values
/// it tried are not listed either.
#[test]
fn a_rejection_lists_only_violations_of_the_candidate_state() {
    let w = world(
        "rep_reject_own",
        "@in trunk\nsort person.\npred born(person, time).\npred parent(person, person).\npred reign(person, time, time).\npred pair(person, person).\nentity ada : person.\nentity bel : person.\nentity cal : person.\nentity dov : person.\nborn(ada, 10).\nunknown ?b1 : time in [0, 100].\nunknown ?b2 : time in [0, 100].\nunknown ?b3 : time in [0, 100].\nborn(bel, ?b1).\nborn(cal, ?b2).\nborn(dov, ?b3).\nparent(ada, bel).\nparent(ada, cal).\nparent(ada, dov).\nconstraint parent_too_young(P, C) :- parent(P, C), born(P, TP), born(C, TC), TC < TP + 15.\nconstraint overlap(A, B) :- reign(A, S1, E1), reign(B, S2, E2), A != B, S1 <= E2, S2 <= E1.\nconstraint selfpair(X) :- pair(X, X).\nconstraint early(P) :- reign(P, S, E), born(P, T), S < T + 15.\n@continuity b1 from trunk\n",
    );
    // The stored witness repairs the three unknowns: their lowest values violate parent_too_young.
    let st: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(Path::new(&w).join("state.json")).unwrap()).unwrap();
    for c in ["trunk", "b1"] {
        for u in ["?b1", "?b2", "?b3"] {
            let v: i64 = st["witness"][c][u].as_str().unwrap().parse().unwrap();
            assert!(v >= 25, "{c} {u} = {v}");
        }
    }
    let dir = Path::new(&w).parent().unwrap().to_path_buf();
    let bad = file(&dir, "bad", "agent:ann", "@in trunk\nreign(ada, 40, 50).\nreign(bel, 45, 60).\nreign(cal, 35, 38).\n");
    let mut outs = vec![];
    for threads in ["1", "8"] {
        for cmd in ["check", "submit"] {
            let t = run(&[cmd, &w, &bad, "--as", "agent:ann", "--threads", threads]);
            let j = run(&[cmd, &w, &bad, "--as", "agent:ann", "--threads", threads, "--json"]);
            assert_eq!((t.code, j.code), (1, 1), "{}{}", t.stdout, t.stderr);
            let listed: Vec<(String, bool)> = j.json()["violations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|d| {
                    let at = format!("{} in {}", d["violation"].as_str().unwrap(), d["continuity"].as_str().unwrap());
                    (at, d["witness_dependent"] == true)
                })
                .collect();
            let want: Vec<(String, bool)> = ["trunk", "b1"]
                .iter()
                .flat_map(|c| {
                    [("early(cal)", true), ("overlap(ada,bel)", false), ("overlap(bel,ada)", false)]
                        .map(|(v, wd)| (format!("{v} in {c}"), wd))
                })
                .collect();
            assert_eq!(listed, want, "{}", j.stdout);
            assert!(!j.has("parent_too_young") && !t.has("parent_too_young"), "{}{}", t.stdout, j.stdout);
            outs.push((t.stdout, j.stdout));
        }
    }
    // The same reports whatever the number of threads, and nothing was stored.
    assert_eq!(outs[0], outs[2]);
    assert_eq!(outs[1], outs[3]);
    let after: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(Path::new(&w).join("state.json")).unwrap()).unwrap();
    assert_eq!(after["witness"], st["witness"]);
    // A search that runs out (one kernel check) on a contribution with no witness-free violation: the values tried
    // violate parent_too_young as well, which canon without the contribution also has under them; only the
    // contribution's own violation is listed, and the rejection says that canon's are left out.
    let tri = file(
        &dir,
        "tri",
        "agent:ann",
        "@in trunk\nunknown ?x : person in {bel, cal}.\nunknown ?y : person in {bel, cal}.\nunknown ?z : person in {bel, cal}.\npair(?x, ?y).\npair(?y, ?z).\npair(?x, ?z).\n",
    );
    let j = run(&["check", &w, &tri, "--as", "agent:ann", "--search-budget", "1", "--json"]);
    assert_eq!(j.code, 1, "{}", j.stdout);
    let v = j.json();
    let vs = v["violations"].as_array().unwrap();
    assert!(!vs.is_empty() && vs.iter().all(|d| d["constraint"] == "selfpair" && d["unresolved"] == true), "{}", j.stdout);
    assert!(!j.has("parent_too_young"), "{}", j.stdout);
    assert!(j.has("canon's own under values the search tried"), "{}", j.stdout);
    assert!(j.has("no witness found within 1 kernel checks"), "{}", j.stdout);
    // With the default budget a completion of canon is found, and the report is about that: the same violation.
    let j = run(&["check", &w, &tri, "--as", "agent:ann", "--json"]);
    let vs = j.json()["violations"].as_array().unwrap().clone();
    assert!(!vs.is_empty() && vs.iter().all(|d| d["constraint"] == "selfpair"), "{}", j.stdout);
    assert!(!j.has("parent_too_young") && !j.has("canon's own under values"), "{}", j.stdout);
}

/// Output does not depend on the number of threads (`--threads`): the Ondermere world built and changed with one thread
/// and with eight stores the same files, every submission's verdict is the same, and every command that reads a world
/// prints the same with either.
#[test]
fn the_same_state_and_output_whatever_the_number_of_threads() {
    let genesis = common::root().join("worlds/ondermere/genesis.lore");
    let s = scratch("rep_threads");
    let steps = [
        ("tide", "agent:mira", "@in trunk\nentity tide_0 : person.\nborn(tide_0, 300).\nentity ev_tide : event.\nhappened(ev_tide, the_sluice, 330).\nattended(tide_0, ev_tide).\n"),
        ("early", "agent:mira", "@in trunk\nentity tide_1 : person.\nborn(tide_1, 300).\ndied(tide_1, 290).\nattended(tide_1, ev_charter).\n"),
        ("rumour", "agent:tobi", "@claims tide_rumour in trunk standing unsettled\nborn(tide_0, 301).\ndied(ysolde_vane, 41).\nattended(corin_vell, ev_charter).\n"),
        ("branch", "owner", "@continuity river from trunk\n@in river\nentity tide_2 : person.\nborn(tide_2, 310).\n@proposed river\ndied(tide_2, 380).\n"),
        ("rule", "agent:ann", "@in trunk\nconstraint late_tide(P) :- born(P, T), T > 400.\n"),
    ];
    let mut outs: Vec<Vec<String>> = vec![];
    let mut worlds = vec![];
    for t in ["1", "8"] {
        let w = s.join(format!("w{t}"));
        let ws = w.to_str().unwrap().to_string();
        let mut out = vec![];
        let o = run(&["init", &ws, genesis.to_str().unwrap(), "--threads", t, "--json"]);
        assert_eq!(o.code, 0, "{}", o.stdout);
        out.push(normalize(&o.stdout, &ws));
        for (k, (name, who, body)) in steps.iter().enumerate() {
            let f = s.join(format!("{name}.lore"));
            std::fs::write(&f, format!("@contribution\ntitle: {name}\nauthor: {who}\nbase: {}\nsummary: s\n\n{body}", k + 1)).unwrap();
            for cmd in ["check", "submit"] {
                let o = run(&[cmd, &ws, f.to_str().unwrap(), "--as", who, "--threads", t, "--json"]);
                out.push(format!("{cmd} {name}: exit {}\n{}", o.code, normalize(&o.stdout, &ws)));
            }
        }
        outs.push(out);
        worlds.push(ws);
    }
    for (a, b) in outs[0].iter().zip(&outs[1]) {
        assert_eq!(a, b, "a submission's output differs between --threads 1 and --threads 8");
    }
    // The same files, byte for byte (the lock aside).
    fn files(d: &Path, rel: &Path, out: &mut std::collections::BTreeMap<String, Vec<u8>>) {
        for e in std::fs::read_dir(d.join(rel)).unwrap().flatten() {
            let r = rel.join(e.file_name());
            if e.path().is_dir() {
                files(d, &r, out);
            } else if e.file_name() != ".lock" {
                out.insert(r.display().to_string(), std::fs::read(e.path()).unwrap());
            }
        }
    }
    let (mut a, mut b) = (Default::default(), Default::default());
    files(Path::new(&worlds[0]), Path::new(""), &mut a);
    files(Path::new(&worlds[1]), Path::new(""), &mut b);
    assert_eq!(a.keys().collect::<Vec<_>>(), b.keys().collect::<Vec<_>>());
    for (k, v) in &a {
        assert!(v == &b[k], "{k} differs between --threads 1 and --threads 8");
    }
    // Every reading command and option, with one thread and with eight.
    let cmds = commands(
        &["ysolde_vane", "tide_0", "corin_vell"],
        &["died(ysolde_vane, 41)", "ancestor(ysolde_vane, wren_vane)", "attended(corin_vell, ev_charter)"],
        &["ancestor(ysolde_vane, D)", "died(P, T)", "knew(P, S, T)"],
        &["tide_rumour", "testimony_of_vey"],
    );
    let w = &worlds[0];
    let mut bad = vec![];
    for cmd in &cmds {
        let args: Vec<&str> = cmd.iter().map(|x| if x == "W" { w.as_str() } else { x.as_str() }).collect();
        let one = run(&[args.as_slice(), &["--threads", "1"]].concat());
        let eight = run(&[args.as_slice(), &["--threads", "8"]].concat());
        if (one.code, &one.stdout, &one.stderr) != (eight.code, &eight.stdout, &eight.stderr) {
            bad.push(cmd.join(" "));
        }
    }
    assert!(bad.is_empty(), "outputs that differ between --threads 1 and --threads 8: {bad:?}");
}
