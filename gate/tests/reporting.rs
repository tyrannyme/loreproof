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
