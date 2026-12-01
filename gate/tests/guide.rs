//! Every example in docs/authoring.md runs against Ondermere with the exit status the guide states.
mod common;
use common::*;
use std::process::Command;

/// Splits a shell line on spaces, honouring single quotes.
fn words(line: &str) -> Vec<String> {
    let (mut out, mut cur, mut quoted, mut any) = (vec![], String::new(), false, false);
    for c in line.chars() {
        match c {
            '\'' => {
                quoted = !quoted;
                any = true;
            }
            ' ' if !quoted => {
                if any {
                    out.push(std::mem::take(&mut cur));
                    any = false;
                }
            }
            c => {
                cur.push(c);
                any = true;
            }
        }
    }
    if any {
        out.push(cur);
    }
    out
}

#[test]
fn the_authoring_guide_examples_run() {
    let (dir, w) = ondermere("guide");
    std::fs::rename(&w, dir.join("ondermere")).unwrap();
    let text = std::fs::read_to_string(root().join("docs/authoring.md")).unwrap();
    assert!(text.split_whitespace().count() <= 5000, "the guide must stay within 5,000 words");
    let lines: Vec<&str> = text.lines().collect();
    let run = |args: &[String]| {
        let o = Command::new(env!("CARGO_BIN_EXE_loreproof")).args(args).current_dir(&dir).output().unwrap();
        (o.status.code().unwrap_or(-1), String::from_utf8_lossy(&o.stdout).to_string())
    };
    let (mut examples, mut commands) = (0, 0);
    let mut i = 0;
    while i < lines.len() {
        if let Some(name) = lines[i].strip_prefix("<!-- file ").and_then(|r| r.strip_suffix(" -->")) {
            // A file of a world of its own, written for the commands that follow (not checked against Ondermere).
            assert_eq!(lines[i + 1], "```lore");
            let end = (i + 2..lines.len()).find(|&j| lines[j] == "```").unwrap();
            std::fs::write(dir.join(name), lines[i + 2..end].join("\n") + "\n").unwrap();
            i = end;
        } else if let Some(rest) = lines[i].strip_prefix("<!-- example ") {
            let (name, tail) = rest.split_once(':').unwrap();
            let code: i32 = tail.trim().trim_end_matches("-->").trim().strip_prefix("check ").unwrap().parse().unwrap();
            assert_eq!(lines[i + 1], "```lore");
            let end = (i + 2..lines.len()).find(|&j| lines[j] == "```").unwrap();
            std::fs::write(dir.join(name), lines[i + 2..end].join("\n") + "\n").unwrap();
            let (got, out) = run(&["check".into(), "ondermere".into(), name.into()]);
            assert_eq!(got, code, "example {name}:\n{out}");
            examples += 1;
            i = end;
        } else if lines[i] == "```sh" {
            let end = (i + 1..lines.len()).find(|&j| lines[j] == "```").unwrap();
            for l in &lines[i + 1..end] {
                let w = words(l);
                assert_eq!(w[0], "loreproof");
                let (got, out) = run(&w[1..]);
                assert_eq!(got, 0, "{l}:\n{out}");
                commands += 1;
            }
            i = end;
        }
        i += 1;
    }
    assert!(examples >= 6 && commands >= 7, "{examples} examples, {commands} commands");
    // What the guide says about specific outputs.
    let (_, out) = run(&["query".into(), "ondermere".into(), "died(ysolde_vane, D)".into()]);
    assert!(
        out.contains("D = ?d_ysolde    [proved]") && out.contains("recorded with unknowns, as written: died(ysolde_vane,?d_ysolde)"),
        "{out}"
    );
    let (_, out) = run(&["check".into(), "ondermere".into(), "masque.lore".into()]);
    assert!(out.contains("dead_actor(anselm_crane,371)") && out.contains("kind: contradiction   assurance: proved"));
    let (_, out) = run(&["check".into(), "ondermere".into(), "cantor.lore".into()]);
    assert!(
        out.contains("dead_actor(anselm_crane,371)")
            && out.contains("written attended(grey_cantor,ev_masque)")
            && out.contains("names joined: anselm_crane and grey_cantor are one"),
        "{out}"
    );
    let (_, out) = run(&["accounts".into(), "ondermere".into()]);
    assert!(
        out.contains("chronicle_of_aumery: untenable (proved under the hypothesis)")
            && out.contains("compatible with every family (they clash with nothing): testimony_of_vey, lantern_whisper, song_of_the_ninth_bell, wren_parent_belief"),
        "{out}"
    );
    let (_, out) = run(&["suppose".into(), "ondermere".into(), "testimony_of_vey".into(), "chronicle_of_aumery".into()]);
    assert!(
        out.contains("line testimony_of_vey line 1037: died(anselm_crane,301)")
            && out.contains("attended(anselm_crane,ev_installation_of_rosamund)"),
        "{out}"
    );
    let (_, out) = run(&["check".into(), "ondermere".into(), "reeve.lore".into()]);
    assert!(out.contains("kind: missing") && out.contains("member_at(ilse_crane,salt_compact,310)"));
    let (_, out) = run(&["check".into(), "ondermere".into(), "rumour.lore".into()]);
    assert!(out.contains("refuted (proved)"), "{out}");
    let (_, out) = run(&["check".into(), "ondermere".into(), "belief.lore".into()]);
    assert!(out.contains("not rang(aurel_astel,bell_ommer,ev_vigil)  entailed (proved)") && out.contains("refuted (proved)"), "{out}");
    let (_, out) = run(&["check".into(), "ondermere".into(), "offer.lore".into()]);
    assert!(out.contains("proposal (entry 2): adoptable"), "{out}");
    let (_, out) = run(&["check".into(), "ondermere".into(), "telling.lore".into()]);
    assert!(out.contains("class C"), "{out}");
    // The merged continuity's example: the later event belongs in `after`, not in trunk, and `strands` prints what the
    // guide shows.
    let (_, out) = run(&["strands".into(), "crossing".into(), "after".into(), "crossed(isel, B, 90)".into()]);
    let shown = text.split("  B = east_bank").nth(1).and_then(|t| t.split("```").next()).unwrap();
    assert!(out.contains(&format!("  B = east_bank{shown}")), "{out}");
    std::fs::write(dir.join("late.lore"), "@contribution\ntitle: t\nauthor: owner\nbase: 2\n\n@in trunk\nseen(isel, ferrow, 95).\n")
        .unwrap();
    let (code, out) = run(&["check".into(), "crossing".into(), "late.lore".into()]);
    assert!(code == 1 && out.contains("violation in under: seen_dead"), "{out}");
    let both = "@contribution\ntitle: t\nauthor: owner\nbase: 2\n\n@in after\n@carry east\ncrossed(isel, east_bank, 90).\n@carry west\ncrossed(isel, west_bank, 90).\n";
    std::fs::write(dir.join("both.lore"), both).unwrap();
    let (code, out) = run(&["check".into(), "crossing".into(), "both.lore".into()]);
    assert!(code == 1 && out.contains("one_bank") && out.contains("carried from east") && out.contains("carried from west"), "{out}");
    let (_, out) = run(&["check".into(), "ondermere".into(), "gil.lore".into()]);
    assert!(out.contains("active(gil_reed,300).  proved"), "{out}");
}
