//! Soundness of the read path (system spec 13.3): every answer `query` shows without a "hangs on" note is true
//! under every valid witness and every reachable choice assignment for which the kernel's check completes without
//! world violations. Many small random worlds are generated (rules with guards that add constants, that compare two
//! unknowns and that sum two variables, negation, `before` facts, unknowns and choices with tiny domains, offset terms
//! (`?u + 3`) in facts and `before` facts, and
//! `unreachable` statements over facts that hold choices); `query` is run for each derived predicate, and every answer
//! it shows is checked by brute force with the kernel over every witness and every choice assignment. `explain` is run
//! on random ground atoms of the same predicates, with integers that are written in the world and integers that are
//! not, and what it says holds (or holds under no values) is checked the same way. A counterexample is a soundness bug
//! in the read path.
//!
//! Completeness in the exact regime (spec 13.4): for the predicates whose rules use no negation (`d0`, `d1`), an
//! answer that holds under every reachable choice assignment in the world without its unknown-bearing facts holds
//! under every reachable assignment and every admissible completion, and its justification is one the bounds decide
//! (no unknown in it). Each such answer must be shown.
mod common;
use common::*;
use loreproof_kernel::View;
use std::collections::BTreeMap;

/// A small deterministic generator (64-bit LCG).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a>(&mut self, xs: &'a [&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }
    fn int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % (hi - lo + 1) as u64) as i64
    }
}

const DERIVED: [&str; 6] = ["d0", "d1", "d2", "d3", "d4", "d5"];

/// One random world: its trunk statements, as text.
fn world(r: &mut Rng) -> String {
    let mut s = String::from(
        "sort p.\nentity a : p.\nentity b : p.\nentity c : p.\npred at(p, time).\npred mark(time).\n\
         pred d0(p, time).\npred d1(p, p).\npred d2(time).\npred d3(p).\npred d4(p, time).\npred d5(time).\n",
    );
    // Unknowns and choices with tiny domains; their ranges overlap the constants written below.
    let base = r.int(0, 6);
    s += &format!("unknown ?u : time in [{base}, {}].\n", base + r.int(0, 3));
    let vb = r.int(0, 8);
    s += &format!("unknown ?v : time in [{vb}, {}].\n", vb + r.int(1, 4));
    s += "unknown ?e : p in {a, b}.\n";
    let cb = r.int(0, 8);
    if r.below(3) > 0 {
        s += &format!("choice ?c : time in [{cb}, {}].\n", cb + r.int(0, 3));
    } else {
        s += &format!("unknown ?c : time in [{cb}, {}].\n", cb + r.int(0, 3));
    }
    let c_choice = s.contains("choice ?c");
    let k_choice = r.below(2) == 0;
    if k_choice {
        s += "choice ?k : p in {b, c}.\n";
    } else {
        s += "unknown ?k : p in {b, c}.\n";
    }
    // Facts that hold only choices, and `unreachable` statements over them: which combinations can occur depends on
    // the choices alone.
    s += "pred pick(time).\npred sel(p).\n";
    if c_choice {
        s += "pick(?c).\n";
        if r.below(2) == 0 {
            s += &format!("unreachable late_pick(T) :- pick(T), T > {}.\n", cb + r.int(0, 3));
        }
    }
    if k_choice {
        s += "sel(?k).\n";
        if c_choice && r.below(2) == 0 {
            s += &format!("unreachable b_early() :- sel(b), pick(T), T < {}.\n", cb + r.int(0, 3));
        }
    }
    // Facts.
    let consts = [r.int(0, 12), r.int(0, 12), r.int(0, 12)];
    let facts = [
        format!("at(a, {}).", consts[0]),
        format!("at(b, {}).", consts[1]),
        "at(c, ?u).".to_string(),
        "at(?e, ?v).".to_string(),
        "at(?k, ?c).".to_string(),
        format!("mark({}).", consts[2]),
        "mark(?u).".to_string(),
        "mark(?c).".to_string(),
        "at(a, ?v).".to_string(),
        // Offset terms (kernel 1.5): a date relative to an unknown or a choice.
        format!("at(c, ?u + {}).", r.int(0, 5)),
        format!("mark(?v - {}).", r.int(0, 4)),
        format!("at(b, ?c + {}).", r.int(1, 3)),
    ];
    for f in &facts {
        if r.below(3) > 0 {
            s += f;
            s += "\n";
        }
    }
    let befores = [
        "before(?u, ?v, 1).",
        "before(?c, ?v, 0).",
        "before(2, ?u, 0).",
        "before(?u, 9, 0).",
        "before(?v, ?u, 2).",
        "before(?u + 2, ?v - 1, 0).",
    ];
    for b in &befores {
        if r.below(4) == 0 {
            s += b;
            s += "\n";
        }
    }
    // Rules, at least one per derived predicate, with guards of every kind.
    let k = |r: &mut Rng| r.int(-2, 14);
    let ops = ["<", "<=", ">", ">=", "=", "!="];
    let mut rules = vec![];
    let off = k(r);
    rules.push(format!("d0(P, T) :- at(P, T), mark(S), T + {} {} S.", r.int(0, 16), r.pick(&ops)));
    rules.push(format!("d0(P, T) :- at(P, T), T {} {off}.", r.pick(&ops)));
    rules.push(format!("d1(P, Q) :- at(P, T), at(Q, S), T {} S.", r.pick(&ops)));
    rules.push(format!("d1(P, Q) :- at(P, T), at(Q, S), T + {} <= S, P != Q.", r.int(0, 6)));
    rules.push("d2(T) :- mark(T), not at(a, T).".to_string());
    rules.push(format!("d2(T) :- mark(T), mark(S), T + S {} {}.", r.pick(&ops), k(r)));
    rules.push(format!("d3(P) :- at(P, T), mark(S), T + S {} {}.", r.pick(&ops), k(r)));
    rules.push("d3(P) :- at(P, T), not d2(T).".to_string());
    rules.push("d4(P, T) :- at(P, T), not d0(P, T).".to_string());
    rules.push(format!("d4(P, T) :- at(P, T), mark(S), S - T {} {}.", r.pick(&ops), k(r)));
    rules.push(format!("d5(T) :- mark(T), not d1(a, b), T {} {}.", r.pick(&ops), k(r)));
    rules.push(format!("d5(T) :- at(P, T), at(Q, S), P != Q, T + S {} {}.", r.pick(&ops), k(r)));
    for (i, rule) in rules.iter().enumerate() {
        // Keep the first rule of each predicate; drop some others.
        if i % 2 == 0 || r.below(3) > 0 {
            s += rule;
            s += "\n";
        }
    }
    // A rule that joins two facts holding choices, so that what holds varies between combinations.
    if r.below(2) == 0 {
        s += &format!("d1(P, Q) :- sel(P), at(Q, T), pick(S), S {} T.\n", r.pick(&ops));
    }
    // A constraint now and then, so that some completions are not admissible.
    if r.below(3) == 0 {
        s += &format!("constraint late(P, T) :- at(P, T), T > {}.\n", r.int(6, 14));
    }
    if r.below(4) == 0 {
        s += "constraint clash(P) :- at(P, T), mark(T).\n";
    }
    s
}

/// Every completion of a view's symbols: the value text of each unknown and choice, by name.
fn completions(view: &View) -> Vec<BTreeMap<String, String>> {
    let mut out: Vec<BTreeMap<String, String>> = vec![BTreeMap::new()];
    for s in view.syms() {
        let vals: Vec<String> = s.dom.values().map(|v| view.val(s.ty, v)).collect();
        out = out
            .iter()
            .flat_map(|m| {
                vals.iter().map(move |v| {
                    let mut m = m.clone();
                    m.insert(s.name.clone(), v.clone());
                    m
                })
            })
            .collect();
    }
    out
}

/// The rows of `d0` and `d1` (whose rules use no negation) that hold under every reachable choice assignment of the world
/// without its unknown-bearing facts: they hold under every reachable assignment and every completion of the world, by
/// a justification with no unknown in it, which the exact read must decide (spec 13.4).
fn decidable(view: &View, trunk: &str) -> BTreeMap<&'static str, Vec<String>> {
    let choices = view.choices();
    let unknowns: Vec<&str> = (0..view.syms().len()).filter(|k| !choices.contains(k)).map(|k| view.syms()[k].name.as_str()).collect();
    let decl = ["sort", "entity", "pred", "unknown", "choice", "constraint", "unreachable"];
    let free: String = trunk
        .lines()
        .filter(|l| {
            let fact = !l.contains(":-") && !l.split_whitespace().next().is_some_and(|w| decl.contains(&w));
            !(fact && unknowns.iter().any(|u| l.contains(u)))
        })
        .map(|l| format!("{l}\n"))
        .collect();
    let fview = loreproof_kernel::load(&[("free.lore".into(), free.into_bytes())]).expect("the world without unknown facts loads");
    let wit: String = (0..view.syms().len())
        .filter(|k| !choices.contains(k))
        .map(|k| format!("{} = {}.\n", view.syms()[k].name, view.val(view.syms()[k].ty, view.syms()[k].dom.values().next().unwrap())))
        .collect();
    let mut assignments: Vec<String> = vec![String::new()];
    for &k in choices {
        let vals: Vec<String> = view.syms()[k].dom.values().map(|v| view.val(view.syms()[k].ty, v)).collect();
        assignments = assignments.iter().flat_map(|a| vals.iter().map(move |v| format!("{a}{} = {v}.\n", view.syms()[k].name))).collect();
    }
    let mut out: BTreeMap<&'static str, Option<Vec<String>>> = BTreeMap::new();
    for a in &assignments {
        let ch = (!choices.is_empty()).then_some(("c", a.as_bytes()));
        let Ok(got) = loreproof_kernel::check(&fview, Some(("w", wit.as_bytes())), ch, 10_000_000) else { return BTreeMap::new() };
        if !got.unreachable.is_empty() {
            continue;
        }
        let dump = got.model.dump();
        for d in ["d0", "d1"] {
            let rows: Vec<String> = dump.iter().filter(|f| f.starts_with(&format!("{d}("))).cloned().collect();
            let e = out.entry(d).or_insert_with(|| Some(rows.clone()));
            if let Some(have) = e {
                have.retain(|x| rows.contains(x));
            }
        }
    }
    out.into_iter().filter_map(|(d, rows)| Some((d, rows?))).collect()
}

#[test]
fn every_shown_answer_holds_in_every_admissible_completion() {
    // `LP_SOUNDNESS=N,SEED` runs N worlds from another seed (the default is a quick run).
    let env = std::env::var("LP_SOUNDNESS").unwrap_or_default();
    let mut it = env.split(',').map(|x| x.trim().parse::<u64>().ok());
    let (count, seed) = (it.next().flatten().unwrap_or(200), it.next().flatten().unwrap_or(0x5eed_1234));
    let mut r = Rng(seed);
    let (mut worlds, mut answers, mut checked, mut explained, mut complete) = (0, 0, 0, 0, 0);
    let mut problems: Vec<String> = vec![];
    for n in 0..count {
        let trunk = world(&mut r);
        let genesis = format!("@contribution\ntitle: Random {n}\nauthor: owner\nbase: 0\nsummary: random\n\n@in trunk\n{trunk}");
        let s = scratch(&format!("soundness_{n}"));
        std::fs::write(s.join("genesis.lore"), &genesis).unwrap();
        let w = s.join("world");
        let o = lp(&["init", w.to_str().unwrap(), s.join("genesis.lore").to_str().unwrap()]);
        if o.code != 0 {
            continue;
        }
        worlds += 1;
        let view = loreproof_kernel::load(&[("t.lore".into(), trunk.as_bytes().to_vec())]).expect("the kernel loads the world");
        let choices: Vec<usize> = view.choices().to_vec();
        // The admissible completions: no world violation under that witness and that assignment.
        let mut models = vec![];
        for c in completions(&view) {
            let wit: String = view
                .syms()
                .iter()
                .enumerate()
                .filter(|(k, _)| !choices.contains(k))
                .map(|(_, s)| format!("{} = {}.\n", s.name, c[&s.name]))
                .collect();
            let ch: String = choices.iter().map(|&k| format!("{} = {}.\n", view.syms()[k].name, c[&view.syms()[k].name])).collect();
            let ch = (!choices.is_empty()).then_some(("c", ch.as_bytes()));
            let got = loreproof_kernel::check(&view, Some(("w", wit.as_bytes())), ch, 10_000_000).expect("the check completes");
            // An assignment that is not reachable is no completion at all.
            if got.violations.is_empty() && got.unreachable.is_empty() {
                models.push((c, got.model.dump()));
            }
        }
        let decidable = decidable(&view, &trunk);
        for d in DERIVED {
            let p = view.pred(d).unwrap();
            // `explain` on ground atoms: `holds` true must hold in every admissible completion, false in none.
            for _ in 0..3 {
                let args: Vec<String> = view.preds()[p]
                    .cols
                    .iter()
                    .map(|t| if t.numeric() { r.int(-1, 16).to_string() } else { ["a", "b", "c"][r.below(3)].to_string() })
                    .collect();
                let atom = format!("{d}({})", args.join(","));
                let o = lp(&["explain", w.to_str().unwrap(), &atom, "--json"]);
                let holds = o.json()["holds"].as_bool();
                explained += 1;
                if let Some(h) = holds {
                    if let Some((c, _)) = models.iter().find(|(_, dump)| dump.contains(&atom) != h) {
                        problems.push(format!("world {n}: explain says {atom} holds: {h}, but not under {c:?}\n{trunk}"));
                    }
                }
            }
            let vars: Vec<String> = (0..view.preds()[p].cols.len()).map(|i| format!("X{i}")).collect();
            let q = format!("{d}({})", vars.join(", "));
            let o = lp(&["query", w.to_str().unwrap(), &q, "--json"]);
            assert_eq!(o.code, 0, "{q} in world {n}:\n{trunk}\n{}{}", o.stdout, o.stderr);
            let shown: Vec<String> = o.json()["answers"]
                .as_array()
                .unwrap()
                .iter()
                .map(|a| {
                    format!("{d}({})", vars.iter().map(|v| a["bindings"][v].as_str().unwrap().to_string()).collect::<Vec<_>>().join(","))
                })
                .collect();
            for row in decidable.get(d).into_iter().flatten() {
                complete += 1;
                if !shown.contains(row) {
                    problems.push(format!(
                        "world {n}: query {q} does not show {row}, which holds under every reachable assignment without unknowns\n{trunk}"
                    ));
                }
            }
            for a in o.json()["answers"].as_array().unwrap() {
                answers += 1;
                for (c, dump) in &models {
                    let args: Vec<String> = vars
                        .iter()
                        .map(|v| {
                            let t = a["bindings"][v].as_str().unwrap().to_string();
                            if t.starts_with('?') {
                                // A symbolic answer, maybe an offset term `?u+3`: its value under this completion.
                                match t.find(['+', '-']) {
                                    Some(k) => {
                                        let (u, n) = t.split_at(k);
                                        let n: i64 = n.trim_start_matches('+').parse().unwrap();
                                        (c[u].parse::<i64>().unwrap() + n).to_string()
                                    }
                                    None => c[&t].clone(),
                                }
                            } else {
                                t
                            }
                        })
                        .collect();
                    let atom = format!("{d}({})", args.join(","));
                    checked += 1;
                    if !dump.contains(&atom) {
                        problems.push(format!(
                            "world {n}: query {q} shows {} ({}), but {atom} does not hold under {c:?}\n{trunk}",
                            a["bindings"], a["assurance"]
                        ));
                    }
                }
            }
        }
    }
    eprintln!(
        "{worlds} worlds accepted, {answers} answers shown, {checked} answer-completion pairs checked, {explained} atoms explained, {complete} decidable answers required"
    );
    assert!(complete > 0, "no decidable answer was required: the completeness check checks nothing");
    assert!(worlds >= count / 3, "too few random worlds were accepted ({worlds} of {count})");
    assert!(problems.is_empty(), "{} unsound answers; the first:\n{}", problems.len(), problems[0]);
}
