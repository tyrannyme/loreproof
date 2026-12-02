//! Every verdict the gate reports with an assurance word, checked by brute force against the kernel (system spec 1.2, 5,
//! 6, 8, 9, 6.4). Small random worlds are generated (tiny domains, so that every witness and every choice assignment
//! can be enumerated): rules with guards that add constants and compare two unknowns, offsets, negation, `before`
//! facts, `same` statements, closures, unknowns with each marking, choices, `unreachable` statements whose bodies
//! mention unknowns, branches and a merged continuity, claim sets with every kind of line, expectations and proposals.
//! Each world is run through the real `loreproof` binary, and what it reports is compared with the truth computed by
//! the kernel library over every witness and every choice assignment. Each property is one-directional:
//!
//! 1. A violation reported `witness_dependent: no` occurs under every admissible witness (domains and `before` facts)
//!    for which the check completes; one reported under every reachable combination occurs under every one, and one
//!    reported under listed combinations occurs under exactly those (for the witness the gate found).
//! 2. A rejection with a `contradiction` that is `proved` or `checked` (not unresolved): no witness makes the candidate
//!    continuity free of world violations. An accepted state: the stored witness does (the kernel's own check).
//! 3. Claim lines: `entailed` holds in every consistent completion and reachable combination, `refuted` conflicts in
//!    every one, and `not`, `or`, `if`, `not same` and `before` lines agree with spec 6.2 evaluated by brute force.
//! 4. An expectation `proved` or `checked` holds under the stored witness; one rejected as hanging on an unknown
//!    differs between two consistent completions that agree on the contribution's own unknowns.
//! 5. `tenable` hypotheses have a witness free of contradictions under every reachable combination, `untenable` ones
//!    (`proved` or `checked`) have none; the pairs `accounts` lists as clashes are decided and are exactly the brute-force
//!    ones, apart from those it lists as not decided; families are the brute-force ones.
//! 6. A proposal `adoptable` is accepted when adopted now; one that `conflicts` is not, and has no consistent witness.
//! 7. Every feasible candidate of a marked entity-valued unknown is reported feasible or not decided, and each reported
//!    feasible and decided is feasible by brute force; likewise for narrowing.
//! 8. Everything reported `proved` comes with a certificate the kernel accepts (for a claim line, the one `prove` gives).
//! 9. Read commands: an atom `explain` shows holds under every admissible witness and reachable combination, one it
//!    leaves out holds under some and fails under others, one it says holds under none holds under none; every ground
//!    answer `query` shows holds under every one.
//! 10. A second store that differs only in the witness stored for the trunk gives the same output, byte for byte, for
//!     every read command (spec 13.1).
//! 11. Claim statuses and read commands agree: `query` answers a ground atom exactly when `explain` shows it, leaves it
//!     out exactly when `explain` does, and a plain claim line is `entailed` exactly when `explain` shows its atom.
//! 12. A rejected candidate lists violations of the candidate state under one coherent witness: where all hold whatever
//!     the witness, each holds under every admissible witness that extends the stored one (so under the stored witness
//!     extended with the contribution's values, which the report is about); where some are unresolved, all of them hold
//!     under one witness, under which the view without the contribution has none of them, or all (canon's own
//!     violations under the values the search tried are listed only when the contribution has none of its own there).
//! 13. `check` and `submit` of the candidate give the same output, and the store the same files, with `--threads 1`
//!     and `--threads 8`.
//!
//! Whether a violation is a `contradiction` is decided, independently of the gate, by a kind view written here from the
//! specification (`kinds_text`): never from the one justification the explainer reports. Generated closures cover
//! patterns as well as whole predicates, so a violation's kind varies between its matches and its combinations. A
//! quarter of the worlds run with `--small-limits`, under which every limit above which the gate falls back (choice
//! combinations, cases of `or` lines, hypotheses judged, family sizes, witnesses tried) is tiny, so that the fallbacks
//! are checked on small worlds.
//!
//! `LP_VERDICTS=N,SEED` runs N worlds from another seed (the default, 1,000 worlds, takes about a minute; the large run
//! is `LP_VERDICTS=20000`). A counterexample is shrunk to a small world and written under `runs/gate-tests/verdicts-cex/`.
mod common;
use common::*;
use loreproof_kernel::View;
use serde_json::Value;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::rc::Rc;
use std::sync::Mutex;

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
    fn int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % (hi - lo + 1) as u64) as i64
    }
    fn chance(&mut self, k: usize, of: usize) -> bool {
        self.below(of) < k
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Worlds
// ---------------------------------------------------------------------------------------------------------------

/// A generated world: the bodies (lines after the header) of the genesis, of an optional second owner contribution
/// that creates a merged continuity, and of the candidate contribution.
#[derive(Clone, Debug)]
struct World {
    genesis: Vec<String>,
    merge: Vec<String>,
    cand: Vec<String>,
    /// Run with `--small-limits`: every limit above which the gate falls back is tiny, so the fallbacks run.
    small: bool,
}

impl World {
    /// A world from its text (`World::text`).
    fn parse(text: &str) -> World {
        let mut parts: Vec<Vec<String>> = vec![vec![], vec![], vec![]];
        let mut k = 0;
        let mut small = false;
        for l in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
            match l {
                "=== genesis" => k = 0,
                "=== merge" => k = 1,
                "=== candidate" => k = 2,
                "=== small limits" => small = true,
                _ => parts[k].push(l.to_string()),
            }
        }
        World { cand: parts.pop().unwrap(), merge: parts.pop().unwrap(), genesis: parts.pop().unwrap(), small }
    }
    fn text(&self) -> String {
        format!(
            "{}=== genesis\n{}\n=== merge\n{}\n=== candidate\n{}\n",
            if self.small { "=== small limits\n" } else { "" },
            self.genesis.join("\n"),
            self.merge.join("\n"),
            self.cand.join("\n")
        )
    }
}

const VOCAB: &str = "sort p.
entity a : p.
entity b : p.
entity c : p.
pred at(p, time).
pred mark(time).
pred stamp(time).
pred who(p).
pred pick(time).
pred sel(p).
pred d0(p, time).
pred d1(p, p).
pred d2(time).
pred d3(p).
pred d6(time).";

const OPS: [&str; 6] = ["<", "<=", ">", ">=", "=", "!="];

/// What the generator knows about the unknowns of a world, for drawing facts and claim lines.
struct Names {
    c_choice: bool,
    k_choice: bool,
    alias: bool,
}

fn op(r: &mut Rng) -> &'static str {
    OPS[r.below(OPS.len())]
}

/// A fact for a contribution: constants, unknowns, offsets, `before` facts.
fn fact(r: &mut Rng, n: &Names) -> String {
    let k = r.int(0, 10);
    let c = if n.alias && r.chance(1, 2) { "c2" } else { "c" };
    match r.below(16) {
        0 => format!("at(a, {k})."),
        1 => format!("at(b, {k})."),
        2 => format!("at({c}, {k})."),
        3 => format!("mark({k})."),
        4 => format!("stamp({k})."),
        5 => "who(a).".into(),
        6 => "who(b).".into(),
        7 => format!("at(?e, {k})."),
        8 => format!("mark(?u + {}).", r.int(0, 2)),
        9 => format!("at({c}, ?v)."),
        10 => format!("before(?u, {k}, 0)."),
        11 => format!("before({}, ?v, 0).", r.int(0, 6)),
        12 => "before(?u, ?v, 0).".into(),
        13 => format!("at(?k, {k})."),
        14 => format!("stamp(?u + {}).", r.int(0, 1)),
        _ => format!("mark(?v - {}).", r.int(0, 2)),
    }
}

/// A plain claim atom (no trailing dot).
fn claim_atom(r: &mut Rng, n: &Names) -> String {
    let k = r.int(0, 10);
    match r.below(16) {
        0 => format!("at(a, {k})"),
        1 => format!("at(c, {k})"),
        2 => format!("mark({k})"),
        3 => format!("stamp({k})"),
        4 => "who(a)".into(),
        5 => "who(b)".into(),
        6 => format!("at(b, ?u + {})", r.int(0, 2)),
        7 => "mark(?u)".into(),
        8 => "at(c, ?v)".into(),
        9 => "d3(a)".into(),
        10 => format!("d2({k})"),
        11 => format!("d6({k})"),
        12 => format!("d0(c, {k})"),
        13 if n.c_choice => "mark(?c)".into(),
        13 => "at(?e, ?v)".into(),
        14 => format!("at(?e, {k})"),
        15 if n.k_choice => "sel(c)".into(),
        _ => "who(c)".into(),
    }
}

/// A claim line of any kind.
fn claim_line(r: &mut Rng, n: &Names) -> String {
    match r.below(12) {
        0..=3 => format!("{}.", claim_atom(r, n)),
        4 | 5 => format!("not {}.", claim_atom(r, n)),
        6 => format!("{} or {}.", claim_atom(r, n), claim_atom(r, n)),
        7 => format!("{} if {}.", claim_atom(r, n), claim_atom(r, n)),
        8 => format!("{} if not {}.", claim_atom(r, n), claim_atom(r, n)),
        9 => match r.below(4) {
            0 => "same a = b.".into(),
            1 if n.alias => "not same c2 = c.".into(),
            2 => "not same a = b.".into(),
            _ => "same b = c.".into(),
        },
        10 => match r.below(3) {
            0 => format!("before(?u, ?v, {}).", r.int(0, 2)),
            1 => format!("before(?u, {}, 0).", r.int(0, 9)),
            _ => format!("before({}, ?v, 0).", r.int(0, 9)),
        },
        _ => format!("{} if {}, not {}.", claim_atom(r, n), claim_atom(r, n), claim_atom(r, n)),
    }
}

/// An expectation line.
fn expect_line(r: &mut Rng, own: bool) -> String {
    let k = r.int(0, 10);
    match r.below(12) {
        0 => "at(c, ?u).".into(),
        1 => format!("mark({k})."),
        2 => format!("d0(a, {k})."),
        3 => "d3(c).".into(),
        4 => format!("d6({k})."),
        5 => "who(a).".into(),
        6 => format!("not d2({k})."),
        7 => format!("not at(_, {k})."),
        8 => "not who(c).".into(),
        9 => "at(?e, ?v).".into(),
        10 if own => "mark(?x).".into(),
        10 => "d2(?u).".into(),
        _ => "not mark(?u).".into(),
    }
}

fn gen(r: &mut Rng) -> World {
    let mut g: Vec<String> = vec!["@in trunk".into()];
    g.extend(VOCAB.lines().map(str::to_string));
    let alias = r.chance(1, 4);
    if alias {
        g.push("entity c2 : p.".into());
        g.push("same c2 = c.".into());
    }
    let ub = r.int(1, 6);
    g.push(format!("unknown ?u : time in [{ub}, {}].", ub + r.int(0, 2)));
    let vb = r.int(1, 7);
    g.push(format!("unknown ?v : time in [{vb}, {}].", vb + r.int(1, 2)));
    let marking = ["", " undecided", " sealed", " unknowable", " sealed"][r.below(5)];
    let edom = if r.chance(1, 2) { "{a, b}" } else { "{a, b, c}" };
    g.push(format!("unknown ?e : p in {edom}{marking}."));
    let cb = r.int(0, 7);
    let c_choice = r.chance(2, 3);
    g.push(format!("{} ?c : time in [{cb}, {}].", if c_choice { "choice" } else { "unknown" }, cb + r.int(0, 2)));
    let k_choice = r.chance(1, 2);
    g.push(format!("{} ?k : p in {{b, c}}.", if k_choice { "choice" } else { "unknown" }));
    let n = Names { c_choice, k_choice, alias };
    if c_choice {
        g.push("pick(?c).".into());
    }
    if k_choice {
        g.push("sel(?k).".into());
    }
    // Facts.
    let c = if alias { "c2" } else { "c" };
    let pool = [
        format!("at(a, {}).", r.int(0, 10)),
        format!("at(b, {}).", r.int(0, 10)),
        format!("at({c}, ?u)."),
        "at(?e, ?v).".to_string(),
        "at(?k, ?c).".to_string(),
        format!("mark({}).", r.int(0, 10)),
        "mark(?u).".to_string(),
        "mark(?c).".to_string(),
        format!("stamp({}).", r.int(0, 10)),
        format!("stamp({}).", r.int(0, 10)),
        "who(?e).".to_string(),
        format!("at(c, ?u + {}).", r.int(0, 3)),
        format!("mark(?v - {}).", r.int(0, 2)),
        format!("at(b, ?c + {}).", r.int(1, 2)),
        "stamp(?v).".to_string(),
    ];
    for (i, f) in pool.iter().enumerate() {
        let p = if i == 14 { 6 } else { 2 };
        if r.below(p) == 0 {
            g.push(f.clone());
        }
    }
    for b in [
        "before(?u, ?v, 1).",
        "before(?c, ?v, 0).",
        "before(2, ?u, 0).",
        "before(?u, 9, 0).",
        "before(?v, ?u, 2).",
        "before(?u + 2, ?v - 1, 0).",
    ] {
        if r.chance(1, 6) {
            g.push(b.into());
        }
    }
    if r.chance(1, 6) {
        g.push("closed stamp(_).".into());
    }
    if r.chance(1, 8) {
        g.push("closed mark(_).".into());
    }
    // Closures over patterns, not whole predicates: an absence is then covered under some bindings (or some choice
    // values) and open under others, so that a violation's kind varies between its matches and its combinations.
    for c in [
        format!("closed stamp({}).", r.int(0, 10)),
        format!("closed mark({}).", r.int(0, 10)),
        "closed at(a, _).".to_string(),
        format!("closed at(b, {}).", r.int(0, 10)),
        "closed who(a).".into(),
    ] {
        if r.chance(1, 5) {
            g.push(c);
        }
    }
    // Rules, at least one per derived predicate.
    let k = |r: &mut Rng| r.int(-2, 12);
    let mut rules = vec![
        format!("d0(P, T) :- at(P, T), mark(S), T + {} {} S.", r.int(0, 6), op(r)),
        format!("d0(P, T) :- at(P, T), T {} {}.", op(r), k(r)),
        format!("d1(P, Q) :- at(P, T), at(Q, S), T {} S.", op(r)),
        format!("d1(P, Q) :- at(P, T), at(Q, S), T + {} <= S, P != Q.", r.int(0, 4)),
        "d2(T) :- mark(T), not at(a, T).".to_string(),
        format!("d2(T) :- mark(T), mark(S), T + S {} {}.", op(r), k(r)),
        format!("d3(P) :- at(P, T), mark(S), T + S {} {}.", op(r), k(r)),
        "d3(P) :- at(P, T), not d2(T).".to_string(),
        "d6(T) :- stamp(T).".to_string(),
        format!("d6(T) :- mark(T), stamp(S), T + {} {} S.", r.int(0, 3), op(r)),
    ];
    if r.chance(1, 3) {
        rules.push(format!("d1(P, Q) :- sel(P), at(Q, T), pick(S), S {} T.", op(r)));
    }
    for (i, rule) in rules.iter().enumerate() {
        if i % 2 == 0 || r.chance(2, 3) {
            g.push(rule.clone());
        }
    }
    // Constraints: contradictions, missing-kind ones over base and derived absences, with and without unknowns below.
    let cons = [
        format!("constraint late(P, T) :- at(P, T), T > {}.", r.int(6, 12)),
        "constraint clash(P) :- at(P, T), mark(T).".to_string(),
        "constraint nostamp(T) :- mark(T), not stamp(T).".to_string(),
        "constraint nod6(T) :- mark(T), not d6(T).".to_string(),
        "constraint need(P) :- who(P), not d3(P).".to_string(),
        format!("constraint early(P) :- who(P), at(P, T), T < {}.", r.int(1, 8)),
        format!("constraint gap(T, S) :- mark(T), stamp(S), T + {} > S, T < S.", r.int(0, 3)),
        "constraint unstamped(P) :- at(P, T), not d6(T).".to_string(),
        "constraint dup(T) :- stamp(T), mark(T).".to_string(),
        format!("constraint pair(P, Q) :- d1(P, Q), P != Q, at(P, T), T > {}.", r.int(2, 9)),
        // One violation for every match: a contradiction where the absence is covered and missing where it is not.
        "constraint zmark() :- mark(T), not stamp(T).".to_string(),
        "constraint zat() :- who(P), not at(P, 3).".to_string(),
    ];
    for cst in &cons {
        if r.chance(1, 4) {
            g.push(cst.clone());
        }
    }
    // `unreachable` statements, some of whose bodies mention unknowns: which combinations are reachable then depends
    // on the witness.
    if c_choice || k_choice {
        let mut un = vec![];
        if c_choice {
            un.push(format!("unreachable late_pick(T) :- pick(T), T > {}.", cb + r.int(0, 2)));
            un.push("unreachable u_dep(T, S) :- pick(T), mark(S), T > S.".to_string());
            un.push(format!("unreachable v_dep(T) :- pick(T), at({c}, T).",));
            un.push("unreachable w_dep(T) :- pick(T), at(?e, T).".to_string());
        }
        if k_choice {
            un.push("unreachable who_dep() :- sel(P), who(P).".to_string());
            un.push("unreachable k_dep(P) :- sel(P), at(P, ?u).".to_string());
        }
        for u in un {
            if r.chance(1, 3) {
                g.push(u);
            }
        }
    }
    // Branches.
    let br = r.chance(1, 2);
    let alt = br && r.chance(1, 2);
    let mut br_facts = vec![];
    let mut alt_facts = vec![];
    if br {
        g.push("@continuity br from trunk".into());
        g.push("@in br".into());
        for _ in 0..r.int(1, 2) {
            let f = fact(r, &n);
            if !f.starts_with("before") {
                br_facts.push(f.clone());
            }
            g.push(f);
        }
    }
    if alt {
        g.push("@continuity alt from trunk".into());
        g.push("@in alt".into());
        for _ in 0..r.int(1, 2) {
            let f = fact(r, &n);
            if !f.starts_with("before") {
                alt_facts.push(f.clone());
            }
            g.push(f);
        }
    }
    // Claim sets.
    if r.chance(3, 4) {
        for i in 0..r.int(1, 5) {
            let cont = if br && r.chance(1, 6) { "br" } else { "trunk" };
            g.push(format!("@claims r{i} in {cont}"));
            if r.chance(1, 8) {
                g.push(format!("entity z{i} : p."));
                g.push(format!("at(z{i}, {}).", r.int(0, 10)));
            }
            for _ in 0..r.int(1, 3) {
                g.push(claim_line(r, &n));
            }
        }
    }
    // Expectations of the genesis.
    if r.chance(1, 3) {
        g.push("@expect trunk".into());
        for _ in 0..r.int(1, 2) {
            g.push(expect_line(r, false));
        }
    }
    // Proposals.
    if r.chance(1, 3) {
        g.push("@proposed trunk".into());
        for _ in 0..r.int(1, 2) {
            g.push(fact(r, &n));
        }
    }
    // The merged continuity, by the owner in a second entry.
    let mut merge = vec![];
    let merged = alt && !br_facts.is_empty() && !alt_facts.is_empty() && r.chance(2, 3);
    if merged {
        merge.push("@continuity m from trunk merges br, alt".into());
        merge.push("@in m".into());
        merge.push("@carry br".into());
        merge.push(br_facts[r.below(br_facts.len())].clone());
        merge.push("@carry alt".into());
        merge.push(alt_facts[r.below(alt_facts.len())].clone());
        if r.chance(1, 2) {
            merge.push("@in m".into());
            merge.push(fact(r, &n));
        }
    }
    // The candidate.
    let conts: Vec<&str> = [Some("trunk"), br.then_some("br"), merged.then_some("m")].into_iter().flatten().collect();
    let cc = if r.chance(2, 3) { "trunk" } else { conts[r.below(conts.len())] };
    let mut x = vec![format!("@in {cc}")];
    let own = r.chance(1, 5);
    if own {
        let xb = r.int(1, 8);
        x.push(format!("unknown ?x : time in [{xb}, {}].", xb + r.int(0, 2)));
        x.push(if r.chance(1, 2) { "mark(?x).".into() } else { "at(a, ?x).".into() });
    }
    for _ in 0..r.int(1, 3) {
        x.push(fact(r, &n));
    }
    if r.chance(2, 3) {
        x.push(format!("@expect {cc}"));
        for _ in 0..r.int(1, 2) {
            x.push(expect_line(r, own));
        }
    }
    if r.chance(1, 4) {
        x.push(format!("@claims s0 in {cc}"));
        for _ in 0..r.int(1, 2) {
            x.push(claim_line(r, &n));
        }
    }
    if r.chance(1, 4) {
        x.push(format!("@proposed {cc}"));
        x.push(fact(r, &n));
    }
    let small = r.chance(1, 4);
    World { genesis: g, merge, cand: x, small }
}

// ---------------------------------------------------------------------------------------------------------------
// Views, as the kernel library sees them
// ---------------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct ClaimSetP {
    name: String,
    cont: String,
    ents: Vec<String>,
    lines: Vec<String>,
}

/// What a sequence of contributions puts in each continuity: its parent and its own statements (carried facts
/// included), the claim sets in declaration order, and the expectations.
#[derive(Clone, Debug, Default)]
struct Parsed {
    parent: BTreeMap<String, String>,
    own: BTreeMap<String, Vec<String>>,
    claims: Vec<ClaimSetP>,
    /// Expectations: (entry index among the parsed bodies, continuity, line).
    expects: Vec<(usize, String, String)>,
}

impl Parsed {
    fn of(bodies: &[&[String]]) -> Parsed {
        let mut p = Parsed::default();
        p.own.insert("trunk".into(), vec![]);
        for (bi, body) in bodies.iter().enumerate() {
            let (mut sec, mut cont) = ("", String::new());
            for l in body.iter() {
                let w: Vec<&str> = l.split_whitespace().collect();
                if let Some(c) = l.strip_prefix("@in ") {
                    (sec, cont) = ("in", c.trim().to_string());
                } else if l.starts_with("@carry ") {
                    sec = "in";
                } else if w.first() == Some(&"@continuity") {
                    p.parent.insert(w[1].into(), w[3].trim_end_matches(',').into());
                    p.own.entry(w[1].into()).or_default();
                    sec = "";
                } else if w.first() == Some(&"@claims") {
                    p.claims.push(ClaimSetP { name: w[1].into(), cont: w[3].into(), ents: vec![], lines: vec![] });
                    sec = "claims";
                } else if let Some(c) = l.strip_prefix("@expect ") {
                    (sec, cont) = ("expect", c.trim().to_string());
                } else if l.starts_with('@') {
                    sec = "";
                } else {
                    match sec {
                        "in" => p.own.entry(cont.clone()).or_default().push(l.clone()),
                        "claims" => {
                            let cs = p.claims.last_mut().unwrap();
                            if l.starts_with("entity ") {
                                cs.ents.push(l.clone());
                            } else {
                                cs.lines.push(l.clone());
                            }
                        }
                        "expect" => p.expects.push((bi, cont.clone(), l.clone())),
                        _ => {}
                    }
                }
            }
        }
        p
    }
    /// The continuity and its ancestors, root first.
    fn chain(&self, cont: &str) -> Vec<String> {
        let mut out = vec![cont.to_string()];
        while let Some(p) = self.parent.get(out.last().unwrap()) {
            out.push(p.clone());
        }
        out.reverse();
        out
    }
    fn view_text(&self, cont: &str) -> String {
        self.chain(cont).iter().flat_map(|c| self.own.get(c).into_iter().flatten()).map(|l| format!("{l}\n")).collect()
    }
    /// The claim sets a continuity has, its ancestors' included, in declaration order.
    fn sets_in(&self, cont: &str) -> Vec<&ClaimSetP> {
        let chain = self.chain(cont);
        self.claims.iter().filter(|c| chain.contains(&c.cont)).collect()
    }
}

/// One evaluation: under one witness and one choice assignment.
struct Ev {
    reach: bool,
    /// World violations and expectation failures: constraint, argument values, and whether its kind is
    /// `contradiction` (no open absence in the kernel's justification).
    viol: Vec<(String, Vec<String>, bool)>,
    dump: HashSet<String>,
}

impl Ev {
    fn world(&self) -> bool {
        self.reach && self.viol.iter().any(|v| !v.0.starts_with("expect_"))
    }
    fn contradiction(&self) -> bool {
        self.reach && self.viol.iter().any(|v| !v.0.starts_with("expect_") && v.2)
    }
    fn admissible(&self) -> bool {
        !self.viol.iter().any(|v| v.0 == "before_violated")
    }
}

type Map = BTreeMap<String, String>;

/// Evaluations by (witness, assignment); `None` where the kernel's check did not complete.
type Evals = HashMap<(usize, usize), Option<Rc<Ev>>>;

/// Every witness and every choice assignment of a view, evaluated by the kernel when first needed.
struct Brute {
    view: View,
    ws: Vec<Map>,
    cs: Vec<Map>,
    ev: RefCell<Evals>,
    cons: RefCell<Option<Vec<usize>>>,
    /// The view's text, and its kind view (`kinds_text`), whose violations are exactly the contradictions: built when
    /// first needed; `None` for a kind view itself.
    text: Option<String>,
    kinds: RefCell<Option<Option<Rc<Brute>>>>,
}

fn product(view: &View, syms: &[usize]) -> Vec<Map> {
    let mut out: Vec<Map> = vec![Map::new()];
    for &k in syms {
        let s = &view.syms()[k];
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

impl Brute {
    fn new(text: &str) -> Option<Brute> {
        let view = loreproof_kernel::load(&[("v.lore".into(), text.as_bytes().to_vec())]).ok()?;
        let choices = view.choices();
        let unknowns: Vec<usize> = (0..view.syms().len()).filter(|k| !choices.contains(k)).collect();
        let ws = product(&view, &unknowns);
        let cs = product(&view, choices);
        Some(Brute {
            view,
            ws,
            cs,
            ev: RefCell::new(HashMap::new()),
            cons: RefCell::new(None),
            text: Some(text.to_string()),
            kinds: RefCell::new(None),
        })
    }
    /// The kind view of this view, built independently of the gate from the text: a violation is a contradiction when
    /// some derivation of it relies on no open absence (system spec 5.1, 6.4).
    fn kinds(&self) -> Option<Rc<Brute>> {
        if let Some(k) = self.kinds.borrow().as_ref() {
            return k.clone();
        }
        let k = self.text.as_ref().and_then(|t| {
            let mut b = Brute::new(&kinds_text(t))?;
            b.text = None;
            Some(Rc::new(b))
        });
        *self.kinds.borrow_mut() = Some(k.clone());
        k
    }
    fn has_choices(&self) -> bool {
        !self.view.choices().is_empty()
    }
    fn vals(&self, w: usize, c: usize) -> Map {
        let mut m = self.ws[w].clone();
        m.extend(self.cs[c].clone());
        m
    }
    fn ev(&self, w: usize, c: usize) -> Option<Rc<Ev>> {
        if let Some(e) = self.ev.borrow().get(&(w, c)) {
            return e.clone();
        }
        let wit: String = self.ws[w].iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
        let ch: String = self.cs[c].iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
        let chf = self.has_choices().then_some(("c", ch.as_bytes()));
        // The kind of each violation: whether the kind view has it (every violation of the model, not only those of the
        // first violating combination: this is a check of one combination).
        let kind: Option<Rc<Ev>> = if self.text.is_some() { self.kinds().and_then(|k| k.ev(w, c)) } else { None };
        let e = loreproof_kernel::check(&self.view, Some(("w", wit.as_bytes())), chf, 50_000_000).ok().map(|got| {
            let all = all_violations(&got.model);
            let viol = all
                .into_iter()
                .map(|(name, args)| {
                    let k = kind.as_ref().is_some_and(|k| k.viol.iter().any(|x| x.0 == format!("{KP}{name}") && x.1 == args));
                    (name, args, k)
                })
                .collect();
            Rc::new(Ev { reach: got.unreachable.is_empty(), viol, dump: got.model.dump().into_iter().collect() })
        });
        self.ev.borrow_mut().insert((w, c), e.clone());
        e
    }
    /// A witness is consistent when every check completes, some assignment is reachable, and no reachable one has a
    /// world violation.
    fn consistent(&self, w: usize) -> bool {
        let mut any = false;
        for c in 0..self.cs.len() {
            let Some(e) = self.ev(w, c) else { return false };
            if e.world() {
                return false;
            }
            any |= e.reach;
        }
        any
    }
    fn cons(&self) -> Vec<usize> {
        if let Some(c) = self.cons.borrow().as_ref() {
            return c.clone();
        }
        let c: Vec<usize> = (0..self.ws.len()).filter(|&w| self.consistent(w)).collect();
        *self.cons.borrow_mut() = Some(c.clone());
        c
    }
    /// The (witness, assignment) pairs of consistent witnesses and reachable assignments.
    fn pairs(&self) -> Vec<(usize, usize)> {
        let mut out = vec![];
        for w in self.cons() {
            for c in 0..self.cs.len() {
                if self.ev(w, c).is_some_and(|e| e.reach) {
                    out.push((w, c));
                }
            }
        }
        out
    }
    /// The index of a witness by its values, entity names read through `same`.
    fn find_w(&self, w: &Map) -> Option<usize> {
        let norm = |m: &Map| -> Map { m.iter().map(|(k, v)| (k.clone(), rep(&self.view, v))).collect() };
        let want = norm(w);
        self.ws.iter().position(|x| norm(x) == want)
    }
    fn find_c(&self, c: &Map) -> Option<usize> {
        let norm = |m: &Map| -> Map { m.iter().map(|(k, v)| (k.clone(), rep(&self.view, v))).collect() };
        let want = norm(c);
        self.cs.iter().position(|x| norm(x) == want)
    }
}

/// The prefix of the kind view's copies.
const KP: &str = "lpk_";

/// Every violation in a model (constraint name, argument values): the kernel's check of one combination reports them all.
fn all_violations(m: &loreproof_kernel::Model) -> Vec<(String, Vec<String>)> {
    let view = m.view();
    let mut out = vec![];
    for (c, p) in view.preds().iter().enumerate().filter(|(_, p)| p.constraint && !p.unreachable) {
        for row in 0..m.count(c) {
            let vals = m.row(c, row).unwrap_or_default();
            out.push((p.name.clone(), vals.iter().zip(&p.cols).map(|(v, ty)| view.val(*ty, *v)).collect()));
        }
    }
    out
}

/// Whether a literal is an atom (`p(...)`), as opposed to a guard.
fn is_atom(l: &str) -> bool {
    let name: String = l.chars().take_while(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == '_').collect();
    !name.is_empty() && l[name.len()..].starts_with('(')
}

/// The kind view of a view's text, one statement per line (written here from the specification, independently of the
/// gate): every constraint becomes a copy `lpk_c` derivable only without an open absence, through copies of the derived
/// predicates: a negated atom of a base predicate is kept and joined, for each closure of it, by the guards that make the
/// closure cover it; a negated atom of a derived predicate is always open, so a body with one has no copy.
fn kinds_text(text: &str) -> String {
    let lines: Vec<&str> = text.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
    let mut derived: BTreeSet<String> = BTreeSet::new();
    let mut closures: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    let mut cols: BTreeMap<String, String> = BTreeMap::new();
    for l in &lines {
        if let Some(rest) = l.strip_prefix("closed ") {
            if let Some((p, args)) = split_atom(rest) {
                closures.entry(p).or_default().push(args);
            }
        } else if let Some(rest) = l.strip_prefix("pred ") {
            if let Some((name, c)) = rest.split_once('(') {
                cols.insert(name.trim().to_string(), c.split(')').next().unwrap_or("").to_string());
            }
        } else if let Some((head, _)) = l.split_once(":-") {
            if !l.starts_with("constraint ") && !l.starts_with("unreachable ") {
                derived.insert(head.split('(').next().unwrap_or("").trim().to_string());
            }
        }
    }
    let mut out: Vec<String> = vec![];
    for l in &lines {
        if !l.starts_with("constraint ") {
            out.push(l.to_string());
        }
    }
    for d in &derived {
        out.push(format!("pred {KP}{d}({}).", cols.get(d).cloned().unwrap_or_default()));
    }
    // The built-in constraint (kernel spec 2.5) has no negation: its copy is itself.
    out.push(format!("constraint {KP}before_violated(A, B, G) :- before(A, B, G), A + G > B."));
    for l in &lines {
        let Some((head, body)) = l.split_once(":-") else { continue };
        if l.starts_with("unreachable ") {
            continue;
        }
        let head = head.trim();
        let new_head = match head.strip_prefix("constraint ") {
            Some(h) => format!("constraint {KP}{h}"),
            None => format!("{KP}{head}"),
        };
        let mut bodies: Vec<Vec<String>> = vec![vec![]];
        for lit in conditions(body.trim().trim_end_matches('.')) {
            let alts: Vec<String> = if let Some(a) = lit.strip_prefix("not ") {
                let Some((p, args)) = split_atom(a) else { continue };
                if derived.contains(&p) {
                    vec![]
                } else {
                    closures
                        .get(&p)
                        .into_iter()
                        .flatten()
                        .filter_map(|c| {
                            let mut alt = vec![lit.clone()];
                            for (t, k) in args.iter().zip(c) {
                                if k == "_" {
                                    continue;
                                }
                                if t == "_" {
                                    return None;
                                }
                                alt.push(format!("{} = {k}", t.replace('+', " + ").replace('-', " - ")));
                            }
                            Some(alt.join(", "))
                        })
                        .collect()
                }
            } else if is_atom(&lit) && derived.contains(lit.split('(').next().unwrap_or("")) {
                vec![format!("{KP}{lit}")]
            } else {
                vec![lit.clone()]
            };
            bodies = bodies.iter().flat_map(|b| alts.iter().map(move |a| [b.clone(), vec![a.clone()]].concat())).collect();
        }
        for b in bodies {
            out.push(format!("{new_head} :- {}.", b.join(", ")));
        }
    }
    out.iter().map(|l| format!("{l}\n")).collect()
}

/// The conditions of an `if` line: split at the commas that are not inside an atom.
fn conditions(s: &str) -> Vec<String> {
    let (mut out, mut cur, mut depth) = (vec![], String::new(), 0);
    for ch in s.chars() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    out.push(cur.trim().to_string());
    out
}

/// An entity name read as the kernel reads it (the representative of its `same` class); anything else unchanged.
fn rep(view: &View, name: &str) -> String {
    view.ent(name).map(|k| view.entities()[k].0.clone()).unwrap_or_else(|| name.to_string())
}

/// `pred(arg, ...)` split, spaces removed, trailing dot dropped.
fn split_atom(s: &str) -> Option<(String, Vec<String>)> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    let s = s.trim_end_matches('.');
    let (p, rest) = s.split_once('(')?;
    let inner = rest.strip_suffix(')')?;
    let args = if inner.is_empty() { vec![] } else { inner.split(',').map(str::to_string).collect() };
    Some((p.to_string(), args))
}

/// A term under values: `?u`, `?u+3`, `?u-1`, an entity (its representative), an integer or `_`.
fn term(view: &View, t: &str, vals: &Map) -> Option<String> {
    if t == "_" {
        return Some("_".into());
    }
    if let Some(rest) = t.strip_prefix('?') {
        return match rest.find(['+', '-']) {
            Some(k) => {
                let name = format!("?{}", &rest[..k]);
                let off: i64 = rest[k..].trim_start_matches('+').parse().ok()?;
                let v: i64 = vals.get(&name)?.parse().ok()?;
                Some((v + off).to_string())
            }
            None => vals.get(t).map(|v| rep(view, v)),
        };
    }
    if let Ok(n) = t.parse::<i64>() {
        return Some(n.to_string());
    }
    Some(rep(view, t))
}

/// An atom as written, under values: predicate and argument values (`_` kept).
fn ground(view: &View, atom: &str, vals: &Map) -> Option<(String, Vec<String>)> {
    let (p, args) = split_atom(atom)?;
    let args: Option<Vec<String>> = args.iter().map(|a| term(view, a, vals)).collect();
    Some((p, args?))
}

fn matches(pat: &[String], got: &[String]) -> bool {
    pat.len() == got.len() && pat.iter().zip(got).all(|(p, g)| p == "_" || p == g)
}

/// Whether an atom as written holds in an evaluation (a pattern with `_` holds when some fact matches it). A `before`
/// atom holds when the order it states does (`A + G <= B`).
fn holds(view: &View, e: &Ev, atom: &str, vals: &Map) -> Option<bool> {
    let (p, args) = ground(view, atom, vals)?;
    if p == "before" {
        let n: Vec<i64> = args.iter().map(|a| a.parse().ok()).collect::<Option<_>>()?;
        return Some(n[0] + n[2] <= n[1]);
    }
    if args.iter().any(|a| a == "_") {
        let prefix = format!("{p}(");
        return Some(e.dump.iter().filter(|f| f.starts_with(&prefix)).any(|f| split_atom(f).is_some_and(|(_, g)| matches(&args, &g))));
    }
    Some(e.dump.contains(&format!("{p}({})", args.join(","))))
}

// ---------------------------------------------------------------------------------------------------------------
// The properties
// ---------------------------------------------------------------------------------------------------------------

const NAMES: [&str; PROPS] = [
    "of any kind",
    "1 witness/choice independence of violations",
    "2 contradictions and accepted states",
    "3 claim-line statuses",
    "4 expectations",
    "5 hypotheses and accounts",
    "6 proposals",
    "7 feasible candidates and narrowing",
    "8 certificates of proved results",
    "9 read commands",
    "10 the same report whichever witness is stored",
    "11 claim statuses and read commands agree",
    "12 a rejection lists violations of one coherent witness",
    "13 the same state and output whatever the number of threads",
];

/// How many properties there are, the first (any kind) included.
const PROPS: usize = 14;

/// Counts of checks and counterexamples, by property.
#[derive(Default)]
struct Tally {
    checks: [u64; PROPS],
    worlds: u64,
    cex: Vec<(usize, String, World)>,
}

/// One run of a world: the checks it made and the counterexamples it found, by property.
#[derive(Default)]
struct Run {
    checks: [u64; PROPS],
    bad: Vec<(usize, String)>,
    ran: bool,
    /// The world as run: the genesis without the constraints a rejected genesis violated.
    world: Option<World>,
    /// For the first counterexamples, found on a rejected genesis: the world of that attempt.
    attempts: Vec<World>,
}

impl Run {
    fn check(&mut self, prop: usize, ok: bool, msg: impl FnOnce() -> String) {
        self.checks[prop] += 1;
        if !ok {
            self.bad.push((prop, msg()));
        }
    }
}

fn header(title: &str, base: u64) -> String {
    format!("@contribution\ntitle: {title}\nauthor: owner\nbase: {base}\nsummary: random\n\n")
}

thread_local! {
    /// Whether the world being run uses `--small-limits` (`World::small`).
    static SMALL: RefCell<bool> = const { RefCell::new(false) };
}

/// Runs the gate: this build, or the one `LP_VERDICTS_BIN` names (an earlier version, to reproduce what this one fixed).
fn gate(args: &[&str]) -> Out {
    let bin = std::env::var("LP_VERDICTS_BIN").unwrap_or_else(|_| env!("CARGO_BIN_EXE_loreproof").to_string());
    let small = SMALL.with(|s| *s.borrow());
    let mut args: Vec<&str> = args.to_vec();
    // Release builds do not have the option.
    if small && cfg!(debug_assertions) {
        args.push("--small-limits");
    }
    let o = std::process::Command::new(bin).args(&args).output().expect("run loreproof");
    Out {
        code: o.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&o.stdout).into(),
        stderr: String::from_utf8_lossy(&o.stderr).into(),
    }
}

fn json_of(o: &Out) -> Option<Value> {
    serde_json::from_str(&o.stdout).ok()
}

fn s(v: &Value) -> String {
    v.as_str().unwrap_or("").to_string()
}

/// Verifies a certificate against a view, under a choice assignment when one is given.
fn verifies(view: &View, cert: &str, under: Option<&Map>) -> bool {
    match under {
        Some(a) if !a.is_empty() => {
            let ch: String = a.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
            loreproof_kernel::verify_under(view, ("c", ch.as_bytes()), "p", cert.as_bytes())
                .is_ok_and(|(_, vs)| !vs.is_empty() && vs.iter().all(|(_, r)| r.is_ok()))
        }
        _ => loreproof_kernel::verify(view, "p", cert.as_bytes()).is_ok_and(|vs| !vs.is_empty() && vs.iter().all(|(_, r)| r.is_ok())),
    }
}

/// Properties 1, 2 and 8 for the violations a verdict reports, in the views `views` gives.
fn violations(run: &mut Run, views: &dyn Fn(&str) -> Option<Rc<Brute>>, list: &Value, rejected: bool, what: &str) {
    for d in list.as_array().into_iter().flatten() {
        if d.get("expectation").is_some() {
            continue;
        }
        let cont = s(&d["continuity"]);
        let Some(b) = views(&cont) else { continue };
        let constraint = s(&d["constraint"]);
        let shown = s(&d["violation"]);
        let wd = d["witness_dependent"].as_bool().unwrap_or(true);
        // A violation is identified by its atom with values (kernel spec 3.4): a choice term in it takes the value of
        // the combination it was found under (the first listed, or its `choices`), an unknown the witness's value.
        // When neither is given, any combination may be its basis.
        let occurs = |basis: Option<usize>, w: usize, c: usize| -> Option<bool> {
            let e = b.ev(w, c)?;
            let mut vals = b.ws[w].clone();
            vals.extend(b.cs[basis.unwrap_or(c)].clone());
            let (_, pat) = ground(&b.view, &shown, &vals)?;
            Some(e.viol.iter().any(|v| v.0 == constraint && matches(&pat, &v.1)))
        };
        let tag = format!("{what}: violation {shown} in {cont} ({} {}, wd {wd})", s(&d["kind"]), s(&d["assurance"]));
        // Which combinations it is said to occur under: every reachable one, or the listed ones.
        let occ = &d["occurs"];
        let combo = |a: &Value| -> Option<usize> {
            let m: Map = a.as_object()?.iter().map(|(k, v)| (k.clone(), s(v))).collect();
            b.find_c(&m)
        };
        let listed: Option<Vec<usize>> = if !b.has_choices() || occ["every"] == true || d["choice_dependent"] == false {
            None
        } else {
            occ["under"].as_array().map(|xs| xs.iter().filter_map(combo).collect())
        };
        // A shown atom with a choice in it may also stand for each combination's own value (`clash(?k)` proved).
        let bases: Vec<Option<usize>> = match (listed.as_ref().and_then(|l| l.first()), combo(&d["choices"])) {
            (Some(&l), _) => vec![Some(l), None],
            (None, Some(c)) => vec![Some(c), None],
            _ => std::iter::once(None).chain((0..b.cs.len()).map(Some)).collect(),
        };
        if !wd {
            let first_miss = |basis: Option<usize>| -> Option<(usize, usize)> {
                for w in 0..b.ws.len() {
                    for c in 0..b.cs.len() {
                        if listed.as_ref().is_some_and(|l| !l.contains(&c)) {
                            continue;
                        }
                        let Some(e) = b.ev(w, c) else { continue };
                        if e.reach && e.admissible() && occurs(basis, w, c) != Some(true) {
                            return Some((w, c));
                        }
                    }
                }
                None
            };
            let misses: Vec<Option<(usize, usize)>> = bases.iter().map(|&k| first_miss(k)).collect();
            let ok = misses.iter().any(Option::is_none);
            run.check(1, ok, || {
                let (w, c) = misses[0].unwrap();
                format!("{tag}: said not to hang on the witness, but absent under {:?}", b.vals(w, c))
            });
        }
        // Exactly the listed combinations, for some witness (the one the gate found).
        if b.has_choices() && occ.is_object() && occ["approximate"] != true {
            let count = occ["count"].as_u64();
            let reach = occ["reachable"].as_u64();
            // A withheld argument (`_`) may stand for rows the gate counts apart: then only containment is checked.
            let wild = shown.split(['(', ',', ')']).any(|a| a == "_");
            let count = count.filter(|_| !wild);
            let full = !wild && listed.as_ref().map(|l| Some(l.len() as u64) == count).unwrap_or(true);
            let some = bases.iter().any(|&basis| {
                (0..b.ws.len()).any(|w| {
                    let mut on = vec![];
                    let mut r = 0;
                    for c in 0..b.cs.len() {
                        let Some(e) = b.ev(w, c) else { return false };
                        if e.reach {
                            r += 1;
                            if occurs(basis, w, c) == Some(true) {
                                on.push(c);
                            }
                        }
                    }
                    let n_ok = count.is_none_or(|n| n == on.len() as u64) && reach.is_none_or(|x| x == r);
                    let set_ok = match &listed {
                        None if wild => true,
                        None => on.len() as u64 == r,
                        Some(l) if full => *l == on,
                        Some(l) => l.iter().all(|c| on.contains(c)),
                    };
                    n_ok && set_ok
                })
            });
            run.check(1, some, || format!("{tag}: occurs {occ} matches no witness's combinations"));
        }
        // A definite contradiction: no witness makes the continuity free of world violations.
        let definite = s(&d["kind"]) == "contradiction" && d["unresolved"] != true && !s(&d["assurance"]).is_empty();
        if rejected && definite {
            let free = b.cons();
            run.check(2, free.is_empty(), || {
                format!("{tag}: a definite contradiction, but this witness has no world violation: {:?}", b.ws[free[0]])
            });
        }
        if s(&d["assurance"]) == "proved" {
            let under: Option<Map> = d["proved_under"].as_object().map(|o| o.iter().map(|(k, v)| (k.clone(), s(v))).collect());
            let ok = d["certificate"].as_str().is_some_and(|c| verifies(&b.view, c, under.as_ref()));
            run.check(8, ok, || format!("{tag}: proved, but its certificate is missing or rejected by the kernel"));
        }
    }
}

/// Property 12 for the violations a rejection of the candidate lists, with the views after and before it and the witness
/// stored for each continuity (which a rejection leaves as it was). In a continuity where every one listed holds
/// whatever the witness, each holds under every admissible witness that extends the stored one. In one where some hang
/// on the witness, there is one witness under which every one listed holds, under which the view without the contribution
/// has none of them except those the contribution forces (present under every admissible witness that is a completion
/// of canon), or (no expectation of the contribution listed) it has all of them: canon's own violations under the values
/// tried are listed only when the contribution has none of its own there.
fn coherent(
    run: &mut Run,
    after: &dyn Fn(&str) -> Option<Rc<Brute>>,
    before: &dyn Fn(&str) -> Option<Rc<Brute>>,
    list: &Value,
    stored: &Value,
    what: &str,
) {
    let all: Vec<&Value> = list.as_array().into_iter().flatten().collect();
    let conts: BTreeSet<String> = all.iter().map(|d| s(&d["continuity"])).collect();
    for cont in conts {
        let Some(b) = after(&cont) else { continue };
        let here: Vec<&&Value> = all.iter().filter(|d| s(&d["continuity"]) == cont).collect();
        let expectation = here.iter().any(|d| d.get("expectation").is_some());
        let world: Vec<(String, String, bool)> = here
            .iter()
            .filter(|d| d.get("expectation").is_none())
            .map(|d| (s(&d["constraint"]), s(&d["violation"]), d["unresolved"] == true))
            .collect();
        if world.is_empty() {
            continue;
        }
        // Whether a violation occurs under a witness of a view, under some reachable combination (`None`: no check
        // completed).
        let occurs = |v: &Brute, w: usize, constraint: &str, shown: &str| -> Option<bool> {
            let mut any = None;
            for c in 0..v.cs.len() {
                let Some(e) = v.ev(w, c) else { continue };
                any = Some(any.unwrap_or(false));
                if !e.reach {
                    continue;
                }
                let Some((_, pat)) = ground(&v.view, shown, &v.vals(w, c)) else { continue };
                if e.viol.iter().any(|x| x.0 == constraint && matches(&pat, &x.1)) {
                    return Some(true);
                }
            }
            any
        };
        let tag = |shown: &str| format!("{what}: violation {shown} in {cont}");
        if !world.iter().any(|x| x.2) {
            let st: Map = stored[&cont].as_object().into_iter().flatten().map(|(k, v)| (k.clone(), rep(&b.view, &s(v)))).collect();
            let extends = |w: usize| st.iter().all(|(k, v)| b.ws[w].get(k).map(|x| rep(&b.view, x)).as_ref() == Some(v));
            let admissible = |w: usize| (0..b.cs.len()).any(|c| b.ev(w, c).is_some_and(|e| e.reach && e.admissible()));
            for (constraint, shown, _) in &world {
                let miss = (0..b.ws.len()).find(|&w| extends(w) && admissible(w) && occurs(&b, w, constraint, shown) == Some(false));
                run.check(12, miss.is_none(), || {
                    format!(
                        "{}: said to hold whatever the witness, but absent under the stored witness extended as {:?}",
                        tag(shown),
                        b.ws[miss.unwrap()]
                    )
                });
            }
            continue;
        }
        let b0 = before(&cont);
        let canon_has = |w: usize, constraint: &str, shown: &str| -> bool {
            let Some(b0) = &b0 else { return false };
            let mut vals = b.ws[w].clone();
            vals.retain(|k, _| b0.view.sym(k).is_some());
            b0.find_w(&vals).is_some_and(|w0| occurs(b0, w0, constraint, shown) == Some(true))
        };
        // Whether the candidate has the violation under every admissible witness whose values complete canon.
        let completes = |w: usize| -> bool {
            let Some(b0) = &b0 else { return true };
            let mut vals = b.ws[w].clone();
            vals.retain(|k, _| b0.view.sym(k).is_some());
            b0.find_w(&vals).is_some_and(|w0| b0.consistent(w0))
        };
        let admissible = |w: usize| (0..b.cs.len()).any(|c| b.ev(w, c).is_some_and(|e| e.reach && e.admissible()));
        let forced = |constraint: &str, shown: &str| -> bool {
            (0..b.ws.len()).all(|w| !(completes(w) && admissible(w)) || occurs(&b, w, constraint, shown) == Some(true))
        };
        let ok = (0..b.ws.len()).any(|w| {
            if !world.iter().all(|(c, sh, _)| occurs(&b, w, c, sh) == Some(true)) {
                return false;
            }
            let theirs: Vec<bool> = world.iter().map(|(c, sh, _)| canon_has(w, c, sh)).collect();
            theirs.iter().zip(&world).all(|(t, (c, sh, _))| !t || forced(c, sh)) || (!expectation && theirs.iter().all(|t| *t))
        });
        run.check(12, ok, || {
            let names: Vec<&str> = world.iter().map(|x| x.1.as_str()).collect();
            format!("{what}: in {cont}, no witness under which {names:?} all hold and canon has all or none of them")
        });
    }
}

/// The brute-force status of a claim atom (spec 6.2): (entailed, refuted).
struct Truth {
    entailed: bool,
    refuted: bool,
    /// Holds under some pair and not another.
    varies: bool,
}

/// Whether an atom names a predicate the view derives.
fn derived(view: &View, atom: &str) -> bool {
    split_atom(atom).and_then(|(p, _)| view.pred(&p)).is_some_and(|p| view.preds()[p].derived && !view.preds()[p].constraint)
}

/// The truth of a plain claim atom in a continuity whose view text is `text`.
fn atom_truth(b: &Brute, text: &str, atom: &str, extra: &RefCell<HashMap<String, Option<Rc<Brute>>>>) -> Option<Truth> {
    let pairs = b.pairs();
    let mut yes = 0;
    for &(w, c) in &pairs {
        if holds(&b.view, &*b.ev(w, c)?, atom, &b.vals(w, c))? {
            yes += 1;
        }
    }
    let entailed = yes == pairs.len();
    let varies = yes > 0 && yes < pairs.len();
    let (p, _) = split_atom(atom)?;
    let refuted = if derived(&b.view, atom) {
        false
    } else if p == "before" {
        yes == 0
    } else if yes > 0 {
        false
    } else {
        // Adding it yields a contradiction under every consistent witness and every reachable assignment.
        let key = format!("{text}\x00{atom}");
        let added = extra.borrow_mut().entry(key).or_insert_with(|| Brute::new(&format!("{text}{atom}.\n")).map(Rc::new)).clone();
        let added = added?;
        pairs.iter().all(|&(w, c)| {
            let (Some(e), Some(_)) = (added.ev(w, c), Some(())) else { return false };
            !e.reach || e.contradiction()
        })
    };
    Some(Truth { entailed, refuted, varies })
}

/// The views a claim line's certificates may be for: the view, the view with one of its atoms added, and the view
/// with a wrapper constraint for an order (`before`), an identity (`not same`) or an absence (`not`).
fn cert_views(text: &str, line: &str) -> Vec<String> {
    let mut out = vec![text.to_string()];
    if let Some(rest) = line.strip_prefix("not same ") {
        out.push(format!("{text}constraint lp_guard() :- {rest}.\n"));
        return out;
    }
    let mut atoms: Vec<String> = vec![];
    for part in line.split(" or ") {
        let (concl, conds) = part.split_once(" if ").map_or((part, ""), |(a, b)| (a, b));
        atoms.push(concl.to_string());
        if !conds.is_empty() {
            atoms.extend(conditions(conds));
        }
    }
    for a in atoms {
        let a = a.trim().trim_start_matches("not ").trim();
        out.push(format!("{text}{a}.\n"));
        out.push(format!("{text}constraint lp_absent() :- not {a}.\n"));
        if let Some((p, args)) = split_atom(a) {
            if p == "before" && args.len() == 3 {
                let g: i64 = args[2].parse().unwrap_or(0);
                let gap = if g < 0 { format!(" - {}", -g) } else { format!(" + {g}") };
                let t = |x: &str| x.replace('+', " + ").replace('-', " - ");
                out.push(format!("{text}constraint lp_guard() :- {}{gap} <= {}.\n", t(&args[0]), t(&args[1])));
            }
        }
    }
    out
}

/// Property 3 (and 8) for the claim reports of a state.
fn claims(
    run: &mut Run,
    parsed: &Parsed,
    views: &dyn Fn(&str) -> Option<Rc<Brute>>,
    reports: &Value,
    extra: &RefCell<HashMap<String, Option<Rc<Brute>>>>,
    what: &str,
) {
    for rep_ in reports.as_array().into_iter().flatten() {
        let cont = s(&rep_["continuity"]);
        let name = s(&rep_["claim_set"]);
        let Some(cs) = parsed.claims.iter().find(|c| c.name == name) else { continue };
        let Some(b) = views(&cont) else { continue };
        let text = parsed.view_text(&cont);
        let facts = rep_["facts"].as_array().cloned().unwrap_or_default();
        if facts.len() != cs.lines.len() {
            continue;
        }
        for (line, f) in cs.lines.iter().zip(&facts) {
            let status = s(&f["status"]);
            let assurance = s(&f["assurance"]);
            let tag = format!("{what}: claim {name} line `{line}` in {cont}: {status} {assurance}");
            let line = line.trim_end_matches('.');
            let t = |a: &str| atom_truth(&b, &text, a.trim(), extra);
            let not_holds = |a: &str| -> Option<bool> {
                let pairs = b.pairs();
                for &(w, c) in &pairs {
                    if holds(&b.view, &*b.ev(w, c)?, a.trim(), &b.vals(w, c))? {
                        return Some(false);
                    }
                }
                Some(true)
            };
            if ["alleged", "identity"].contains(&status.as_str()) || line.contains(" z") || line.contains("(z") {
                continue;
            }
            // Property 8: a line reported `proved` carries its certificates, each accepted against the view, the view
            // with one of the line's atoms added, or the view with a wrapper constraint (an order, identity or absence).
            if assurance == "proved" {
                let certs = names_of(&f["certificates"]);
                let views = cert_views(&text, line);
                let ok = !certs.is_empty()
                    && certs.iter().all(|c| {
                        views.iter().any(|v| {
                            loreproof_kernel::load(&[("v.lore".into(), v.as_bytes().to_vec())]).is_ok_and(|view| verifies(&view, c, None))
                        })
                    });
                run.check(8, ok, || format!("{tag}: proved, but a certificate is missing or rejected by the kernel"));
            }
            if let Some(rest) = line.strip_prefix("not same ") {
                let (x, y) = rest.split_once('=').unwrap();
                if status == "refuted" {
                    run.check(3, rep(&b.view, x.trim()) == rep(&b.view, y.trim()), || format!("{tag}: canon does not join them"));
                }
                continue;
            }
            if line.starts_with("same ") {
                continue;
            }
            if let Some(a) = line.strip_prefix("not ") {
                let Some(ta) = t(a) else { continue };
                match status.as_str() {
                    "entailed" => run.check(3, not_holds(a) == Some(true), || format!("{tag}: the atom holds under some completion")),
                    "refuted" => run.check(3, ta.entailed, || format!("{tag}: the atom is not entailed")),
                    _ => {}
                }
                continue;
            }
            if line.contains(" or ") {
                let parts: Vec<&str> = line.split(" or ").collect();
                let ts: Vec<Truth> = parts.iter().filter_map(|a| t(a)).collect();
                if ts.len() != parts.len() {
                    continue;
                }
                match status.as_str() {
                    "entailed" => run.check(3, ts.iter().any(|x| x.entailed), || format!("{tag}: no disjunct is entailed")),
                    "refuted" => run.check(3, ts.iter().all(|x| x.refuted), || format!("{tag}: some disjunct is not refuted")),
                    _ => {}
                }
                continue;
            }
            if let Some((concl, conds)) = line.split_once(" if ") {
                let Some(tc) = t(concl) else { continue };
                // Each condition: (entailed, refuted) by brute force.
                let mut cs_ = vec![];
                for cnd in conditions(conds) {
                    let cnd = cnd.as_str();
                    let v = if let Some(a) = cnd.strip_prefix("not ") {
                        let Some(ta) = t(a) else { continue };
                        (not_holds(a) == Some(true), ta.entailed)
                    } else {
                        let Some(ta) = t(cnd) else { continue };
                        (ta.entailed, ta.refuted)
                    };
                    cs_.push(v);
                }
                match status.as_str() {
                    "entailed" => run.check(3, tc.entailed || cs_.iter().any(|x| x.1), || {
                        format!("{tag}: neither the conclusion is entailed nor a condition refuted")
                    }),
                    "refuted" => run.check(3, tc.refuted && cs_.iter().all(|x| x.0), || {
                        format!("{tag}: not every condition is entailed with the conclusion refuted")
                    }),
                    _ => {}
                }
                continue;
            }
            // A plain line.
            let Some(ta) = t(line) else { continue };
            match status.as_str() {
                "entailed" => run.check(3, ta.entailed, || format!("{tag}: does not hold under every completion")),
                "refuted" => run.check(3, ta.refuted, || format!("{tag}: some completion admits it")),
                "open" => run.check(3, true, String::new),
                _ => {}
            }
            if ta.varies {
                run.check(3, status == "open", || format!("{tag}: its truth differs between completions, so it must be open"));
            }
        }
    }
}

/// Properties 4 (accepted) and 8 for the expectations of a state.
fn expectations_held(run: &mut Run, views: &dyn Fn(&str) -> Option<Rc<Brute>>, state: &Value, what: &str) {
    for e in state["expectations"].as_array().into_iter().flatten() {
        let a = s(&e["assurance"]);
        if e["holds"] != true || (a != "proved" && a != "checked") {
            continue;
        }
        let cont = s(&e["continuity"]);
        let Some(b) = views(&cont) else { continue };
        let text = s(&e["expectation"]);
        let tag = format!("{what}: expectation {} {} in {cont} ({a})", e["entry"], text);
        let wit: Map = state["witness"][&cont].as_object().map(|o| o.iter().map(|(k, v)| (k.clone(), s(v))).collect()).unwrap_or_default();
        let Some(w) = b.find_w(&wit) else { continue };
        let (neg, atom) = match text.trim_end_matches('.').strip_prefix("not ") {
            Some(x) => (true, x.to_string()),
            None => (false, text.trim_end_matches('.').to_string()),
        };
        let mut ok = true;
        for c in 0..b.cs.len() {
            let Some(ev) = b.ev(w, c) else { continue };
            if !ev.reach {
                continue;
            }
            if holds(&b.view, &ev, &atom, &b.vals(w, c)).map(|h| h != neg) != Some(true) {
                ok = false;
            }
        }
        run.check(4, ok, || format!("{tag}: does not hold under the stored witness"));
        if a == "proved" {
            let ok = e["certificate"].as_str().is_some_and(|c| verifies(&b.view, c, None));
            run.check(8, ok, || format!("{tag}: proved, but its certificate is missing or rejected"));
        }
    }
}

/// Property 7: the feasible candidates of each sealed or unknowable entity-valued unknown, per continuity.
fn feasible(run: &mut Run, views: &dyn Fn(&str) -> Option<Rc<Brute>>, state: &Value, what: &str) {
    for (cont, us) in state["feasible"].as_object().into_iter().flatten() {
        let Some(b) = views(cont) else { continue };
        for (u, cands) in us.as_object().into_iter().flatten() {
            let got: BTreeSet<String> = cands.as_array().into_iter().flatten().map(|x| rep(&b.view, &s(x))).collect();
            let open: BTreeSet<String> = names_of(&state["undecided"][cont][u]).iter().map(|x| rep(&b.view, x)).collect();
            let want: BTreeSet<String> = b.cons().iter().filter_map(|&w| b.ws[w].get(u).map(|v| rep(&b.view, v))).collect();
            // Feasible or not decided (spec 5.4): every feasible candidate is listed, and one listed and decided is feasible.
            let ok = want.is_subset(&got) && got.iter().all(|c| want.contains(c) || open.contains(c));
            run.check(7, ok, || {
                format!("{what}: feasible candidates of {u} in {cont}: reported {got:?} (not decided {open:?}), brute force {want:?}")
            });
        }
    }
}

/// The statements a claim set adds when supposed (spec 6.4), as `hypo::Space::new` builds them: fixed ones, and per `or`
/// or `if` line its cases. `reqs` numbers requirement constraints across the continuity's claim sets.
fn adds_of(view: &View, cs: &ClaimSetP, reqs: &mut usize) -> Adds {
    let mut fixed: Vec<String> = cs.ents.clone();
    let mut cases = vec![];
    let stmt = |a: &str, yes: bool, reqs: &mut usize| -> String {
        let a = a.trim();
        if yes && !derived(view, a) {
            return format!("{a}.");
        }
        *reqs += 1;
        format!("constraint lp_hyp_{}() :- {}{a}.", reqs, if yes { "not " } else { "" })
    };
    for l in &cs.lines {
        let l = l.trim_end_matches('.');
        if let Some(rest) = l.strip_prefix("not same ") {
            *reqs += 1;
            fixed.push(format!("constraint lp_hyp_{}() :- {rest}.", reqs));
        } else if l.starts_with("same ") {
            fixed.push(format!("{l}."));
        } else if let Some(a) = l.strip_prefix("not ") {
            fixed.push(stmt(a, false, reqs));
        } else if l.contains(" or ") {
            cases.push(l.split(" or ").map(|a| vec![stmt(a, true, reqs)]).collect());
        } else if let Some((c, conds)) = l.split_once(" if ") {
            let mut cs_ = vec![vec![stmt(c, true, reqs)]];
            for cnd in conditions(conds) {
                cs_.push(vec![match cnd.strip_prefix("not ") {
                    Some(a) => stmt(a, true, reqs),
                    None => stmt(&cnd, false, reqs),
                }]);
            }
            cases.push(cs_);
        } else {
            fixed.push(stmt(l, true, reqs));
        }
    }
    (fixed, cases)
}

/// Tenability by claim sets.
type Memo = BTreeMap<Vec<usize>, Option<bool>>;

/// What a claim set adds when supposed: fixed statements, and per `or` or `if` line its cases.
type Adds = (Vec<String>, Vec<Vec<Vec<String>>>);

/// Hypotheses of one continuity by brute force: every case combination's view, memoized by subset.
struct Hyps {
    text: String,
    adds: Vec<Adds>,
    names: Vec<String>,
    memo: RefCell<Memo>,
    views: RefCell<HashMap<String, Option<Rc<Brute>>>>,
}

impl Hyps {
    fn new(parsed: &Parsed, cont: &str) -> Option<Hyps> {
        let text = parsed.view_text(cont);
        let view = loreproof_kernel::load(&[("v.lore".into(), text.as_bytes().to_vec())]).ok()?;
        let mut reqs = 0;
        let sets = parsed.sets_in(cont);
        let adds = sets.iter().map(|cs| adds_of(&view, cs, &mut reqs)).collect();
        Some(Hyps {
            text,
            adds,
            names: sets.iter().map(|c| c.name.clone()).collect(),
            memo: RefCell::new(BTreeMap::new()),
            views: RefCell::new(HashMap::new()),
        })
    }
    /// The case views of a set of claim sets.
    fn case_texts(&self, which: &[usize]) -> Vec<String> {
        let mut lists: Vec<&Vec<Vec<String>>> = vec![];
        let mut fixed: Vec<String> = vec![];
        for &s in which {
            fixed.extend(self.adds[s].0.iter().cloned());
            lists.extend(self.adds[s].1.iter());
        }
        let mut combos: Vec<Vec<String>> = vec![fixed];
        for l in lists {
            combos = combos.iter().flat_map(|c| l.iter().map(move |case| [c.clone(), case.clone()].concat())).collect();
        }
        combos
            .into_iter()
            .map(|adds| {
                let mut seen = vec![];
                for a in adds {
                    if !seen.contains(&a) {
                        seen.push(a);
                    }
                }
                format!("{}{}", self.text, seen.iter().map(|a| format!("{a}\n")).collect::<String>())
            })
            .collect()
    }
    fn view(&self, text: &str) -> Option<Rc<Brute>> {
        self.views.borrow_mut().entry(text.to_string()).or_insert_with(|| Brute::new(text).map(Rc::new)).clone()
    }
    /// Tenable: some case has a witness free of contradictions under every reachable assignment, a contradiction being
    /// a violation of the kind view (`kinds_text`). `None`: some case view does not load, or there are more than 64 cases.
    fn tenable(&self, which: &[usize]) -> Option<bool> {
        let mut key = which.to_vec();
        key.sort();
        if let Some(t) = self.memo.borrow().get(&key) {
            return *t;
        }
        let texts = self.case_texts(&key);
        let mut out = Some(false);
        if texts.len() > 64 {
            out = None;
        }
        for t in texts.iter().filter(|_| out.is_some()) {
            let Some(b) = self.view(t) else {
                out = None;
                break;
            };
            let free = |w: usize| -> bool {
                let mut any = false;
                for c in 0..b.cs.len() {
                    let Some(e) = b.ev(w, c) else { return false };
                    if e.contradiction() {
                        return false;
                    }
                    any |= e.reach;
                }
                any
            };
            if (0..b.ws.len()).any(free) {
                out = Some(true);
                break;
            }
        }
        self.memo.borrow_mut().insert(key, out);
        out
    }
    fn index(&self, name: &str) -> Option<usize> {
        self.names.iter().position(|n| n == name)
    }
}

fn names_of(v: &Value) -> Vec<String> {
    v.as_array().into_iter().flatten().map(s).collect()
}

/// Property 5 for one hypothesis report: tenable or untenable (with its certificates, property 8).
fn hypothesis(run: &mut Run, h: &Hyps, t: &Value, what: &str) -> Option<()> {
    let which: Vec<usize> = names_of(&t["claim_sets"]).iter().map(|n| h.index(n)).collect::<Option<_>>()?;
    let status = s(&t["status"]);
    let a = s(&t["assurance"]);
    let tag = format!("{what}: hypothesis {:?} {status} {a}", names_of(&t["claim_sets"]));
    // Tenable by the kernel's justifications, as spec 6.4 reads `contradiction`; untenable when some derivation of a
    // contradiction uses no absence, which a certificate may show.
    match status.as_str() {
        "tenable" => {
            let brute = h.tenable(&which)?;
            run.check(5, brute, || format!("{tag}: no witness is free of contradictions in any case"))
        }
        "untenable" if a != "unresolved" => {
            let brute = h.tenable(&which)?;
            run.check(5, !brute, || format!("{tag}: some case has a witness free of contradictions"))
        }
        _ => {}
    }
    if a.starts_with("proved") {
        let certs: Vec<String> = names_of(&t["certificates"]);
        let texts = h.case_texts(&which);
        let ok = !certs.is_empty()
            && certs.iter().all(|c| {
                texts.iter().any(|tx| {
                    h.view(tx).is_some_and(|b| verifies(&b.view, c, None) || (0..b.cs.len()).any(|k| verifies(&b.view, c, Some(&b.cs[k]))))
                })
            });
        run.check(8, ok, || format!("{tag}: a certificate is missing or rejected against every case view"));
    }
    Some(())
}

/// The maximal sets among some sets.
fn maximal(mut sets: Vec<Vec<usize>>) -> BTreeSet<Vec<usize>> {
    sets.sort_by_key(|s| std::cmp::Reverse(s.len()));
    let mut out: Vec<Vec<usize>> = vec![];
    for s in sets {
        if !out.iter().any(|f| s.iter().all(|x| f.contains(x))) {
            out.push(s);
        }
    }
    out.into_iter().collect()
}

/// Property 5 for an `accounts` report.
fn accounts(run: &mut Run, h: &Hyps, acc: &Value, what: &str) -> Option<()> {
    let mut exact = true;
    let undecided = acc["undecided"].as_array().cloned().unwrap_or_default();
    for t in acc["singles"].as_array().into_iter().flatten().chain(acc["pairs"].as_array().into_iter().flatten()).chain(&undecided) {
        hypothesis(run, h, t, what);
        if s(&t["assurance"]) == "unresolved" || s(&t["status"]) == "not evaluated" {
            exact = false;
        }
    }
    // A pair listed among those that cannot be true together was decided (spec 6.4): one not evaluated or unresolved is
    // listed apart and joins no dispute.
    for t in acc["pairs"].as_array().into_iter().flatten() {
        let decided = s(&t["status"]) == "untenable" && s(&t["assurance"]) != "unresolved";
        run.check(5, decided, || {
            format!("{what}: pair {:?} listed as a clash but {} {}", names_of(&t["claim_sets"]), s(&t["status"]), s(&t["assurance"]))
        });
    }
    let apart: BTreeSet<Vec<usize>> = undecided
        .iter()
        .map(|t| {
            let mut v: Vec<usize> = names_of(&t["claim_sets"]).iter().filter_map(|n| h.index(n)).collect();
            v.sort();
            v
        })
        .collect();
    let singles_exact =
        acc["singles"].as_array().into_iter().flatten().all(|t| s(&t["assurance"]) != "unresolved" && s(&t["status"]) != "not evaluated");
    if !singles_exact || h.names.len() > 6 {
        return Some(());
    }
    let ok: Vec<usize> = acc["singles"]
        .as_array()?
        .iter()
        .filter(|t| s(&t["status"]) == "tenable")
        .filter_map(|t| h.index(&names_of(&t["claim_sets"])[0]))
        .collect();
    // Pairs: exactly the untenable pairs of claim sets each tenable alone.
    let got: BTreeSet<Vec<usize>> = acc["pairs"]
        .as_array()?
        .iter()
        .map(|t| {
            let mut v: Vec<usize> = names_of(&t["claim_sets"]).iter().filter_map(|n| h.index(n)).collect();
            v.sort();
            v
        })
        .collect();
    let mut want = BTreeSet::new();
    for (k, &i) in ok.iter().enumerate() {
        for &j in &ok[k + 1..] {
            match h.tenable(&[i, j]) {
                Some(false) => _ = want.insert(vec![i.min(j), i.max(j)]),
                Some(true) => {}
                None => return Some(()),
            }
        }
    }
    let ok = got.is_subset(&want) && want.iter().all(|p| got.contains(p) || apart.contains(p));
    run.check(5, ok, || format!("{what}: accounts pairs {got:?} (not decided: {apart:?}), brute force {want:?} (of {:?})", h.names));
    if !exact || acc["notes"].as_array().into_iter().flatten().any(|n| s(n).contains("not confirmed")) {
        return Some(());
    }
    // Families per dispute: the maximal tenable subsets of its claim sets.
    let mut fams_all: Vec<BTreeSet<Vec<usize>>> = vec![];
    for d in acc["disputes"].as_array().into_iter().flatten().filter(|d| d["exact"] == true) {
        let g: Vec<usize> = names_of(&d["claim_sets"]).iter().filter_map(|n| h.index(n)).collect();
        let got: BTreeSet<Vec<usize>> = d["families"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|f| {
                let mut v: Vec<usize> = names_of(f).iter().filter_map(|n| h.index(n)).collect();
                v.sort();
                v
            })
            .collect();
        let mut found = vec![];
        for mask in 1u32..(1 << g.len()) {
            let set: Vec<usize> = (0..g.len()).filter(|i| mask & (1 << i) != 0).map(|i| g[i]).collect();
            match h.tenable(&set) {
                Some(true) => found.push(set),
                Some(false) => {}
                None => return Some(()),
            }
        }
        let want = maximal(found);
        run.check(5, got == want, || format!("{what}: dispute {g:?}: families {got:?}, brute force {want:?} (of {:?})", h.names));
        fams_all.push(want);
    }
    // Claim sets that clash with nothing are compatible with every family: every choice of one family per dispute,
    // together with all of them, is tenable.
    let free: Vec<usize> = names_of(&acc["compatible_with_all"]).iter().filter_map(|n| h.index(n)).collect();
    let mut combos: Vec<Vec<usize>> = vec![free.clone()];
    for f in &fams_all {
        combos = combos.iter().flat_map(|c| f.iter().map(move |x| [c.clone(), x.clone()].concat())).collect();
        if combos.len() > 16 {
            return Some(());
        }
    }
    for c in combos.iter().filter(|c| c.len() > 1) {
        run.check(5, h.tenable(c) != Some(false), || {
            format!("{what}: {c:?} (one family per dispute, with every free claim set) is untenable")
        });
    }
    Some(())
}

// ---------------------------------------------------------------------------------------------------------------
// One world
// ---------------------------------------------------------------------------------------------------------------

/// A cache of brute-force views by text.
#[derive(Default)]
struct Views {
    by: RefCell<HashMap<String, Option<Rc<Brute>>>>,
}

impl Views {
    fn get(&self, text: &str) -> Option<Rc<Brute>> {
        self.by.borrow_mut().entry(text.to_string()).or_insert_with(|| Brute::new(text).map(Rc::new)).clone()
    }
}

fn state(world: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(Path::new(world).join("state.json")).unwrap_or_default()).unwrap_or(Value::Null)
}

/// The checks of an accepted state: the stored witness (property 2), claims (3), expectations (4), feasible (7).
fn accepted(run: &mut Run, parsed: &Parsed, views: &Views, world: &str, extra: &RefCell<HashMap<String, Option<Rc<Brute>>>>, what: &str) {
    let st = state(world);
    let by = |c: &str| views.get(&parsed.view_text(c));
    for (cont, w) in st["witness"].as_object().into_iter().flatten() {
        let Some(b) = by(cont) else { continue };
        let wit: Map = w.as_object().into_iter().flatten().map(|(k, v)| (k.clone(), s(v))).collect();
        let ok = b.find_w(&wit).is_some_and(|w| b.consistent(w));
        run.check(2, ok, || format!("{what}: the stored witness of {cont} {wit:?} is not free of world violations"));
    }
    claims(run, parsed, &by, &st["claims"], extra, what);
    expectations_held(run, &by, &st, what);
    feasible(run, &by, &st, what);
}

fn run_world(world: &World, dir: &Path) -> Run {
    SMALL.with(|s| *s.borrow_mut() = world.small);
    let mut run = Run::default();
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).unwrap();
    let w = dir.join("world");
    let wd = w.to_str().unwrap();
    let write = |name: &str, text: String| {
        let p = dir.join(name);
        std::fs::write(&p, text).unwrap();
        p.to_str().unwrap().to_string()
    };
    let views = Views::default();
    // A genesis that is rejected is checked like any rejection (properties 1, 2 and 8); the constraints it violates
    // are then dropped and it is tried again, so that most worlds get going.
    let mut fixed = world.clone();
    let world = &mut fixed;
    for attempt in 0.. {
        let g = write("genesis.lore", header("Genesis", 0) + &world.genesis.join("\n") + "\n");
        let o = gate(&["init", wd, &g, "--json"]);
        if o.code == 0 {
            break;
        }
        let Some(v) = json_of(&o) else { return run };
        let p = Parsed::of(&[&world.genesis]);
        violations(&mut run, &|c: &str| views.get(&p.view_text(c)), &v["violations"], s(&v["decision"]) == "rejected", "genesis");
        // A counterexample here belongs to this attempt's genesis.
        while run.attempts.len() < run.bad.len() {
            run.attempts.push(world.clone());
        }
        let names: BTreeSet<String> = v["violations"].as_array().into_iter().flatten().map(|d| s(&d["constraint"])).collect();
        let before = world.genesis.len();
        world.genesis.retain(|l| {
            !(l.starts_with("constraint ") || l.starts_with("unreachable "))
                || !names.iter().any(|n| l.split_whitespace().nth(1).is_some_and(|h| h.split('(').next() == Some(n.as_str())))
        });
        if world.genesis.len() == before {
            // Rejected for something else, such as a failed expectation: without the genesis's expectations.
            if let Some(i) = world.genesis.iter().position(|l| l.starts_with("@expect")) {
                let end = (i + 1..world.genesis.len()).find(|&k| world.genesis[k].starts_with('@')).unwrap_or(world.genesis.len());
                world.genesis.drain(i..end);
            }
        }
        if world.genesis.len() == before || attempt >= 4 {
            return run;
        }
        let _ = std::fs::remove_dir_all(&w);
    }
    let world = &*world;
    run.ran = true;
    run.world = Some(world.clone());
    let extra = RefCell::new(HashMap::new());
    let mut bodies: Vec<&[String]> = vec![&world.genesis];
    let mut head = 1;
    accepted(&mut run, &Parsed::of(&bodies), &views, wd, &extra, "genesis");
    if !world.merge.is_empty() {
        let m = write("merge.lore", header("Merge", 1) + &world.merge.join("\n") + "\n");
        if gate(&["submit", wd, &m, "--as", "owner", "--json"]).code == 0 {
            bodies.push(&world.merge);
            head = 2;
            accepted(&mut run, &Parsed::of(&bodies), &views, wd, &extra, "merge");
        }
    }
    let before = Parsed::of(&bodies);
    // The candidate.
    let x = write("cand.lore", header("Candidate", head) + &world.cand.join("\n") + "\n");
    let stored = state(wd)["witness"].clone();
    // Property 13: with one thread and with eight, the same output of `check`, and of `submit` into a copy of the store,
    // and the same files stored.
    let one = dir.join("one");
    let _ = std::fs::remove_dir_all(&one);
    copy_dir(&w, &one);
    let c1 = gate(&["check", wd, &x, "--as", "owner", "--json", "--threads", "1"]);
    let c8 = gate(&["check", wd, &x, "--as", "owner", "--json", "--threads", "8"]);
    run.check(13, (c1.code, &c1.stdout) == (c8.code, &c8.stdout), || {
        format!("check: --threads 1 and 8 differ:\n{}\n{}", c1.stdout, c8.stdout)
    });
    let s1 = gate(&["submit", one.to_str().unwrap(), &x, "--as", "owner", "--json", "--threads", "1"]);
    let o = gate(&["submit", wd, &x, "--as", "owner", "--json", "--threads", "8"]);
    let same_files = |a: &Path, b: &Path| -> Vec<String> {
        let mut diff = vec![];
        let mut todo = vec![std::path::PathBuf::new()];
        while let Some(rel) = todo.pop() {
            let (pa, pb) = (a.join(&rel), b.join(&rel));
            let names = |p: &Path| -> BTreeSet<String> {
                std::fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect()
            };
            let (na, nb) = (names(&pa), names(&pb));
            for n in na.union(&nb).filter(|n| *n != ".lock") {
                let (fa, fb) = (pa.join(n), pb.join(n));
                if fa.is_dir() && fb.is_dir() {
                    todo.push(rel.join(n));
                } else if std::fs::read(&fa).ok() != std::fs::read(&fb).ok() {
                    diff.push(rel.join(n).display().to_string());
                }
            }
        }
        diff
    };
    let normal = |t: &str, d: &str| t.replace(d, "WORLD");
    let differ = same_files(&w, &one);
    run.check(13, (s1.code, normal(&s1.stdout, one.to_str().unwrap())) == (o.code, normal(&o.stdout, wd)) && differ.is_empty(), || {
        format!("submit: --threads 1 and 8 differ (files {differ:?}):\n{}\n{}", s1.stdout, o.stdout)
    });
    let _ = std::fs::remove_dir_all(&one);
    let mut all = bodies.clone();
    all.push(&world.cand);
    let after = Parsed::of(&all);
    if let Some(v) = json_of(&o) {
        let dec = s(&v["decision"]);
        let by_after = |c: &str| views.get(&after.view_text(c));
        violations(&mut run, &by_after, &v["violations"], dec == "rejected", "candidate");
        if dec == "rejected" {
            let by_before = |c: &str| views.get(&before.view_text(c));
            coherent(&mut run, &by_after, &by_before, &v["violations"], &stored, "candidate");
        }
        if dec == "accepted" {
            accepted(&mut run, &after, &views, wd, &extra, "candidate");
            // Narrowing: before and after are the brute-force feasible sets of the two states.
            for n in v["narrowing"].as_array().into_iter().flatten() {
                let (cont, u) = (s(&n["continuity"]), s(&n["unknown"]));
                for (key, p) in [("before", &before), ("after", &after)] {
                    let Some(b) = views.get(&p.view_text(&cont)) else { continue };
                    let got: BTreeSet<String> = names_of(&n[key]).iter().map(|x| rep(&b.view, x)).collect();
                    let want: BTreeSet<String> = b.cons().iter().filter_map(|&w| b.ws[w].get(&u).map(|x| rep(&b.view, x))).collect();
                    let open: BTreeSet<String> =
                        if key == "after" { names_of(&n["not_decided"]).iter().map(|x| rep(&b.view, x)).collect() } else { got.clone() };
                    let ok = want.is_subset(&got) && got.iter().all(|c| want.contains(c) || open.contains(c));
                    run.check(7, ok, || format!("candidate: narrowing of {u} in {cont}: {key} {got:?}, brute force {want:?}"));
                }
            }
        } else if dec == "rejected" {
            // Property 4: an expectation rejected as hanging on an unknown differs between two consistent completions
            // that agree on the contribution's own unknowns.
            let own: Vec<String> = world
                .cand
                .iter()
                .filter_map(|l| l.strip_prefix("unknown ").map(|r| r.split_whitespace().next().unwrap().to_string()))
                .collect();
            let exps: Vec<&(usize, String, String)> = after.expects.iter().filter(|e| e.0 == all.len() - 1).collect();
            for e in v["expectations"].as_array().into_iter().flatten() {
                let note = s(&e["note"]);
                if e["holds"] != false || !note.contains("depends on") {
                    continue;
                }
                let Some(k) = e["index"].as_u64() else { continue };
                let Some((_, cont, text)) = exps.get(k as usize - 1) else { continue };
                let Some(b) = views.get(&after.view_text(cont)) else { continue };
                let (neg, atom) = match text.trim_end_matches('.').strip_prefix("not ") {
                    Some(x) => (true, x.to_string()),
                    None => (false, text.trim_end_matches('.').to_string()),
                };
                let truth = |w: usize| -> Option<bool> {
                    let mut all = true;
                    for c in 0..b.cs.len() {
                        let ev = b.ev(w, c)?;
                        if ev.reach && holds(&b.view, &ev, &atom, &b.vals(w, c))? == neg {
                            all = false;
                        }
                    }
                    Some(all)
                };
                let cons = b.cons();
                let differs = cons
                    .iter()
                    .any(|&w1| cons.iter().any(|&w2| own.iter().all(|u| b.ws[w1].get(u) == b.ws[w2].get(u)) && truth(w1) != truth(w2)));
                run.check(4, differs, || {
                    format!("candidate: expectation {text} in {cont} rejected as hanging ({note}), but it does not differ")
                });
            }
        }
    }
    // Accounts in each continuity with claim sets.
    let now = state(wd);
    let fin = Parsed::of(&bodies_now(&now, world));
    let conts: BTreeSet<String> = fin.claims.iter().map(|c| c.cont.clone()).collect();
    for cont in conts {
        let o = gate(&["accounts", wd, "--in", &cont, "--json"]);
        let (Some(acc), Some(h)) = (json_of(&o), Hyps::new(&fin, &cont)) else { continue };
        accounts(&mut run, &h, &acc, &format!("accounts in {cont}"));
    }
    // Proposals: adoptable ones are accepted when adopted now; conflicting ones are not, and have no consistent witness.
    let o = gate(&["proposals", wd, "--json"]);
    if let Some(p) = json_of(&o) {
        for pr in p["proposals"].as_array().into_iter().flatten() {
            let status = s(&pr["status"]);
            let entry = pr["entry"].as_u64().unwrap_or(0);
            let head = now["head"].as_u64().unwrap_or(1);
            let a = write("adopt.lore", header("Adopt", head) + &format!("@adopts {entry}\n"));
            let o = gate(&["check", wd, &a, "--as", "owner", "--json"]);
            let dec = json_of(&o).map(|v| s(&v["decision"])).unwrap_or_default();
            let tag = format!("proposal {entry} ({status})");
            match status.as_str() {
                "adoptable" => {
                    run.check(6, dec == "accepted" || dec == "pending", || format!("{tag}: adopting it now is {dec}: {}", o.stdout))
                }
                "conflicts" => {
                    run.check(6, dec == "rejected", || format!("{tag}: adopting it now is {dec}"));
                    // The proposal's statements added: some continuity below has no consistent witness.
                    let mut adds: BTreeMap<String, Vec<String>> = BTreeMap::new();
                    let mut rets: BTreeMap<String, Vec<String>> = BTreeMap::new();
                    for st in pr["statements"].as_array().into_iter().flatten() {
                        let to = if st["retract"] == true { &mut rets } else { &mut adds };
                        to.entry(s(&st["continuity"])).or_default().push(s(&st["statement"]));
                    }
                    let mut pp = fin.clone();
                    let squash = |x: &str| x.chars().filter(|c| !c.is_whitespace()).collect::<String>();
                    for (c, xs) in &adds {
                        pp.own.entry(c.clone()).or_default().extend(xs.iter().cloned());
                    }
                    for (c, xs) in &rets {
                        if let Some(o) = pp.own.get_mut(c) {
                            o.retain(|l| !xs.iter().any(|x| squash(x) == squash(l)));
                        }
                    }
                    let by_p = |c: &str| views.get(&pp.view_text(c));
                    violations(&mut run, &by_p, &pr["violations"], false, &tag);
                    let any_bad = pp.own.keys().any(|c| by_p(c).is_some_and(|b| b.cons().is_empty()));
                    let definite = pr["violations"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .any(|d| s(&d["kind"]) == "contradiction" && d["unresolved"] != true);
                    if definite {
                        run.check(6, any_bad, || format!("{tag}: every continuity has a consistent witness with it adopted"));
                    }
                }
                _ => {}
            }
        }
    }
    reads(&mut run, &fin, &views, wd, &now);
    same_whichever_witness(&mut run, world, dir, wd, &views);
    run
}

/// The ground atoms each continuity's reads are tested on: plain claim lines without unknowns, and fixed probes.
const PROBES: [&str; 12] =
    ["d3(a)", "d3(b)", "d3(c)", "d2(3)", "d2(5)", "d6(5)", "d0(a, 4)", "d0(c, 2)", "d1(a, b)", "at(a, 4)", "mark(3)", "who(a)"];

/// Properties 9 and 11: what `explain` and `query` say about ground atoms holds by brute force over every admissible
/// witness and reachable combination, and claim statuses agree with them (spec 13.3).
fn reads(run: &mut Run, fin: &Parsed, views: &Views, wd: &str, st: &Value) {
    let mut conts: BTreeSet<String> = BTreeSet::from(["trunk".to_string()]);
    conts.extend(fin.parent.keys().cloned());
    for cont in conts {
        if !fin.parent.contains_key(&cont) && cont != "trunk" {
            continue;
        }
        let Some(b) = views.get(&fin.view_text(&cont)) else { continue };
        // Claim lines of this continuity, with their reported status.
        let mut atoms: Vec<(String, Option<String>)> = PROBES.iter().map(|a| (a.to_string(), None)).collect();
        for r in st["claims"].as_array().into_iter().flatten().filter(|r| s(&r["continuity"]) == cont) {
            let Some(cs) = fin.claims.iter().find(|c| c.name == s(&r["claim_set"])) else { continue };
            let facts = r["facts"].as_array().cloned().unwrap_or_default();
            for (line, f) in cs.lines.iter().zip(&facts) {
                let l = line.trim_end_matches('.');
                let compound = l.contains(" or ") || l.contains(" if ") || l.starts_with("not ") || l.starts_with("same ");
                if compound || l.contains('?') || l.contains("(z") || l.contains(" z") || l.starts_with("before") {
                    continue;
                }
                if split_atom(l).is_some() && !l.starts_with("not ") && !l.starts_with("same ") {
                    atoms.push((l.to_string(), Some(s(&f["status"]))));
                }
            }
        }
        let pairs: Vec<(usize, usize)> = (0..b.ws.len())
            .flat_map(|w| (0..b.cs.len()).map(move |c| (w, c)))
            .filter(|&(w, c)| b.ev(w, c).is_some_and(|e| e.reach && e.admissible()))
            .collect();
        if pairs.is_empty() {
            continue;
        }
        for (atom, claim) in atoms {
            let o = gate(&["explain", wd, &atom, "--in", &cont, "--json"]);
            let Some(v) = json_of(&o) else { continue };
            if v.get("missing").is_some() {
                continue;
            }
            let (mut yes, mut no) = (0, 0);
            for &(w, c) in &pairs {
                match b.ev(w, c).and_then(|e| holds(&b.view, &e, &atom, &b.vals(w, c))) {
                    Some(true) => yes += 1,
                    Some(false) => no += 1,
                    None => {}
                }
            }
            let tag = format!("read {atom} in {cont}");
            let shown = v["holds"] == true;
            if shown {
                run.check(9, no == 0 && yes > 0, || format!("{tag}: shown as holding, but it fails under {no} admissible pair(s)"));
                if s(&v["assurance"]) == "proved" {
                    let ok = v["certificate"].as_str().is_some_and(|c| verifies(&b.view, c, None));
                    run.check(8, ok, || format!("{tag}: proved, but its certificate is missing or rejected"));
                }
            } else if v["left_out"] == true {
                run.check(9, yes > 0 && no > 0, || {
                    format!("{tag}: left out as holding under some values, but it holds under {yes} and fails under {no}")
                });
            } else if v["holds"] == false {
                run.check(9, yes == 0, || format!("{tag}: said to hold under no values, but it holds under {yes} admissible pair(s)"));
            }
            // Property 11: query agrees with explain, and a claim status with both.
            let q = gate(&["query", wd, &atom, "--in", &cont, "--json"]);
            if let Some(qv) = json_of(&q) {
                let answered = qv["answers"].as_array().is_some_and(|a| !a.is_empty());
                run.check(11, answered == shown, || format!("{tag}: query answers {answered}, explain holds {shown}"));
                let left = qv["left_out"]["count"].as_u64().unwrap_or(0) > 0;
                run.check(11, left == (v["left_out"] == true), || format!("{tag}: query leaves out {left}, explain {}", v["left_out"]));
            }
            if let Some(c) = claim {
                run.check(11, (c == "entailed") == shown, || format!("{tag}: claim status {c}, explain holds {shown}"));
            }
        }
        // Shown answers of open queries hold under every admissible pair.
        for body in ["d0(P, T)", "d3(P)", "d2(T)", "at(P, T)", "d1(P, Q)"] {
            let o = gate(&["query", wd, body, "--in", &cont, "--json"]);
            let Some(v) = json_of(&o) else { continue };
            for an in v["answers"].as_array().into_iter().flatten() {
                let bind: Map = an["bindings"].as_object().into_iter().flatten().map(|(k, x)| (k.clone(), s(x))).collect();
                if bind.values().any(|x| x.starts_with('?')) {
                    continue;
                }
                let mut atom = body.to_string();
                for (k, x) in &bind {
                    atom = atom.replace(k.as_str(), x);
                }
                let fails = pairs
                    .iter()
                    .filter(|&&(w, c)| b.ev(w, c).and_then(|e| holds(&b.view, &e, &atom, &b.vals(w, c))) == Some(false))
                    .count();
                run.check(9, fails == 0, || format!("query {body} in {cont}: shows {atom}, which fails under {fails} admissible pair(s)"));
            }
        }
    }
}

/// Text with the world's path and every hash replaced, for comparing two stores.
fn normalized(text: &str, world: &str) -> String {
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

/// Property 10 (spec 13.1): a second store that differs only in the witness stored for the trunk gives the same output,
/// byte for byte, for every read command, as long as the two stores accepted the same contributions.
fn same_whichever_witness(run: &mut Run, world: &World, dir: &Path, wd: &str, views: &Views) {
    let w = world.genesis.iter().map(|l| l.len()).sum::<usize>() % 3;
    if w != 0 {
        return;
    }
    let p = Parsed::of(&[&world.genesis]);
    let Some(b) = views.get(&p.view_text("trunk")) else { return };
    let st = state(wd);
    let stored: Map = st["witness"]["trunk"].as_object().into_iter().flatten().map(|(k, v)| (k.clone(), s(v))).collect();
    let Some(other) = b.cons().into_iter().rev().map(|k| b.ws[k].clone()).find(|x| *x != stored && !x.is_empty()) else { return };
    let dir2 = dir.join("second");
    let _ = std::fs::remove_dir_all(&dir2);
    std::fs::create_dir_all(&dir2).unwrap();
    let w2 = dir2.join("world");
    let wd2 = w2.to_str().unwrap();
    let wit: String = other.iter().map(|(k, v)| format!("{k} = {v}.\n")).collect();
    let g = dir2.join("genesis.lore");
    std::fs::write(&g, header("Genesis", 0) + &world.genesis.join("\n") + "\n@witness trunk\n" + &wit).unwrap();
    if gate(&["init", wd2, g.to_str().unwrap()]).code != 0 {
        return;
    }
    let st2 = state(wd2);
    if st2["witness"]["trunk"] == st["witness"]["trunk"] {
        return;
    }
    // The same contributions, with the same decisions.
    let first = state(wd);
    let titles = |v: &Value| -> Vec<String> { v["entries"].as_array().into_iter().flatten().map(|e| s(&e["title"])).collect() };
    for (name, body, head) in [("merge", &world.merge, 1), ("cand", &world.cand, 2)] {
        if body.is_empty() {
            continue;
        }
        let head = state(wd2)["head"].as_u64().unwrap_or(head);
        let f = dir2.join(format!("{name}.lore"));
        std::fs::write(&f, header(if name == "merge" { "Merge" } else { "Candidate" }, head) + &body.join("\n") + "\n").unwrap();
        gate(&["submit", wd2, f.to_str().unwrap(), "--as", "owner"]);
    }
    if titles(&first) != titles(&state(wd2)) {
        return;
    }
    let mut conts: Vec<String> = vec!["trunk".into()];
    conts.extend(Parsed::of(&bodies_now(&first, world)).parent.keys().cloned());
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
        add(v(&["proposals", "W"]));
        add(v(&["coverage", "W"]));
        add(v(&["vocab", "W"]));
        add(v(&["history", "W", "a"]));
        for c in &conts {
            add(v(&["unknowns", "W", "--in", c]));
            add(v(&["accounts", "W", "--in", c]));
            for body in ["d0(P, T)", "d3(P)", "d2(T)", "at(P, T)", "mark(T)", "d1(P, Q)"] {
                add(v(&["query", "W", body, "--in", c]));
            }
            for a in ["d3(a)", "d2(3)", "d6(5)", "at(a, 4)", "mark(3)"] {
                for cmd in ["explain", "why-not", "prove"] {
                    add(v(&[cmd, "W", a, "--in", c]));
                }
            }
            for e in ["a", "b", "c"] {
                add(v(&["brief", "W", e, "--in", c]));
                add(v(&["brief", "W", e, "--in", c, "--claims"]));
            }
            if c != "trunk" {
                add(v(&["diff", "W", c]));
            }
        }
        if conts.iter().any(|c| c == "m") {
            add(v(&["strands", "W", "m", "d3(P)"]));
        }
        for cs in Parsed::of(&bodies_now(&first, world)).claims.iter().filter(|c| c.cont == "trunk") {
            add(v(&["suppose", "W", &cs.name]));
        }
    }
    for cmd in cmds {
        let out = |w: &str| {
            let args: Vec<&str> = cmd.iter().map(|x| if x == "W" { w } else { x.as_str() }).collect();
            let o = gate(&args);
            format!("exit {}\n{}{}", o.code, normalized(&o.stdout, w), normalized(&o.stderr, w))
        };
        let (a, b2) = (out(wd), out(wd2));
        run.check(10, a == b2, || {
            let diff: Vec<String> =
                a.lines().zip(b2.lines()).filter(|(x, y)| x != y).take(3).map(|(x, y)| format!("< {x}\n> {y}")).collect();
            format!("{}: output differs between stores that differ only in the stored witness:\n{}", cmd.join(" "), diff.join("\n"))
        });
    }
}

/// The bodies of the contributions now in the world: the genesis, the merge if it was accepted, the candidate if it
/// was.
fn bodies_now<'w>(st: &Value, world: &'w World) -> Vec<&'w [String]> {
    let head = st["head"].as_u64().unwrap_or(1);
    let mut out: Vec<&[String]> = vec![&world.genesis];
    let merged =
        !world.merge.is_empty() && head >= 2 && st["entries"].as_array().is_some_and(|e| e.iter().any(|x| s(&x["title"]) == "Merge"));
    if merged {
        out.push(&world.merge);
    }
    if st["entries"].as_array().is_some_and(|e| e.iter().any(|x| s(&x["title"]) == "Candidate")) {
        out.push(&world.cand);
    }
    out
}

/// What kind of counterexample a message describes, so that shrinking keeps the same kind.
fn kind(msg: &str) -> &'static str {
    const KINDS: [&str; 33] = [
        "said not to hang",
        "matches no witness",
        "definite contradiction",
        "certificate",
        "stored witness",
        "does not hold under every",
        "some completion admits",
        "must be open",
        "neither the conclusion",
        "not every condition",
        "no disjunct",
        "some disjunct",
        "the atom holds",
        "the atom is not",
        "canon does not join",
        "does not hold under the stored",
        "does not differ",
        "no witness is free",
        "some case has a witness",
        "accounts pairs",
        "families",
        "is untenable",
        "adopting it now",
        "every continuity has",
        "feasible candidates",
        "narrowing",
        "shown as holding",
        "left out as holding",
        "said to hold under no",
        "output differs",
        "query answers",
        "claim status",
        "listed as a clash",
    ];
    KINDS.iter().find(|k| msg.contains(*k)).copied().unwrap_or("")
}

/// Shrinks a world while it still has a counterexample to `prop`: lines are dropped one at a time.
fn shrink(world: &World, prop: usize, dir: &Path) -> (World, String) {
    let first = run_world(world, dir).bad.into_iter().find(|b| b.0 == prop).map(|b| b.1).unwrap_or_default();
    let k = kind(&first);
    let bad = |w: &World| -> Option<String> { run_world(w, dir).bad.into_iter().find(|b| b.0 == prop && kind(&b.1) == k).map(|b| b.1) };
    let mut cur = world.clone();
    let mut msg = first;
    loop {
        let mut progress = false;
        // Whole sections first: a directive with the lines up to the next one.
        for part in 0..3 {
            let mut i = 0;
            loop {
                let lines = match part {
                    0 => &cur.genesis,
                    1 => &cur.merge,
                    _ => &cur.cand,
                };
                if i >= lines.len() {
                    break;
                }
                if !lines[i].starts_with('@') || i == 0 {
                    i += 1;
                    continue;
                }
                let end =
                    (i + 1..lines.len()).find(|&k| lines[k].starts_with('@') && !lines[k].starts_with("@carry")).unwrap_or(lines.len());
                let mut next = cur.clone();
                match part {
                    0 => next.genesis.drain(i..end),
                    1 => next.merge.drain(i..end),
                    _ => next.cand.drain(i..end),
                };
                if let Some(m) = bad(&next) {
                    cur = next;
                    msg = m;
                    progress = true;
                } else {
                    i += 1;
                }
            }
        }
        for part in 0..3 {
            let mut i = 0;
            loop {
                let lines = match part {
                    0 => &cur.genesis,
                    1 => &cur.merge,
                    _ => &cur.cand,
                };
                if i >= lines.len() {
                    break;
                }
                if lines[i].starts_with('@') && !(part == 1 && i == 0) {
                    i += 1;
                    continue;
                }
                let mut next = cur.clone();
                let l = match part {
                    0 => &mut next.genesis,
                    1 => &mut next.merge,
                    _ => &mut next.cand,
                };
                if part == 1 && i == 0 {
                    l.clear();
                } else {
                    l.remove(i);
                }
                if let Some(m) = bad(&next) {
                    cur = next;
                    msg = m;
                    progress = true;
                } else {
                    i += 1;
                }
            }
        }
        if !progress {
            return (cur, msg);
        }
    }
}

#[test]
fn every_verdict_with_an_assurance_word_holds_by_brute_force() {
    let env = std::env::var("LP_VERDICTS").unwrap_or_default();
    let mut it = env.split(',').map(|x| x.trim().parse::<u64>().ok());
    let (count, seed) = (it.next().flatten().unwrap_or(1000), it.next().flatten().unwrap_or(0x7e5d_0807));
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()).clamp(1, 12) as u64;
    let tally = Mutex::new(Tally::default());
    std::thread::scope(|sc| {
        for t in 0..threads {
            let tally = &tally;
            sc.spawn(move || {
                let dir = runs().join(format!("verdicts_{t}"));
                let only: Option<u64> = std::env::var("LP_VERDICTS_ONLY").ok().and_then(|x| x.parse().ok());
                let mut n = t;
                while n < count {
                    if only.is_some_and(|o| o != n) {
                        n += threads;
                        continue;
                    }
                    let mut r = Rng(seed ^ n.wrapping_mul(0x9e37_79b9_7f4a_7c15));
                    r.next();
                    let world = gen(&mut r);
                    let run = run_world(&world, &dir);
                    if only.is_some() {
                        eprintln!("--- as generated\n{}", world.text());
                    }
                    let world = run.world.clone().unwrap_or(world);
                    if only.is_some() {
                        eprintln!("{}", world.text());
                        for b in &run.bad {
                            eprintln!("property {}: {}", b.0, b.1);
                        }
                    }
                    let mut tl = tally.lock().unwrap();
                    tl.worlds += u64::from(run.ran);
                    for p in 0..PROPS {
                        tl.checks[p] += run.checks[p];
                    }
                    for (i, (p, m)) in run.bad.into_iter().enumerate() {
                        let w = run.attempts.get(i).cloned().unwrap_or_else(|| world.clone());
                        tl.cex.push((p, format!("world {n}: {m}"), w));
                    }
                    drop(tl);
                    n += threads;
                }
            });
        }
    });
    let tally = tally.into_inner().unwrap();
    let mut by: BTreeMap<usize, Vec<&(usize, String, World)>> = BTreeMap::new();
    for c in &tally.cex {
        by.entry(c.0).or_default().push(c);
    }
    eprintln!("{} worlds accepted of {count}", tally.worlds);
    for p in 1..PROPS {
        eprintln!("property {}: {} checks, {} counterexamples", NAMES[p], tally.checks[p], by.get(&p).map_or(0, |v| v.len()));
    }
    // Each property's first counterexample, shrunk and written to disk.
    let out = runs().join("verdicts-cex");
    let _ = std::fs::remove_dir_all(&out);
    let mut report = String::new();
    if !by.is_empty() {
        std::fs::create_dir_all(&out).unwrap();
    }
    for (p, cs) in &by {
        let shrunk = std::env::var("LP_VERDICTS_NO_SHRINK").is_err();
        let (w, msg) = if shrunk { shrink(&cs[0].2, *p, &runs().join("verdicts_shrink")) } else { (cs[0].2.clone(), cs[0].1.clone()) };
        let file = out.join(format!("property{p}.txt"));
        let all: Vec<&str> = cs.iter().take(500).map(|c| c.1.as_str()).collect();
        std::fs::write(&file, format!("{msg}\n\n{}\n\nfirst counterexamples:\n{}\n", w.text(), all.join("\n"))).unwrap();
        report += &format!("property {}: {} counterexamples; shrunk: {msg}\n  written to {}\n", NAMES[*p], cs.len(), file.display());
    }
    for p in 1..PROPS {
        assert!(tally.checks[p] > 0 || count < 50, "property {} made no checks", NAMES[p]);
    }
    assert!(by.is_empty(), "{report}");
}

/// Counterexamples the harness found in the 0.7.0 gate, shrunk, kept as regression tests (each reproduces against
/// that build with `LP_VERDICTS_BIN=runs/bin/loreproof-m7`): each world must make checks of the property it failed
/// (a world whose genesis is rejected is checked through that rejection) and give no counterexample to any property.
const REGRESSIONS: &[(&str, usize, &str)] = &[
    (
        "absent_pattern_with_unknown",
        1,
        "=== genesis
        @in trunk
        pred mark(time).
        pred stamp(time).
        unknown ?v : time in [6, 8].
        choice ?c : time in [7, 7].
        mark(?c).
        stamp(6).
        mark(?v - 1).
        constraint nostamp(T) :- mark(T), not stamp(T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "absent_derived_pattern_with_unknown",
        0,
        "=== genesis
        @in trunk
        sort p.
        entity b : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred d6(time).
        unknown ?c : time in [4, 5].
        mark(?c).
        stamp(5).
        at(b, ?c + 1).
        d6(T) :- stamp(T).
        constraint nod6(T) :- mark(T), not d6(T).
        constraint unstamped(P) :- at(P, T), not d6(T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "every_combination_through_the_witness",
        1,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        pred at(p, time).
        pred mark(time).
        unknown ?v : time in [6, 7].
        choice ?c : time in [6, 8].
        at(a, 6).
        mark(?c).
        mark(?v - 0).
        constraint clash(P) :- at(P, T), mark(T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "reachability_hangs_on_unknown",
        1,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        pred at(p, time).
        pred stamp(time).
        pred pick(time).
        pred d6(time).
        unknown ?e : p in {a, b}.
        choice ?c : time in [5, 7].
        pick(?c).
        at(a, 5).
        stamp(7).
        at(b, ?c + 2).
        d6(T) :- stamp(T).
        constraint unstamped(P) :- at(P, T), not d6(T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "proof_under_unreachable_combination",
        1,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred pick(time).
        unknown ?e : p in {a, b, c} unknowable.
        choice ?c : time in [1, 2].
        pick(?c).
        at(a, 1).
        mark(?c).
        stamp(2).
        constraint dup(T) :- stamp(T), mark(T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "definite_under_unreachable_combination",
        2,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        pred at(p, time).
        pred mark(time).
        pred pick(time).
        unknown ?e : p in {a, b} sealed.
        choice ?c : time in [3, 4].
        pick(?c).
        at(b, 3).
        mark(?c).
        constraint clash(P) :- at(P, T), mark(T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "before_cycle_at_unreachable_value",
        2,
        "=== genesis
        @in trunk
        sort p.
        entity c : p.
        pred at(p, time).
        pred pick(time).
        entity c2 : p.
        same c2 = c.
        unknown ?u : time in [4, 6].
        unknown ?v : time in [4, 6].
        choice ?c : time in [5, 7].
        pick(?c).
        at(c, ?u + 2).
        before(?c, ?v, 0).
        unreachable v_dep(T) :- pick(T), at(c2, T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "entailed_through_two_one_sided_sources",
        3,
        "=== genesis
        @in trunk
        pred mark(time).
        unknown ?v : time in [4, 6].
        choice ?c : time in [1, 3].
        mark(?c).
        mark(?v - 1).
        @claims r0 in trunk
        mark(3).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "or_through_two_one_sided_sources",
        0,
        "=== genesis
        @in trunk
        sort p.
        entity c : p.
        pred mark(time).
        pred who(p).
        pred d2(time).
        unknown ?u : time in [2, 3].
        choice ?c : time in [0, 2].
        mark(?u).
        mark(?c).
        d2(T) :- mark(T), mark(S), T + S != 2.
        @claims r0 in trunk
        d2(2) or who(c).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "hypothesis_witness_reaches_nothing",
        0,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred pick(time).
        unknown ?u : time in [6, 8].
        unknown ?v : time in [3, 5].
        unknown ?e : p in {a, b} sealed.
        choice ?c : time in [7, 7].
        choice ?k : p in {b, c}.
        pick(?c).
        at(?k, ?c).
        unreachable v_dep(T) :- pick(T), at(c, T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        @claims r3 in trunk
        before(?u, ?v, 0).
        same a = b.
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "hypothesis_witness_reaches_nothing_2",
        0,
        "=== genesis
        @in trunk
        sort p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred pick(time).
        unknown ?u : time in [2, 4].
        choice ?c : time in [0, 1].
        unknown ?k : p in {b, c}.
        pick(?c).
        at(?k, ?c).
        unreachable v_dep(T) :- pick(T), at(c, T).
        @claims r0 in trunk
        same b = c.
        before(?u, 0, 0).
        === merge
        === candidate
        @in br
",
    ),
    (
        "untenable_proof_under_unreachable_combination",
        5,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred who(p).
        pred sel(p).
        unknown ?e : p in {a, b, c} sealed.
        choice ?k : p in {b, c}.
        sel(?k).
        who(?e).
        unreachable who_dep() :- sel(P), who(P).
        @claims r1 in trunk
        not sel(c).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "adoptable_but_narrows_unknowable",
        6,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred pick(time).
        unknown ?u : time in [1, 2].
        unknown ?e : p in {a, b} unknowable.
        choice ?c : time in [2, 4].
        unknown ?k : p in {b, c}.
        pick(?c).
        unreachable u_dep(T, S) :- pick(T), mark(S), T > S.
        unreachable w_dep(T) :- pick(T), at(?e, T).
        @proposed trunk
        at(?k, 2).
        mark(?u + 1).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "adoptable_but_settles_unknowable",
        6,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred who(p).
        unknown ?e : p in {a, b, c} unknowable.
        who(?e).
        @proposed trunk
        who(a).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "feasible_after_no_reachable_combination",
        7,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred pick(time).
        unknown ?e : p in {a, b, c} undecided.
        choice ?c : time in [0, 0].
        unknown ?k : p in {b, c}.
        pick(?c).
        at(?k, ?c).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "narrowing_after_no_reachable_combination",
        7,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred pick(time).
        unknown ?e : p in {a, b, c} undecided.
        choice ?c : time in [0, 0].
        unknown ?k : p in {b, c}.
        pick(?c).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        === merge
        === candidate
        @in trunk
        at(?k, 0).
",
    ),
    (
        "claim_certificate_entailed",
        8,
        "=== genesis
        @in trunk
        pred mark(time).
        unknown ?u : time in [3, 3].
        mark(?u).
        @claims r1 in trunk
        mark(?u).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "claim_certificate_refuted_order",
        8,
        "=== genesis
        @in trunk
        unknown ?u : time in [6, 8].
        unknown ?v : time in [3, 5].
        @claims r3 in trunk
        before(?u, ?v, 0).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "universal_cycle_at_unreachable_value",
        7,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        pred who(p).
        pred pick(time).
        unknown ?e : p in {a, b} sealed.
        choice ?c : time in [5, 7].
        unknown ?v : time in [5, 6].
        pick(?c).
        who(?e).
        before(?c, ?v, 0).
        unreachable late_pick(T) :- pick(T), T > 6.
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "claim_addition_reaches_nothing",
        6,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred stamp(time).
        pred pick(time).
        unknown ?k : p in {b, c}.
        choice ?c : time in [0, 1].
        pick(?c).
        at(?k, ?c).
        unreachable cut(T) :- pick(T), stamp(T).
        @claims r0 in trunk
        stamp(0).
        @proposed trunk
        stamp(1).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "refuted_after_a_search_that_counts_missing",
        3,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred who(p).
        pred pick(time).
        pred sel(p).
        pred d0(p, time).
        pred d1(p, p).
        pred d2(time).
        pred d3(p).
        pred d6(time).
        unknown ?v : time in [1, 2].
        unknown ?e : p in {a, b}.
        at(?e, ?v).
        constraint need(P) :- who(P), not d3(P).
        constraint early(P) :- who(P), at(P, T), T < 7.
        @claims r2 in trunk
        who(a).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        "contradiction_under_another_combination",
        5,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred who(p).
        pred pick(time).
        pred sel(p).
        pred d0(p, time).
        pred d1(p, p).
        pred d2(time).
        pred d3(p).
        pred d6(time).
        choice ?c : time in [2, 4].
        at(a, 3).
        mark(?c).
        d3(P) :- at(P, T), mark(S), T + S = 7.
        d3(P) :- at(P, T), not d2(T).
        @claims r1 in trunk
        not d3(a).
        === merge
        === candidate
        @in trunk
",
    ),
    (
        // Found in 0.9.0 during development: an unknown written only in an `unreachable` body, and in no fact, was read
        // with nothing, so a submission that changed what its candidates depend on reused the old candidates (spec 5.6).
        "unknown_only_in_a_rule_body",
        7,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred pick(time).
        unknown ?e : p in {a, b, c} unknowable.
        choice ?c : time in [2, 3].
        pick(?c).
        at(b, ?c + 1).
        constraint clash(P) :- at(P, T), mark(T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        @continuity br from trunk
        @in br
        at(a, 3).
        === merge
        === candidate
        @in br
        unknown ?x : time in [3, 4].
        mark(?x).
",
    ),
    (
        // Found by the extended harness in the 0.9.0 build (`LP_VERDICTS_BIN=runs/bin/loreproof-r1base`), shrunk.
        "unevaluated_pair_is_no_clash",
        5,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred who(p).
        pred pick(time).
        pred d1(p, p).
        unknown ?v : time in [4, 6].
        unknown ?e : p in {a, b} sealed.
        choice ?c : time in [3, 5].
        unknown ?k : p in {b, c}.
        pick(?c).
        at(?e, ?v).
        at(?k, ?c).
        closed at(a, _).
        d1(P, Q) :- at(P, T), at(Q, S), T < S.
        constraint early(P) :- who(P), at(P, T), T < 4.
        constraint pair(P, Q) :- d1(P, Q), P != Q, at(P, T), T > 6.
        constraint zat() :- who(P), not at(P, 3).
        unreachable late_pick(T) :- pick(T), T > 3.
        @claims r1 in trunk
        at(a, 7) or who(a).
        same a = b.
        @claims r2 in trunk
        at(z2, 7).
        === merge

        === candidate
        @in trunk
",
    ),
    (
        // Found by the extended harness in the 0.9.0 build (`LP_VERDICTS_BIN=runs/bin/loreproof-r1base`), shrunk.
        "left_out_of_what_holds_everywhere",
        9,
        "=== genesis
        @in trunk
        sort p.
        entity c : p.
        pred at(p, time).
        pred d2(time).
        pred d3(p).
        unknown ?u : time in [5, 5].
        at(c, ?u + 3).
        d3(P) :- at(P, T), not d2(T).
        === merge

        === candidate
        @in trunk
",
    ),
    (
        // Found by the extended harness in the 0.9.0 build (`LP_VERDICTS_BIN=runs/bin/loreproof-r1base`), shrunk.
        "refutation_certificate_from_the_stored_witness",
        10,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred who(p).
        pred pick(time).
        pred d0(p, time).
        pred d1(p, p).
        pred d2(time).
        pred d3(p).
        pred d6(time).
        unknown ?u : time in [3, 5].
        unknown ?v : time in [6, 7].
        unknown ?e : p in {a, b} undecided.
        unknown ?c : time in [2, 4].
        unknown ?k : p in {b, c}.
        at(a, 8).
        at(c, ?u).
        at(?e, ?v).
        at(?k, ?c).
        who(?e).
        mark(?v - 0).
        closed who(a).
        d1(P, Q) :- at(P, T), at(Q, S), T + 1 <= S, P != Q.
        d2(T) :- mark(T), not at(a, T).
        d2(T) :- mark(T), mark(S), T + S <= 6.
        d3(P) :- at(P, T), not d2(T).
        constraint early(P) :- who(P), at(P, T), T < 1.
        constraint pair(P, Q) :- d1(P, Q), P != Q, at(P, T), T > 7.
        @claims r0 in trunk
        entity z0 : p.
        at(z0, 1).
        @claims r1 in trunk
        d3(a) if at(c, ?v), not at(b, ?u + 1).
        not d0(c, 5).
        not d2(9).
        === merge

        === candidate
        @in trunk
        at(c, ?v).
        @claims s0 in trunk
        not at(a, 3).
",
    ),
    (
        // Found by the extended harness in the 0.9.0 build (`LP_VERDICTS_BIN=runs/bin/loreproof-r1base`), shrunk.
        "query_and_explain_disagree_on_a_ground_atom",
        11,
        "=== genesis
        @in trunk
        pred mark(time).
        pred d2(time).
        unknown ?u : time in [3, 5].
        mark(?u).
        d2(T) :- mark(T), mark(S), T + S <= 10.
        === merge

        === candidate
        @in trunk
",
    ),
    (
        // Found by the large run of the extended harness (20,000 worlds) during this change, shrunk.
        "refuted_through_two_one_sided_sources",
        0,
        "=== small limits
        === genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        unknown ?v : time in [1, 2].
        unknown ?e : p in {a, b, c} unknowable.
        choice ?c : time in [0, 2].
        mark(?c).
        mark(?v - 1).
        constraint clash(P) :- at(P, T), mark(T).
        @claims r2 in trunk
        at(a, 0) if at(c, 0), not at(?e, 6).
        === merge

        === candidate
        @in trunk
",
    ),
    (
        // Found by the large run of the extended harness (20,000 worlds) during this change, shrunk.
        "untenable_through_two_one_sided_sources",
        0,
        "=== genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred pick(time).
        unknown ?v : time in [6, 8].
        unknown ?e : p in {a, b, c} unknowable.
        choice ?c : time in [7, 9].
        pick(?c).
        mark(?c).
        mark(?v - 1).
        constraint clash(P) :- at(P, T), mark(T).
        unreachable w_dep(T) :- pick(T), at(?e, T).
        @claims r1 in trunk
        entity z1 : p.
        at(z1, 7).
        at(c, 0) if not at(c, ?v).
        === merge

        === candidate
        @in trunk
",
    ),
    (
        // Found by the large run of the extended harness (20,000 worlds) during this change, shrunk.
        "an_own_unknown_in_an_expectation_body",
        10,
        "=== small limits
        === genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred who(p).
        pred pick(time).
        pred sel(p).
        pred d0(p, time).
        pred d1(p, p).
        pred d2(time).
        pred d3(p).
        pred d6(time).
        entity c2 : p.
        unknown ?u : time in [1, 2].
        unknown ?v : time in [6, 8].
        unknown ?e : p in {a, b} sealed.
        unknown ?c : time in [0, 1].
        unknown ?k : p in {b, c}.
        at(?e, ?v).
        at(?k, ?c).
        who(?e).
        mark(?v - 0).
        stamp(?v).
        d2(T) :- mark(T), not at(a, T).
        d3(P) :- at(P, T), mark(S), T + S > 2.
        d1(P, Q) :- sel(P), at(Q, T), pick(S), S <= T.
        @claims r0 in trunk
        who(b) if at(b, ?u + 2), not stamp(9).
        not who(b).
        @claims r1 in trunk
        who(a).
        @claims r2 in trunk
        @claims r3 in trunk
        who(b).
        at(b, ?u + 1) or d6(5).
        @claims r4 in trunk
        not who(c).
        before(?u, 1, 0).
        @expect trunk
        not mark(?u).
        @proposed trunk
        who(b).
        === merge

        === candidate
        @in trunk
        mark(1).
",
    ),
];

#[test]
fn shrunk_counterexamples_stay_fixed() {
    let mut bad = vec![];
    for (name, prop, text) in REGRESSIONS {
        let w = World::parse(text);
        let run = run_world(&w, &runs().join(format!("verdicts_regression_{name}")));
        // Property 0: any check (where the fix reports something conservatively, so that the property makes none).
        let made = if *prop == 0 { run.checks.iter().sum() } else { run.checks[*prop] };
        if made == 0 {
            bad.push(format!("{name}: no check of property {}", NAMES[*prop]));
        }
        bad.extend(run.bad.into_iter().map(|b| format!("{name}: property {}: {}", b.0, b.1)));
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Found twice by the large run (20,000 worlds); not fixed, a limit of this version (system spec 15), kept ignored.
///
/// What is guaranteed: after a submission, an earlier entry's expectation that holds for every completion, or for none
/// (by the bounds, or by a certificate the kernel accepts), gives that entry the same status whichever witness was
/// stored. What is not: any other expectation is judged under the witness the submission's search ends on, and that
/// search starts from the stored witness (spec 5.6, step 1). One that hangs only on its owner's unknowns holds when that
/// witness satisfies it; one that may hang on someone else's is tested by demonstration with the owner's unknowns kept
/// at that witness's values (spec 8). Here the genesis expects `not d2(7)`, and the candidate adds `mark(?x)`: the
/// expectation holds for every value of the candidate's `?x` exactly when the genesis's own `?e` and `?v` are `a` and
/// 7, so a store whose witness has those values keeps entry 1 `active`, and one whose witness does not makes it `stale`.
/// Deciding it without any witness needs two things the gate does not do: asking whether some values of the owner's
/// unknowns make the expectation hold for every value of everyone else's, and a search whose outcome does not depend on
/// where it starts (an acceptance search from nothing, against the cost bound of spec 5.6).
#[test]
#[ignore]
fn known_stale_status_through_the_search_from_the_stored_witness() {
    let w = World::parse(
        "=== small limits
        === genesis
        @in trunk
        sort p.
        entity a : p.
        entity b : p.
        entity c : p.
        pred at(p, time).
        pred mark(time).
        pred stamp(time).
        pred who(p).
        pred pick(time).
        pred sel(p).
        pred d0(p, time).
        pred d1(p, p).
        pred d2(time).
        pred d3(p).
        pred d6(time).
        unknown ?u : time in [4, 4].
        unknown ?v : time in [7, 8].
        unknown ?e : p in {a, b} undecided.
        choice ?c : time in [0, 0].
        choice ?k : p in {b, c}.
        sel(?k).
        at(?e, ?v).
        mark(2).
        who(?e).
        at(c, ?u + 3).
        mark(?v - 0).
        at(b, ?c + 2).
        closed at(b, 9).
        d0(P, T) :- at(P, T), mark(S), T + 4 > S.
        d0(P, T) :- at(P, T), T < -2.
        d2(T) :- mark(T), not at(a, T).
        d3(P) :- at(P, T), not d2(T).
        d1(P, Q) :- sel(P), at(Q, T), pick(S), S >= T.
        @continuity br from trunk
        @in br
        mark(2).
        @claims r0 in trunk
        entity z0 : p.
        at(z0, 2).
        d0(c, 10) if not d3(a).
        d6(0) if at(b, ?u + 1), not mark(?u).
        @claims r1 in br
        at(c, ?v) if mark(?c).
        @claims r2 in br
        @expect trunk
        not d2(7).
        not who(c).
        === merge

        === candidate
        @in trunk
        unknown ?x : time in [6, 7].
        mark(?x).
",
    );
    let run = run_world(&w, &runs().join("verdicts_known_stale"));
    assert!(run.bad.is_empty(), "{:?}", run.bad);
}
