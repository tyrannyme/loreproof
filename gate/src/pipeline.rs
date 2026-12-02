//! The verification pipeline (system spec 4 to 9): applies a contribution to a copy of the canon, finds a
//! witness for every continuity, runs the revision loop, and evaluates expectations, proofs, claim sets and
//! sealed unknowns. Every accept decision rests on kernel checks and kernel-verified proofs; in replay mode the
//! recorded witnesses are checked instead of searched for.
use crate::authority::{self, Class, Reason};
use crate::canon::{Built, Canon, Origin, Problem, Status};
use crate::claims::{self, ClaimReport};
use crate::contrib::{Contribution, Section};
use crate::just::{self, is_world, justify, settings};
use crate::open::Marking;
use crate::prover::Certifier;
use crate::report::{self, VDiag};
use crate::search::Search;
use loreproof_kernel::check::{Dom, RAtom, View, T};
use loreproof_kernel::syntax::Stmt;
use loreproof_kernel::{Error, Model, Violation};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Kernel checks per sealed candidate.
pub const SEALED_BUDGET: usize = 12;

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExpState {
    pub entry: u32,
    pub index: usize,
    pub continuity: String,
    pub expectation: String,
    pub holds: bool,
    /// `proved` or `checked` when it holds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assurance: Option<String>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub note: String,
    /// The certificate behind `proved`: the contribution's own, or one the gate found and the kernel accepted.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub certificate: Option<String>,
}

/// Everything computed from the canon that is cached in `state.json`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Derived {
    pub feasible: BTreeMap<String, BTreeMap<String, Vec<String>>>,
    pub expectations: Vec<ExpState>,
    pub claims: Vec<ClaimReport>,
    /// Why each stale entry is stale.
    pub reasons: Vec<EntryReasons>,
    /// Every open proposal's computed status (spec 13).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proposals: Vec<ProposalState>,
}

/// Whether adopting a proposal now would be accepted (spec 13): `adoptable`, or `conflicts` with what it would cause.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProposalState {
    pub entry: u32,
    pub status: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflicts: Vec<String>,
}

/// The mechanical telling check of a contribution's artifacts (spec 14): `checked`, and it says only that the text
/// does not contain the rule's forbidden phrases.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TellingRec {
    pub rule: String,
    pub assurance: String,
    pub result: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryReasons {
    pub entry: u32,
    pub reasons: Vec<String>,
}

impl Derived {
    pub fn reasons_of(&self, n: u32) -> Vec<String> {
        self.reasons.iter().find(|r| r.entry == n).map(|r| r.reasons.clone()).unwrap_or_default()
    }
}

#[derive(Clone, Debug)]
pub struct World {
    pub canon: Canon,
    pub derived: Derived,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Approval {
    pub by: String,
    pub assurance: String,
    #[serde(default)]
    pub note: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArtifactRec {
    pub path: String,
    pub stance: String,
    pub sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContRec {
    pub continuity: String,
    pub parent: Option<String>,
    /// Evidence that a completion exists; not canon.
    pub witness: BTreeMap<String, String>,
    /// In a view with an `unreachable` statement: the reachable choice combinations out of all, "N of M" (spec 5, item 5).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reachable: Option<String>,
}

/// How many choice combinations of a continuity are reachable, out of how many (spec 5, item 5): stated by every
/// verdict on a world with an `unreachable` statement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Combinations {
    pub continuity: String,
    pub reachable: u64,
    pub of: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Affected {
    pub entry: u32,
    pub continuity: String,
    pub reason: String,
    pub detail: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Narrowing {
    pub continuity: String,
    pub unknown: String,
    pub before: Vec<String>,
    pub after: Vec<String>,
    /// The unknown's marking when it is not `sealed` (`unknowable`).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub marking: String,
}

impl Narrowing {
    /// `sealed`, `unknowable` or `undecided`.
    pub fn marking(&self) -> &str {
        if self.marking.is_empty() {
            "sealed"
        } else {
            &self.marking
        }
    }
    /// The class it needs (spec 5, item 4; spec 7). Narrowing a sealed unknown to two or more feasible candidates
    /// needs a steward, and to a single one settles it, which needs the owner; narrowing an undecided unknown is
    /// recorded only when it leaves one candidate, which settles it (a steward). Narrowing an unknowable unknown is
    /// rejected at every class (`Narrowing::forbidden`); its reason is class C, like any settling of one.
    pub fn reason(&self) -> Reason {
        let gone: Vec<&str> = self.before.iter().filter(|b| !self.after.contains(b)).map(String::as_str).collect();
        let gone = format!("eliminates the candidate(s) {}", gone.join(", "));
        let left = self.after.join(", ");
        let u = &self.unknown;
        let (class, reason) = match (self.marking(), self.after.len()) {
            ("unknowable", _) => (Class::C, format!("{gone}: narrows unknowable {u}, which no class allows")),
            ("undecided", _) => {
                (Class::B, format!("{gone}, leaving only {left}: settles undecided {u} (an invitation: a steward may approve it)"))
            }
            (_, 1) => (
                Class::C,
                format!("{gone}, leaving only {left}: narrowing a sealed unknown to one candidate settles it, which only the owner may do"),
            ),
            _ => (Class::B, gone),
        };
        Reason { class, line: 0, statement: format!("narrows {} {} in {}", self.marking(), self.unknown, self.continuity), reason }
    }
    /// The rejection of narrowing an unknowable unknown (spec 5, item 4), which names the way out; `None` otherwise.
    pub fn forbidden(&self) -> Option<String> {
        (self.marking() == "unknowable").then(|| {
            let gone: Vec<&str> = self.before.iter().filter(|b| !self.after.contains(b)).map(String::as_str).collect();
            format!(
                "in {}: this rules out {} as {} (feasible before: {}; after: {}). {} is unknowable: canon must never state it, and each candidate ruled out is part of stating it, so narrowing it is rejected at every class, the owner's included. The only way out is to retract the marking first (retract the declaration and declare it again without unknowable), in a contribution of its own that the owner approves (class C)",
                self.continuity,
                gone.join(", "),
                self.unknown,
                self.before.join(", "),
                self.after.join(", "),
                self.unknown
            )
        })
    }
}

/// Why an expectation that hangs on the unknowns `names` fails (spec 8), the same whichever value the stored witness
/// holds. A sealed or unknowable unknown (by its marking now, or before this contribution) that the entry declares
/// itself may still not be relied on; any other unknown may not be relied on by an entry that does not declare it.
/// `who` names the entry (`this contribution`, `entry 5`) and `own` the unknowns it declares.
fn hangs_note(names: &[String], view: &View, prior: &BTreeMap<String, Marking>, own: &BTreeSet<String>, who: &str) -> String {
    let marking = |n: &str| {
        let now = view.sym(n).map(|k| Marking::of(&view.syms[k]));
        [now, prior.get(n).copied()].into_iter().flatten().filter(|m| m.protected()).max()
    };
    let (mine, others): (Vec<&String>, Vec<&String>) = names.iter().partition(|n| own.contains(*n) && marking(n).is_some());
    let mut parts = vec![];
    if !others.is_empty() {
        let list: Vec<&str> = others.iter().map(|s| s.as_str()).collect();
        parts.push(format!(
            "whether it holds depends on {}, which {who} does not declare; canon leaves {} open, so an artifact cannot rely on it either way",
            list.join(", "),
            if others.len() == 1 { "it" } else { "them" }
        ));
    }
    if !mine.is_empty() {
        let words: Vec<String> = mine.iter().map(|n| format!("{} {n}", marking(n).map_or("", |m| m.word()))).collect();
        parts.push(format!(
            "{} on the value of {}, which {who} declares itself; an expectation must not hang on the value of a sealed or unknowable unknown at all, not even its own, since relying on one value would settle it",
            if others.is_empty() { "whether it holds depends" } else { "it also depends" },
            words.join(", ")
        ));
    }
    parts.join("; ")
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofRec {
    pub continuity: String,
    pub name: String,
    pub goal: String,
    pub assurance: String,
}

/// `verdict.json` (system spec 2).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Verdict {
    pub entry: u32,
    pub title: String,
    pub author: String,
    pub base: u32,
    pub summary: String,
    pub content_sha256: String,
    pub previous_chain_sha256: String,
    pub chain_sha256: String,
    pub kernel: String,
    /// The gate version that produced the verdict; empty for verdicts written before versions were recorded.
    #[serde(default)]
    pub gate: String,
    /// The date it was accepted (`YYYY-MM-DD`, UTC); empty for verdicts written before dates were recorded.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub submitted: String,
    pub rules_sha256: String,
    pub approvals: Vec<Approval>,
    pub class: Class,
    pub class_reasons: Vec<Reason>,
    pub continuities: Vec<ContRec>,
    pub expectations: Vec<ExpState>,
    pub claims: Vec<ClaimReport>,
    pub proofs: Vec<ProofRec>,
    pub artifacts: Vec<ArtifactRec>,
    pub narrowing: Vec<Narrowing>,
    pub quarantined: Vec<Affected>,
    pub stale: Vec<Affected>,
    pub restored: Vec<u32>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub telling: Vec<TellingRec>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Decision {
    Accepted,
    Pending,
    Rejected,
}

/// The result of verifying a contribution.
#[derive(Debug, Serialize)]
pub struct Outcome {
    pub decision: Decision,
    pub entry: u32,
    pub head: u32,
    pub class: Class,
    pub class_reasons: Vec<Reason>,
    pub problems: Vec<Problem>,
    pub violations: Vec<VDiag>,
    pub proof_failures: Vec<String>,
    pub claims: Vec<ClaimReport>,
    pub notes: Vec<String>,
    pub narrowing: Vec<Narrowing>,
    pub quarantined: Vec<Affected>,
    pub stale: Vec<Affected>,
    pub restored: Vec<u32>,
    pub expectations: Vec<ExpState>,
    /// The reachable choice combinations of each continuity whose view has an `unreachable` statement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub combinations: Vec<Combinations>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub telling: Vec<TellingRec>,
    /// This contribution's own proposal, with its computed status.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub proposals: Vec<ProposalState>,
    /// In replay: what the current rules would class or decide differently from the recorded verdict.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub replay_diff: Vec<String>,
    #[serde(skip)]
    pub verdict: Option<Verdict>,
    #[serde(skip)]
    pub world: Option<World>,
}

/// What is being verified.
pub struct Input<'a> {
    pub contrib: &'a Contribution,
    pub author: &'a str,
    pub approvals: &'a [Approval],
    pub artifacts: Vec<ArtifactRec>,
    /// In replay, the recorded verdict: its witnesses are checked and its quarantines applied.
    pub replay: Option<&'a Verdict>,
    /// The date of acceptance (`YYYY-MM-DD`), the default date of its statements (spec 15).
    pub date: &'a str,
    /// The texts of its artifacts (path, text), for the telling rules (spec 14).
    pub texts: Vec<(String, String)>,
}

/// The version of this gate, recorded in every verdict (spec 2: replay re-establishes entries whatever version
/// accepted them and lists those the current rules would class or decide differently).
pub const GATE: &str = concat!("loreproof ", env!("CARGO_PKG_VERSION"));

pub fn kernel_version() -> String {
    format!("loreproof-kernel (kernel spec {})", loreproof_kernel::VERSION)
}

/// One continuity's view, loaded with the expectations in force.
pub struct ContEval {
    pub name: String,
    pub built: Built,
    pub view: View,
    pub dropped: Vec<(usize, String)>,
}

/// The witness a revision's search ended on in one continuity, and the negative cycle it found, if any.
type Ended = (BTreeMap<String, String>, Option<Vec<String>>);

/// A continuity's witness, and the kernel's universal check under it (spec 5, "Witness search"): the check the search
/// ended on, so that it is made once.
pub struct Searched<'v> {
    pub witness: BTreeMap<String, String>,
    /// Whether the witness leaves no hard violation (no world violation, no failed expectation of this contribution).
    pub found: bool,
    pub cycle: Option<Vec<String>>,
    /// The check under `witness`, in which this contribution's expectations count.
    pub u: just::Universal<'v>,
}

enum Fail {
    Own(String),
    Other(u32, String),
}

/// A kernel error in contribution terms: where it was found, and for `resource` that the check had no verdict.
pub fn kernel_message(canon: &Canon, built: &Built, e: &Error, me: u32) -> String {
    let msg = e.msg.strip_prefix(&format!("{}:{}: ", e.file, e.line)).unwrap_or(&e.msg);
    let at = built.locate(&e.file, e.line).map(|_| report::place(canon, built, &e.file, e.line, me));
    if e.code == "resource" && e.msg.contains("choice assignments") {
        return format!(
            "too many choice assignments to check: every constraint and expectation must hold under every assignment, and the domains of the choices multiply to more than the kernel's limit of {} (kernel spec 3.5). Narrow the choices' domains, or split the world into continuities (one per value of a choice, `@continuity C from P`, with that value stated as a fact there)",
            loreproof_kernel::MAX_ASSIGNMENTS
        );
    }
    // The kernel names the choice assignment an error arose under (kernel spec 3.5).
    let under = e.msg.rsplit_once("(choices ").map(|x| x.1.trim_end_matches(')').to_string());
    let under = under.map_or(String::new(), |a| {
        format!(" (under the choices {a}; every choice assignment is checked, so the cost grows with their number)")
    });
    match (e.code, at) {
        ("resource", Some(at)) => {
            format!("too expensive to check: the work budget ran out while evaluating the rule or constraint at {at}{under}")
        }
        ("resource", None) => format!("too expensive to check: the work budget ran out{under}"),
        (code, Some(at)) => format!("{code} error at {at}: {msg}"),
        (code, None) => format!("{code} error: {}", e.msg),
    }
}

/// A kernel error of a check of `view` in contribution terms; for a view in which no choice combination is reachable
/// (the kernel's `unreachable`), with how many combinations there are (spec 5, item 5).
pub fn view_message(canon: &Canon, built: &Built, view: &View, e: &Error, me: u32) -> String {
    if e.code == "unreachable" {
        return format!(
            "no choice combination is reachable (0 of {}): the unreachable statements rule out every combination of the choices' values, so the view would say nothing (kernel spec 3.5)",
            just::combinations(view)
        );
    }
    kernel_message(canon, built, e, me)
}

/// A loaded view: its files, the kernel view, and the expectations dropped as ill-formed.
type Loaded = (Built, View, Vec<(usize, String)>);

/// Loads a continuity's view with its expectations; an expectation of another entry that no longer fits the
/// vocabulary is dropped (it fails) and the load retried.
fn load(canon: &Canon, cont: &str, me: u32) -> Result<Loaded, Fail> {
    let (mut skip, mut dropped) = (BTreeSet::new(), vec![]);
    loop {
        let mut built = canon.build(cont, true, &skip);
        let e = match built.view() {
            Ok(v) => return Ok((built, v, dropped)),
            Err(e) => e,
        };
        let msg = kernel_message(canon, &built, &e, me);
        let other = |o: u32| o != me && matches!(e.code, "name" | "type");
        match built.locate(&e.file, e.line) {
            Some(Origin::Expect(i)) if canon.expects[i].owner != me => {
                skip.insert(i);
                dropped.push((i, msg));
            }
            Some(Origin::Stmt(i)) if other(canon.stmts[i].owner) => return Err(Fail::Other(canon.stmts[i].owner, msg)),
            Some(Origin::Claim(i)) if other(canon.claimsets[i].owner) => return Err(Fail::Other(canon.claimsets[i].owner, msg)),
            _ => return Err(Fail::Own(msg)),
        }
    }
}

/// Loads one continuity's view with the expectations in force.
fn load_cont(canon: &Canon, cont: &str, me: u32) -> Result<ContEval, Fail> {
    let (built, view, dropped) = load(canon, cont, me)?;
    Ok(ContEval { name: cont.to_string(), built, view, dropped })
}

/// Searches for a witness of a loaded continuity from `start` (or checks the recorded one), keeping the kernel's check
/// of the witness it ends on.
fn search_cont<'v>(
    canon: &Canon,
    ev: &'v ContEval,
    me: u32,
    start: &BTreeMap<String, String>,
    recorded: Option<&BTreeMap<String, String>>,
) -> Result<Searched<'v>, String> {
    let own = format!("expect_{me}_");
    let hard = |v: &Violation| is_world(v) || v.constraint.starts_with(&own);
    let soft = |v: &Violation| !hard(v);
    let kerr = |e: Error| view_message(canon, &ev.built, &ev.view, &e, me);
    let (witness, cycle, u) = match recorded {
        Some(w) => (w.clone(), None, just::check_hard(&ev.view, w, &hard).map_err(kerr)?),
        None => {
            let f = Search {
                view: &ev.view,
                start,
                fixed: &BTreeMap::new(),
                hard: &|_, v| hard(v),
                soft: &soft,
                budget: settings::search_budget(),
            }
            .run()
            .map_err(kerr)?;
            let u = match f.universal {
                Some(u) => u,
                None => just::check_hard(&ev.view, &f.witness, &hard).map_err(kerr)?,
            };
            (f.witness, f.cycle, u)
        }
    };
    let found = cycle.is_none() && !u.violations.iter().any(hard);
    Ok(Searched { witness, found, cycle, u })
}

/// Searches every loaded continuity in order, parents first: each starts from its stored witness, else its parent's,
/// with the values the contribution proposes; in replay, the recorded witnesses are checked instead. An error names
/// the continuity.
fn search_all<'v>(
    canon: &Canon,
    evals: &'v [ContEval],
    me: u32,
    c: &Contribution,
    replay: Option<&Verdict>,
) -> Result<Vec<Searched<'v>>, String> {
    let mut out: Vec<Searched<'v>> = vec![];
    for ev in evals {
        let parent = canon.cont(&ev.name).and_then(|x| x.parent.clone());
        let mut start = match canon.witness.get(&ev.name) {
            Some(w) => w.clone(),
            None => parent
                .and_then(|p| evals.iter().position(|e| e.name == p))
                .and_then(|k| out.get(k))
                .map(|s| s.witness.clone())
                .unwrap_or_default(),
        };
        start.extend(c.witness_for(&ev.name));
        // A merged continuity's unknowns that it has no value for yet start from the values its strands have (spec 17).
        for e in canon.cont(&ev.name).map(|x| x.merges.clone()).unwrap_or_default() {
            let w = evals.iter().position(|x| x.name == e).and_then(|k| out.get(k)).map(|s| &s.witness).or(canon.witness.get(&e));
            for (u, v) in w.into_iter().flatten() {
                start.entry(u.clone()).or_insert_with(|| v.clone());
            }
        }
        let recorded = replay.and_then(|v| v.continuities.iter().find(|x| x.continuity == ev.name)).map(|x| &x.witness);
        out.push(search_cont(canon, ev, me, &start, recorded).map_err(|m| format!("in {}: {m}", ev.name))?);
    }
    Ok(out)
}

/// Every violation that counts (`hard`) in one continuity, diagnosed (spec 10). In a view with choices and at most
/// `just::EXACT` combinations, every reachable combination is evaluated: each violation is reported with the
/// combinations it occurs under, every reachable one or the list, including violations that only combinations after
/// the kernel's first violating one have (spec 5, item 5). Above that number, the kernel's `choice_dependent` flag
/// decides and the report says that it is approximate. Returns the diagnoses and, when they were counted, the
/// reachable combinations out of all.
fn violations_of(
    canon: &Canon,
    ev: &ContEval,
    s: &Searched,
    cert: &Certifier,
    me: u32,
    hard: &dyn Fn(&Violation) -> bool,
) -> (Vec<VDiag>, Option<(u64, u64)>) {
    let view = &ev.view;
    let diagnose = |m: &Model, v: &Violation| report::diagnose(canon, &ev.name, &ev.built, m, cert, v, me);
    let mut out: Vec<VDiag> = s.u.violations.iter().filter(|v| hard(v)).map(|v| diagnose(&s.u.model, v)).collect();
    if out.is_empty() || view.choices().is_empty() {
        return (out, None);
    }
    let approximate = |out: &mut Vec<VDiag>| {
        for d in out.iter_mut() {
            d.occurs = Some(report::Occurs::flagged(d));
        }
    };
    if just::combinations(view) > just::EXACT {
        approximate(&mut out);
        let counts = if just::has_unreachable(view) { just::each(view, &s.witness, &mut |_, _, _| Ok(())).ok() } else { None };
        return (out, counts);
    }
    let mut under: BTreeMap<String, Vec<just::Assignment>> = BTreeMap::new();
    let mut extra: Vec<VDiag> = vec![];
    let known: BTreeSet<String> = out.iter().map(|d| d.atom.clone()).collect();
    // A violation said not to hang on the witness must not under any combination it is listed under: under each, the
    // unknowns its justification there hangs on (none when it holds as written for every completion).
    // How the violation is justified under each combination it occurs under: its root as written, whether the kernel's
    // flag says the row holds under every witness, whether it holds as written for every completion, and what it
    // hangs on. A violation said not to hang on the witness must not under any of them (spec 5, item 5).
    type Seen = (String, bool, bool, Vec<String>);
    let mut seen: BTreeMap<String, Vec<Seen>> = BTreeMap::new();
    let counts = just::each(view, &s.witness, &mut |a, m, reachable| {
        if reachable {
            let mut flags = loreproof_kernel::Justifier::new(m);
            for v in loreproof_kernel::justify::violations(m).iter().filter(|v| hard(v)) {
                let list = under.entry(v.atom.clone()).or_default();
                if list.is_empty() && !known.contains(&v.atom) {
                    extra.push(diagnose(m, v));
                }
                list.push(a.clone());
                let free = !flags.flags(v.pred, v.row).witness_dependent;
                let j = justify(m, v.pred, v.row);
                let names =
                    j.hangs_on(view).into_iter().filter(|n| view.sym(n).is_some_and(|k| !crate::open::is_choice(view, k))).collect();
                seen.entry(v.atom.clone()).or_default().push((ev.built.shown(&j.root(view)), free, cert.everywhere(&j), names));
            }
        }
        Ok(())
    });
    out.extend(extra);
    match counts {
        Ok((reachable, of)) => {
            for d in out.iter_mut() {
                d.occurs = Some(report::Occurs::exact(under.get(&d.atom).map(Vec::as_slice).unwrap_or_default(), reachable));
                if d.occurs.as_ref().is_some_and(|o| o.every) {
                    d.choices = None;
                }
                // A certificate with the choices left opaque holds under every combination whatever the witness.
                let opaque = d.certificate.is_some() && d.proved_under.is_none();
                // The row it names holds under every witness (the kernel's flag), or the violation holds as written for
                // every completion with the root shown; when the root shown names an unknown, only the latter says that
                // what is shown holds under every witness.
                let shown_unknown = crate::open::unknowns(view).any(|k| names_symbol(&d.violation, &view.syms[k].name));
                let mut hangs: Option<BTreeSet<String>> = None;
                for (root, free, everywhere, names) in seen.get(&d.atom).into_iter().flatten() {
                    let same = *root == d.violation && *everywhere;
                    if !(same || (*free && !shown_unknown)) {
                        hangs.get_or_insert_with(BTreeSet::new).extend(names.iter().cloned());
                    }
                }
                if let (Some(h), false, false) = (hangs, d.witness_dependent, opaque) {
                    d.witness_dependent = true;
                    d.unresolved = d.certificate.is_none();
                    d.hangs_on.extend(h.iter().cloned());
                    d.hangs_on.sort();
                    d.hangs_on.dedup();
                    d.hints.push(
                        "under some of the combinations it occurs under, it holds only through the values the witness gives the unknowns it hangs on".into(),
                    );
                }
            }
            (out, Some((reachable, of)))
        }
        Err(_) => {
            approximate(&mut out);
            (out, None)
        }
    }
}

/// Whether a text names a symbol (`?u`), as a whole name: `?u` in `p(?u)` or `p(?u+1)`, not in `p(?uv)`.
fn names_symbol(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(i, _)| !text[i + name.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_'))
}

/// The entries other than `me` and the genesis that own a source fact of the violation's justification.
fn culprits(canon: &Canon, built: &Built, model: &Model, v: &Violation, me: u32) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for f in justify(model, v.pred, v.row).sources() {
        let owners = canon.owners(built, &model.view.atom(&f));
        if !owners.contains(&me) {
            out.extend(owners.into_iter().filter(|&o| o != 1));
        }
    }
    out
}

fn rejected(head: u32, class: Class, reasons: Vec<Reason>) -> Outcome {
    Outcome {
        decision: Decision::Rejected,
        entry: head + 1,
        head,
        class,
        class_reasons: reasons,
        problems: vec![],
        violations: vec![],
        proof_failures: vec![],
        claims: vec![],
        notes: vec![],
        narrowing: vec![],
        quarantined: vec![],
        stale: vec![],
        restored: vec![],
        expectations: vec![],
        combinations: vec![],
        telling: vec![],
        proposals: vec![],
        replay_diff: vec![],
        verdict: None,
        world: None,
    }
}

/// Verifies a contribution against the world (spec 4 to 9).
/// Undoes the revision loop's last quarantine (spec 9): restores every status and the list of quarantined entries as
/// they were before it, and keeps that entry, which the contribution's own statements need.
fn undo_quarantine(u: (u32, Vec<Status>, usize), cand: &mut Canon, quarantined: &mut Vec<Affected>, kept: &mut BTreeSet<u32>) {
    let (q, statuses, n) = u;
    for (e, st) in cand.entries.iter_mut().zip(statuses) {
        e.status = st;
    }
    quarantined.truncate(n);
    kept.insert(q);
}

pub fn run(world: &World, input: Input) -> Outcome {
    let head = world.canon.head();
    let me = head + 1;
    let c = input.contrib;
    // With adopted statements as its own (spec 13).
    let cx = &world.canon.expand_adoptions(c);
    let mut cand = world.canon.clone();
    let pre_reasons = authority::classify(&world.canon, c, me, input.author, false);
    let mut out = rejected(head, authority::class_of(&pre_reasons), pre_reasons);
    // A removal meant as a proposal but written as `@retract` is a real one (spec 3, 13): say so where it is easy to miss.
    let proposes = c.sections.iter().any(|s| matches!(s, Section::Proposed { .. } | Section::ProposedRetract { .. }));
    for s in c.sections.iter().filter(|_| proposes) {
        if let Section::Retract { cont, line, .. } = s {
            out.notes.push(format!(
                "this contribution proposes statements and also has @retract {cont} (line {}): a @retract is a real retraction, applied to canon now if it is accepted, and is not part of the proposal; to propose removing a statement, write @proposed-retract {cont}",
                line
            ));
        }
    }
    if let Err(p) = cand.apply(me, input.author, c) {
        out.problems = p;
        return out;
    }
    cand.entries[me as usize - 1].date = if c.date.is_empty() { input.date.to_string() } else { c.date.clone() };
    // For each continuity, the one whose view it had before this contribution (itself, or for a continuity this
    // contribution creates, the nearest existing ancestor), and every unknown's marking in that view: what the
    // contribution changes from (spec 5, item 4). A marking follows its unknown into every continuity that inherits it.
    let bases: BTreeMap<String, String> = cand
        .cont_names()
        .into_iter()
        .filter_map(|k| cand.chain(&k).into_iter().find(|x| world.canon.cont(x).is_some()).map(|b| (k, b)))
        .collect();
    let priors: BTreeMap<&str, BTreeMap<String, Marking>> =
        bases.iter().map(|(k, b)| (k.as_str(), authority::marks_in(&world.canon, b))).collect();
    let no_marks = BTreeMap::new();
    let prior_in = |cont: &str| priors.get(cont).unwrap_or(&no_marks);
    if !input.texts.is_empty() {
        cand.texts.insert(me, input.texts.clone());
    }
    // Spec 15: an author may attribute statements only to themselves; the owner may attribute to anyone.
    out.problems.extend(crate::history::misattributions(c, input.author));
    // Spec 5, item 4: settling an unknowable unknown is rejected at every class. In replay it is listed, not enforced.
    let forbidden = authority::forbidden(&world.canon, c, me, input.author);
    if input.replay.is_some() {
        out.replay_diff.extend(forbidden.iter().map(|f| format!("the current rules would reject it: line {}: {}", f.0, f.1)));
    } else {
        out.problems.extend(forbidden.into_iter().map(|(line, message)| Problem { line, message }));
    }
    // Witness proposals only for unknowns this contribution declares in that continuity.
    for s in &c.sections {
        let Section::Witness { cont, values, line } = s else { continue };
        let declared: BTreeMap<&String, Marking> = cx
            .sections
            .iter()
            .filter_map(|x| if let Section::In { cont: k, stmts, .. } = x { (k == cont).then_some(stmts) } else { None })
            .flatten()
            .filter_map(|s| Marking::of_stmt(&s.stmt).map(|(_, m)| (s, m)))
            .filter_map(|(s, m)| if let Stmt::Symbol(u, ..) = &s.stmt { Some((u, m)) } else { None })
            .collect();
        for (u, _) in values {
            let message = match declared.get(u) {
                None => format!("@witness {cont} proposes a value for {u}, which this contribution does not declare in {cont}"),
                Some(m) if m.is_choice() => format!(
                    "@witness {cont} proposes a value for {u}, which is a choice: every value of a choice must be served, so no witness gives it one"
                ),
                Some(_) => continue,
            };
            out.problems.push(Problem { line: *line, message });
        }
    }
    if !out.problems.is_empty() {
        return out;
    }
    // A carried fact the merged continuity already has (from its base, say) is a notice too.
    for s in &c.sections {
        let Section::Carry { cont, stmts, .. } = s else { continue };
        let have = cand.stmts_in(cont);
        for src in stmts {
            if let Some(&k) = have.iter().find(|&&k| cand.stmts[k].owner != me && cand.stmts[k].src.text == src.text) {
                let st = &cand.stmts[k];
                out.notes.push(format!(
                    "line {}: {} is already in the view of {cont} (entry {} line {}); carrying it adds nothing",
                    src.line, src.text, st.owner, st.src.line
                ));
            }
        }
    }
    // A fact already in canon is a notice, not an error.
    for s in &cx.sections {
        let Section::In { cont, stmts, .. } = s else { continue };
        let have = world.canon.stmts_in(cont);
        for src in stmts.iter().filter(|x| matches!(x.stmt, Stmt::Fact(_))) {
            if let Some(&k) = have.iter().find(|&&k| world.canon.stmts[k].src.text == src.text) {
                let st = &world.canon.stmts[k];
                out.notes.push(format!(
                    "line {}: {} is already in canon (entry {} line {}); restating it adds nothing",
                    src.line, src.text, st.owner, st.src.line
                ));
            }
        }
    }
    // A revision retracts or supersedes earlier content, or adds rules or constraints at class C, where with the
    // owner's approval the new rules win (spec 7, 9); only a revision may quarantine others.
    let adds_rules = cx
        .sections
        .iter()
        .any(|s| matches!(s, Section::In { stmts, .. } if stmts.iter().any(|x| matches!(x.stmt, Stmt::Rule(..) | Stmt::Constraint(..)))));
    let revising = input.replay.is_none()
        && (cx.sections.iter().any(|s| matches!(s, Section::Retract { .. } | Section::Supersedes { .. }))
            || (adds_rules && out.class == Class::C));
    // Problems of the current rules rather than of consistency: in replay they are listed, not enforced (spec 2).
    let mut rule_problems: Vec<Problem> = vec![];
    let own_unks: BTreeSet<String> = cx
        .sections
        .iter()
        .filter_map(|s| if let Section::In { stmts, .. } = s { Some(stmts) } else { None })
        .flatten()
        .filter_map(|s| Marking::of_stmt(&s.stmt).filter(|m| !m.1.is_choice()).map(|m| m.0.to_string()))
        .collect();
    let mut quarantined: Vec<Affected> = input.replay.map(|v| v.quarantined.clone()).unwrap_or_default();
    for q in quarantined.iter().filter(|q| q.entry < me) {
        cand.entries[q.entry as usize - 1].status = Status::Quarantined;
    }
    // The revision loop (spec 9): repeat until every continuity has a witness without world violations. A revision
    // searches inside the loop; the witnesses it ends on are checked once more below. Anything else searches once,
    // below, and keeps the check its search ended on (spec 5: one universal check per continuity is the norm).
    let mut ended: Option<Vec<Ended>> = None;
    // Entries the revision cannot quarantine because its own statements use their declarations, and the state before
    // the last quarantine the loop chose (the entry, every status, how many were quarantined), until the views load
    // again without it: if this contribution's statements no longer load, that quarantine is undone and the entry kept.
    let mut kept: BTreeSet<u32> = BTreeSet::new();
    let mut undo: Option<(u32, Vec<Status>, usize)> = None;
    let evals: Vec<ContEval> = 'outer: loop {
        // Carried facts are the strand's, not copies (spec 17): an entry whose carried fact has left its strand's view,
        // or would no longer mean what it means there, is quarantined in the merged continuity, which may remove facts
        // that other merged continuities carry, and so on. A carried fact of this contribution that fails is rejected.
        loop {
            let broken = cand.broken_carries();
            if broken.is_empty() {
                break;
            }
            let own: Vec<Problem> = broken
                .iter()
                .filter(|(i, _)| cand.stmts[*i].owner == me || cand.stmts[*i].owner == 1)
                .map(|(i, why)| {
                    let st = &cand.stmts[*i];
                    let message =
                        if st.owner == me { why.clone() } else { format!("{why} (the genesis carried it, so it cannot be quarantined)") };
                    Problem { line: if st.owner == me { st.src.line } else { 0 }, message }
                })
                .collect();
            // A carried fact of this contribution that breaks only because the loop just quarantined the entry that
            // declares what it names (spec 17: a carried fact may mention only what the merged view declares) is the
            // same case as a statement that no longer loads: that quarantine is undone and the entry kept, so that
            // the violations themselves are reported.
            if !own.is_empty() {
                if let Some(u) = undo.take() {
                    undo_quarantine(u, &mut cand, &mut quarantined, &mut kept);
                    continue 'outer;
                }
                out.problems.extend(own);
                return out;
            }
            for (i, why) in broken {
                let (o, cont) = (cand.stmts[i].owner, cand.stmts[i].cont.clone());
                if cand.status(o) == Status::Quarantined {
                    continue;
                }
                cand.entries[o as usize - 1].status = Status::Quarantined;
                quarantined.push(Affected {
                    entry: o,
                    continuity: cont,
                    reason: format!("a fact it carried is no longer the strand's: {why}"),
                    detail: vec![],
                });
            }
        }
        let mut evals: Vec<ContEval> = vec![];
        for cont in cand.cont_names() {
            if input.replay.is_some_and(|v| !v.continuities.iter().any(|x| x.continuity == cont)) {
                out.notes.push(format!("replay: the verdict records no witness for {cont}"));
                return out;
            }
            match load_cont(&cand, &cont, me) {
                Ok(ev) => evals.push(ev),
                Err(Fail::Other(o, msg)) if revising && o != 1 => {
                    cand.entries[o as usize - 1].status = Status::Quarantined;
                    quarantined.push(Affected {
                        entry: o,
                        continuity: cont.clone(),
                        reason: format!("its statements no longer fit the vocabulary: {msg}"),
                        detail: vec![],
                    });
                    continue 'outer;
                }
                Err(Fail::Other(..) | Fail::Own(_)) if undo.is_some() => {
                    undo_quarantine(undo.take().expect("a quarantine to undo"), &mut cand, &mut quarantined, &mut kept);
                    continue 'outer;
                }
                Err(Fail::Other(_, msg) | Fail::Own(msg)) => {
                    out.problems.push(Problem { line: 0, message: format!("in {cont}: {msg}") });
                    return out;
                }
            }
        }
        if revising {
            let searched = match search_all(&cand, &evals, me, c, input.replay) {
                Ok(s) => s,
                Err(message) => {
                    out.problems.push(Problem { line: 0, message });
                    return out;
                }
            };
            // Among the owners of a source fact of some remaining world violation, quarantine the latest. Its reason
            // is a violation that does not depend on the witness when it has one (spec 5, item 3).
            let mut pick: Option<(u32, bool, Affected)> = None;
            for (ev, s) in evals.iter().zip(&searched).filter(|(_, s)| !s.found) {
                let Ok(just::Universal { model, violations: vs, .. }) = just::check_hard(&ev.view, &s.witness, &is_world) else {
                    continue;
                };
                let cert = Certifier::new(&ev.view);
                for v in vs.iter().filter(|v| is_world(v)) {
                    if let Some(&q) = culprits(&cand, &ev.built, &model, v, me).difference(&kept).last() {
                        if pick.as_ref().is_none_or(|p| q > p.0 || (q == p.0 && p.1)) {
                            let d = report::diagnose(&cand, &ev.name, &ev.built, &model, &cert, v, q);
                            let reason = format!("{}: {}", d.violation, d.message);
                            let hidden = d.withheld && d.certificate.is_none();
                            let reason = if hidden { format!("{reason} (it hangs on {})", d.hangs_on.join(", ")) } else { reason };
                            pick = Some((q, hidden, Affected { entry: q, continuity: ev.name.clone(), reason, detail: d.tree }));
                        }
                    }
                }
            }
            if let Some((q, _, a)) = pick {
                undo = Some((q, cand.entries.iter().map(|e| e.status).collect(), quarantined.len()));
                cand.entries[q as usize - 1].status = Status::Quarantined;
                quarantined.push(a);
                continue 'outer;
            }
            ended = Some(searched.into_iter().map(|s| (s.witness, s.cycle)).collect());
        }
        break evals;
    };
    // The checks under the chosen witnesses; every world violation and failed expectation of this contribution is
    // reported, in every continuity (spec 10).
    let own = format!("expect_{me}_");
    let hard = |v: &Violation| is_world(v) || v.constraint.starts_with(&own);
    let searched: Result<Vec<Searched>, String> = match ended {
        None => search_all(&cand, &evals, me, c, input.replay),
        Some(ws) => evals
            .iter()
            .zip(ws)
            .map(|(ev, (witness, cycle))| {
                let u = just::check_hard(&ev.view, &witness, &hard)
                    .map_err(|e| format!("in {}: {}", ev.name, view_message(&cand, &ev.built, &ev.view, &e, me)))?;
                let found = cycle.is_none() && !u.violations.iter().any(hard);
                Ok(Searched { witness, found, cycle, u })
            })
            .collect(),
    };
    let searched = match searched {
        Ok(s) => s,
        Err(message) => {
            out.problems.push(Problem { line: 0, message });
            return out;
        }
    };
    let certs: Vec<Certifier> = evals.iter().map(|e| Certifier::new(&e.view)).collect();
    for ((ev, s), cert) in evals.iter().zip(&searched).zip(&certs) {
        let (diags, counts) = violations_of(&cand, ev, s, cert, me, &hard);
        let world_v = diags.iter().any(|d| d.expectation.is_none());
        for mut d in diags {
            if let Some(e) = cand.expects.iter().find(|e| e.name() == d.constraint).filter(|e| !e.item.neg) {
                d.hints.extend(crate::query::why_not_lines(&cand, &ev.built, &ev.view, &e.item.atom.to_string()));
            }
            out.violations.push(d);
        }
        if let Some((reachable, of)) = counts.or(s.u.counts).filter(|_| just::has_unreachable(&ev.view)) {
            out.combinations.push(Combinations { continuity: ev.name.clone(), reachable, of });
        }
        if let Some(cyc) = &s.cycle {
            out.notes.push(format!(
                "in {}: the domains and these before facts form a negative cycle, a contradiction: {}",
                ev.name,
                cyc.join(", ")
            ));
        }
        if world_v && input.replay.is_some() {
            out.notes.push(format!("replay: the recorded witness for {} leaves world violations", ev.name));
        } else if world_v && revising {
            out.notes.push(if kept.is_empty() {
                "the revision is self-contradictory: these violations rest only on its own statements and on the genesis".into()
            } else {
                let list: Vec<String> = kept.iter().map(|k| format!("entry {k}")).collect();
                format!(
                    "the revision cannot win here: these violations rest only on its own statements, the genesis, and {}, which it cannot quarantine because its own statements use declarations from {}",
                    list.join(", "),
                    if kept.len() == 1 { "it" } else { "them" }
                )
            });
        } else if !s.found && s.cycle.is_none() && out.violations.iter().any(|d| d.unresolved) {
            out.notes.push(format!(
                "in {}: no witness found within {} kernel checks (--search-budget); a violation marked unresolved is checked: unresolved, not a proof of inconsistency",
                ev.name,
                settings::search_budget()
            ));
        }
    }
    if !out.violations.is_empty() {
        return out;
    }
    // Spec 8: no expectation may hang on unknowns its owner does not declare; at submission that rejects this
    // contribution's own, and for accepted entries it is a failure, so that no status reveals the witness.
    // The unknowns an entry declares, whatever their marking.
    let declared_by = |o: u32| -> BTreeSet<String> {
        if o == me {
            return own_unks.clone();
        }
        cand.stmts
            .iter()
            .filter(|s| s.owner == o)
            .filter_map(|s| Marking::of_stmt(&s.src.stmt).filter(|m| !m.1.is_choice()).map(|m| m.0.to_string()))
            .collect()
    };
    // The unknowns whose values are an entry's to choose: an unknown that was sealed or unknowable before this
    // contribution is not, whatever marking it declares it again with (`demonstrate` leaves out the ones sealed or
    // unknowable now).
    let declared = |o: u32, cont: &str| -> BTreeSet<String> {
        let mut d = declared_by(o);
        if o == me {
            d.retain(|u| !prior_in(cont).get(u).is_some_and(|m| m.protected()));
        }
        d
    };
    // Certificates of the positive expectations, from their justifications in each continuity's model.
    let mut exp_certs: BTreeMap<(usize, usize), Option<String>> = BTreeMap::new();
    for (k, ((ev, s), cert)) in evals.iter().zip(&searched).zip(&certs).enumerate() {
        let u = &s.u;
        for &i in &ev.built.expects {
            let e = &cand.expects[i];
            if e.item.neg || u.fails(&e.name()).is_some() {
                continue;
            }
            let model = &u.model;
            let c = just::resolve(&ev.view, &e.item.atom).and_then(|g| expectation_certificate(cert, model, &g, &e.name()));
            exp_certs.insert((k, i), c);
        }
    }
    let mut found: BTreeMap<usize, crate::demo::Found> = BTreeMap::new();
    for (k, (ev, s)) in evals.iter().zip(&searched).enumerate() {
        let certified = |i: usize| exp_certs.get(&(k, i)).is_some_and(|c| c.is_some());
        match crate::demo::demonstrate(&cand, ev, s, &certified, &|o| declared(o, &ev.name)) {
            Ok(d) => {
                for (i, f) in d {
                    let e = &cand.expects[i];
                    let crate::demo::Found::Hangs(names) = &f else {
                        found.insert(i, f);
                        continue;
                    };
                    if e.owner != me {
                        found.insert(i, f);
                        continue;
                    }
                    rule_problems.push(Problem {
                        line: e.item.line,
                        message: format!(
                            "expectation {me}.{} in {} `{}`: {}",
                            e.index,
                            ev.name,
                            e.item.text,
                            hangs_note(names, &ev.view, prior_in(&ev.name), &own_unks, "this contribution")
                        ),
                    });
                }
            }
            Err(e) => {
                out.notes.push(format!("in {}: the expectations could not be tested against other values of the unknowns: {e}", ev.name))
            }
        }
    }
    let mut derived = Derived::default();
    let mut own_proofs: Vec<ProofRec> = vec![];
    let mut stale_reasons: BTreeMap<u32, Vec<(String, String, Vec<String>)>> = BTreeMap::new();
    for (k, ((ev, sr), cert)) in evals.iter().zip(&searched).zip(&certs).enumerate() {
        let (u, witness) = (&sr.u, &sr.witness);
        let model = &u.model;
        // Stored proofs of this continuity.
        let mut proof_ok: BTreeMap<(u32, String), Result<(), String>> = BTreeMap::new();
        for pf in cand.proofs.iter().filter(|p| p.cont == ev.name && cand.status(p.owner).in_view()) {
            match loreproof_kernel::verify(&ev.view, "proof", pf.text.as_bytes()) {
                Ok(rs) => {
                    for (name, r) in rs {
                        proof_ok.insert((pf.owner, name), r.map_err(|(s, why)| format!("invalid at step {s}: {why}")));
                    }
                }
                Err(e) => {
                    for (name, _) in &pf.goals {
                        proof_ok.insert((pf.owner, name.clone()), Err(format!("{} error: {}", e.code, e.msg)));
                    }
                }
            }
        }
        for pf in cand.proofs.iter().filter(|p| p.cont == ev.name && p.owner == me) {
            for (name, goal) in &pf.goals {
                match &proof_ok[&(me, name.clone())] {
                    Ok(()) => own_proofs.push(ProofRec {
                        continuity: ev.name.clone(),
                        name: name.clone(),
                        goal: goal.clone(),
                        assurance: "proved".into(),
                    }),
                    Err(why) => out.proof_failures.push(format!("proof {name} in {}: {why}", ev.name)),
                }
            }
        }
        // Expectations.
        for &i in &ev.built.expects {
            let e = &cand.expects[i];
            let mut st = ExpState {
                entry: e.owner,
                index: e.index,
                continuity: e.cont.clone(),
                expectation: e.item.text.clone(),
                holds: true,
                ..Default::default()
            };
            if let Some(crate::demo::Found::Hangs(names)) = found.get(&i) {
                // The same report whichever value the stored witness holds.
                st.holds = false;
                st.note = hangs_note(names, &ev.view, prior_in(&ev.name), &declared_by(e.owner), &format!("entry {}", e.owner));
                stale_reasons.entry(e.owner).or_default().push((
                    ev.name.clone(),
                    format!("expectation {}.{} ({}) {}", e.owner, e.index, e.item.text, st.note),
                    vec![],
                ));
            } else if let Some(a) = u.fails(&e.name()) {
                // Under the assignment it fails under: the reported one, or a later one (kernel spec 3.5).
                st.holds = false;
                let under = if a == model.choices() { None } else { just::check_under(&ev.view, witness, &a).ok() };
                let (m, vs) = under.as_ref().map_or((model, &u.violations), |x| (&x.0, &x.1));
                let Some(v) = vs.iter().find(|v| v.constraint == e.name()) else { continue };
                let d = report::diagnose(&cand, &ev.name, &ev.built, m, cert, v, e.owner);
                st.note = d.message.clone();
                if let Some(a) = &d.choices {
                    st.note += &format!(" (under the choices {})", report::assignment_text(a));
                }
                stale_reasons.entry(e.owner).or_default().push((
                    ev.name.clone(),
                    format!("expectation {}.{} fails: {}", e.owner, e.index, e.item.text),
                    d.tree,
                ));
            } else if e.item.neg {
                st.assurance = Some("checked".into());
            } else {
                let goal = e.item.atom.to_string();
                let own = cand.proofs.iter().filter(|p| p.cont == ev.name && p.owner == e.owner).find_map(|p| {
                    p.goals
                        .iter()
                        .find(|(n, g)| *g == goal && proof_ok.get(&(e.owner, n.clone())).is_some_and(|r| r.is_ok()))
                        .map(|_| p.text.clone())
                });
                st.certificate = own.or_else(|| exp_certs.get(&(k, i)).cloned().flatten());
                st.assurance = Some(if st.certificate.is_some() { "proved" } else { "checked" }.into());
            }
            if st.holds && st.assurance.as_deref() == Some("checked") {
                if let Some(crate::demo::Found::Survived(t)) =
                    found.get(&i).filter(|f| !matches!(f, crate::demo::Found::Survived(t) if t.is_empty()))
                {
                    st.note = format!("checked against other values of {} (it differed under none tried; this is not a proof that it is independent of them)", t.join(", "));
                }
            }
            derived.expectations.push(st);
        }
        for (i, msg) in &ev.dropped {
            let e = &cand.expects[*i];
            derived.expectations.push(ExpState {
                entry: e.owner,
                index: e.index,
                continuity: e.cont.clone(),
                expectation: e.item.text.clone(),
                holds: false,
                note: format!("no longer fits the vocabulary: {msg}"),
                ..Default::default()
            });
            stale_reasons.entry(e.owner).or_default().push((
                ev.name.clone(),
                format!("expectation {}.{} no longer fits the vocabulary", e.owner, e.index),
                vec![msg.clone()],
            ));
        }
        // Stored proofs of others that no longer verify and were not re-proved through their expectation.
        for ((o, name), r) in proof_ok.iter().filter(|(k, r)| k.0 != me && r.is_err()) {
            let goal = cand
                .proofs
                .iter()
                .filter(|p| p.owner == *o)
                .flat_map(|p| p.goals.iter())
                .find(|g| &g.0 == name)
                .map(|g| g.1.clone())
                .unwrap_or_default();
            let reproved = derived.expectations.iter().any(|x| {
                x.entry == *o
                    && x.continuity == ev.name
                    && x.holds
                    && x.assurance.as_deref() == Some("proved")
                    && x.expectation == format!("{goal}.")
            });
            if !reproved {
                stale_reasons.entry(*o).or_default().push((
                    ev.name.clone(),
                    format!("stored proof {name} no longer verifies: {}", r.clone().unwrap_err()),
                    vec![],
                ));
            }
        }
        // Claim sets, inherited ones included; the declared standing is enforced where it was declared (spec 6).
        let mut hyp = claims::Hyp::default();
        let mut spaces: BTreeMap<String, Option<crate::hypo::Space>> = BTreeMap::new();
        let sets: Vec<&crate::canon::ClaimSet> = cand.claimsets_in(&ev.name).into_iter().map(|i| &cand.claimsets[i]).collect();
        if let Err(e) = claims::prescreen(&ev.view, model, witness, &sets, &mut hyp) {
            out.notes.push(format!("in {}: the claim lines were not checked together ({}); each is checked alone", ev.name, e.msg));
        }
        for i in cand.claimsets_in(&ev.name) {
            let cs = &cand.claimsets[i];
            let facts = match claims::statuses(cert, model, witness, cs, &mut hyp) {
                Ok(f) => f,
                Err(e) => {
                    out.problems.push(Problem {
                        line: 0,
                        message: format!("claim set {} in {}: {}", cs.name, ev.name, kernel_message(&cand, &ev.built, &e, me)),
                    });
                    continue;
                }
            };
            let mut holds = claims::standing_holds(cs.standing, &facts);
            // `mistaken` is also supported by the claim set as a whole being untenable with a certificate (spec 6, 16).
            let mut untenable = None;
            if cs.standing == crate::contrib::Standing::Mistaken && !holds {
                let sp = spaces.entry(ev.name.clone()).or_insert_with(|| crate::hypo::Space::new(&cand, &ev.name).ok());
                if let Some((sp, k)) = sp.as_ref().and_then(|sp| Some((sp, sp.index(&cs.name)?))) {
                    let t = sp.suppose(&[k]);
                    if t.assurance.as_deref() == Some("proved under the hypothesis") {
                        holds = true;
                        let lines: Vec<String> = t.lines.iter().map(|l| format!("line {}: {}", l.line, l.text)).collect();
                        untenable = Some(format!("untenable as a whole (proved under the hypothesis): {}", lines.join("; ")));
                    }
                }
            }
            let rep = ClaimReport {
                untenable,
                claim_set: cs.name.clone(),
                entry: cs.owner,
                continuity: ev.name.clone(),
                declared_in: cs.cont.clone(),
                standing: cs.standing,
                standing_holds: holds,
                facts,
                held: claims::held(&ev.view, &cs.name),
            };
            if cs.owner == me {
                if let Some(k) = rep.facts.iter().position(|f| f.ill_formed) {
                    let f = &rep.facts[k];
                    let line = cs.lines.get(k).map_or(0, |l| l.line);
                    out.problems.push(Problem { line, message: format!("claim set {}: {}: {}", cs.name, f.fact, f.note) });
                }
                if cs.cont == ev.name && !holds {
                    rule_problems.push(Problem {
                        line: 0,
                        message: format!(
                            "claim set {} is declared {} in {}, but its computed statuses do not support that",
                            cs.name,
                            cs.standing.word(),
                            cs.cont
                        ),
                    });
                }
            } else if cs.cont == ev.name && !holds {
                stale_reasons.entry(cs.owner).or_default().push((
                    ev.name.clone(),
                    format!("claim set {} no longer has its declared standing {}", cs.name, cs.standing.word()),
                    vec![],
                ));
            }
            derived.claims.push(rep);
        }
        // Marked entity-valued unknowns: which candidates remain feasible (spec 5, items 4 and 6). The marking that
        // counts is the stricter of the one before this contribution and the one after it, so that a contribution that
        // changes the marking cannot also narrow the unknown under the weaker one.
        let none = |_: &Violation| false;
        for u in ev.view.syms.iter() {
            let now = Marking::of(u);
            let m = match prior_in(&ev.name).get(&u.name) {
                Some(old) if !now.is_choice() && !old.is_choice() => now.max(*old),
                _ => now,
            };
            if !(m.protected() || m == Marking::Undecided) {
                continue;
            }
            let Dom::Set(cands) = &u.dom else { continue };
            let mut after = vec![];
            for &cid in cands {
                let cn = ev.view.ents[cid as usize].0.clone();
                let ok = witness.get(&u.name) == Some(&cn) || {
                    let fixed = BTreeMap::from([(u.name.clone(), cn.clone())]);
                    let s =
                        Search { view: &ev.view, start: witness, fixed: &fixed, hard: &just::world, soft: &none, budget: SEALED_BUDGET };
                    s.run().is_ok_and(|f| f.found)
                };
                if ok {
                    after.push(cn);
                }
            }
            if after.is_empty() {
                rule_problems.push(Problem {
                    line: 0,
                    message: format!("in {}: no candidate of the {} unknown {} remains feasible", ev.name, m.word(), u.name),
                });
            }
            // A continuity this contribution creates starts from its parent's candidates; an unknown that a merged
            // continuity (or one below it) has no record of yet, from a strand's, since a fact carried from there may
            // narrow it (spec 17).
            let base = bases.get(&ev.name).unwrap_or(&ev.name);
            let from_strands = || {
                let strands = cand.chain(&ev.name).into_iter().flat_map(|k| cand.cont(&k).map(|x| x.merges.clone()).unwrap_or_default());
                strands.into_iter().find_map(|e| world.derived.feasible.get(&e).and_then(|f| f.get(&u.name)))
            };
            if let Some(before) = world.derived.feasible.get(base).and_then(|f| f.get(&u.name)).or_else(from_strands) {
                // An undecided unknown is settled only when one candidate is left (spec 5, item 4).
                let counts = m.protected() || (after.len() == 1 && before.len() > 1);
                if before.iter().any(|b| !after.contains(b)) && counts {
                    let nw = Narrowing {
                        continuity: ev.name.clone(),
                        unknown: u.name.clone(),
                        before: before.clone(),
                        after: after.clone(),
                        marking: if m == Marking::Sealed { String::new() } else { m.word().into() },
                    };
                    if let Some(message) = nw.forbidden().filter(|_| !after.is_empty()) {
                        rule_problems.push(Problem { line: 0, message });
                    }
                    out.narrowing.push(nw);
                }
            }
            // Recorded only while the marking now calls for it: one that a relaxation leaves unmarked is judged here
            // under its old marking, and not tracked from now on (so a rebuild from the log records the same).
            if now.protected() || now == Marking::Undecided {
                derived.feasible.entry(ev.name.clone()).or_default().insert(u.name.clone(), after);
            }
        }
    }
    // Telling rules (spec 14): the mechanical layer. This contribution's artifacts must not contain a forbidden phrase of
    // any rule in force; other entries whose artifacts do, or whose artifact a reviewer attested broken, are stale.
    let rules = cand.tellings_in_force();
    let own_hits = crate::telling::hits(&rules, cand.texts.get(&me).map(Vec::as_slice).unwrap_or_default());
    for (path, line, rule, phrase, text) in own_hits.clone() {
        rule_problems.push(Problem {
            line: 0,
            message: format!("artifact {path} line {line} contains \"{phrase}\", which telling rule {rule} forbids: \"{text}\""),
        });
    }
    if !input.texts.is_empty() {
        out.telling = rules
            .iter()
            .filter(|t| !t.forbid.is_empty() && !own_hits.iter().any(|h| h.2 == t.name))
            .map(|t| TellingRec {
                rule: t.name.clone(),
                assurance: "checked".into(),
                result: "its artifacts do not contain the rule's forbidden phrases (this says only that the text does not contain them)"
                    .into(),
            })
            .collect();
    }
    for (o, reason) in crate::telling::stale_reasons(&cand, me) {
        stale_reasons.entry(o).or_default().push(("telling".into(), reason, vec![]));
    }
    if input.replay.is_some() {
        out.replay_diff.extend(rule_problems.iter().map(|p| format!("the current rules would reject it: {}", p.message)));
    } else {
        out.problems.extend(rule_problems);
    }
    if !out.proof_failures.is_empty() || !out.problems.is_empty() {
        out.claims = derived.claims.into_iter().filter(|r| r.entry == me).collect();
        // A rejection still shows what narrowing would need (an unknowable unknown's: no class allows it).
        out.class_reasons.extend(out.narrowing.iter().map(Narrowing::reason));
        out.class = authority::class_of(&out.class_reasons);
        return out;
    }
    // Statuses of everything else (spec 8).
    let (mut stale, mut restored) = (vec![], vec![]);
    for o in 1..me {
        let st = cand.status(o);
        if !st.in_view() {
            continue;
        }
        let rs = stale_reasons.remove(&o).unwrap_or_default();
        let new = if rs.is_empty() { Status::Active } else { Status::Stale };
        if st == Status::Active && new == Status::Stale {
            stale.extend(rs.iter().map(|(cont, reason, detail)| Affected {
                entry: o,
                continuity: cont.clone(),
                reason: reason.clone(),
                detail: detail.clone(),
            }));
        }
        if st == Status::Stale && new == Status::Active {
            restored.push(o);
        }
        if !rs.is_empty() {
            derived.reasons.push(EntryReasons { entry: o, reasons: rs.iter().map(|r| format!("{}: {}", r.0, r.1)).collect() });
        }
        cand.entries[o as usize - 1].status = new;
    }
    // Final class: supersession of one's own entries is class A when nothing else depended on them.
    let own_free = quarantined.is_empty() && stale.is_empty();
    let mut reasons = authority::classify(&world.canon, c, me, input.author, own_free);
    reasons.extend(out.narrowing.iter().map(Narrowing::reason));
    let class = authority::class_of(&reasons);
    let approvals: Vec<String> = input.approvals.iter().map(|a| a.by.clone()).collect();
    let mut ok = authority::approved(class, input.author, &approvals);
    // A revision that quarantines others takes effect only through an explicit approval, even when its author has
    // the authority (spec 7: "with the owner's approval").
    if ok && input.replay.is_none() && !quarantined.is_empty() && input.approvals.is_empty() {
        ok = false;
        out.notes.push(format!(
            "it would quarantine {} entr{}: it takes effect only when approved with loreproof review{}",
            quarantined.len(),
            if quarantined.len() == 1 { "y" } else { "ies" },
            if input.author == "owner" {
                " (the owner's own submission is its own approval at every class, except a revision that would quarantine other entries: that is parked, so that what it removes is seen before it is confirmed)"
            } else {
                ""
            }
        ));
    } else if ok && input.replay.is_none() && class > Class::A && input.author == "owner" && input.approvals.is_empty() {
        out.notes.push(format!(
            "class {}: the owner's own submission is its own approval, so it is applied at once (it quarantines nothing)",
            class.word()
        ));
    }
    if let Some(rec) = input.replay {
        if rec.class != class {
            let above: Vec<String> = reasons
                .iter()
                .filter(|r| r.class == class && !rec.class_reasons.contains(r))
                .map(|r| format!("{} [{}]", r.statement, r.reason))
                .collect();
            out.replay_diff.push(format!(
                "the current rules class it {} (recorded {}): {}",
                class.word(),
                rec.class.word(),
                above.join("; ")
            ));
        }
        if !ok {
            out.replay_diff.push(format!("the current rules would leave it pending: class {} {}", class.word(), class.needs()));
            ok = true;
        }
    }
    for (ev, s) in evals.iter().zip(&searched) {
        cand.witness.insert(ev.name.clone(), s.witness.clone());
    }
    let retired: Vec<String> = cand.conts.iter().filter(|x| x.retired.is_some()).map(|x| x.name.clone()).collect();
    cand.witness.retain(|k, _| !retired.contains(k));
    // Every open proposal, against the canon as it now stands (spec 13).
    for &entry in cand.open_proposals().keys() {
        derived.proposals.push(proposal_status(&cand, &derived.feasible, entry).0);
    }
    out.proposals = derived.proposals.iter().filter(|p| p.entry == me).cloned().collect();
    let own_exp: Vec<ExpState> = derived.expectations.iter().filter(|e| e.entry == me).cloned().collect();
    let verdict = Verdict {
        entry: me,
        title: c.title.clone(),
        author: input.author.to_string(),
        base: c.base,
        summary: c.summary.clone(),
        content_sha256: String::new(),
        previous_chain_sha256: String::new(),
        chain_sha256: String::new(),
        kernel: kernel_version(),
        gate: GATE.to_string(),
        submitted: input.date.to_string(),
        rules_sha256: crate::store::sha256_hex(cand.rules_text().as_bytes()),
        approvals: input.approvals.to_vec(),
        class,
        class_reasons: reasons.clone(),
        continuities: evals
            .iter()
            .zip(&searched)
            .map(|(e, s)| ContRec {
                continuity: e.name.clone(),
                parent: cand.cont(&e.name).and_then(|x| x.parent.clone()),
                witness: s.witness.clone(),
                reachable: out.combinations.iter().find(|x| x.continuity == e.name).map(|x| just::reachable_text(x.reachable, x.of)),
            })
            .collect(),
        expectations: own_exp.clone(),
        claims: derived.claims.iter().filter(|r| r.entry == me).cloned().collect(),
        proofs: own_proofs,
        artifacts: input.artifacts.clone(),
        narrowing: out.narrowing.clone(),
        quarantined: quarantined.clone(),
        stale: stale.clone(),
        restored: restored.clone(),
        telling: out.telling.clone(),
    };
    out.decision = if ok { Decision::Accepted } else { Decision::Pending };
    out.class = class;
    out.class_reasons = reasons;
    out.claims = verdict.claims.clone();
    out.expectations = own_exp;
    out.quarantined = quarantined;
    out.stale = stale;
    out.restored = restored;
    out.verdict = Some(verdict);
    out.world = Some(World { canon: cand, derived });
    out
}

/// Loads a continuity's view (no expectations unless asked) with its stored witness, for queries.
pub fn open_view(world: &World, cont: &str, expectations: bool) -> Result<(Built, View, BTreeMap<String, String>), String> {
    if world.canon.cont(cont).is_none() {
        return Err(format!("continuity {cont} does not exist"));
    }
    let mut built = world.canon.build(cont, expectations, &BTreeSet::new());
    let view = built.view().map_err(|e| kernel_message(&world.canon, &built, &e, 0))?;
    Ok((built, view, world.canon.witness.get(cont).cloned().unwrap_or_default()))
}

/// A kernel check of a view opened for queries, its error in contribution terms.
pub fn check_view<'v>(
    world: &World,
    built: &Built,
    view: &'v View,
    w: &BTreeMap<String, String>,
) -> Result<(Model<'v>, Vec<Violation>), String> {
    just::check(view, w).map_err(|e| kernel_message(&world.canon, built, &e, 0))
}

/// A certificate of an expectation's atom (unknowns and choices kept), from its row in the model, else by the fallback
/// search.
fn expectation_certificate(cert: &Certifier, model: &Model, goal: &RAtom, name: &str) -> Option<String> {
    let view = cert.view;
    let args: Vec<String> = goal
        .args
        .iter()
        .zip(&view.preds[goal.pred].cols)
        .map(|(t, ty)| match t {
            // The value the model is under: the witness's for an unknown, the assignment's for a choice.
            T::Sym(u, n) => model.vals.get(*u).and_then(|&v| v.checked_add(*n)).map(|v| view.val(*ty, v)).unwrap_or_default(),
            other => view.term(*ty, *other),
        })
        .collect();
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    match model.lookup(&view.preds[goal.pred].name, &refs) {
        Some((p, row)) => cert.for_row(model, p, row, goal, false, name),
        None => cert.search(goal, false, name),
    }
}

/// Re-establishes an entry that this gate version recorded, for `replay` (spec 2), at the cost of its kernel checks:
/// its structure, every continuity's kernel check under the recorded witness (no world violation, no failure of its
/// own expectations), its proofs, and the parts of its verdict that do not need the derived statuses (class, rules
/// hash, witnesses, proofs). Statuses follow the verdict's recorded quarantines, stale and restored entries; the derived
/// results are recomputed once, at the end of the replay, by `derive`. Returns the world and the recomputed verdict,
/// which the caller seals and compares with the recorded one.
pub fn recheck(world: World, c: &Contribution, rec: &Verdict) -> Result<(World, Verdict), String> {
    let World { canon: before, derived } = world;
    let mut cand = before.clone();
    let me = cand.head() + 1;
    cand.apply(me, &rec.author, c).map_err(|p| p.iter().map(|x| x.message.clone()).collect::<Vec<_>>().join("; "))?;
    cand.entries[me as usize - 1].date = if c.date.is_empty() { rec.submitted.clone() } else { c.date.clone() };
    for q in rec.quarantined.iter().filter(|q| q.entry < me) {
        cand.entries[q.entry as usize - 1].status = Status::Quarantined;
    }
    let own = format!("expect_{me}_");
    let mut proofs = vec![];
    let mut reach: BTreeMap<String, String> = BTreeMap::new();
    for cont in cand.cont_names() {
        let w = rec
            .continuities
            .iter()
            .find(|x| x.continuity == cont)
            .map(|x| &x.witness)
            .ok_or(format!("the verdict records no witness for {cont}"))?;
        let (built, view, _) = load(&cand, &cont, me).map_err(|f| match f {
            Fail::Own(m) | Fail::Other(_, m) => format!("in {cont}: {m}"),
        })?;
        let hard = |v: &Violation| is_world(v) || v.constraint.starts_with(&own);
        let u = just::check_hard(&view, w, &hard).map_err(|e| format!("in {cont}: {}", view_message(&cand, &built, &view, &e, me)))?;
        if let Some(v) = u.violations.iter().find(|v| hard(v)) {
            return Err(format!("the recorded witness for {cont} leaves world violations ({})", v.atom));
        }
        if let Some((r, of)) = u.counts.filter(|_| just::has_unreachable(&view)) {
            reach.insert(cont.clone(), just::reachable_text(r, of));
        }
        for pf in cand.proofs.iter().filter(|p| p.cont == cont && p.owner == me) {
            let rs = loreproof_kernel::verify(&view, "proof", pf.text.as_bytes())
                .map_err(|e| format!("proof in {cont}: {} error: {}", e.code, e.msg))?;
            for (name, r) in rs {
                r.map_err(|(s, why)| format!("proof {name} in {cont}: invalid at step {s}: {why}"))?;
                let goal = pf.goals.iter().find(|g| g.0 == name).map(|g| g.1.clone()).unwrap_or_default();
                proofs.push(ProofRec { continuity: cont.clone(), name, goal, assurance: "proved".into() });
            }
        }
        cand.witness.insert(cont.clone(), w.clone());
    }
    let retired: Vec<String> = cand.conts.iter().filter(|x| x.retired.is_some()).map(|x| x.name.clone()).collect();
    cand.witness.retain(|k, _| !retired.contains(k));
    for a in &rec.stale {
        cand.entries[a.entry as usize - 1].status = Status::Stale;
    }
    for &r in &rec.restored {
        cand.entries[r as usize - 1].status = Status::Active;
    }
    let mut reasons = authority::classify(&before, c, me, &rec.author, rec.quarantined.is_empty() && rec.stale.is_empty());
    reasons.extend(rec.narrowing.iter().map(Narrowing::reason));
    let mut v = rec.clone();
    v.kernel = kernel_version();
    v.gate = GATE.to_string();
    v.rules_sha256 = crate::store::sha256_hex(cand.rules_text().as_bytes());
    v.class = authority::class_of(&reasons);
    v.class_reasons = reasons;
    v.continuities = cand
        .cont_names()
        .into_iter()
        .map(|n| ContRec {
            parent: cand.cont(&n).and_then(|x| x.parent.clone()),
            witness: cand.witness.get(&n).cloned().unwrap_or_default(),
            reachable: reach.get(&n).cloned(),
            continuity: n,
        })
        .collect();
    v.proofs = proofs;
    Ok((World { canon: cand, derived }, v))
}

/// Recomputes every status and derived result of a world from its canon and stored witnesses, checking each continuity
/// under its witness: what the pipeline computes after accepting an entry, without adding one.
pub fn derive(world: &World) -> Result<World, String> {
    let head = world.canon.head();
    let empty = Contribution {
        title: String::new(),
        author: "owner".into(),
        base: head,
        summary: String::new(),
        date: String::new(),
        sections: vec![],
        messages: BTreeMap::new(),
    };
    let rec = Verdict {
        entry: head + 1,
        title: String::new(),
        author: "owner".into(),
        base: head,
        summary: String::new(),
        content_sha256: String::new(),
        previous_chain_sha256: String::new(),
        chain_sha256: String::new(),
        kernel: kernel_version(),
        gate: GATE.into(),
        submitted: String::new(),
        rules_sha256: String::new(),
        approvals: vec![],
        class: Class::A,
        class_reasons: vec![],
        continuities: world
            .canon
            .conts
            .iter()
            .filter(|c| c.retired.is_none())
            .map(|c| ContRec {
                continuity: c.name.clone(),
                parent: c.parent.clone(),
                witness: world.canon.witness.get(&c.name).cloned().unwrap_or_default(),
                reachable: None,
            })
            .collect(),
        expectations: vec![],
        claims: vec![],
        proofs: vec![],
        artifacts: vec![],
        narrowing: vec![],
        quarantined: vec![],
        stale: vec![],
        restored: vec![],
        telling: vec![],
    };
    let input = Input { contrib: &empty, author: "owner", approvals: &[], artifacts: vec![], replay: Some(&rec), date: "", texts: vec![] };
    let out = run(world, input);
    if out.decision != Decision::Accepted {
        let mut why: Vec<String> = out.problems.iter().map(|p| p.message.clone()).collect();
        why.extend(out.violations.iter().map(|v| format!("{} in {}", v.violation, v.continuity)));
        why.extend(out.notes.clone());
        return Err(format!("the state does not re-establish: {}", why.join("; ")));
    }
    let mut w = out.world.ok_or("no world")?;
    w.canon.entries.pop();
    Ok(w)
}

/// Whether adopting entry `entry`'s open proposal into `canon` now would be accepted (spec 13): its statements are added
/// and its proposed retractions made, as a new entry, and every continuity whose view that changes is searched for a
/// witness, as for a submission. The others are as `canon` has them, consistent under their stored witnesses, so they
/// are not checked again. Returns the status and the diagnostics of the violations it would cause. Proposal content
/// enters only this throwaway copy of the canon.
/// The feasible candidates of each marked entity-valued unknown, by continuity (spec 5, item 6).
pub type Feasible = BTreeMap<String, BTreeMap<String, Vec<String>>>;

/// What adopting a proposal would be rejected for in one continuity besides its violations (spec 5, items 4 and 6):
/// narrowing an unknowable unknown, or leaving a marked unknown no feasible candidate. Candidates are tried as the
/// pipeline tries them, from the witness found.
fn narrowing_forbidden(cand: &Canon, feasible: &Feasible, ev: &ContEval, witness: &BTreeMap<String, String>) -> Vec<String> {
    let none = |_: &Violation| false;
    let mut out = vec![];
    let base = cand.chain(&ev.name).into_iter().find(|k| feasible.contains_key(k));
    for u in ev.view.syms.iter() {
        let m = Marking::of(u);
        if !(m.protected() || m == Marking::Undecided) {
            continue;
        }
        let Dom::Set(cands) = &u.dom else { continue };
        let after: Vec<String> = cands
            .iter()
            .map(|&cid| ev.view.ents[cid as usize].0.clone())
            .filter(|cn| {
                witness.get(&u.name) == Some(cn) || {
                    let fixed = BTreeMap::from([(u.name.clone(), cn.clone())]);
                    let s =
                        Search { view: &ev.view, start: witness, fixed: &fixed, hard: &just::world, soft: &none, budget: SEALED_BUDGET };
                    s.run().is_ok_and(|f| f.found)
                }
            })
            .collect();
        if after.is_empty() {
            out.push(format!("in {}: no candidate of the {} unknown {} would remain feasible", ev.name, m.word(), u.name));
            continue;
        }
        let before = base.as_ref().and_then(|b| feasible.get(b)).and_then(|f| f.get(&u.name));
        if m == Marking::Unknowable {
            if let Some(before) = before.filter(|b| b.iter().any(|x| !after.contains(x))) {
                let gone: Vec<&str> = before.iter().filter(|b| !after.contains(b)).map(String::as_str).collect();
                out.push(format!(
                    "in {}: adopting it would rule out {} as {}, which is unknowable: narrowing it is rejected at every class",
                    ev.name,
                    gone.join(", "),
                    u.name
                ));
            }
        }
    }
    out
}

pub fn proposal_status(canon: &Canon, feasible: &Feasible, entry: u32) -> (ProposalState, Vec<VDiag>) {
    let mut cand = canon.clone();
    let n = cand.head() + 1;
    let author = canon.entry(entry).author.clone();
    let c = Contribution {
        title: String::new(),
        author: author.clone(),
        base: n - 1,
        summary: String::new(),
        date: String::new(),
        sections: vec![Section::Adopts { entry, line: 0 }],
        messages: BTreeMap::new(),
    };
    let conflict = |v: Vec<String>, d: Vec<VDiag>| (ProposalState { entry, status: "conflicts".into(), conflicts: v }, d);
    // Adopting it would settle an unknowable unknown, which no class allows (spec 5, item 4).
    let forbidden = authority::forbidden(canon, &c, n, &author);
    if !forbidden.is_empty() {
        return conflict(forbidden.into_iter().map(|(_, m)| m).collect(), vec![]);
    }
    if let Err(p) = cand.apply(n, &author, &c) {
        return conflict(p.into_iter().map(|x| x.message).collect(), vec![]);
    }
    let touched: BTreeSet<String> =
        canon.proposals.iter().filter(|p| p.owner == entry && p.adopted.is_none()).flat_map(|p| cand.descendants(&p.cont)).collect();
    let (mut lines, mut diags) = (vec![], vec![]);
    // A proposed removal that takes a carried fact out of its strand would quarantine the entry that carried it (spec 17).
    for (i, _) in cand.broken_carries() {
        let st = &cand.stmts[i];
        let e = st.carried.clone().unwrap_or_default();
        lines.push(format!(
            "in {}: adopting it would quarantine entry {}, which carried {} from {e}: it would no longer be the strand's",
            st.cont, st.owner, st.src.text
        ));
    }
    let mut evals: Vec<ContEval> = vec![];
    for cont in cand.cont_names() {
        match load_cont(&cand, &cont, n) {
            Err(Fail::Own(m) | Fail::Other(_, m)) => lines.push(format!("in {cont}: {m}")),
            // A continuity the adoption does not change is not checked again; its parent's witness is still a start.
            Ok(ev) => evals.push(ev),
        }
    }
    if lines.is_empty() {
        for ev in evals.iter().filter(|e| touched.contains(&e.name)) {
            let parent = cand.cont(&ev.name).and_then(|x| x.parent.clone());
            let start =
                cand.witness.get(&ev.name).cloned().or_else(|| parent.and_then(|p| cand.witness.get(&p).cloned())).unwrap_or_default();
            match search_cont(&cand, ev, n, &start, None) {
                Err(m) => lines.push(format!("in {}: {m}", ev.name)),
                Ok(s) if s.found => lines.extend(narrowing_forbidden(&cand, feasible, ev, &s.witness)),
                Ok(s) => {
                    let cert = Certifier::new(&ev.view);
                    for d in violations_of(&cand, ev, &s, &cert, n, &is_world).0 {
                        lines.push(format!(
                            "in {}: {} ({}, {}): {}{}",
                            d.continuity,
                            d.violation,
                            d.kind,
                            d.assurance,
                            d.message,
                            d.under_text()
                        ));
                        diags.push(d);
                    }
                    if let Some(cyc) = &s.cycle {
                        lines.push(format!("in {}: the domains and these before facts form a negative cycle: {}", ev.name, cyc.join(", ")));
                    }
                }
            }
        }
    }
    if lines.is_empty() {
        (ProposalState { entry, status: "adoptable".into(), conflicts: vec![] }, vec![])
    } else {
        conflict(lines, diags)
    }
}
