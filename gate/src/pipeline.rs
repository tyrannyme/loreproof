//! The verification pipeline (system spec 4 to 10), in five stages (`run`): apply a contribution to a copy of the
//! canon and class what it changes; run the revision loop; kernel-check every continuity under the witness that will be
//! stored; derive every status (`statuses`); decide. Every accept decision rests on kernel checks and kernel-verified
//! proofs; in replay the recorded witnesses are checked instead of searched for, and the same stages run otherwise.
use crate::authority::{self, Class, Reason};
use crate::canon::{Built, Canon, Effect, Origin, Problem, Status};
use crate::claims::ClaimReport;
use crate::contrib::{Contribution, Section};
use crate::just::{self, is_world, justify, settings};
use crate::open::Marking;
use crate::prover::Certifier;
use crate::report::{self, VDiag};
use crate::search::Search;
use crate::text::Text;
use loreproof_kernel::syntax::Stmt;
use loreproof_kernel::{Error, Model, View, Violation};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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
    /// The candidates of each marked entity-valued unknown that are feasible or not decided, by continuity (spec 5.4).
    pub feasible: BTreeMap<String, BTreeMap<String, Vec<String>>>,
    /// Those of `feasible` whose feasibility the search did not decide.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub undecided: BTreeMap<String, BTreeMap<String, Vec<String>>>,
    pub expectations: Vec<ExpState>,
    pub claims: Vec<ClaimReport>,
    /// Why each stale entry is stale.
    pub reasons: Vec<EntryReasons>,
    /// Every open proposal's computed status (spec 9).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub proposals: Vec<ProposalState>,
}

/// Whether adopting a proposal now would be accepted (spec 9): `adoptable`, or `conflicts` with what it would cause.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProposalState {
    pub entry: u32,
    pub status: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflicts: Vec<String>,
}

/// The mechanical telling check of a contribution's artifacts (spec 11.1): `checked`, and it says only that the text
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
    /// The class of the effect that was shown when it was given (spec 7.6).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub class: Option<Class>,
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
    /// In a view with an `unreachable` statement: the reachable choice combinations out of all, "N of M" (spec 5.5).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reachable: Option<String>,
}

/// How many choice combinations of a continuity are reachable, out of how many (spec 5.5): stated by every
/// verdict on a world with an `unreachable` statement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Combinations {
    pub continuity: String,
    /// How many are reachable under the stored witness: recorded in the verdict for replay, and shown only when no
    /// witness could make it another number (spec 13.1).
    #[serde(skip)]
    pub count: u64,
    pub of: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reachable: Option<u64>,
    /// The unknowns which combinations are reachable may depend on (an `unreachable` statement depends on them): then
    /// the number is not shown.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub hangs_on: Vec<String>,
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
    /// The candidates feasible, or not decided, before and after (spec 5.4: one not decided counts as feasible).
    pub before: Vec<String>,
    pub after: Vec<String>,
    /// Those of `after` whose feasibility the search did not decide.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub not_decided: Vec<String>,
    /// Those of `not_decided` that were shown feasible before: the contribution may have ruled them out, which the class
    /// rules count as narrowing.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsure: Vec<String>,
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
    /// The class it needs (spec 5.4; spec 7.2). Narrowing a sealed unknown to two or more feasible candidates
    /// needs a steward, and to a single one settles it, which needs the owner; narrowing an undecided unknown is
    /// recorded only when it leaves one candidate, which settles it (a steward). Narrowing an unknowable unknown is
    /// rejected at every class (`Narrowing::forbidden`); its reason is class C, like any settling of one.
    /// The candidates it rules out.
    pub fn gone(&self) -> Vec<&str> {
        self.before.iter().filter(|b| !self.after.contains(b)).map(String::as_str).collect()
    }
    pub fn reason(&self) -> Reason {
        let mut gone = format!("eliminates the candidate(s) {}", self.gone().join(", "));
        if self.gone().is_empty() {
            // Only candidates whose feasibility is no longer decided: counted as narrowing for the class (the stricter
            // class), never as settling and never as a rejection.
            let u = &self.unknown;
            let why = format!(
                "may rule out {}: the search did not decide whether {} still feasible, so this is classed as narrowing",
                self.unsure.join(", "),
                if self.unsure.len() == 1 { "it is" } else { "they are" }
            );
            let class = if self.marking() == "unknowable" { Class::C } else { Class::B };
            return Reason { class, line: 0, statement: format!("may narrow {} {u} in {}", self.marking(), self.continuity), reason: why };
        }
        if !self.unsure.is_empty() {
            gone += &format!(" (and may rule out {}, not decided)", self.unsure.join(", "));
        }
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
    /// The rejection of narrowing an unknowable unknown (spec 5.4), which names the way out; `None` otherwise.
    pub fn forbidden(&self) -> Option<String> {
        (self.marking() == "unknowable" && !self.gone().is_empty()).then(|| {
            let gone = self.gone();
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofRec {
    pub continuity: String,
    pub name: String,
    pub goal: String,
    pub assurance: String,
}

/// `verdict.json` (system spec 2).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Verdict {
    /// The log format (spec 2): 2 when the chain covers the decision record; 1 (absent) for a world written before.
    #[serde(default = "format_one")]
    pub format: u32,
    pub entry: u32,
    pub title: String,
    pub author: String,
    pub base: u32,
    pub summary: String,
    pub content_sha256: String,
    pub previous_chain_sha256: String,
    pub chain_sha256: String,
    /// The SHA-256 of the decision record in canonical form (spec 2; `store::decision`); empty in format 1.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub decision_sha256: String,
    pub kernel: String,
    /// The gate version that produced the verdict; empty for verdicts written before versions were recorded.
    #[serde(default)]
    pub gate: String,
    /// The date it was accepted (`YYYY-MM-DD`, UTC); empty for verdicts written before dates were recorded.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub submitted: String,
    /// The kernel checks per witness search it was verified with (`--search-budget`): an input of its revision loop and
    /// of the statuses of proposals, so replay uses it again; 0 in format 1.
    #[serde(default)]
    pub search_budget: u64,
    /// The work budget of each of its kernel checks (`--max-work`). It decides only whether the checks finish, never what
    /// they find (a check that runs out decides nothing), so replay gives each check at least this much; 0 for an entry
    /// written before it was recorded.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub max_work: u64,
    /// The attestation chain when it was accepted (spec 2): how many records, and the hash of the last.
    #[serde(default)]
    pub attestations: usize,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub attestations_sha256: String,
    /// The pending record it was approved from, if any: how a crash between the log and that record is reconciled.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub pending: String,
    /// For an entry upgraded from format 1, what the upgrade did (spec 2).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub upgraded: String,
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

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Decision {
    Accepted,
    Pending,
    #[default]
    Rejected,
}

/// The result of verifying a contribution.
#[derive(Debug, Default, Serialize)]
pub struct Outcome {
    pub decision: Decision,
    pub entry: u32,
    pub head: u32,
    pub class: Class,
    pub class_reasons: Vec<Reason>,
    pub problems: Vec<Problem>,
    pub violations: Vec<VDiag>,
    /// The violations that were counted and not diagnosed (spec 13.5).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub undiagnosed: Vec<Undiagnosed>,
    pub proof_failures: Vec<String>,
    pub claims: Vec<ClaimReport>,
    pub notes: Vec<String>,
    pub narrowing: Vec<Narrowing>,
    pub quarantined: Vec<Affected>,
    /// What would leave a view with the entries it quarantines (spec 10.1).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub leaving: Vec<authority::Leaving>,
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
    /// A check ran out of its work budget, so nothing was decided (spec 5.6).
    #[serde(skip)]
    pub exhausted: bool,
    #[serde(skip)]
    pub verdict: Option<Verdict>,
    #[serde(skip)]
    pub world: Option<World>,
}

fn format_one() -> u32 {
    1
}

fn is_zero(n: &u64) -> bool {
    *n == 0
}

/// The log format this gate writes (spec 2).
pub const FORMAT: u32 = 2;

/// The version of the system specification this gate implements.
pub const SPEC: &str = "2.1";

/// A recorded verdict being replayed: its witnesses are checked instead of searched for. `legacy` replays an entry of a
/// world written before the chain covered decision records (format 1), under the earlier rules: its recorded quarantines
/// are applied, and no revision loop runs (spec 2).
pub struct Replay<'a> {
    pub verdict: &'a Verdict,
    pub legacy: bool,
    /// Leaves out the derived results that no verdict reads (`statuses::derive`), for replay to compute once at its end.
    pub defer: bool,
}

/// What is being verified.
pub struct Input<'a> {
    pub contrib: &'a Contribution,
    pub author: &'a str,
    pub approvals: &'a [Approval],
    pub artifacts: Vec<ArtifactRec>,
    /// In replay, the recorded verdict.
    pub replay: Option<Replay<'a>>,
    /// The date of acceptance (`YYYY-MM-DD`), the default date of its statements (spec 12).
    pub date: &'a str,
    /// The texts of its artifacts (path, text), for the telling rules (spec 11.1).
    pub texts: Vec<crate::store::ArtifactText>,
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

/// A continuity's witness, and what the kernel's universal check under it said (spec 5.6). The model is not kept: one is
/// held at a time, not one for every continuity.
pub struct Searched {
    pub witness: BTreeMap<String, String>,
    /// Whether the witness leaves no hard violation (no world violation, no failed expectation of this contribution).
    pub found: bool,
    /// Whether the search showed that no witness exists (`search::Found::definite`).
    pub definite: bool,
    pub cycle: Option<Vec<String>>,
    /// The check under `witness`, in which this contribution's expectations count.
    pub u: just::Summary,
}

pub(crate) enum Fail {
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
/// (the kernel's `unreachable`), with how many combinations there are (spec 5.5).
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
            // Every undeclared name of the contribution is reported at once, not only the first the kernel found.
            _ if e.code == "name" => {
                let all = canon.build(cont, true, &skip);
                let mine: Vec<String> = all
                    .undeclared()
                    .into_iter()
                    .filter(|(at, _)| !matches!(all.locate(&at.file, at.line), Some(Origin::Expect(i)) if canon.expects[i].owner != me))
                    .map(|(at, what)| format!("{what} at {}", report::place(canon, &all, &at.file, at.line, me)))
                    .collect();
                return Err(Fail::Own(match mine.as_slice() {
                    [] => msg,
                    [one] => format!("name error: {one}"),
                    _ => format!("name errors: {}", mine.join("; ")),
                }));
            }
            // An entity in a column of another sort: which sort the column takes, which the kernel's message leaves out.
            _ if e.code == "type" => {
                let all = canon.build(cont, true, &skip);
                let why = all.wrong_sort(&e.file, e.line).map(|w| format!("{msg}: {w}"));
                return Err(Fail::Own(why.unwrap_or(msg)));
            }
            _ => return Err(Fail::Own(msg)),
        }
    }
}

/// Loads one continuity's view with the expectations in force.
pub(crate) fn load_cont(canon: &Canon, cont: &str, me: u32) -> Result<ContEval, Fail> {
    let (built, view, dropped) = load(canon, cont, me)?;
    Ok(ContEval { name: cont.to_string(), built, view, dropped })
}

/// Searches for a witness of a loaded continuity from `start` (or checks the recorded one), keeping the kernel's check
/// of the witness it ends on.
pub(crate) fn search_cont(
    canon: &Canon,
    ev: &ContEval,
    me: u32,
    start: &BTreeMap<String, String>,
    recorded: Option<&BTreeMap<String, String>>,
) -> Result<Searched, String> {
    let hard = hard_of(me);
    let soft = |v: &Violation| !hard(v);
    let kerr = |e: Error| view_message(canon, &ev.built, &ev.view, &e, me);
    let (witness, cycle, u, definite) = match recorded {
        Some(w) => (w.clone(), None, just::check_hard(&ev.view, w, &hard).map_err(kerr)?, false),
        None => {
            let f = Search { view: &ev.view, start, fixed: &BTreeMap::new(), hard: &hard, soft: &soft, budget: settings::search_budget() }
                .run()
                .map_err(kerr)?;
            let u = match f.universal {
                Some(u) => u,
                None => just::check_hard(&ev.view, &f.witness, &hard).map_err(kerr)?,
            };
            (f.witness, f.cycle, u, f.definite)
        }
    };
    let found = cycle.is_none() && !u.violations.iter().any(&hard);
    Ok(Searched { witness, found, definite, cycle, u: u.summary() })
}

/// Searches every loaded continuity in order, parents first: each starts from its stored witness, else its parent's,
/// with the values the contribution proposes. An error names the continuity.
fn search_all(canon: &Canon, evals: &[ContEval], me: u32, c: &Contribution) -> Result<Vec<Searched>, String> {
    let mut out: Vec<Searched> = vec![];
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
        // A merged continuity's unknowns that it has no value for yet start from the values its strands have (spec 4.4).
        for e in canon.cont(&ev.name).map(|x| x.merges.clone()).unwrap_or_default() {
            let w = evals.iter().position(|x| x.name == e).and_then(|k| out.get(k)).map(|s| &s.witness).or(canon.witness.get(&e));
            for (u, v) in w.into_iter().flatten() {
                start.entry(u.clone()).or_insert_with(|| v.clone());
            }
        }
        let mut s = search_cont(canon, ev, me, &start, None).map_err(|m| format!("in {}: {m}", ev.name))?;
        // When nothing is found from the stored witness, the search is made again from nothing (spec 5.6 adds a start;
        // the kernel's check of what is found is what counts). Then what a rejection reports does not depend on the
        // stored witness, and a proposal found adoptable from nothing (`statuses::proposal_status`) is accepted. A
        // negative cycle is the view's whatever the start, but the values checked beside it are then not the stored ones.
        if !s.found {
            let mut fresh = crate::search::canonical(&ev.view, false).unwrap_or_default();
            fresh.extend(c.witness_for(&ev.name));
            s = search_cont(canon, ev, me, &fresh, None).map_err(|m| format!("in {}: {m}", ev.name))?;
        }
        out.push(s);
    }
    Ok(out)
}

/// Violations diagnosed in full in one continuity; those after them are counted (spec 13.5).
pub const DIAGNOSED: usize = 100;

/// Violations of one constraint in one continuity that were counted and not diagnosed (spec 13.5).
#[derive(Clone, Debug, Serialize)]
pub struct Undiagnosed {
    pub continuity: String,
    pub constraint: String,
    pub count: u64,
}

impl Undiagnosed {
    /// In words; an expectation by its number.
    pub fn text(&self) -> String {
        let what = match self.constraint.strip_prefix("expect_").and_then(|x| x.split_once('_')) {
            Some((entry, index)) => format!("expectation {entry}.{index}"),
            None => format!("constraint {}", self.constraint),
        };
        let (n, cont) = (self.count, &self.continuity);
        let s = if n == 1 { "" } else { "s" };
        format!("{n} more violation{s} of {what} in {cont}, counted and not diagnosed (the first {DIAGNOSED} in {cont} are)")
    }
}

/// The violations of one continuity: the first `DIAGNOSED` diagnosed, the rest counted by constraint.
#[derive(Default)]
pub(crate) struct Diagnosed {
    pub diags: Vec<VDiag>,
    pub more: Vec<Undiagnosed>,
    /// The reachable combinations out of all, when they were counted.
    pub counts: Option<(u64, u64)>,
    /// Some were left out because they were to be (`except`).
    pub left_out: bool,
}

/// The violations that reject a contribution of entry `me`: world violations, and failed expectations of its own.
fn hard_of(me: u32) -> impl Fn(&Violation) -> bool {
    let own = format!("expect_{me}_");
    move |v| is_world(v) || v.constraint.starts_with(&own)
}

/// Every violation that counts (`hard`) in one continuity but those in `except`, the first `DIAGNOSED` of them diagnosed
/// and the rest counted by constraint (spec 13.5). In a view with choices and at most
/// `just::exact()` combinations, every reachable combination is evaluated: each violation is reported with the
/// combinations it occurs under, every reachable one or the list, including violations that only combinations after
/// the kernel's first violating one have (spec 13.4). Above that number, the kernel's `choice_dependent` flag
/// decides and the report says that it is approximate. The violations are taken in the order of their atoms; with
/// choices, those of the kernel's first violating combination come first, then those of each later one.
pub(crate) fn violations_of(
    canon: &Canon,
    ev: &ContEval,
    s: &Searched,
    cert: &Certifier,
    me: u32,
    hard: &dyn Fn(&Violation) -> bool,
    except: &BTreeSet<String>,
) -> Diagnosed {
    let view = &ev.view;
    let diagnose = |m: &Model, v: &Violation| report::diagnose(canon, &ev.name, &ev.built, m, cert, v, me);
    // A check that runs out of work is noted (`just::spent`), and the outcome is then that nothing was decided.
    let Ok((model, mut first)) = just::check_under(view, &s.witness, &s.u.under) else { return Diagnosed::default() };
    first.retain(|v| hard(v));
    if first.is_empty() {
        return Diagnosed::default();
    }
    let kept = first.len();
    first.retain(|v| !except.contains(&v.atom));
    let mut left_out = first.len() < kept;
    let mut out: Vec<VDiag> = first.iter().take(DIAGNOSED).map(|v| diagnose(&model, v)).collect();
    let mut count: BTreeMap<String, u64> = BTreeMap::new();
    for v in first.iter().skip(DIAGNOSED) {
        *count.entry(v.constraint.clone()).or_default() += 1;
    }
    let more = |count: BTreeMap<String, u64>| -> Vec<Undiagnosed> {
        count.into_iter().map(|(constraint, count)| Undiagnosed { continuity: ev.name.clone(), constraint, count }).collect()
    };
    if view.choices().is_empty() {
        return Diagnosed { diags: out, more: more(count), counts: None, left_out };
    }
    // The violations after the first `DIAGNOSED`, each counted once whatever the combinations it occurs under.
    let mut rest: BTreeSet<String> = first.into_iter().skip(DIAGNOSED).map(|v| v.atom).collect();
    drop(model);
    let approximate = |out: &mut Vec<VDiag>| {
        for d in out.iter_mut() {
            d.occurs = Some(report::Occurs::flagged(d));
        }
    };
    if just::combinations(view) > just::exact() {
        approximate(&mut out);
        let counts = if just::has_unreachable(view) { just::each(view, &s.witness, &mut |_, _, _| Ok(())).ok() } else { None };
        return Diagnosed { diags: out, more: more(count), counts, left_out };
    }
    let mut under: BTreeMap<String, Vec<just::Assignment>> = BTreeMap::new();
    let mut extra: Vec<VDiag> = vec![];
    let mut known: BTreeSet<String> = out.iter().map(|d| d.atom.clone()).collect();
    // A violation said not to hang on the witness must not under any combination it is listed under: under each, the
    // unknowns its justification there hangs on (none when it holds as written for every completion).
    // How the violation is justified under each combination it occurs under: its root as written, whether the kernel's
    // flag says the row holds under every witness, whether it holds as written for every completion, and what it
    // hangs on. A violation said not to hang on the witness must not under any of them (spec 13.4).
    type Seen = (String, bool, bool, Vec<String>);
    let mut seen: BTreeMap<String, Vec<Seen>> = BTreeMap::new();
    let counts = just::each(view, &s.witness, &mut |a, m, reachable| {
        let m = &m;
        if reachable {
            let mut flags = just::justifier(m);
            for v in crate::just::violations(m).iter().filter(|v| hard(v)) {
                if except.contains(&v.atom) {
                    left_out = true;
                    continue;
                }
                if !known.contains(&v.atom) {
                    if known.len() >= DIAGNOSED {
                        if rest.insert(v.atom.clone()) {
                            *count.entry(v.constraint.clone()).or_default() += 1;
                        }
                        continue;
                    }
                    known.insert(v.atom.clone());
                    extra.push(diagnose(m, v));
                }
                under.entry(v.atom.clone()).or_default().push(a.clone());
                let free = !flags.flags(v.pred, v.row).inspect_err(just::spent).map_or(true, |f| f.witness_dependent);
                let j = justify(m, v.pred, v.row);
                let names =
                    j.hangs_on(view).into_iter().filter(|n| view.sym(n).is_some_and(|k| !crate::open::is_choice(view, k))).collect();
                seen.entry(v.atom.clone()).or_default().push((
                    ev.built.shown(&j.root(view)),
                    free,
                    crate::every::everywhere(cert, &j),
                    names,
                ));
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
                let shown_unknown = crate::open::unknowns(view).any(|k| names_symbol(&d.violation, &view.syms()[k].name));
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
            Diagnosed { diags: out, more: more(count), counts: Some((reachable, of)), left_out }
        }
        Err(_) => {
            approximate(&mut out);
            Diagnosed { diags: out, more: more(count), counts: None, left_out }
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
        let owners = canon.owners(built, &model.view().atom(&f));
        if !owners.contains(&me) {
            out.extend(owners.into_iter().filter(|&o| o != 1));
        }
    }
    out
}

fn rejected(head: u32) -> Outcome {
    Outcome { entry: head + 1, head, ..Default::default() }
}

/// Verifies a contribution against the world (spec 4 to 10), in five stages: it is applied to a copy of the canon
/// (`apply`), the revision loop quarantines what a revision defeats (`revise`), every continuity is kernel-checked under
/// the witness that will be stored (`final_check`), the derived statuses are computed (`statuses::derive`), and the
/// class, approvals and verdict decide the outcome (`decide`). In replay the recorded witnesses are checked instead of
/// searched for, and what the current rules would decide differently is listed (`Outcome::replay_diff`).
///
/// A check that ran out of its work budget, in any stage, has no verdict: nothing is decided from it (no status, class
/// or witness), and the outcome is a rejection that says so (spec 5.6). The work budget therefore never changes what is
/// accepted or recorded.
pub fn run(world: &World, input: Input) -> Outcome {
    just::begin();
    let mut out = stages(world, input);
    if just::exhausted() {
        let m = "too expensive to check: the work budget ran out in a check that the verdict rests on, so nothing was decided (--max-work)";
        if !out.problems.iter().any(|p| p.message.contains("too expensive to check")) {
            out.problems.push(Problem { line: 0, message: m.into() });
        }
        out.decision = Decision::Rejected;
        (out.exhausted, out.verdict, out.world) = (true, None, None);
    }
    out
}

fn stages(world: &World, input: Input) -> Outcome {
    let mut out = rejected(world.canon.head());
    let Some(mut ap) = just::timed("apply", || apply(world, &input, &mut out)) else { return out };
    let Some((evals, ended)) = just::timed("views", || revise(&mut ap, &input, &mut out)) else { return out };
    let Some(ck) = just::timed("final check", || final_check(world, &ap, &evals, ended, &input, &mut out)) else { return out };
    let Some(st) = just::timed("statuses", || crate::statuses::derive(world, &mut ap, &ck, &input, &mut out)) else { return out };
    just::timed("decide", || decide(world, ap, ck, st, &input, out))
}

/// A contribution applied to a copy of the canon, with what the later stages read.
pub(crate) struct Applied {
    pub cand: Canon,
    pub eff: Effect,
    pub me: u32,
    /// For each continuity, the one whose view it had before this contribution: itself, or for one it creates, the
    /// nearest existing ancestor; and every unknown's marking in that view (spec 5.3, 5.4).
    pub bases: BTreeMap<String, String>,
    pub priors: BTreeMap<String, BTreeMap<String, Marking>>,
    /// The unknowns this contribution declares (not its choices).
    pub own_unks: BTreeSet<String>,
    /// A revision may quarantine others (spec 10.1).
    pub revising: bool,
    pub quarantined: Vec<Affected>,
    /// Entries the revision cannot quarantine because its own statements use their declarations.
    pub kept: BTreeSet<u32>,
    /// Problems of the current rules rather than of consistency: in replay they are listed, not enforced (spec 2).
    pub rule_problems: Vec<Problem>,
}

/// The markings of a view with no unknown.
pub(crate) static NO_MARKS: BTreeMap<String, Marking> = BTreeMap::new();

/// Stage 1: applies the contribution to a copy of the canon and classes what it changed (spec 3, 7.2).
fn apply(world: &World, input: &Input, out: &mut Outcome) -> Option<Applied> {
    let c = input.contrib;
    let me = world.canon.head() + 1;
    let mut cand = world.canon.clone();
    let (eff, problems) = cand.apply(me, input.author, c);
    let (reasons, forbidden) = authority::classify(&world.canon, &cand, &eff, me, input.author, false);
    out.class = authority::class_of(&reasons);
    out.class_reasons = reasons;
    // A removal meant as a proposal but written as `@retract` is a real one (spec 3, 9): say so where it is easy to miss.
    if c.sections.iter().any(|s| matches!(s, Section::Proposed { .. } | Section::ProposedRetract { .. })) {
        for s in &c.sections {
            if let Section::Retract { cont, line, .. } = s {
                out.notes.push(format!(
                    "this contribution proposes statements and also has @retract {cont} (line {line}): a @retract is a real retraction, applied to canon now if it is accepted, and is not part of the proposal; to propose removing a statement, write @proposed-retract {cont}"
                ));
            }
        }
    }
    if !problems.is_empty() {
        out.problems = problems;
        return None;
    }
    cand.entries[me as usize - 1].date = if c.date.is_empty() { input.date.to_string() } else { c.date.clone() };
    let bases: BTreeMap<String, String> = cand
        .cont_names()
        .into_iter()
        .filter_map(|k| cand.chain(&k).into_iter().find(|x| world.canon.cont(x).is_some()).map(|b| (k, b)))
        .collect();
    let priors = bases.iter().map(|(k, b)| (k.clone(), authority::marks_in(&world.canon, b))).collect();
    if !input.texts.is_empty() {
        cand.texts.insert(me, input.texts.clone());
    }
    // Spec 12: an author may attribute statements only to themselves; the owner may attribute to anyone.
    out.problems.extend(crate::history::misattributions(c, input.author));
    // Spec 5.4: settling an unknowable unknown is rejected at every class. In replay it is listed, not enforced.
    if input.replay.is_some() {
        out.replay_diff.extend(forbidden.iter().map(|f| format!("the current rules would reject it: line {}: {}", f.0, f.1)));
    } else {
        out.problems.extend(forbidden.into_iter().map(|(line, message)| Problem { line, message }));
    }
    let added =
        |cont: &str| -> Vec<&crate::canon::CStmt> { eff.added.iter().map(|&i| &cand.stmts[i]).filter(|s| s.cont == cont).collect() };
    // Two paths that differ only by case name one file on some platforms (spec 3.4).
    if input.replay.is_none() {
        for a in &input.artifacts {
            let low = a.path.to_lowercase();
            let other =
                world.canon.entries.iter().flat_map(|e| e.contrib.sections.iter().map(move |s| (e.n, s))).find_map(|(n, s)| match s {
                    Section::Artifact { path, .. } if *path != a.path && path.to_lowercase() == low => Some((n, path)),
                    _ => None,
                });
            if let Some((n, path)) = other {
                let message = format!(
                    "artifact path {} differs only by case from {path}, an artifact of entry {n}: use the same spelling or another name",
                    a.path
                );
                out.problems.push(Problem { line: 0, message });
            }
        }
    }
    // Witness proposals only for unknowns this contribution declares in that continuity.
    for s in &c.sections {
        let Section::Witness { cont, values, line } = s else { continue };
        let declared: BTreeMap<&str, Marking> = added(cont).into_iter().filter_map(|s| Marking::of_stmt(&s.src.stmt)).collect();
        for (u, _) in values {
            let message = match declared.get(u.as_str()) {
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
        return None;
    }
    // A fact already in the view is a notice, not an error: restated, or carried into a view that has it.
    for &i in &eff.added {
        let st = &cand.stmts[i];
        if !matches!(st.src.stmt, Stmt::Fact(_)) {
            continue;
        }
        let have = if st.carried.is_some() { cand.stmts_in(&st.cont) } else { world.canon.stmts_in(&st.cont) };
        if let Some(&k) = have.iter().find(|&&k| cand.stmts[k].owner != me && cand.stmts[k].src.text == st.src.text) {
            let (old, line) = (&cand.stmts[k], st.src.line);
            out.notes.push(match &st.carried {
                Some(_) => format!(
                    "line {line}: {} is already in the view of {} (entry {} line {}); carrying it adds nothing",
                    st.src.text, st.cont, old.owner, old.src.line
                ),
                None => format!(
                    "line {line}: {} is already in canon (entry {} line {}); restating it adds nothing",
                    st.src.text, old.owner, old.src.line
                ),
            });
        }
    }
    let own_unks = eff
        .added
        .iter()
        .filter_map(|&i| Marking::of_stmt(&cand.stmts[i].src.stmt).filter(|m| !m.1.is_choice()).map(|m| m.0.to_string()))
        .collect();
    // A revision retracts or supersedes earlier content, or adds rules or constraints at class C, where with the
    // owner's approval the new rules win (spec 7.5, 10.1); only a revision may quarantine others. A world written before
    // the log covered decisions is replayed under the earlier rules: its recorded quarantines are applied (spec 2).
    let adds_rules = eff.added.iter().any(|&i| matches!(cand.stmts[i].src.stmt, Stmt::Rule(..) | Stmt::Constraint(..)));
    let legacy = input.replay.as_ref().is_some_and(|r| r.legacy);
    let revising = !legacy && (!eff.retracted.is_empty() || !eff.superseded.is_empty() || (adds_rules && out.class == Class::C));
    let quarantined: Vec<Affected> = input.replay.as_ref().filter(|r| r.legacy).map(|r| r.verdict.quarantined.clone()).unwrap_or_default();
    for q in &quarantined {
        if q.entry == 0 || q.entry >= me {
            out.problems
                .push(Problem { line: 0, message: format!("replay: the verdict quarantines entry {}, which does not exist", q.entry) });
            return None;
        }
        cand.entries[q.entry as usize - 1].status = Status::Quarantined;
    }
    Some(Applied { cand, eff, me, bases, priors, own_unks, revising, quarantined, kept: BTreeSet::new(), rule_problems: vec![] })
}

/// Undoes the revision loop's last quarantine (spec 10.1): restores every status and the list of quarantined entries as
/// they were before it, and keeps that entry, which the contribution's own statements need.
fn undo_quarantine(u: (u32, Vec<Status>, usize), ap: &mut Applied) {
    let (q, statuses, n) = u;
    for (e, st) in ap.cand.entries.iter_mut().zip(statuses) {
        e.status = st;
    }
    ap.quarantined.truncate(n);
    ap.kept.insert(q);
}

/// Stage 2: loads every continuity's view and, for a revision, runs the revision loop (spec 10.1): until every
/// continuity has a witness without world violations, the latest entry other than the revision that owns a source fact
/// of a remaining violation is quarantined. A carried fact that has left its strand quarantines the entry that carried
/// it (spec 4.4). Returns the loaded views and, for a revision, the witnesses its search ended on.
fn revise(ap: &mut Applied, input: &Input, out: &mut Outcome) -> Option<(Vec<ContEval>, Option<Vec<Ended>>)> {
    let me = ap.me;
    // The state before the last quarantine the loop chose (the entry, every status, how many were quarantined), until the
    // views load again without it: if this contribution's statements no longer load, that quarantine is undone.
    let mut undo: Option<(u32, Vec<Status>, usize)> = None;
    'outer: loop {
        // Carried facts are the strand's, not copies (spec 4.4): an entry whose carried fact has left its strand's view,
        // or would no longer mean what it means there, is quarantined in the merged continuity, which may remove facts
        // that other merged continuities carry, and so on. A carried fact of this contribution that fails is rejected.
        loop {
            let broken = ap.cand.broken_carries();
            if broken.is_empty() {
                break;
            }
            let own: Vec<Problem> = broken
                .iter()
                .filter(|(i, _)| ap.cand.stmts[*i].owner == me || ap.cand.stmts[*i].owner == 1)
                .map(|(i, why)| {
                    let st = &ap.cand.stmts[*i];
                    let message =
                        if st.owner == me { why.clone() } else { format!("{why} (the genesis carried it, so it cannot be quarantined)") };
                    Problem { line: if st.owner == me { st.src.line } else { 0 }, message }
                })
                .collect();
            // A carried fact of this contribution that breaks only because the loop just quarantined the entry that
            // declares what it names is the same case as a statement that no longer loads: that quarantine is undone.
            if !own.is_empty() {
                if let Some(u) = undo.take() {
                    undo_quarantine(u, ap);
                    continue 'outer;
                }
                out.problems.extend(own);
                return None;
            }
            for (i, why) in broken {
                let (o, cont) = (ap.cand.stmts[i].owner, ap.cand.stmts[i].cont.clone());
                if ap.cand.status(o) != Status::Quarantined {
                    ap.cand.entries[o as usize - 1].status = Status::Quarantined;
                    let reason = format!("a fact it carried is no longer the strand's: {why}");
                    ap.quarantined.push(Affected { entry: o, continuity: cont, reason, detail: vec![] });
                }
            }
        }
        let mut evals: Vec<ContEval> = vec![];
        for cont in ap.cand.cont_names() {
            match load_cont(&ap.cand, &cont, me) {
                Ok(ev) => evals.push(ev),
                Err(Fail::Other(o, msg)) if ap.revising && o != 1 => {
                    ap.cand.entries[o as usize - 1].status = Status::Quarantined;
                    let reason = format!("its statements no longer fit the vocabulary: {msg}");
                    ap.quarantined.push(Affected { entry: o, continuity: cont.clone(), reason, detail: vec![] });
                    continue 'outer;
                }
                Err(Fail::Other(..) | Fail::Own(_)) if undo.is_some() => {
                    undo_quarantine(undo.take().expect("a quarantine to undo"), ap);
                    continue 'outer;
                }
                Err(Fail::Other(_, msg) | Fail::Own(msg)) => {
                    out.problems.push(Problem { line: 0, message: format!("in {cont}: {msg}") });
                    return None;
                }
            }
        }
        if !ap.revising {
            return Some((evals, None));
        }
        let searched = match search_all(&ap.cand, &evals, me, input.contrib) {
            Ok(s) => s,
            Err(message) => {
                out.problems.push(Problem { line: 0, message });
                return None;
            }
        };
        // Among the owners of a source fact of some remaining world violation, quarantine the latest. Its reason is a
        // violation that does not depend on the witness when it has one (spec 13.1). Facts are labelled from the
        // revision's side: its own are "this contribution", the quarantined entry's are that entry's.
        let mut pick: Option<(u32, bool, Affected)> = None;
        for (ev, s) in evals.iter().zip(&searched).filter(|(_, s)| !s.found) {
            let Ok(just::Universal { model, violations: vs, .. }) = just::check_hard(&ev.view, &s.witness, &is_world) else { continue };
            let cert = Certifier::new(&ev.view);
            for v in vs.iter().filter(|v| is_world(v)) {
                if let Some(&q) = culprits(&ap.cand, &ev.built, &model, v, me).difference(&ap.kept).last() {
                    if pick.as_ref().is_none_or(|p| q > p.0 || (q == p.0 && p.1)) {
                        let d = report::diagnose(&ap.cand, &ev.name, &ev.built, &model, &cert, v, me);
                        let reason = format!("{}: {}", d.violation, d.message_text());
                        let hidden = d.withheld && d.certificate.is_none();
                        let reason = if hidden { format!("{reason} (it hangs on {})", d.hangs_on.join(", ")) } else { reason };
                        pick = Some((q, hidden, Affected { entry: q, continuity: ev.name.clone(), reason, detail: d.tree }));
                    }
                }
            }
        }
        if let Some((q, _, a)) = pick {
            undo = Some((q, ap.cand.entries.iter().map(|e| e.status).collect(), ap.quarantined.len()));
            ap.cand.entries[q as usize - 1].status = Status::Quarantined;
            ap.quarantined.push(a);
            continue 'outer;
        }
        let ended = searched.into_iter().map(|s| (s.witness, s.cycle)).collect();
        return Some((evals, Some(ended)));
    }
}

/// Every continuity of an accepted state, kernel-checked under the witness that will be stored for it. Its fields are
/// private to this module, so `final_check` is the only way to make one, and `decide` the only way from one to a
/// world to store.
pub(crate) struct Checked<'v> {
    evals: &'v [ContEval],
    searched: Vec<Searched>,
    certs: Vec<Certifier<'v>>,
}

impl<'v> Checked<'v> {
    /// Each continuity's view, its check under the witness to store, and its certifier.
    pub fn parts(&self) -> (&'v [ContEval], &[Searched], &[Certifier<'v>]) {
        (self.evals, &self.searched, &self.certs)
    }
}

/// Stage 3, the invariant of the gate (spec 1.3, 2): **every continuity that is evaluated is kernel-checked under the
/// witness that will be stored for it, and has no world violation and no failed expectation of this contribution,
/// before anything is stored.** The witness is the recorded one in replay, the one the revision loop ended on, or the
/// one a search finds; whichever it is, the kernel's check of it here is what counts. Every violation is reported, in
/// every continuity (spec 13.5), and any rejects the contribution.
fn final_check<'v>(
    world: &World,
    ap: &Applied,
    evals: &'v [ContEval],
    ended: Option<Vec<Ended>>,
    input: &Input,
    out: &mut Outcome,
) -> Option<Checked<'v>> {
    let (cand, me) = (&ap.cand, ap.me);
    let hard = hard_of(me);
    let given: Option<Vec<Ended>> = match (&input.replay, ended) {
        (Some(r), _) => {
            let mut ws = vec![];
            for ev in evals {
                match r.verdict.continuities.iter().find(|x| x.continuity == ev.name) {
                    Some(x) => ws.push((x.witness.clone(), None)),
                    None => {
                        out.problems.push(Problem { line: 0, message: format!("replay: the verdict records no witness for {}", ev.name) });
                        return None;
                    }
                }
            }
            Some(ws)
        }
        (None, ended) => ended,
    };
    let searched: Result<Vec<Searched>, String> = match given {
        None => search_all(cand, evals, me, input.contrib),
        // Each continuity's given witness is checked on its own, so the checks run side by side.
        Some(ws) => {
            let pairs: Vec<(&ContEval, Ended)> = evals.iter().zip(ws).collect();
            let check = |(ev, (witness, cycle)): &(&ContEval, Ended)| {
                let u = just::check_hard(&ev.view, witness, &hard)
                    .map_err(|e| format!("in {}: {}", ev.name, view_message(cand, &ev.built, &ev.view, &e, me)))?;
                let found = cycle.is_none() && !u.violations.iter().any(&hard);
                Ok(Searched { witness: witness.clone(), found, definite: false, cycle: cycle.clone(), u: u.summary() })
            };
            // The first alone: what its model holds decides how many of the others run at once (`settings::threads`).
            let (first, rest) = pairs.split_at(pairs.len().min(1));
            let mut done: Vec<Result<Searched, String>> = first.iter().map(check).collect();
            done.extend(just::par_map(rest, check));
            done.into_iter().collect()
        }
    };
    let searched = match searched {
        Ok(s) => s,
        Err(message) => {
            out.problems.push(Problem { line: 0, message });
            return None;
        }
    };
    let certs: Vec<Certifier> = evals.iter().map(|e| Certifier::new(&e.view)).collect();
    for ((ev, s), cert) in evals.iter().zip(&searched).zip(&certs) {
        let Diagnosed { diags, more, counts, .. } = if input.replay.is_none() && !s.found {
            failed_search(world, ap, ev, s, cert, input, out)
        } else if s.found {
            // Nothing that counts is violated.
            Diagnosed::default()
        } else {
            violations_of(cand, ev, s, cert, me, &hard, &BTreeSet::new())
        };
        let world_v = diags.iter().any(|d| d.expectation.is_none()) || more.iter().any(|x| just::is_world_name(&x.constraint));
        let all_shown = more.is_empty();
        out.undiagnosed.extend(more);
        for mut d in diags {
            if let Some(e) = cand.expects.iter().find(|e| e.name() == d.constraint).filter(|e| !e.item.neg) {
                d.hints.extend(crate::query::why_not_lines(cand, &ev.built, &ev.view, &e.item.atom.text()));
            }
            out.violations.push(d);
        }
        if let Some((reachable, of)) = counts.or(s.u.counts).filter(|_| just::has_unreachable(&ev.view)) {
            let hangs_on: Vec<String> = just::reach_unknowns(&ev.view).into_iter().map(|k| ev.view.syms()[k].name.clone()).collect();
            let shown = hangs_on.is_empty().then_some(reachable);
            out.combinations.push(Combinations { continuity: ev.name.clone(), count: reachable, of, reachable: shown, hangs_on });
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
        } else if world_v && ap.revising {
            out.notes.push(if ap.kept.is_empty() {
                "the revision is self-contradictory: these violations rest only on its own statements and on the genesis".into()
            } else {
                let list: Vec<String> = ap.kept.iter().map(|k| format!("entry {k}")).collect();
                format!(
                    "the revision cannot win here: these violations rest only on its own statements, the genesis, and {}, which it cannot quarantine because its own statements use declarations from {}",
                    list.join(", "),
                    if ap.kept.len() == 1 { "it" } else { "them" }
                )
            });
        } else if !s.found
            && s.cycle.is_none()
            && (all_shown || !s.definite)
            && !out.violations.iter().any(|d| d.continuity == ev.name && !d.unresolved)
        {
            out.notes.push(format!(
                "in {}: no witness found within {} kernel checks (--search-budget); a violation marked unresolved is checked: unresolved, not a proof of inconsistency",
                ev.name,
                settings::search_budget()
            ));
        }
    }
    if !out.violations.is_empty() {
        return None;
    }
    if let Some((ev, _)) = evals.iter().zip(&searched).find(|(_, s)| !s.found) {
        out.problems.push(Problem { line: 0, message: format!("in {}: no witness without violations was found", ev.name) });
        return None;
    }
    Some(Checked { evals, searched, certs })
}

/// What a rejection reports of a continuity in which no witness was found (spec 5.6, 13.1, 13.5): the violations of the
/// candidate view under one coherent witness that is the same whichever witness is stored, never one that only the
/// search's own wandering produced.
///
/// - The witness is a completion of canon, found from nothing in the view without this contribution, extended with the
///   values the contribution proposes and, for its other unknowns, values a search chooses: the stored witness extended,
///   without the stored values, whose use would let a report reveal them (spec 13.1). Canon has no violation under it, so
///   every violation reported is the contribution's doing, whether or not it hangs on the witness.
/// - When no such completion is found within the budget or it cannot be extended, or there is no canon (the genesis), the report is about the
///   witness the search from nothing ended on, less the violations that the view without this contribution also has
///   under it: those are canon's own, under values the search tried, and canon has a witness without them. When nothing
///   else is violated, what blocks the contribution is canon's under those values, and all of them are reported.
fn failed_search(
    world: &World,
    ap: &Applied,
    ev: &ContEval,
    s: &Searched,
    cert: &Certifier,
    input: &Input,
    out: &mut Outcome,
) -> Diagnosed {
    let hard = hard_of(ap.me);
    let reported = |except: &BTreeSet<String>| violations_of(&ap.cand, ev, s, cert, ap.me, &hard, except);
    let all = BTreeSet::new();
    let Some(base) = ap.bases.get(&ev.name) else { return reported(&all) };
    if let Some(r) = under_canon(world, ap, ev, base, cert, input) {
        return r;
    }
    let Some(theirs) = canon_has(world, base, &s.witness) else { return reported(&all) };
    let mine = reported(&theirs);
    if mine.diags.is_empty() {
        return reported(&all);
    }
    if mine.left_out {
        out.notes.push(format!(
            "in {}: violations that canon without this contribution also has under the same values are not listed: they are canon's own under values the search tried, and canon's stored witness satisfies them",
            ev.name
        ));
    }
    mine
}

/// The violations of the candidate view `ev` under a completion of canon found from nothing, extended with the values
/// the contribution proposes (see `failed_search`): those values are fixed, and a search chooses only the other unknowns
/// the contribution declares, so that no violation is of a value nobody gave. A violation that no witness removes would
/// stop that search, so it is set aside and the search made again for the rest. `None` when no completion of canon was
/// found, when it cannot be extended (the contribution's `before` facts contradict its values), or when nothing is
/// violated.
fn under_canon(world: &World, ap: &Applied, ev: &ContEval, base: &str, cert: &Certifier, input: &Input) -> Option<Diagnosed> {
    let hard = hard_of(ap.me);
    let (_, mut fixed, found) = crate::hypo::fresh(&world.canon, base)?;
    if !found {
        return None;
    }
    fixed.extend(input.contrib.witness_for(&ev.name));
    let none = |_: &Violation| false;
    let mut known: BTreeSet<String> = BTreeSet::new();
    // Each round sets aside at least one violation more, so few rounds are made; the rounds are bounded all the same.
    for _ in 0..8 {
        let left = |v: &Violation| hard(v) && !known.contains(&v.atom);
        let f = Search { view: &ev.view, start: &fixed, fixed: &fixed, hard: &left, soft: &none, budget: settings::search_budget() }
            .run()
            .ok()?;
        let u = f.universal?;
        let mut flags = just::justifier(&u.model);
        let sure: Vec<String> = u
            .violations
            .iter()
            .filter(|v| left(v) && flags.flags(v.pred, v.row).inspect_err(just::spent).is_ok_and(|x| !x.witness_dependent))
            .map(|v| v.atom.clone())
            .collect();
        // With choices, the check reports violations by constraint across the combinations, so none is set aside.
        if sure.is_empty() || f.found || !ev.view.choices().is_empty() {
            if !u.violations.iter().any(&hard) {
                return None;
            }
            let s = Searched { witness: f.witness, found: false, definite: f.definite, cycle: f.cycle, u: u.summary() };
            drop(u);
            return Some(violations_of(&ap.cand, ev, &s, cert, ap.me, &hard, &BTreeSet::new()));
        }
        known.extend(sure);
    }
    None
}

/// The world violations (atoms) that continuity `cont` of `world` has under `w`, under some reachable choice
/// combination; `None` when that cannot be told (`w` does not cover its unknowns, too many combinations, an error).
fn canon_has(world: &World, cont: &str, w: &BTreeMap<String, String>) -> Option<BTreeSet<String>> {
    let (_, view, _) = open_view(world, cont, false).ok()?;
    if just::combinations(&view) > just::exact() {
        return None;
    }
    let mut atoms = BTreeSet::new();
    just::each(&view, w, &mut |_, m, reachable| {
        if reachable {
            atoms.extend(just::violations(&m).into_iter().filter(is_world).map(|v| v.atom));
        }
        Ok(())
    })
    .ok()?;
    Some(atoms)
}

/// Stage 5: the class with what the derived statuses showed (spec 7.2: one's own supersession is class A when nothing
/// else depended on it), the approvals, and the verdict. The world returned stores, for every continuity, the witness
/// `final_check` checked, and nothing else.
fn decide(world: &World, ap: Applied, ck: Checked, st: Statuses, input: &Input, mut out: Outcome) -> Outcome {
    let Statuses { derived, own_proofs, stale, restored } = st;
    let (c, me) = (input.contrib, ap.me);
    let own_free = ap.quarantined.is_empty() && stale.is_empty();
    let (mut reasons, forbidden) = authority::classify(&world.canon, &ap.cand, &ap.eff, me, input.author, own_free);
    reasons.extend(out.narrowing.iter().map(Narrowing::reason));
    reasons.extend(crate::reach::lost(&world.canon, &ap.cand, &ap.eff.added, &ap.bases, ck.evals));
    out.leaving = authority::leaving(&world.canon, &ap.cand);
    // What quarantine would take out of a view is settled only now (spec 5.4, 10.1): an unknowable unknown never.
    if !out.leaving.is_empty() && !forbidden.is_empty() {
        let new = forbidden.into_iter().map(|(line, message)| Problem { line, message });
        if input.replay.is_some() {
            out.replay_diff.extend(new.map(|p| format!("the current rules would reject it: {}", p.message)));
        } else {
            out.problems.extend(new);
            out.class = authority::class_of(&reasons);
            out.class_reasons = reasons;
            out.quarantined = ap.quarantined;
            return out;
        }
    }
    let class = authority::class_of(&reasons);
    let approvals: Vec<String> = input.approvals.iter().map(|a| a.by.clone()).collect();
    let mut ok = authority::approved(class, input.author, &approvals);
    // A revision that quarantines others takes effect only through an explicit approval, even when its author has the
    // authority (spec 7.5, 7.6: the owner's revision is parked so that what it removes is seen before it is confirmed).
    if ok && !ap.quarantined.is_empty() && input.approvals.is_empty() {
        ok = false;
        out.notes.push(format!(
            "it would quarantine {} entr{}: it takes effect only when approved with loreproof review{}",
            ap.quarantined.len(),
            if ap.quarantined.len() == 1 { "y" } else { "ies" },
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
    if let Some(rec) = &input.replay {
        if rec.verdict.class != class {
            let above: Vec<String> = reasons
                .iter()
                .filter(|r| r.class == class && !rec.verdict.class_reasons.contains(r))
                .map(|r| format!("{} [{}]", r.statement, r.reason))
                .collect();
            out.replay_diff.push(format!(
                "the current rules class it {} (recorded {}): {}",
                class.word(),
                rec.verdict.class.word(),
                above.join("; ")
            ));
        }
        if !ok {
            out.replay_diff.push(format!("the current rules would leave it pending: class {} {}", class.word(), class.needs()));
            ok = true;
        }
    }
    let mut cand = ap.cand;
    cand.witness = ck.evals.iter().zip(&ck.searched).map(|(e, s)| (e.name.clone(), s.witness.clone())).collect();
    out.proposals = derived.proposals.iter().filter(|p| p.entry == me).cloned().collect();
    let own_exp: Vec<ExpState> = derived.expectations.iter().filter(|e| e.entry == me).cloned().collect();
    let verdict = Verdict {
        format: FORMAT,
        entry: me,
        title: c.title.clone(),
        author: input.author.to_string(),
        base: c.base,
        summary: c.summary.clone(),
        kernel: kernel_version(),
        gate: GATE.to_string(),
        submitted: input.date.to_string(),
        search_budget: settings::search_budget() as u64,
        max_work: settings::max_work(),
        rules_sha256: crate::store::sha256_hex(cand.rules_text().as_bytes()),
        approvals: input.approvals.to_vec(),
        class,
        class_reasons: reasons.clone(),
        continuities: ck
            .evals
            .iter()
            .zip(&ck.searched)
            .map(|(e, s)| ContRec {
                continuity: e.name.clone(),
                parent: cand.cont(&e.name).and_then(|x| x.parent.clone()),
                witness: s.witness.clone(),
                reachable: out.combinations.iter().find(|x| x.continuity == e.name).map(|x| just::reachable_text(x.count, x.of)),
            })
            .collect(),
        expectations: own_exp.clone(),
        claims: derived.claims.iter().filter(|r| r.entry == me).cloned().collect(),
        proofs: own_proofs,
        artifacts: input.artifacts.clone(),
        narrowing: out.narrowing.clone(),
        quarantined: ap.quarantined.clone(),
        stale: stale.clone(),
        restored: restored.clone(),
        telling: out.telling.clone(),
        ..Default::default()
    };
    out.decision = if ok { Decision::Accepted } else { Decision::Pending };
    out.class = class;
    out.class_reasons = reasons;
    out.claims = verdict.claims.clone();
    out.expectations = own_exp;
    out.quarantined = ap.quarantined;
    out.stale = stale;
    out.restored = restored;
    out.verdict = Some(verdict);
    out.world = Some(World { canon: cand, derived });
    out
}

/// What the derived statuses give the decision: the derived results, this contribution's proofs, and the entries made
/// stale or active again.
pub(crate) struct Statuses {
    pub derived: Derived,
    pub own_proofs: Vec<ProofRec>,
    pub stale: Vec<Affected>,
    pub restored: Vec<u32>,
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

/// Recomputes every status and derived result of a world from its canon and stored witnesses, checking each continuity
/// under its stored witness: what the pipeline computes after accepting an entry, without adding one (after an
/// attestation, spec 11.2). With `defer`, as replay does between entries (`Replay::defer`).
pub fn restatus(world: &World, defer: bool) -> Result<World, String> {
    let head = world.canon.head();
    let empty = Contribution {
        title: String::new(),
        author: "owner".into(),
        base: head,
        summary: String::new(),
        date: String::new(),
        sections: vec![],
    };
    let continuities = world
        .canon
        .cont_names()
        .into_iter()
        .map(|c| ContRec {
            witness: world.canon.witness.get(&c).cloned().unwrap_or_default(),
            parent: None,
            reachable: None,
            continuity: c,
        })
        .collect();
    let rec = Verdict { continuities, ..blank_verdict(head + 1) };
    let replay = Some(Replay { verdict: &rec, legacy: true, defer });
    let input = Input { contrib: &empty, author: "owner", approvals: &[], artifacts: vec![], replay, date: "", texts: vec![] };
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

/// A verdict with nothing recorded.
pub fn blank_verdict(entry: u32) -> Verdict {
    Verdict {
        format: FORMAT,
        entry,
        author: "owner".into(),
        base: entry.saturating_sub(1),
        kernel: kernel_version(),
        gate: GATE.into(),
        ..Default::default()
    }
}
