//! Hypotheses (system spec 6.4): what follows if claim sets were true. The hypothesis view of claim sets `S1, ..., Sn`
//! in continuity `C` is `C`'s view (without expectations, which are not world constraints) plus their content read as
//! if asserted: plain lines over base predicates as facts, with the alleged entities the claim sets declare; identity
//! lines as `same` statements; a `not atom` line, and a plain line over a derived predicate, as requirements (a
//! constraint that the atom does not, or does, hold); `or` and `if` lines by trying their cases, at most `max_cases()`
//! combinations. A hypothesis view is built on a copy of the view's statements for one command and dropped: nothing
//! here writes, and nothing in canon can read it.
//!
//! A hypothesis is `tenable` when some case combination has a witness under which no world violation of kind
//! `contradiction` occurs under any reachable choice combination; `missing` violations are listed as what the account
//! leaves unsupported. Otherwise it is `untenable`: `proved under the hypothesis` when the kernel accepts a certificate
//! of a contradiction against the hypothesis view (in every case), `checked` when a contradiction does not hang on the
//! witness, `unresolved` when the search merely ran out.
//!
//! No witness value is read or shown: every search starts from a witness found for the continuity's view from nothing
//! (`Space::new`), never from the stored one, so the report is the same whichever witness is stored; violations are
//! shown as `report::diagnose` shows them, withholding what would reveal the witness the search found.
use crate::canon::{Built, Canon, Origin};
use crate::contrib::Claim;
use crate::just::{self, settings, Sym};
use crate::prover::Certifier;
use crate::report::{self, VDiag};
use crate::search::Search;
use crate::text::Text;
use loreproof_explain::Node;
use loreproof_kernel::syntax::{Atom, Lit, Stmt, Term};
use loreproof_kernel::View;
use loreproof_kernel::Violation;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

/// The most case combinations of `or` and `if` lines tried for one hypothesis (spec 6.4).
pub fn max_cases() -> usize {
    settings::limit(64, 4)
}
/// Families are computed exactly up to this many claim sets (spec 6.4).
pub fn max_family() -> usize {
    settings::limit(16, 3)
}
/// The most hypotheses `accounts` judges in all (spec 6.4).
pub fn max_hypotheses() -> usize {
    settings::limit(4096, 12)
}
/// Without monotonicity (see `Space::monotone`) families are found by trying every subset, up to this many claim sets.
fn max_exhaustive() -> usize {
    settings::limit(10, 3)
}

pub(crate) type Witness = BTreeMap<String, String>;

/// A claim line as reports name it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct LineRef {
    pub claim_set: String,
    pub line: usize,
    pub text: String,
}

impl LineRef {
    pub fn show(&self) -> String {
        format!("{} line {}: {}", self.claim_set, self.line, self.text)
    }
}

/// One statement a hypothesis adds, as kernel text, and the claim line (index into `Space::lines`) it comes from.
#[derive(Clone)]
struct Add {
    text: String,
    line: usize,
}

/// What a claim set adds: statements that are always added, and for each `or` or `if` line its cases.
struct SetAdds {
    fixed: Vec<Add>,
    cases: Vec<Vec<Vec<Add>>>,
}

/// The claim sets of one continuity, ready to be supposed, with what every hypothesis shares: the view's statements,
/// its derived predicates, and the witness every search starts from.
pub struct Space<'c> {
    canon: &'c Canon,
    pub cont: String,
    base: Built,
    /// The continuity's view as loaded with its expectations, when the caller has it: what is read from the view, and
    /// the kind view, come from it (less the expectations) instead of from a view built again.
    src: Option<&'c View>,
    /// The kind view of the continuity's view (`kind`), built when first needed: a single fact added to it is the kind
    /// view of that fact's hypothesis, since facts take no part in the rewriting.
    base_kinds: std::cell::OnceCell<Option<crate::kind::Kinds>>,
    pub names: Vec<String>,
    sets: Vec<SetAdds>,
    lines: Vec<LineRef>,
    /// Requirement constraint name -> claim line.
    reqs: BTreeMap<String, usize>,
    start: Witness,
    /// Adding a claim set can only add contradictions (no identity lines, no `unreachable` statement, no closure over a
    /// predicate a line adds facts of): then a set is tenable only if every subset is, and a witness that serves a
    /// set serves its subsets.
    pub monotone: bool,
    /// How many hypothesis views were built and judged, and how many witness searches ran.
    pub views: std::cell::Cell<usize>,
    /// How many hypotheses were judged, and the most that may be (spec 6.4: `accounts` judges at most 4,096).
    pub judged: std::cell::Cell<usize>,
    pub budget: usize,
}

/// What one case combination of a hypothesis comes to.
struct Case {
    tenable: bool,
    /// For an untenable case: `proved`, `checked` or `unresolved`.
    assurance: &'static str,
    lines: BTreeSet<usize>,
    contradictions: Vec<VDiag>,
    unsupported: Vec<String>,
    witness: Witness,
    proved_under: Option<String>,
    /// For a case untenable by cases: which unknowns' candidates were tried.
    note: String,
    /// For an untenable case: whether a contradiction shown arises under every reachable combination of choices, for
    /// every witness (a certificate with the choices opaque, or one that hangs on no unknown and no choice).
    every: bool,
    /// The unknowns and choices the contradictions shown hang on, by name.
    hangs: BTreeSet<String>,
}

/// Whether claim sets can be true together, as `suppose` and `accounts` report it (spec 6.4).
#[derive(Clone, Debug, Serialize)]
pub struct Tenability {
    pub claim_sets: Vec<String>,
    pub continuity: String,
    /// `tenable`, `untenable` or `not evaluated`.
    pub status: String,
    /// For `untenable`: `proved under the hypothesis`, `checked under the hypothesis` or `unresolved`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assurance: Option<String>,
    /// For `untenable`: the claim lines responsible, from each claim set involved.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub lines: Vec<LineRef>,
    /// For `untenable`: the contradictions, as written, each with its message.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub contradictions: Vec<String>,
    /// The certificates behind `proved under the hypothesis`, verified by the kernel against the hypothesis view.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub certificates: Vec<String>,
    /// For `tenable`: the world violations of kind `missing`: what the account leaves unsupported.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unsupported: Vec<String>,
    /// Case combinations of `or` and `if` lines (1 without them).
    pub cases: usize,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub note: String,
    /// The witness the search found (never shown): a start for larger hypotheses, and with monotonicity what serves
    /// every subset.
    #[serde(skip)]
    witness: Option<Witness>,
    /// The case combination it was tenable under.
    #[serde(skip)]
    combo: Option<Vec<usize>>,
    /// For `untenable`: whether, in every case, a contradiction shown arises under every reachable combination of
    /// choices for every witness (spec 6.2: a claim line is refuted only then).
    #[serde(skip)]
    pub every_combination: bool,
    /// For `untenable`: the unknowns and choices its contradictions hang on.
    #[serde(skip)]
    pub hangs: Vec<String>,
}

impl Tenability {
    /// Whether it was decided: tenable, or untenable with a contradiction that is proved or checked.
    pub fn decided(&self) -> bool {
        self.status == "tenable" || (self.status == "untenable" && self.assurance.as_deref() != Some("unresolved"))
    }
    pub fn tenable(&self) -> bool {
        self.status == "tenable"
    }
    /// One line: `tenable`, `untenable (proved under the hypothesis)`, ...
    pub fn word(&self) -> String {
        match &self.assurance {
            Some(a) => format!("{} ({a})", self.status),
            None => self.status.clone(),
        }
    }
    /// Text lines, indented.
    pub fn render(&self, pad: &str) -> String {
        let mut s = String::new();
        for c in &self.contradictions {
            s += &format!("{pad}contradiction: {c}\n");
        }
        for l in &self.lines {
            s += &format!("{pad}line {}\n", l.show());
        }
        for u in &self.unsupported {
            s += &format!("{pad}unsupported (missing): {u}\n");
        }
        for c in &self.certificates {
            s += &format!("{pad}certificate (accepted by the kernel's proof checker against the hypothesis view):\n");
            for l in c.lines() {
                s += &format!("{pad}  {l}\n");
            }
        }
        if !self.note.is_empty() {
            s += &format!("{pad}note: {}\n", self.note);
        }
        s
    }
}

impl<'c> Space<'c> {
    /// The claim sets of `cont` (`Canon::claimsets_in`), and the witness every search starts from: one found for the
    /// view itself from nothing, so that nothing depends on the stored witness.
    pub fn new(canon: &'c Canon, cont: &str) -> Result<Space<'c>, String> {
        Self::with_start(canon, cont, None, None)
    }

    /// `new`, with the witness found from nothing for the continuity's view given (`fresh`), and the continuity's view as
    /// loaded with its expectations (`ContEval::view`), which is read instead of building the view again.
    pub fn with_start(canon: &'c Canon, cont: &str, start: Option<&Witness>, src: Option<&'c View>) -> Result<Space<'c>, String> {
        if canon.cont(cont).is_none() {
            return Err(format!("continuity {cont} does not exist"));
        }
        let base = canon.build(cont, false, &BTreeSet::new());
        let own: View;
        let view: &View = match src {
            Some(v) => v,
            None => {
                let mut b = base.clone();
                own = b.view().map_err(|e| crate::pipeline::kernel_message(canon, &b, &e, 0))?;
                &own
            }
        };
        let mut prefix = "lp_hyp_".to_string();
        while view.preds().iter().any(|p| p.name.starts_with(&prefix)) {
            prefix.insert(3, 'h');
        }
        let derived = |a: &Atom| view.pred(&a.pred).is_some_and(|p| view.preds()[p].derived && !view.preds()[p].constraint);
        let mut sp = Space {
            canon,
            cont: cont.to_string(),
            base,
            src,
            names: vec![],
            sets: vec![],
            lines: vec![],
            reqs: BTreeMap::new(),
            start: Witness::new(),
            monotone: !just::has_unreachable(view),
            base_kinds: std::cell::OnceCell::new(),
            views: std::cell::Cell::new(0),
            judged: std::cell::Cell::new(0),
            budget: usize::MAX,
        };
        let closed: BTreeSet<&str> = view.closures().iter().map(|c| view.preds()[c.pred].name.as_str()).collect();
        for i in canon.claimsets_in(cont) {
            let cs = &canon.claimsets[i];
            let mut adds = SetAdds { fixed: vec![], cases: vec![] };
            let line = |sp: &mut Space, l: usize, text: String| {
                sp.lines.push(LineRef { claim_set: cs.name.clone(), line: l, text });
                sp.lines.len() - 1
            };
            for (e, sort, l) in &cs.entities {
                let k = line(&mut sp, *l, format!("entity {e} : {sort}"));
                adds.fixed.push(Add { text: format!("entity {e} : {sort}."), line: k });
            }
            for cl in &cs.lines {
                let k = line(&mut sp, cl.line, cl.text.clone());
                // A statement asserting an atom (`yes`) or its negation, as a fact or a requirement.
                // A statement asserting an atom (`yes`) or its negation, as a fact or a requirement; a name that canon
                // does not have and the claim set does not declare is alleged too, of the sort of its column.
                let stmt = |sp: &mut Space, a: &Atom, yes: bool| -> Vec<Add> {
                    let mut out: Vec<Add> = vec![];
                    let cols = view.pred(&a.pred).map(|p| view.preds()[p].cols.clone()).unwrap_or_default();
                    for (t, ty) in a.args.iter().zip(&cols) {
                        if let (loreproof_kernel::syntax::Term::Ent(e), loreproof_kernel::Ty::Sort(sort)) = (t, ty) {
                            if view.ent(e).is_none() && !cs.entities.iter().any(|x| x.0 == *e) {
                                out.push(Add { text: format!("entity {e} : {}.", view.sorts()[*sort]), line: k });
                            }
                        }
                    }
                    if yes && !derived(a) {
                        if closed.contains(a.pred.as_str()) {
                            sp.monotone = false;
                        }
                        out.push(Add { text: format!("{a}.", a = a.text()), line: k });
                        return out;
                    }
                    let name = format!("{prefix}{}", sp.reqs.len() + 1);
                    sp.reqs.insert(name.clone(), k);
                    out.push(Add { text: format!("constraint {name}() :- {}{a}.", if yes { "not " } else { "" }, a = a.text()), line: k });
                    out
                };
                match &cl.claim {
                    Claim::Atom(a) => adds.fixed.extend(stmt(&mut sp, a, true)),
                    Claim::Not(a) => adds.fixed.extend(stmt(&mut sp, a, false)),
                    Claim::Same(a, b) => {
                        sp.monotone = false;
                        adds.fixed.push(Add { text: format!("same {a} = {b}."), line: k });
                    }
                    // A denial of identity is a requirement that the two names are not one: any hypothesis that joins
                    // them violates it (spec 6.2).
                    Claim::NotSame(a, b) => {
                        let name = format!("{prefix}{}", sp.reqs.len() + 1);
                        sp.reqs.insert(name.clone(), k);
                        adds.fixed.push(Add { text: format!("constraint {name}() :- {a} = {b}."), line: k });
                    }
                    Claim::Or(xs) => {
                        let cases = xs.iter().map(|a| stmt(&mut sp, a, true)).collect();
                        adds.cases.push(cases);
                    }
                    // Material implication: the conclusion holds, or some condition fails.
                    Claim::If(c, conds) => {
                        let mut cases = vec![stmt(&mut sp, c, true)];
                        for (neg, a) in conds {
                            cases.push(stmt(&mut sp, a, *neg));
                        }
                        adds.cases.push(cases);
                    }
                }
            }
            sp.names.push(cs.name.clone());
            sp.sets.push(adds);
        }
        // The start of every search: a witness for the view found from nothing (not the stored one).
        sp.start = match start {
            Some(w) => w.clone(),
            None => {
                crate::search::from_nothing(view, &Witness::new(), &just::is_world, settings::search_budget())
                    .map_err(|e| crate::pipeline::kernel_message(canon, &sp.base, &e, 0))?
                    .witness
            }
        };
        Ok(sp)
    }

    /// The index of a claim set of this continuity by name.
    pub fn index(&self, name: &str) -> Option<usize> {
        self.names.iter().position(|n| n == name)
    }

    /// The case lists of a hypothesis, in order: one per `or` or `if` line of the claim sets.
    fn case_lists(&self, which: &[usize]) -> Vec<&Vec<Vec<Add>>> {
        which.iter().flat_map(|&s| self.sets[s].cases.iter()).collect()
    }

    /// The hypothesis of the claim sets `which` (indices), tenable or not (spec 6.4). The search starts from `start`, or
    /// the space's own; the case combination `prefer` is tried first; without `search`, only the start is checked.
    fn judge(&self, which: &[usize], start: Option<&Witness>, prefer: Option<&[usize]>, search: bool) -> Tenability {
        let mut t = self.blank(which);
        if self.judged.get() >= self.budget {
            t.note = format!("not judged: the limit of {} hypotheses judged by one command was reached", self.budget);
            return t;
        }
        self.judged.set(self.judged.get() + 1);
        let lists = self.case_lists(which);
        let total = lists.iter().try_fold(1usize, |n, l| n.checked_mul(l.len()).filter(|&n| n <= max_cases()));
        let Some(total) = total else {
            t.note = format!("its or and if lines have more than {} combinations of cases: not evaluated", max_cases());
            return t;
        };
        t.cases = total;
        let mut combos: Vec<Vec<usize>> = vec![vec![]];
        for l in &lists {
            combos = combos.iter().flat_map(|c| (0..l.len()).map(move |k| [c.clone(), vec![k]].concat())).collect();
        }
        if let Some(p) = prefer.filter(|p| combos.contains(&p.to_vec())) {
            combos.retain(|c| c != p);
            combos.insert(0, p.to_vec());
        }
        let mut cases: Vec<Case> = vec![];
        for combo in combos {
            let mut adds: Vec<&Add> = which.iter().flat_map(|&s| self.sets[s].fixed.iter()).collect();
            adds.extend(lists.iter().zip(&combo).flat_map(|(l, &k)| l[k].iter()));
            match self.case(&adds, start.unwrap_or(&self.start), search, true) {
                Err(msg) => {
                    t.note = msg;
                    return t;
                }
                Ok(c) if c.tenable => {
                    t.status = "tenable".into();
                    t.unsupported = c.unsupported;
                    t.witness = Some(c.witness);
                    t.combo = Some(combo);
                    return t;
                }
                Ok(c) => cases.push(c),
            }
        }
        // Untenable in every case: as weak as its weakest case.
        t.status = "untenable".into();
        t.every_combination = cases.iter().all(|c| c.every);
        let rank = |a: &str| match a {
            "proved" => 2,
            "checked" => 1,
            _ => 0,
        };
        let weakest = cases.iter().map(|c| c.assurance).min_by_key(|a| rank(a)).unwrap_or("unresolved");
        t.assurance = Some(match weakest {
            "unresolved" => "unresolved".to_string(),
            a => format!("{a} under the hypothesis"),
        });
        let mut lines: BTreeSet<usize> = BTreeSet::new();
        for (k, c) in cases.iter().enumerate() {
            lines.extend(&c.lines);
            let case = if total > 1 { format!("case {} of {total}: ", k + 1) } else { String::new() };
            for d in &c.contradictions {
                let a = if c.assurance == "unresolved" { "checked: unresolved".to_string() } else { c.assurance.to_string() };
                let under = c.proved_under.as_ref().filter(|_| d.certificate.is_some()).map(|u| format!(" under {u}")).unwrap_or_default();
                t.contradictions.push(format!("{case}{}: {} [{a}{under}, under the hypothesis]", d.violation, d.message_text()));
                t.certificates.extend(d.certificate.clone().filter(|_| weakest == "proved"));
            }
        }
        t.certificates.sort();
        t.certificates.dedup();
        t.lines = lines.into_iter().filter_map(|i| self.lines.get(i).cloned()).collect();
        let mut notes: Vec<&str> = cases.iter().map(|c| c.note.as_str()).filter(|n| !n.is_empty()).collect();
        notes.dedup();
        t.note = notes.join("; ");
        if weakest == "unresolved" {
            t.note = format!(
                "no witness without a contradiction was found within {} kernel checks (--search-budget): not a proof that the claim sets cannot be true together",
                settings::search_budget()
            );
        }
        t
    }

    /// One case combination: its view built and judged (spec 6.4). Tenability is a kernel check of the hypothesis view's
    /// kind view (`kind`), whose violations are exactly the contradictions, under every reachable choice combination at
    /// once: no justification's reading decides it, and no constraint is ever set aside. Above `just::exact()`
    /// combinations the case is not evaluated.
    /// Without `detail` (a claim line's fact alone, spec 6.2), only what decides tenability is computed: the kind view's
    /// universal check, the contradictions of the combination it reports, and nothing unsupported.
    fn case(&self, adds: &[&Add], start: &Witness, search: bool, detail: bool) -> Result<Case, String> {
        self.views.set(self.views.get() + 1);
        let mut built = self.base.clone();
        let mut texts: Vec<String> = vec![];
        let mut origin: Vec<usize> = vec![];
        for a in adds {
            if !texts.contains(&a.text) {
                texts.push(a.text.clone());
                origin.push(a.line);
                built.labels.push(match self.lines.get(a.line) {
                    Some(l) => format!("claim set {} line {}, supposed", l.claim_set, l.line),
                    None => "the claim line, supposed".into(),
                });
            }
        }
        built.add_text(&texts).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
        let view = built.view().map_err(|e| {
            format!("the hypothesis view is not well-formed: {}", crate::pipeline::kernel_message(self.canon, &built, &e, 0))
        })?;
        let kerr = |e: loreproof_kernel::Error| crate::pipeline::kernel_message(self.canon, &built, &e, 0);
        if just::combinations(&view) > just::exact() {
            return Err(format!(
                "the choices have more than {} combinations, so whether a contradiction arises is not decided over each: not evaluated",
                just::exact()
            ));
        }
        let k = crate::kind::kinds(&view).map_err(kerr)?;
        if !k.exact {
            return Err("a rule has too many ways of covering its negated atoms by closures to judge its kind: not evaluated".into());
        }
        let all = |_: &Violation| true;
        let mut witness = if search {
            let none = |_: &Violation| false;
            let f = Search { view: &k.view, start, fixed: &Witness::new(), hard: &all, soft: &none, budget: settings::search_budget() }
                .run()
                .map_err(kerr)?;
            if f.witness.is_empty() {
                start.clone()
            } else {
                f.witness
            }
        } else {
            start.clone()
        };
        // Every unknown needs a value; one the start does not give (none here) takes its domain's first.
        for u in crate::open::unknowns(&view).map(|k| &view.syms()[k]) {
            witness.entry(u.name.clone()).or_insert_with(|| view.val(u.ty, u.dom.values().next().unwrap_or_default()));
        }
        let mut c = Case {
            tenable: false,
            assurance: "unresolved",
            lines: BTreeSet::new(),
            contradictions: vec![],
            unsupported: vec![],
            witness: witness.clone(),
            proved_under: None,
            note: String::new(),
            every: false,
            hangs: BTreeSet::new(),
        };
        let cert = Certifier::new(&view);
        // The contradictions under each reachable combination, from the kind view; what is violated in the hypothesis
        // view and not in its kind view is missing.
        let reach_free = just::reach_unknowns(&view).is_empty();
        let mut found: Vec<(just::Assignment, Violation, just::Just)> = vec![];
        // First the kernel's universal check of the kind view: no contradiction under any reachable combination, or the
        // first combination with one. Every combination is enumerated only for the detail of a report.
        let u = match just::check_hard(&k.view, &witness, &all) {
            Err(e) if e.code == "unreachable" => {
                c.note =
                    "no choice combination is reachable under the witness found, and no other was found within the search budget".into();
                return Ok(c);
            }
            r => r.map_err(kerr)?,
        };
        let reachable = if u.violations.is_empty() {
            1
        } else if !detail || k.view.choices().is_empty() {
            let a = u.model.choices();
            for v in &u.violations {
                found.push((a.clone(), v.clone(), just::justify(&u.model, v.pred, v.row)));
            }
            1
        } else {
            just::each(&k.view, &witness, &mut |a, m, reachable| {
                let m = &m;
                if reachable {
                    for v in just::violations(m) {
                        if !found.iter().any(|f| f.1.atom == v.atom) {
                            let j = just::justify(m, v.pred, v.row);
                            found.push((a.clone(), v, j));
                        }
                    }
                }
                Ok(())
            })
            .map_err(kerr)?
            .0
        };
        // A witness under which no choice combination is reachable is no witness (kernel spec 3.5): nothing is decided
        // by it.
        if reachable == 0 {
            c.note = "no choice combination is reachable under the witness found, and no other was found within the search budget".into();
            return Ok(c);
        }
        if found.is_empty() {
            c.tenable = true;
            if !detail {
                return Ok(c);
            }
            let mut seen: BTreeSet<String> = BTreeSet::new();
            just::each(&view, &witness, &mut |_, m, reachable| {
                let m = &m;
                for v in just::violations(m).iter().filter(|v| reachable && just::is_world(v)) {
                    if seen.len() < 20 && seen.insert(v.atom.clone()) {
                        let mut d = report::diagnose(self.canon, &self.cont, &built, m, &cert, v, 0);
                        self.requirement(&mut d, &v.constraint);
                        c.unsupported.push(format!("{}: {}", d.violation, d.message_text()));
                    }
                }
                Ok(())
            })
            .map_err(kerr)?;
            c.unsupported.sort();
            return Ok(c);
        }
        // Untenable under this witness: proved with a certificate (choices opaque, or under one combination whose
        // reachability no witness changes), checked when a contradiction holds whatever the witness, else by cases.
        let mut kept: Vec<(VDiag, BTreeSet<usize>, &'static str)> = vec![];
        for (a, v, j) in &found {
            let name = k.original(&v.constraint).to_string();
            let goal = match &j.sym[0] {
                Sym::Atom(g) => view.pred(&name).map(|p| loreproof_kernel::RAtom { pred: p, args: g.args.clone() }),
                _ => None,
            };
            let mut proof: Option<(String, Option<just::Assignment>)> =
                goal.as_ref().and_then(|g| cert.search(g, true, "contradiction")).map(|c| (c, None));
            if proof.is_none() && reach_free && !a.is_empty() {
                if let (Some(g), Ok(fv)) = (&goal, just::fixed_view(&view, a)) {
                    let fg = fv.pred(&name).map(|p| loreproof_kernel::RAtom { pred: p, args: fixed_args(&view, &fv, &g.args, a) });
                    proof = fg.and_then(|g| Certifier::new(&fv).search(&g, true, "contradiction")).map(|c| (c, Some(a.clone())));
                }
            }
            // The explainer's two flags are each about one of witness and combination: under every pair together a
            // contradiction is known to arise only when, besides, every fact it uses is stated without any unknown or
            // choice (a fact given both as `mark(?c)` and `mark(?u)` is neither's alone, `joint`).
            let fixed = !j.flags.witness_dependent && (reach_free || (!j.flags.choice_dependent && joint(j)));
            c.every |= (proof.is_some() && proof.as_ref().is_some_and(|p| p.1.is_none()))
                || (!j.flags.witness_dependent && !j.flags.choice_dependent && joint(j));
            let assurance = if proof.is_some() {
                "proved"
            } else if fixed {
                "checked"
            } else {
                "unresolved"
            };
            // How it shows in the hypothesis view: its diagnosis there, under the combination it arose under.
            let under = if a.is_empty() { just::check(&view, &witness) } else { just::check_under(&view, &witness, a) };
            let Ok((m, vs)) = under else { continue };
            let Some(ov) = vs.iter().find(|x| x.constraint == name && x.args == v.args) else { continue };
            let mut d = report::diagnose(self.canon, &self.cont, &built, &m, &cert, ov, 0);
            self.requirement(&mut d, &name);
            d.certificate = proof.as_ref().map(|p| p.0.clone());
            d.proved_under = proof.as_ref().and_then(|p| p.1.clone()).map(|x| x.into_iter().collect());
            let lines = self.responsible(&k.view, j, &|t| extra_of(&built, t, &origin), adds, &k);
            c.hangs.extend(j.hangs_on(&k.view));
            kept.push((d, lines, assurance));
        }
        let rank = |a: &str| match a {
            "proved" => 2,
            "checked" => 1,
            _ => 0,
        };
        let best = kept.iter().map(|x| rank(x.2)).max().unwrap_or(0);
        c.assurance = ["unresolved", "checked", "proved"][best];
        for (d, lines, a) in kept.into_iter().filter(|x| rank(x.2) == best) {
            let _ = a;
            if c.proved_under.is_none() {
                c.proved_under = d.proved_under.as_ref().map(report::assignment_text);
            }
            c.lines.extend(lines);
            c.contradictions.push(d);
        }
        if search && c.assurance == "unresolved" {
            self.by_cases(&k, &texts, &origin, adds, &mut c).map_err(kerr)?;
        }
        Ok(c)
    }

    /// A requirement constraint's violation, said as the claim line that does not hold.
    fn requirement(&self, d: &mut VDiag, constraint: &str) {
        if let Some(l) = self.reqs.get(constraint).map(|&k| &self.lines[k]) {
            d.message_from = None;
            d.message = format!("the claim line `{}` ({} line {}) does not hold under the hypothesis", l.text, l.claim_set, l.line);
        }
    }

    /// A case that the witness search found untenable without covering it (spec 6.4): every combination of candidates
    /// of the entity-valued unknowns its contradictions hang on is tried, each unknown read as that candidate in the
    /// kind view, at most `MAX_SPLIT` combinations. One that has a witness free of contradictions makes the case tenable.
    /// When each ends in a contradiction that holds whatever the witness, the case is untenable, `checked`, and the
    /// lines responsible are those of every combination's contradictions. Otherwise it stays `unresolved`. The
    /// combinations are tried in the order of the candidates as declared, so nothing depends on any stored witness.
    fn by_cases(
        &self,
        k: &crate::kind::Kinds,
        texts: &[String],
        origin: &[usize],
        adds: &[&Add],
        c: &mut Case,
    ) -> Result<(), loreproof_kernel::Error> {
        let view = &k.view;
        let entity_unknown = |n: &str| {
            view.sym(n).is_some_and(|k| !crate::open::is_choice(view, k) && matches!(view.syms()[k].dom, loreproof_kernel::Dom::Set(_)))
        };
        let first: BTreeSet<String> =
            c.contradictions.iter().flat_map(|d| d.hangs_on.iter().cloned()).filter(|n| entity_unknown(n)).collect();
        if first.is_empty() {
            return Ok(());
        }
        let candidates = |n: &str| -> Vec<String> {
            let k = view.sym(n).expect("a declared unknown");
            view.syms()[k].dom.values().map(|v| view.val(view.syms()[k].ty, v)).collect()
        };
        let all = |_: &Violation| true;
        // A worklist of partial assignments; each is split on the unknowns its contradictions still hang on.
        let mut todo: Vec<BTreeMap<String, String>> = vec![BTreeMap::new()];
        let mut split: Vec<String> = first.into_iter().collect();
        let (mut tried, mut lines, mut closed) = (0usize, BTreeSet::new(), vec![]);
        let mut every_free = true;
        while let Some(fixed) = todo.pop() {
            let open: Vec<&String> = split.iter().filter(|u| !fixed.contains_key(*u)).collect();
            if let Some(u) = open.first() {
                for v in candidates(u).into_iter().rev() {
                    let mut f = fixed.clone();
                    f.insert((*u).clone(), v);
                    todo.push(f);
                }
                continue;
            }
            tried += 1;
            if tried > MAX_SPLIT {
                return Ok(());
            }
            let stmts: Vec<loreproof_kernel::syntax::Located> = view
                .statements()
                .iter()
                .map(|l| loreproof_kernel::syntax::Located { stmt: fix_stmt(&l.stmt, &fixed), at: l.at.clone() })
                .collect();
            let fv = View::new(stmts)?;
            let none = |_: &Violation| false;
            let f =
                Search { view: &fv, start: &c.witness, fixed: &Witness::new(), hard: &all, soft: &none, budget: settings::search_budget() }
                    .run()?;
            let mut w = f.witness.clone();
            for k in crate::open::unknowns(&fv) {
                let u = &fv.syms()[k];
                w.entry(u.name.clone()).or_insert_with(|| {
                    c.witness.get(&u.name).cloned().unwrap_or_else(|| fv.val(u.ty, u.dom.values().next().unwrap_or_default()))
                });
            }
            if f.found {
                // A completion free of contradictions: confirmed against the kind view itself.
                let mut full = w.clone();
                full.extend(fixed.clone());
                let u = just::check_hard(view, &full, &all)?;
                if u.violations.is_empty() && (u.counts.is_some() || view.choices().is_empty()) {
                    c.tenable = true;
                    c.witness = full;
                    c.contradictions.clear();
                    c.lines.clear();
                    c.assurance = "unresolved";
                    return Ok(());
                }
            }
            let u = just::check_hard(&fv, &w, &all)?;
            let fixed_texts: Vec<String> = texts.iter().map(|t| fix_symbols(t, &fixed)).collect();
            let of = |t: &str| -> Vec<usize> {
                fixed_texts
                    .iter()
                    .enumerate()
                    .filter(|(_, x)| x.trim_end_matches('.') == t)
                    .filter_map(|(k, _)| origin.get(k).copied())
                    .collect()
            };
            let reach_free = just::reach_unknowns(&fv).is_empty();
            let mut ends = false;
            let mut free = false;
            let mut more: BTreeSet<String> = BTreeSet::new();
            let mut these = BTreeSet::new();
            for v in &u.violations {
                let j = just::justify(&u.model, v.pred, v.row);
                if !j.flags.witness_dependent && (reach_free || (!j.flags.choice_dependent && joint(&j))) {
                    ends = true;
                    free |= !j.flags.choice_dependent && joint(&j);
                    these.extend(self.responsible(&fv, &j, &of, adds, k));
                } else {
                    more.extend(j.hangs_on(&fv).into_iter().filter(|n| entity_unknown(n) && !fixed.contains_key(n)));
                }
            }
            if ends {
                every_free &= free;
                lines.extend(these);
                closed.push(fixed);
            } else if !more.is_empty() {
                split.extend(more);
                todo.push(fixed);
            } else {
                return Ok(());
            }
        }
        let named: BTreeSet<&String> = closed.iter().flat_map(|f| f.keys()).collect();
        let named: Vec<&str> = named.into_iter().map(String::as_str).collect();
        c.assurance = "checked";
        c.every = every_free;
        c.lines = lines;
        c.contradictions.clear();
        c.note = format!(
            "every combination of candidates of {} ({}) was tried, and each ends in a contradiction",
            named.join(", "),
            closed.len()
        );
        Ok(())
    }

    /// The claim lines a contradiction rests on: the supposed facts among its sources (`facts` gives the claim lines of
    /// a source fact's text), the requirement it violates, and the identity lines that join a name it is about.
    fn responsible(
        &self,
        view: &View,
        j: &just::Just,
        facts: &dyn Fn(&str) -> Vec<usize>,
        adds: &[&Add],
        k: &crate::kind::Kinds,
    ) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut names: BTreeSet<String> = BTreeSet::new();
        for (i, n) in j.tree.nodes.iter().enumerate() {
            match n {
                Node::Rule { rule, .. } => {
                    let name = &view.preds()[view.rules()[*rule].head.pred].name;
                    out.extend(self.reqs.get(k.original(name)));
                }
                Node::Fact { sources, .. } => {
                    for s in sources {
                        out.extend(facts(&view.atom(s)));
                    }
                }
                _ => {}
            }
            let text = match &j.sym[i] {
                Sym::Atom(a) | Sym::Absent(a) => view.atom(a),
                Sym::Guard(_) => j.text(view, i),
            };
            names.extend(k.plain(&text).split(['(', ')', ',', ' ']).map(str::to_string));
        }
        let rep = |x: &str| view.ent(x).map(|k| view.entities()[k].0.clone());
        for a in adds {
            if let Some(rest) = a.text.strip_prefix("same ") {
                let (x, y) = rest.trim_end_matches('.').split_once(" = ").unwrap_or(("", ""));
                if [x, y].iter().any(|n| rep(n).is_some_and(|r| names.contains(&r))) {
                    out.insert(a.line);
                }
            }
        }
        out
    }

    /// Whether the statements `texts`, added together, violate nothing under the witness every search starts from, under
    /// every reachable choice combination.
    pub fn clean_together(&self, texts: &[String]) -> bool {
        let mut built = self.base.clone();
        if built.add_text(texts).is_err() {
            return false;
        }
        let Ok(view) = built.view() else { return false };
        let mut w = self.start.clone();
        for u in crate::open::unknowns(&view).map(|k| &view.syms()[k]) {
            w.entry(u.name.clone()).or_insert_with(|| view.val(u.ty, u.dom.values().next().unwrap_or_default()));
        }
        just::check_hard(&view, &w, &just::is_world)
            .is_ok_and(|u| u.violations.is_empty() && (u.counts.is_some() || view.choices().is_empty()))
    }

    /// The hypothesis of one statement asserted alone (a claim line's fact, spec 6.2 `refuted`): `text` is kernel text.
    pub fn judge_text(&self, text: &str) -> Tenability {
        let mut t = self.blank(&[]);
        // First the fast way: the fact added to the continuity's kind view, searched from the space's witness. Tenable
        // there is tenable (that view is the hypothesis's kind view); anything else is judged in full below.
        let quick = self
            .base_kinds
            .get_or_init(|| {
                let own: View;
                let v: &View = match self.src {
                    Some(v) => v,
                    None => {
                        let mut b = self.base.clone();
                        own = b.view().ok()?;
                        &own
                    }
                };
                // The view without its expectations: an expectation is a constraint `expect_N_M`, a reserved name.
                let world = |s: &loreproof_kernel::syntax::Stmt| {
                    !matches!(s, loreproof_kernel::syntax::Stmt::Constraint(n, ..) if n.starts_with("expect_"))
                };
                (just::combinations(v) <= just::exact()).then(|| crate::kind::kinds_where(v, &world).ok()).flatten().filter(|k| k.exact)
            })
            .as_ref()
            .and_then(|k| {
                let stmt = loreproof_kernel::syntax::parse_view("claim", text.as_bytes()).ok()?;
                let kv = k.view.with(stmt).ok()?;
                let all = |_: &Violation| true;
                let none = |_: &Violation| false;
                let f = Search {
                    view: &kv,
                    start: &self.start,
                    fixed: &Witness::new(),
                    hard: &all,
                    soft: &none,
                    budget: settings::search_budget(),
                }
                .run()
                .ok()?;
                Some(f.found)
            });
        if quick == Some(true) {
            t.status = "tenable".into();
            return t;
        }
        let add = Add { text: text.to_string(), line: usize::MAX };
        match self.case(&[&add], &self.start, true, false) {
            Err(msg) => t.note = msg,
            Ok(c) if c.tenable => {
                t.status = "tenable".into();
                t.unsupported = c.unsupported;
            }
            Ok(c) => {
                t.status = "untenable".into();
                t.every_combination = c.every;
                t.hangs = c.hangs.iter().cloned().collect();
                t.assurance = Some(match c.assurance {
                    "unresolved" => "unresolved".to_string(),
                    a => format!("{a} under the hypothesis"),
                });
                for d in &c.contradictions {
                    t.contradictions.push(format!("{}: {}", d.violation, d.message_text()));
                    if c.assurance == "proved" && d.proved_under.is_none() {
                        t.certificates.extend(d.certificate.clone());
                    }
                }
                t.note = c.note;
            }
        }
        t
    }

    /// `suppose`: the hypothesis of the named claim sets.
    pub fn suppose(&self, which: &[usize]) -> Tenability {
        self.judge(which, None, None, true)
    }

    /// Every case combination of a hypothesis that is tenable on its own, judged one by one (for `suppose --query`,
    /// which answers what holds under each of them).
    pub fn tenable_cases(&self, which: &[usize]) -> Vec<Tenability> {
        let lists = self.case_lists(which);
        let total: usize = lists.iter().map(|l| l.len()).product();
        if total <= 1 || total > max_cases() {
            let t = self.suppose(which);
            return if t.tenable() { vec![t] } else { vec![] };
        }
        let mut combos: Vec<Vec<usize>> = vec![vec![]];
        for l in &lists {
            combos = combos.iter().flat_map(|c| (0..l.len()).map(move |k| [c.clone(), vec![k]].concat())).collect();
        }
        combos
            .into_iter()
            .filter_map(|c| {
                let t = self.judge_only(which, &c);
                t.tenable().then_some(t)
            })
            .collect()
    }

    /// A report on a hypothesis not yet judged.
    fn blank(&self, which: &[usize]) -> Tenability {
        Tenability {
            claim_sets: which.iter().map(|&s| self.names[s].clone()).collect(),
            continuity: self.cont.clone(),
            status: "not evaluated".into(),
            assurance: None,
            lines: vec![],
            contradictions: vec![],
            certificates: vec![],
            unsupported: vec![],
            cases: 1,
            note: String::new(),
            witness: None,
            combo: None,
            every_combination: false,
            hangs: vec![],
        }
    }

    /// One case combination of a hypothesis alone.
    fn judge_only(&self, which: &[usize], combo: &[usize]) -> Tenability {
        let lists = self.case_lists(which);
        let mut adds: Vec<&Add> = which.iter().flat_map(|&s| self.sets[s].fixed.iter()).collect();
        adds.extend(lists.iter().zip(combo).flat_map(|(l, &k)| l[k].iter()));
        let mut t = self.blank(which);
        match self.case(&adds, &self.start, true, true) {
            Ok(c) if c.tenable => {
                t.status = "tenable".into();
                t.combo = Some(combo.to_vec());
                t.witness = Some(c.witness);
            }
            Ok(_) => t.status = "untenable".into(),
            Err(m) => {
                t.status = "not evaluated".into();
                t.note = m;
            }
        }
        t
    }

    /// The statements of a hypothesis's tenable case (or of its first case when none is), as kernel text with labels:
    /// what `suppose --query` adds to the view.
    pub fn statements(&self, which: &[usize], t: &Tenability) -> Vec<(String, String)> {
        let lists = self.case_lists(which);
        let combo = t.combo.clone().unwrap_or_else(|| vec![0; lists.len()]);
        let mut adds: Vec<&Add> = which.iter().flat_map(|&s| self.sets[s].fixed.iter()).collect();
        adds.extend(lists.iter().zip(&combo).flat_map(|(l, &k)| l[k].iter()));
        let mut out: Vec<(String, String)> = vec![];
        for a in adds {
            if !out.iter().any(|x| x.0 == a.text) {
                let l = &self.lines[a.line];
                out.push((a.text.clone(), format!("claim set {} line {}, supposed", l.claim_set, l.line)));
            }
        }
        out
    }
}

/// A continuity's view without expectations (no world constraint reads them), and a witness for it found from nothing
/// (`search::from_nothing`, never the stored one), with whether it is free of world violations: what hypotheses and
/// feasibility searches start from.
pub fn fresh(canon: &Canon, cont: &str) -> Option<Fresh> {
    just::timed("fresh witnesses", || fresh_(canon, cont))
}

/// What `fresh` gives: the view, the witness, and whether it is free of world violations.
pub type Fresh = (View, Witness, bool);

/// `fresh` for a continuity's view as loaded (with its expectations, which no world constraint reads and which the
/// search, counting world violations only, does not count): the witness, and whether it is free of world violations.
pub fn fresh_in(view: &View) -> Option<(Witness, bool)> {
    just::timed("fresh witnesses", || {
        let f = crate::search::from_nothing(view, &Witness::new(), &just::is_world, settings::search_budget()).ok()?;
        let w = if f.witness.is_empty() { crate::search::canonical(view, false).unwrap_or_default() } else { f.witness };
        Some((w, f.found))
    })
}

fn fresh_(canon: &Canon, cont: &str) -> Option<Fresh> {
    let mut b = canon.build(cont, false, &BTreeSet::new());
    let view = b.view().ok()?;
    let (found, w) = {
        let f = crate::search::from_nothing(&view, &Witness::new(), &just::is_world, settings::search_budget()).ok()?;
        (f.found, f.witness)
    };
    let w = if w.is_empty() { crate::search::canonical(&view, false).unwrap_or_default() } else { w };
    Some((view, w, found))
}

/// One dispute (spec 6.4): claim sets connected by the clashes among them, with the families they form.
#[derive(Debug, Serialize)]
pub struct Dispute {
    pub claim_sets: Vec<String>,
    /// The maximal sets of this dispute's claim sets that are tenable together, when computed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub families: Option<Vec<Vec<String>>>,
    /// Whether the families are exact: computed while the dispute has at most `max_family()` claim sets.
    pub exact: bool,
}

/// What `accounts` reports for a continuity (spec 6.4).
#[derive(Debug, Serialize)]
pub struct Accounts {
    pub continuity: String,
    pub singles: Vec<Tenability>,
    /// The pairs of claim sets each tenable alone that cannot be true together, with the lines that clash.
    pub pairs: Vec<Tenability>,
    /// The disputes: claim sets grouped by the clashes that connect them, each with its own families.
    pub disputes: Vec<Dispute>,
    /// The pairs of claim sets each tenable alone whose hypothesis was not evaluated or unresolved: neither a clash nor a
    /// compatibility, and in no dispute (spec 6.4).
    pub undecided: Vec<Tenability>,
    /// Claim sets tenable alone that clash with nothing: compatible with every family of every dispute.
    pub compatible_with_all: Vec<String>,
    /// Claim sets tenable alone that clash with nothing decided, but with a pair among `undecided`.
    pub not_decided: Vec<String>,
    pub notes: Vec<String>,
    /// How many hypothesis views were built and judged.
    pub hypotheses_judged: usize,
}

/// The most combinations of families, one from each dispute, tried to confirm that the disputes are independent.
const MAX_COMBINATIONS: usize = 4096;

/// `accounts`: each claim set alone, the pairs that cannot be true together, and the families of each dispute
/// (spec 6.4).
pub fn accounts(canon: &Canon, cont: &str) -> Result<Accounts, String> {
    let mut sp = Space::new(canon, cont)?;
    sp.budget = max_hypotheses();
    let sp = sp;
    let n = sp.names.len();
    let singles: Vec<Tenability> = (0..n).map(|i| sp.suppose(&[i])).collect();
    let ok: Vec<usize> = (0..n).filter(|&i| singles[i].tenable()).collect();
    let mut notes = vec![];
    let mut memo: BTreeMap<Vec<usize>, Tenability> = BTreeMap::new();
    for &i in &ok {
        memo.insert(vec![i], singles[i].clone());
    }
    // A set's hypothesis, from the witness of a tenable subset it contains when there is one.
    let judge = |memo: &mut BTreeMap<Vec<usize>, Tenability>, set: &[usize]| -> Tenability {
        if let Some(t) = memo.get(set) {
            return t.clone();
        }
        // With monotonicity, a tenable superset's witness and case serve the set: one check, no search.
        if sp.monotone {
            let sup = memo
                .iter()
                .find(|(k, t)| t.tenable() && set.iter().all(|x| k.contains(x)) && k.len() > set.len())
                .map(|(k, t)| (k.clone(), t.clone()));
            if let Some((k, t)) = sup {
                let combo = restrict(&sp, &k, t.combo.as_deref().unwrap_or_default(), set);
                let v = sp.judge(set, t.witness.as_ref(), Some(&combo), false);
                if v.tenable() {
                    memo.insert(set.to_vec(), v.clone());
                    return v;
                }
            }
        }
        let start = memo
            .iter()
            .filter(|(k, t)| t.tenable() && k.iter().all(|x| set.contains(x)))
            .max_by_key(|(k, _)| k.len())
            .and_then(|(_, t)| t.witness.clone());
        let t = sp.judge(set, start.as_ref(), None, true);
        memo.insert(set.to_vec(), t.clone());
        t
    };
    // Every claim set tenable alone, supposed together first: when that is tenable and adding a set can only add
    // contradictions, its witness settles every pair with a check each.
    if sp.monotone && ok.len() > 2 {
        judge(&mut memo, &ok);
    }
    let mut pairs = vec![];
    let mut undecided_pairs = vec![];
    let mut clashes: Vec<Vec<usize>> = vec![];
    // A pair that was not evaluated, or whose search ran out, is neither a clash nor a compatibility: it is listed apart
    // and joins no dispute (spec 6.4).
    let mut open_pair: BTreeSet<usize> = BTreeSet::new();
    for (a, &i) in ok.iter().enumerate() {
        for &k in &ok[a + 1..] {
            let t = judge(&mut memo, &[i, k]);
            if t.tenable() {
                continue;
            }
            if t.decided() {
                clashes.push(vec![i, k]);
                pairs.push(t);
            } else {
                open_pair.extend([i, k]);
                undecided_pairs.push(t);
            }
        }
    }
    let alone = |status: &str| -> Vec<&str> { (0..n).filter(|&i| singles[i].status == status).map(|i| sp.names[i].as_str()).collect() };
    let (untenable, unevaluated) = (alone("untenable"), alone("not evaluated"));
    if !untenable.is_empty() || !unevaluated.is_empty() {
        let mut why = vec![];
        if !untenable.is_empty() {
            why.push(format!("{} cannot be true even alone", untenable.join(", ")));
        }
        if !unevaluated.is_empty() {
            why.push(format!("{} could not be evaluated", unevaluated.join(", ")));
        }
        notes.push(format!("pairs and families are formed only from claim sets each tenable alone; {}", why.join("; ")));
    }
    // Disputes: the claim sets connected by clashes (sets that cannot be true together), starting from the pairs. A
    // clash among three or more that are pairwise compatible shows when one family from each group fails together: its
    // smallest failing part joins the groups it touches, and the families are computed again.
    let mut groups: Vec<Vec<usize>> = components(&ok, &clashes);
    let mut fams: BTreeMap<Vec<usize>, Option<Vec<Vec<usize>>>> = BTreeMap::new();
    let mut unverified = false;
    let mut undecided: Vec<String> = vec![];
    let names = |xs: &[usize]| -> Vec<String> { xs.iter().map(|&i| sp.names[i].clone()).collect() };
    loop {
        for g in &groups {
            if !fams.contains_key(g) {
                // Families are exact only when every hypothesis they rest on was decided: one that is unresolved or not
                // evaluated is not known to be untenable, so the group gets singles and pairs only.
                let mut decided = true;
                let f = group_families(&sp, g, &mut |s| {
                    let t = judge(&mut memo, s);
                    decided &= t.decided();
                    t.tenable()
                });
                // Out of hypotheses to judge before the families were found: singles and pairs only, and why.
                if f.is_none() && sp.judged.get() >= sp.budget {
                    decided = false;
                }
                if !decided {
                    undecided.push(names(g).join(", "));
                }
                fams.insert(g.clone(), f.filter(|_| decided));
            }
        }
        // One family from each group whose families are known, every combination.
        let known: Vec<&Vec<Vec<usize>>> = groups.iter().filter_map(|g| fams[g].as_ref()).collect();
        if known.len() < groups.len() {
            unverified = true;
        }
        let total = known.iter().try_fold(1usize, |t, f| t.checked_mul(f.len()).filter(|&t| t <= MAX_COMBINATIONS));
        let Some(total) = total else {
            unverified = true;
            break;
        };
        let mut failing = None;
        for c in 0..total {
            let mut set: Vec<usize> = vec![];
            let mut k = c;
            for f in &known {
                set.extend(&f[k % f.len()]);
                k /= f.len();
            }
            set.sort();
            if set.len() > 1 {
                let t = judge(&mut memo, &set);
                if !t.decided() {
                    unverified = true;
                } else if !t.tenable() {
                    failing = Some(set);
                    break;
                }
            }
        }
        let Some(set) = failing else { break };
        // The smallest failing part: drop each claim set in turn while what is left still fails.
        let mut m = set;
        let mut i = 0;
        while i < m.len() && m.len() > 2 {
            let mut t = m.clone();
            t.remove(i);
            if judge(&mut memo, &t).tenable() {
                i += 1;
            } else {
                m = t;
            }
        }
        clashes.push(m);
        let next = components(&ok, &clashes);
        if next == groups {
            // Adding a claim set removed a contradiction somewhere (not monotone): the grouping cannot be confirmed.
            unverified = true;
            break;
        }
        groups = next;
    }
    let mut disputes = vec![];
    let mut compatible_with_all = vec![];
    let mut not_decided = vec![];
    for g in &groups {
        if g.len() == 1 && open_pair.contains(&g[0]) {
            not_decided.push(sp.names[g[0]].clone());
            continue;
        }
        if g.len() == 1 {
            compatible_with_all.push(sp.names[g[0]].clone());
            continue;
        }
        let f = fams.get(g).cloned().flatten();
        disputes.push(Dispute { claim_sets: names(g), exact: f.is_some(), families: f.map(|fs| fs.iter().map(|f| names(f)).collect()) });
    }
    undecided.sort();
    undecided.dedup();
    if !undecided.is_empty() {
        notes.push(format!(
            "families are not reported for {}: a hypothesis they rest on is unresolved or not evaluated, so it is not known which of those claim sets can be true together; only singles and pairs are reported",
            undecided.join("; ")
        ));
    }
    let big: Vec<String> =
        disputes.iter().filter(|d| !d.exact && !undecided.contains(&d.claim_sets.join(", "))).map(|d| d.claim_sets.join(", ")).collect();
    if !big.is_empty() {
        let limit = if sp.monotone { max_family() } else { max_exhaustive() };
        let why = if sp.monotone {
            String::new()
        } else {
            format!(
                "; identity lines, a closure over a supposed predicate or an unreachable statement mean that adding a claim set may remove a contradiction, so every subset is tried, which is done only up to {} claim sets", max_exhaustive()
            )
        };
        notes.push(format!(
            "families are computed exactly only while a dispute has at most {limit} claim sets{why}; for {} only singles and pairs are reported",
            big.join("; ")
        ));
    }
    if !not_decided.is_empty() {
        notes.push(format!(
            "{} clash with nothing that was decided, but a hypothesis with another claim set was not evaluated or its search ran out (listed apart): whether they are compatible with every family is not decided",
            not_decided.join(", ")
        ));
    }
    if sp.judged.get() >= sp.budget {
        notes.push(format!(
            "the limit of {} hypotheses judged by one command was reached: what was not judged is reported as not evaluated, and a dispute whose families needed more gets singles and pairs only",
            sp.budget
        ));
    }
    if unverified {
        notes.push(format!(
            "the disputes were not confirmed independent of one another: that needs every combination of their families, at most {MAX_COMBINATIONS}"
        ));
    }
    notes.push(format!(
        "families are computed per dispute: claim sets grouped by the clashes that connect them, each group's families on their own; {} claim set(s) clash with nothing and are compatible with every family. The grouping depends on how the sources were divided into claim sets",
        compatible_with_all.len()
    ));
    if disputes.iter().all(|d| d.exact) {
        notes.push(format!(
            "families computed exactly (every dispute has at most {} claim sets); a claim set whose hypothesis is unresolved or not evaluated counts as not tenable",
            if sp.monotone { max_family() } else { max_exhaustive() }
        ));
    }
    Ok(Accounts {
        continuity: cont.into(),
        singles,
        pairs,
        undecided: undecided_pairs,
        disputes,
        compatible_with_all,
        not_decided,
        notes,
        hypotheses_judged: sp.judged.get(),
    })
}

/// The groups of claim sets that some clash connects: connected components of `ok` under the clashes, each sorted, in
/// order of their smallest member.
fn components(ok: &[usize], clashes: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut parent: BTreeMap<usize, usize> = ok.iter().map(|&i| (i, i)).collect();
    fn root(p: &BTreeMap<usize, usize>, mut x: usize) -> usize {
        while p[&x] != x {
            x = p[&x];
        }
        x
    }
    for c in clashes {
        for w in c.windows(2) {
            let (a, b) = (root(&parent, w[0]), root(&parent, w[1]));
            parent.insert(a.max(b), a.min(b));
        }
    }
    let mut by: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &i in ok {
        by.entry(root(&parent, i)).or_default().push(i);
    }
    by.into_values().collect()
}

/// The families of one group of claim sets: the maximal subsets tenable together. Exact while the group has at most
/// `max_family()` claim sets (when adding a claim set can only add contradictions: the cliques of the compatibility
/// graph, shrunk until tenable) or `max_exhaustive()` (otherwise: every subset); `None` beyond.
fn group_families(sp: &Space, g: &[usize], tenable: &mut dyn FnMut(&[usize]) -> bool) -> Option<Vec<Vec<usize>>> {
    if g.len() == 1 {
        return Some(vec![g.to_vec()]);
    }
    if sp.monotone {
        if g.len() > max_family() {
            return None;
        }
        let mut compatible: BTreeSet<(usize, usize)> = BTreeSet::new();
        for (a, &i) in g.iter().enumerate() {
            for &k in &g[a + 1..] {
                if tenable(&[i, k]) {
                    compatible.insert((i, k));
                }
            }
        }
        let spent = || sp.judged.get() >= sp.budget;
        return families_monotone(g, &compatible, tenable, &spent);
    }
    if g.len() > max_exhaustive() {
        return None;
    }
    let mut found: Vec<Vec<usize>> = vec![];
    for mask in 1u32..(1 << g.len()) {
        let set: Vec<usize> = (0..g.len()).filter(|i| mask & (1 << i) != 0).map(|i| g[i]).collect();
        if sp.judged.get() >= sp.budget {
            return None;
        }
        if tenable(&set) {
            found.push(set);
        }
    }
    Some(maximal(found))
}

/// The case combination of `set` that `combo` (one of `k`'s) chooses for the lines `set` shares with `k`.
fn restrict(sp: &Space, k: &[usize], combo: &[usize], set: &[usize]) -> Vec<usize> {
    let mut at = 0;
    let mut by: BTreeMap<usize, &[usize]> = BTreeMap::new();
    for &s in k {
        let n = sp.sets[s].cases.len();
        by.insert(s, combo.get(at..at + n).unwrap_or_default());
        at += n;
    }
    set.iter().flat_map(|s| by.get(s).map(|x| x.to_vec()).unwrap_or_default()).collect()
}

/// The maximal sets among some sets, sorted.
fn maximal(mut sets: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    sets.sort_by_key(|s| std::cmp::Reverse(s.len()));
    let mut out: Vec<Vec<usize>> = vec![];
    for s in sets {
        if !out.iter().any(|f| s.iter().all(|x| f.contains(x))) {
            out.push(s);
        }
    }
    out.sort();
    out
}

/// Families when adding a claim set can only add contradictions: every tenable set is a clique of the compatibility
/// graph (its pairs are tenable), so the maximal cliques (Bron-Kerbosch) are tried, and a clique that is not tenable
/// gives way to its subsets one element smaller, until tenable ones are found.
fn families_monotone(
    ok: &[usize],
    compatible: &BTreeSet<(usize, usize)>,
    tenable: &mut dyn FnMut(&[usize]) -> bool,
    spent: &dyn Fn() -> bool,
) -> Option<Vec<Vec<usize>>> {
    let adj = |a: usize, b: usize| compatible.contains(&(a.min(b), a.max(b)));
    let mut cliques: Vec<Vec<usize>> = vec![];
    fn bk(r: Vec<usize>, mut p: Vec<usize>, mut x: Vec<usize>, adj: &dyn Fn(usize, usize) -> bool, out: &mut Vec<Vec<usize>>) {
        if p.is_empty() && x.is_empty() {
            out.push(r);
            return;
        }
        while let Some(v) = p.first().copied() {
            let mut r2 = r.clone();
            r2.push(v);
            r2.sort();
            let p2 = p.iter().copied().filter(|&u| u != v && adj(u, v)).collect();
            let x2 = x.iter().copied().filter(|&u| adj(u, v)).collect();
            bk(r2, p2, x2, adj, out);
            p.retain(|&u| u != v);
            x.push(v);
        }
    }
    bk(vec![], ok.to_vec(), vec![], &adj, &mut cliques);
    let mut found: Vec<Vec<usize>> = vec![];
    let mut tried: BTreeSet<Vec<usize>> = BTreeSet::new();
    let mut todo: Vec<Vec<usize>> = cliques;
    todo.sort();
    while let Some(s) = todo.pop() {
        // Out of hypotheses to judge: the caller sees an undecided one and reports singles and pairs only.
        if spent() {
            return None;
        }
        if s.is_empty() || !tried.insert(s.clone()) || found.iter().any(|f| s.iter().all(|x| f.contains(x))) {
            continue;
        }
        if s.len() <= 2 || tenable(&s) {
            found.push(s);
            continue;
        }
        for k in 0..s.len() {
            let mut t = s.clone();
            t.remove(k);
            todo.push(t);
        }
    }
    Some(maximal(found))
}

/// The claim sets named on the command line, as indices of the space; an unknown name is an error.
pub fn resolve(sp: &Space, names: &[String]) -> Result<Vec<usize>, String> {
    let mut out = vec![];
    for n in names {
        let i = sp.index(n).ok_or_else(|| format!("{n} is not a claim set of {}", sp.cont))?;
        if !out.contains(&i) {
            out.push(i);
        }
    }
    out.sort();
    Ok(out)
}

/// The claim lines (indices into `Space::lines`) behind a source fact's text in a hypothesis view: the statements added
/// with `add_text`, by their origin.
fn extra_of(built: &Built, text: &str, origin: &[usize]) -> Vec<usize> {
    built
        .facts
        .get(text)
        .into_iter()
        .flatten()
        .filter_map(|o| if let Origin::Extra(k) = o { origin.get(*k).copied() } else { None })
        .collect()
}

/// The most combinations of candidates tried to settle a case by cases (spec 6.4).
const MAX_SPLIT: usize = 4096;

/// A term with each unknown of `fixed` read as its candidate.
fn fix_term(t: &Term, fixed: &BTreeMap<String, String>) -> Term {
    match t {
        Term::Sym(u) => fixed.get(u).map_or_else(|| t.clone(), |v| Term::Ent(v.clone())),
        _ => t.clone(),
    }
}

/// A statement with each unknown of `fixed` read as its candidate: in facts, and in constraint and `unreachable`
/// bodies (rules hold no unknowns).
pub(crate) fn fix_stmt(st: &Stmt, fixed: &BTreeMap<String, String>) -> Stmt {
    let atom = |a: &Atom| Atom { pred: a.pred.clone(), args: a.args.iter().map(|t| fix_term(t, fixed)).collect() };
    let body = |b: &[Lit]| -> Vec<Lit> {
        b.iter()
            .map(|l| match l {
                Lit::Pos(a) => Lit::Pos(atom(a)),
                Lit::Neg(a) => Lit::Neg(atom(a)),
                Lit::Guard(x, op, y) => {
                    let side = |s: &[(i64, Term)]| s.iter().map(|(k, t)| (*k, fix_term(t, fixed))).collect();
                    Lit::Guard(side(x), *op, side(y))
                }
            })
            .collect()
    };
    match st {
        Stmt::Fact(a) => Stmt::Fact(atom(a)),
        Stmt::Constraint(n, vs, b) => Stmt::Constraint(n.clone(), vs.clone(), body(b)),
        Stmt::Unreachable(n, vs, b) => Stmt::Unreachable(n.clone(), vs.clone(), body(b)),
        other => other.clone(),
    }
}

/// The canonical text of a statement given as text, with each unknown of `fixed` read as its candidate.
fn fix_symbols(text: &str, fixed: &BTreeMap<String, String>) -> String {
    match loreproof_kernel::syntax::parse_view("fix", text.as_bytes()) {
        Ok(ls) => ls.iter().map(|l| fix_stmt(&l.stmt, fixed).text()).collect::<Vec<_>>().join(" "),
        Err(_) => text.to_string(),
    }
}

/// Whether every fact a justification uses has a source stated without any unknown or choice: then, with neither of the
/// explainer's flags set, it holds under every witness and every combination together.
fn joint(j: &just::Just) -> bool {
    j.tree.nodes.iter().all(|n| match n {
        Node::Fact { sources, .. } => sources.iter().any(|s| !just::has_sym(s)),
        _ => true,
    })
}

/// An atom's arguments read in the view with the choices of assignment `a` replaced by their values (`just::fixed_view`):
/// a choice becomes its value, an unknown keeps its name (renumbered in the fixed view).
fn fixed_args(view: &View, fv: &View, args: &[loreproof_kernel::T], a: &just::Assignment) -> Vec<loreproof_kernel::T> {
    use loreproof_kernel::T;
    args.iter()
        .map(|t| match *t {
            T::Sym(k, n) => {
                let name = &view.syms()[k].name;
                match a.iter().find(|(c, _)| c == name) {
                    Some((_, v)) => match v.parse::<i64>() {
                        Ok(x) => T::Const(x.saturating_add(n)),
                        Err(_) => fv.ent(v).map_or(*t, |e| T::Const(e as i64)),
                    },
                    None => fv.sym(name).map_or(*t, |k2| T::Sym(k2, n)),
                }
            }
            other => other,
        })
        .collect()
}
