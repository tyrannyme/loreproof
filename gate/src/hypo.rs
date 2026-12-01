//! Hypotheses (system spec 16): what follows if claim sets were true. The hypothesis view of claim sets `S1, ..., Sn`
//! in continuity `C` is `C`'s view (without expectations, which are not world constraints) plus their content read as
//! if asserted: plain lines over base predicates as facts, with the alleged entities the claim sets declare; identity
//! lines as `same` statements; a `not atom` line, and a plain line over a derived predicate, as requirements (a
//! constraint that the atom does not, or does, hold); `or` and `if` lines by trying their cases, at most `MAX_CASES`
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
use loreproof_kernel::check::View;
use loreproof_kernel::syntax::Atom;
use loreproof_kernel::{Model, Node, Violation};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

/// The most case combinations of `or` and `if` lines tried for one hypothesis (spec 16).
pub const MAX_CASES: usize = 64;
/// Families are computed exactly up to this many claim sets (spec 16).
pub const MAX_FAMILY: usize = 16;
/// Without monotonicity (see `Space::monotone`) families are found by trying every subset, up to this many claim sets.
const MAX_EXHAUSTIVE: usize = 10;

type Witness = BTreeMap<String, String>;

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
}

/// Whether claim sets can be true together, as `suppose` and `accounts` report it (spec 16).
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
}

impl Tenability {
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
        if canon.cont(cont).is_none() {
            return Err(format!("continuity {cont} does not exist"));
        }
        let base = canon.build(cont, false, &BTreeSet::new());
        let mut b = base.clone();
        let view = b.view().map_err(|e| crate::pipeline::kernel_message(canon, &b, &e, 0))?;
        let mut prefix = "lp_hyp_".to_string();
        while view.preds.iter().any(|p| p.name.starts_with(&prefix)) {
            prefix.insert(3, 'h');
        }
        let derived = |a: &Atom| view.pred(&a.pred).is_some_and(|p| view.preds[p].derived && !view.preds[p].constraint);
        let mut sp = Space {
            canon,
            cont: cont.to_string(),
            base,
            names: vec![],
            sets: vec![],
            lines: vec![],
            reqs: BTreeMap::new(),
            start: Witness::new(),
            monotone: !just::has_unreachable(&view),
            views: std::cell::Cell::new(0),
        };
        let closed: BTreeSet<&str> = view.closures.iter().map(|c| view.preds[c.pred].name.as_str()).collect();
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
                    let cols = view.pred(&a.pred).map(|p| view.preds[p].cols.clone()).unwrap_or_default();
                    for (t, ty) in a.args.iter().zip(&cols) {
                        if let (loreproof_kernel::syntax::Term::Ent(e), loreproof_kernel::check::Ty::Sort(sort)) = (t, ty) {
                            if view.ent(e).is_none() && !cs.entities.iter().any(|x| x.0 == *e) {
                                out.push(Add { text: format!("entity {e} : {}.", view.sorts[*sort]), line: k });
                            }
                        }
                    }
                    if yes && !derived(a) {
                        if closed.contains(a.pred.as_str()) {
                            sp.monotone = false;
                        }
                        out.push(Add { text: format!("{a}."), line: k });
                        return out;
                    }
                    let name = format!("{prefix}{}", sp.reqs.len() + 1);
                    sp.reqs.insert(name.clone(), k);
                    out.push(Add { text: format!("constraint {name}() :- {}{a}.", if yes { "not " } else { "" }), line: k });
                    out
                };
                match &cl.claim {
                    Claim::Atom(a) => adds.fixed.extend(stmt(&mut sp, a, true)),
                    Claim::Not(a) => adds.fixed.extend(stmt(&mut sp, a, false)),
                    Claim::Same(a, b) => {
                        sp.monotone = false;
                        adds.fixed.push(Add { text: format!("same {a} = {b}."), line: k });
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
        let none = |_: &Violation| false;
        let f = Search {
            view: &view,
            start: &Witness::new(),
            fixed: &Witness::new(),
            hard: &just::world,
            soft: &none,
            budget: settings::search_budget(),
        }
        .run()
        .map_err(|e| crate::pipeline::kernel_message(canon, &b, &e, 0))?;
        sp.start = f.witness;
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

    /// The hypothesis of the claim sets `which` (indices), tenable or not (spec 16). The search starts from `start`, or
    /// the space's own; the case combination `prefer` is tried first; without `search`, only the start is checked.
    fn judge(&self, which: &[usize], start: Option<&Witness>, prefer: Option<&[usize]>, search: bool) -> Tenability {
        let mut t = self.blank(which);
        let lists = self.case_lists(which);
        let total = lists.iter().try_fold(1usize, |n, l| n.checked_mul(l.len()).filter(|&n| n <= MAX_CASES));
        let Some(total) = total else {
            t.note = format!("its or and if lines have more than {MAX_CASES} combinations of cases: not evaluated");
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
            match self.case(&adds, start.unwrap_or(&self.start), search) {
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
                let a = if d.unresolved { "checked: unresolved".to_string() } else { d.assurance.clone() };
                let under = c.proved_under.as_ref().filter(|_| d.certificate.is_some()).map(|u| format!(" under {u}")).unwrap_or_default();
                t.contradictions.push(format!("{case}{}: {} [{a}{under}, under the hypothesis]", d.violation, d.message));
                t.certificates.extend(d.certificate.clone().filter(|_| weakest == "proved"));
            }
        }
        t.certificates.sort();
        t.certificates.dedup();
        t.lines = lines.into_iter().map(|i| self.lines[i].clone()).collect();
        if weakest == "unresolved" {
            t.note = format!(
                "no witness without a contradiction was found within {} kernel checks (--search-budget): not a proof that the claim sets cannot be true together",
                settings::search_budget()
            );
        }
        t
    }

    /// One case combination: its view built and judged (spec 16).
    fn case(&self, adds: &[&Add], start: &Witness, search: bool) -> Result<Case, String> {
        self.views.set(self.views.get() + 1);
        let mut built = self.base.clone();
        let mut texts: Vec<String> = vec![];
        let mut origin: Vec<usize> = vec![];
        for a in adds {
            if !texts.contains(&a.text) {
                texts.push(a.text.clone());
                origin.push(a.line);
                let l = &self.lines[a.line];
                built.labels.push(format!("claim set {} line {}, supposed", l.claim_set, l.line));
            }
        }
        built.add_text(&texts).map_err(|e| format!("{} error: {}", e.code, e.msg))?;
        let view = built.view().map_err(|e| {
            format!("the hypothesis view is not well-formed: {}", crate::pipeline::kernel_message(self.canon, &built, &e, 0))
        })?;
        let kerr = |e: loreproof_kernel::Error| crate::pipeline::kernel_message(self.canon, &built, &e, 0);
        let witness = if search {
            let none = |_: &Violation| false;
            let f = Search {
                view: &view,
                start,
                fixed: &Witness::new(),
                hard: &just::contradiction,
                soft: &none,
                budget: settings::search_budget(),
            }
            .run()
            .map_err(kerr)?;
            if f.witness.is_empty() && crate::open::unknowns(&view).next().is_some() {
                start.clone()
            } else {
                f.witness
            }
        } else {
            start.clone()
        };
        // Every unknown needs a value; one the start does not give (none here) takes its domain's first.
        let mut witness = witness;
        for k in crate::open::unknowns(&view) {
            let u = &view.syms[k];
            witness.entry(u.name.clone()).or_insert_with(|| view.val(u.ty, u.dom.values()[0]));
        }
        let cert = Certifier::new(&view);
        let mut c = Case {
            tenable: false,
            assurance: "unresolved",
            lines: BTreeSet::new(),
            contradictions: vec![],
            unsupported: vec![],
            witness: witness.clone(),
            proved_under: None,
        };
        let mut seen: BTreeSet<String> = BTreeSet::new();
        // The claim lines behind each contradiction, in the order of `c.contradictions`.
        let mut responsible: Vec<BTreeSet<usize>> = vec![];
        let mut visit = |m: &Model| {
            for v in loreproof_kernel::justify::violations(m).iter().filter(|v| just::is_world(v)) {
                if !seen.insert(v.atom.clone()) {
                    continue;
                }
                let mut d = report::diagnose(self.canon, &self.cont, &built, m, &cert, v, 0);
                if let Some(l) = self.reqs.get(&v.constraint).map(|&k| &self.lines[k]) {
                    d.message = format!("the claim line `{}` ({} line {}) does not hold under the hypothesis", l.text, l.claim_set, l.line);
                }
                if just::contradiction(m, v) {
                    let j = just::justify(m, v.pred, v.row);
                    responsible.push(self.responsible(&built, &view, &j, &origin, adds));
                    if d.proved_under.is_some() && c.proved_under.is_none() {
                        c.proved_under = d.proved_under.as_ref().map(report::assignment_text);
                    }
                    c.contradictions.push(d);
                } else if c.unsupported.len() < 20 {
                    c.unsupported.push(format!("{}: {}", d.violation, d.message));
                }
            }
        };
        if view.choices().is_empty() || just::combinations(&view) > just::EXACT {
            let u = just::check_kind(&view, &witness, &just::contradiction).map_err(kerr)?;
            visit(&u.model);
        } else {
            just::each(&view, &witness, &mut |_, m, reachable| {
                if reachable {
                    visit(m);
                }
                Ok(())
            })
            .map_err(kerr)?;
        }
        c.tenable = c.contradictions.is_empty();
        c.assurance = if c.contradictions.iter().any(|d| d.certificate.is_some()) {
            "proved"
        } else if c.contradictions.iter().any(|d| !d.witness_dependent) {
            "checked"
        } else {
            "unresolved"
        };
        // With a certificate, the proved contradictions are what is shown, and their lines are the ones responsible.
        let keep = |d: &VDiag| match c.assurance {
            "proved" => d.certificate.is_some(),
            "checked" => !d.witness_dependent,
            _ => true,
        };
        let kept: Vec<bool> = c.contradictions.iter().map(keep).collect();
        for (lines, _) in responsible.into_iter().zip(&kept).filter(|x| *x.1) {
            c.lines.extend(lines);
        }
        let mut k = 0;
        c.contradictions.retain(|_| {
            k += 1;
            kept[k - 1]
        });
        c.unsupported.sort();
        Ok(c)
    }

    /// The claim lines a contradiction rests on: the supposed facts among its sources, the requirement it violates,
    /// and the identity lines that join a name it is about.
    fn responsible(&self, built: &Built, view: &View, j: &just::Just, origin: &[usize], adds: &[&Add]) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut names: BTreeSet<String> = BTreeSet::new();
        for (i, n) in j.tree.nodes.iter().enumerate() {
            match n {
                Node::Rule { rule, .. } => {
                    let name = &view.preds[view.rules[*rule].head.pred].name;
                    out.extend(self.reqs.get(name));
                }
                Node::Fact { sources, .. } => {
                    for s in sources {
                        let text = view.atom(s);
                        for o in built.facts.get(&text).into_iter().flatten() {
                            if let Origin::Extra(k) = o {
                                out.extend(origin.get(*k));
                            }
                        }
                    }
                }
                _ => {}
            }
            if let Sym::Atom(a) | Sym::Absent(a) = &j.sym[i] {
                let text = view.atom(a);
                names.extend(text.split(['(', ')', ',']).map(str::to_string));
            }
        }
        for a in adds {
            if let Some(rest) = a.text.strip_prefix("same ") {
                let (x, y) = rest.trim_end_matches('.').split_once(" = ").unwrap_or(("", ""));
                if names.contains(built.rep(x)) || names.contains(built.rep(y)) {
                    out.insert(a.line);
                }
            }
        }
        out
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
        if total <= 1 || total > MAX_CASES {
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
        }
    }

    /// One case combination of a hypothesis alone.
    fn judge_only(&self, which: &[usize], combo: &[usize]) -> Tenability {
        let lists = self.case_lists(which);
        let mut adds: Vec<&Add> = which.iter().flat_map(|&s| self.sets[s].fixed.iter()).collect();
        adds.extend(lists.iter().zip(combo).flat_map(|(l, &k)| l[k].iter()));
        let mut t = self.blank(which);
        match self.case(&adds, &self.start, true) {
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

/// What `accounts` reports for a continuity (spec 16).
#[derive(Debug, Serialize)]
pub struct Accounts {
    pub continuity: String,
    pub singles: Vec<Tenability>,
    /// The pairs of claim sets each tenable alone that cannot be true together, with the lines that clash.
    pub pairs: Vec<Tenability>,
    /// The maximal sets of claim sets that are tenable together, when computed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub families: Option<Vec<Vec<String>>>,
    pub families_exact: bool,
    pub notes: Vec<String>,
    /// How many hypothesis views were built and judged.
    pub hypotheses_judged: usize,
}

/// `accounts`: each claim set alone, the pairs that cannot be true together, and the families (spec 16).
pub fn accounts(canon: &Canon, cont: &str) -> Result<Accounts, String> {
    let sp = Space::new(canon, cont)?;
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
    // contradictions, its witness settles every pair and the one family with a check each.
    if sp.monotone && ok.len() > 2 {
        judge(&mut memo, &ok);
    }
    let mut pairs = vec![];
    let mut compatible: BTreeSet<(usize, usize)> = BTreeSet::new();
    for (a, &i) in ok.iter().enumerate() {
        for &k in &ok[a + 1..] {
            let t = judge(&mut memo, &[i, k]);
            if t.tenable() {
                compatible.insert((i, k));
            } else {
                pairs.push(t);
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
    let (families, exact) = if n > MAX_FAMILY {
        notes
            .push(format!("{n} claim sets: families are computed exactly only up to {MAX_FAMILY}, so only singles and pairs are reported"));
        (None, false)
    } else if sp.monotone {
        (Some(families_monotone(&ok, &compatible, &mut |s| judge(&mut memo, s).tenable())), true)
    } else if n <= MAX_EXHAUSTIVE {
        // Adding a set may remove a contradiction here (an identity line joins two names, a closure covers a supposed
        // fact, or an unreachable statement may rule a combination out), so every subset is tried.
        let mut tenable: Vec<Vec<usize>> = vec![];
        for mask in 1u32..(1 << n) {
            let set: Vec<usize> = (0..n).filter(|i| mask & (1 << i) != 0).collect();
            if judge(&mut memo, &set).tenable() {
                tenable.push(set);
            }
        }
        (Some(maximal(tenable)), true)
    } else {
        notes.push(format!(
            "families not computed: identity lines, a closure over a supposed predicate or an unreachable statement mean that adding a claim set may remove a contradiction, so every subset would have to be tried, which is done only up to {MAX_EXHAUSTIVE} claim sets"
        ));
        (None, false)
    };
    let fam = families.map(|fs| fs.into_iter().map(|f| f.into_iter().map(|i| sp.names[i].clone()).collect()).collect());
    if exact {
        notes.push(format!(
            "families computed exactly ({n} claim set{}, at most {MAX_FAMILY}); a claim set whose hypothesis is unresolved or not evaluated counts as not tenable",
            if n == 1 { "" } else { "s" }
        ));
    }
    Ok(Accounts { continuity: cont.into(), singles, pairs, families: fam, families_exact: exact, notes, hypotheses_judged: sp.views.get() })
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
fn families_monotone(ok: &[usize], compatible: &BTreeSet<(usize, usize)>, tenable: &mut dyn FnMut(&[usize]) -> bool) -> Vec<Vec<usize>> {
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
    maximal(found)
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
