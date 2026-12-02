//! Derived statuses (system spec 6, 8, 9, 10, 11): after every accepted contribution the gate evaluates every
//! continuity's expectations, stored proofs, claim sets and marked unknowns, and every open proposal, and updates
//! statuses: entries become `stale` or `active` again. What a submission cannot affect keeps what was found for it
//! (spec 5.6, `changes`): claim sets, sealed candidates and open proposals are searched again only when it may.
use crate::authority;
use crate::canon::Problem;
use crate::canon::{Canon, Status};
use crate::changes::{self, Changes};
use crate::claims::{self, ClaimReport};
use crate::contrib::{Claim, Contribution, Section};
use crate::just::{self, is_world, settings};
use crate::open::Marking;
use crate::pipeline::{
    load_cont, search_cont, violations_of, Affected, Applied, Checked, ContEval, Derived, EntryReasons, ExpState, Fail, Input, Narrowing,
    Outcome, ProofRec, ProposalState, Statuses, TellingRec, World, NO_MARKS,
};
use crate::prover::Certifier;
use crate::report::{self, VDiag};
use crate::search::Search;
use crate::text::{quoted, Text};
use loreproof_kernel::{Dom, Model, RAtom, View, Violation, T};
use std::collections::{BTreeMap, BTreeSet};

/// The predicates and unknowns a claim set's lines mention, and the predicates that say when it is held: what its
/// report reads (another claim set's content never enters it, spec 6.4).
fn claim_names(cs: &crate::canon::ClaimSet) -> Vec<String> {
    let mut out: Vec<String> = ["claim_from", "claim_until"].iter().map(|s| s.to_string()).collect();
    for l in &cs.lines {
        match &l.claim {
            Claim::Atom(a) | Claim::Not(a) => changes::atom_names(a, &mut out),
            Claim::Or(xs) => xs.iter().for_each(|a| changes::atom_names(a, &mut out)),
            Claim::If(c, conds) => std::iter::once(c).chain(conds.iter().map(|x| &x.1)).for_each(|a| changes::atom_names(a, &mut out)),
            Claim::Same(..) | Claim::NotSame(..) => {}
        }
    }
    out
}

/// The predicates and unknowns an open proposal's statements mention (`None`: one of them changes what everything
/// means).
fn proposal_names(canon: &Canon, entry: u32) -> Option<Vec<String>> {
    let mut out = vec![];
    for p in canon.proposals.iter().filter(|p| p.owner == entry && p.adopted.is_none()) {
        out.extend(changes::stmt_names(&p.src.stmt)?);
    }
    Some(out)
}

/// Stage 4 of the pipeline: every derived status, under the witnesses `final_check` checked. Rejects the contribution
/// (`None`) when its own proofs fail, when its claim sets or expectations break the current rules, or when it eliminates
/// every candidate of a marked unknown.
pub(crate) fn derive(world: &World, ap: &mut Applied, ck: &Checked, input: &Input, out: &mut Outcome) -> Option<Statuses> {
    let Applied { cand, me, priors, own_unks, bases, rule_problems: rp, .. } = ap;
    let me = *me;
    let mut rule_problems = std::mem::take(rp);
    let prior_in = |c: &str| priors.get(c).unwrap_or(&NO_MARKS);
    let (evals, searched, certs) = ck.parts();
    cand.witness = evals.iter().zip(searched).map(|(e, s)| (e.name.clone(), s.witness.clone())).collect();
    let changes = Changes::new(&world.canon, cand);
    // In replay between entries, what no verdict reads is left out, to be computed once at the end: the report of a
    // claim set that is not this contribution's, where its standing cannot make its entry stale (another continuity than
    // the one it was declared in, or the standing `unsettled`), and the status of another entry's proposal.
    let defer = input.replay.as_ref().is_some_and(|r| r.defer);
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
    // Found from a witness found from nothing, never from the stored one, so that `proved` or `checked` does not depend
    // on it (spec 13.1).
    let mut exp_certs: BTreeMap<(usize, usize), Option<String>> = BTreeMap::new();
    for (k, ((ev, s), cert)) in evals.iter().zip(searched).zip(certs).enumerate() {
        let u = &s.u;
        let mut canonical: Option<Option<Model>> = None;
        for &i in &ev.built.expects {
            let e = &cand.expects[i];
            if e.item.neg || u.fails(&e.name()).is_some() {
                continue;
            }
            let model = canonical
                .get_or_insert_with(|| crate::search::canonical(&ev.view, false).and_then(|w| just::check(&ev.view, &w).ok()).map(|x| x.0))
                .as_ref();
            let c = just::resolve(&ev.view, &e.item.atom).and_then(|g| expectation_certificate(cert, model, &g, &e.name()));
            exp_certs.insert((k, i), c);
        }
    }
    // The demonstrations of every continuity's expectations, and the costly parts of each continuity's statuses that
    // depend on nothing computed after them (claim reports, feasible candidates of marked unknowns): independent across
    // continuities and unknowns, so found side by side, in one pool of threads (two calls side by side would race for
    // the threads, and the one that lost would run alone). Their results are used below in order, as a serial run would.
    let (demos, prepared) = {
        let cand: &Canon = cand;
        let changes = &changes;
        enum Job {
            Prepare(usize),
            Demo(usize),
        }
        enum Done {
            Prepared(Box<Prepared>),
            Demo(Result<BTreeMap<usize, crate::demo::Found>, String>),
        }
        // The costlier jobs first, so that they start first.
        let jobs: Vec<Job> = (0..evals.len()).map(Job::Prepare).chain((0..evals.len()).map(Job::Demo)).collect();
        let done = just::par_map(&jobs, |j| match *j {
            Job::Prepare(k) => Done::Prepared(Box::new(prepare(world, cand, &evals[k], changes, me, defer, prior_in(&evals[k].name)))),
            Job::Demo(k) => {
                let certified = |i: usize| exp_certs.get(&(k, i)).is_some_and(|c| c.is_some());
                Done::Demo(just::timed("demonstration", || {
                    crate::demo::demonstrate(cand, &evals[k], &searched[k], &certified, &|o| declared(o, &evals[k].name))
                }))
            }
        });
        let (mut demos, mut prepared) = (vec![], vec![]);
        for d in done {
            match d {
                Done::Prepared(p) => prepared.push(*p),
                Done::Demo(d) => demos.push(d),
            }
        }
        (demos, prepared)
    };
    let mut found: BTreeMap<usize, crate::demo::Found> = BTreeMap::new();
    for (ev, d) in evals.iter().zip(demos) {
        match d {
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
                            hangs_note(names, &ev.view, prior_in(&ev.name), own_unks, "this contribution")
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
    for (k, (((ev, sr), cert), prep)) in evals.iter().zip(searched).zip(certs).zip(prepared).enumerate() {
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
                let d = report::diagnose(cand, &ev.name, &ev.built, m, cert, v, e.owner);
                st.note = d.message_text();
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
                let goal = e.item.atom.text();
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
        // Claim sets, inherited ones included; the declared standing is enforced where it was declared (spec 6.3).
        let Prepared { mut reports, claim_error, feasible: feas } = prep;
        if let Some(e) = claim_error {
            out.problems.push(Problem { line: 0, message: format!("in {}: the claim sets could not be evaluated: {e}", ev.name) });
        }
        reports.sort_by_key(|r| r.0);
        for (i, rep) in reports.drain(..) {
            let cs = &cand.claimsets[i];
            let holds = rep.standing_holds;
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
        // Marked entity-valued unknowns: which candidates remain feasible (spec 5.4), found in `prepare`.
        for (u, m, now, (after, open)) in feas {
            if after.is_empty() {
                rule_problems.push(Problem {
                    line: 0,
                    message: format!("in {}: no candidate of the {} unknown {} remains feasible", ev.name, m.word(), u),
                });
            }
            // A continuity this contribution creates starts from its parent's candidates; an unknown that a merged
            // continuity (or one below it) has no record of yet, from a strand's, since a fact carried from there may
            // narrow it (spec 4.4).
            let base = bases.get(&ev.name).unwrap_or(&ev.name);
            let from_strands = || {
                let strands = cand.chain(&ev.name).into_iter().flat_map(|k| cand.cont(&k).map(|x| x.merges.clone()).unwrap_or_default());
                strands.into_iter().find_map(|e| world.derived.feasible.get(&e).and_then(|f| f.get(&u)))
            };
            let before = world.derived.feasible.get(base).and_then(|f| f.get(&u)).or_else(from_strands);
            let before_open = world.derived.undecided.get(base).and_then(|f| f.get(&u)).cloned().unwrap_or_default();
            if let Some(nw) = narrowing(&ev.name, &u, m, before, &after, &before_open, &open) {
                if let Some(message) = nw.forbidden().filter(|_| !after.is_empty()) {
                    rule_problems.push(Problem { line: 0, message });
                }
                out.narrowing.push(nw);
            }
            // Recorded only while the marking now calls for it: one that a relaxation leaves unmarked is judged here
            // under its old marking, and not tracked from now on (so a rebuild from the log records the same).
            if now.protected() || now == Marking::Undecided {
                derived.feasible.entry(ev.name.clone()).or_default().insert(u.clone(), after);
                if !open.is_empty() {
                    derived.undecided.entry(ev.name.clone()).or_default().insert(u, open);
                }
            }
        }
    }
    // Telling rules (spec 11.1): the mechanical layer. This contribution's artifacts must not contain a forbidden phrase of
    // any rule in force; other entries whose artifacts do, or whose artifact a reviewer attested broken, are stale.
    let rules = cand.tellings_in_force();
    let own_texts = cand.texts.get(&me).map(Vec::as_slice).unwrap_or_default();
    let own_hits = crate::telling::hits(&rules, own_texts);
    let unread = crate::telling::unread(&rules, own_texts);
    for (path, line, rule, phrase, text) in own_hits.clone() {
        rule_problems.push(Problem {
            line: 0,
            message: format!(
                "artifact {path} line {line} contains {}, which telling rule {rule} forbids: {}",
                quoted(&phrase),
                quoted(&text)
            ),
        });
    }
    let all_read = unread.is_empty();
    rule_problems.extend(unread.into_iter().map(|message| Problem { line: 0, message }));
    if !input.texts.is_empty() && all_read {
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
        if !out.telling.is_empty() {
            out.notes.push(crate::telling::LIMIT.into());
        }
    }
    for (o, reason) in crate::telling::stale_reasons(cand, me) {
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
        return None;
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
    // Every open proposal, against the canon as it now stands (spec 9); one the submission cannot affect keeps its status.
    for (&entry, ps) in cand.open_proposals().iter().filter(|(&e, _)| !defer || e == me) {
        let kept = world.derived.proposals.iter().find(|p| p.entry == entry);
        let names = proposal_names(cand, entry);
        let reach: BTreeSet<String> = ps.iter().flat_map(|&i| cand.descendants(&cand.proposals[i].cont)).collect();
        let affected = reach.iter().any(|c| changes.affects(c, names.as_deref()));
        derived.proposals.push(match kept.filter(|_| !affected && entry != me) {
            Some(p) => p.clone(),
            None => proposal_status(cand, &derived.feasible, entry).0,
        });
    }
    Some(Statuses { derived, own_proofs, stale, restored })
}

/// What `derive` finds for one continuity before the rest: the claim reports (kept, or computed, by index into
/// `Canon::claimsets`), why the claim sets could not be evaluated if they could not, and for each marked entity-valued
/// unknown, its name, the marking that counts, its marking now, and the candidates feasible and not decided.
struct Prepared {
    reports: Vec<(usize, ClaimReport)>,
    claim_error: Option<String>,
    feasible: Vec<(String, Marking, Marking, Candidates)>,
}

/// The candidates feasible (not decided ones included), and those not decided.
type Candidates = (Vec<String>, Vec<String>);

/// One task of `prepare`: the claim sets, or one marked unknown's candidates.
enum Task<'v> {
    Claims,
    Feasible(&'v loreproof_kernel::Symbol),
}

/// The claim reports and feasible candidates of one continuity (see `Prepared`). What the submission cannot affect keeps
/// what was found for it (spec 5.6).
fn prepare(
    world: &World,
    cand: &Canon,
    ev: &ContEval,
    changes: &Changes,
    me: u32,
    defer: bool,
    prior: &BTreeMap<String, Marking>,
) -> Prepared {
    // Claim sets, inherited ones included; one the submission cannot affect keeps its report. In replay between entries
    // (`defer`), one that no verdict reads is left out.
    let mut reports: Vec<(usize, ClaimReport)> = vec![];
    let mut todo: Vec<usize> = vec![];
    for i in cand.claimsets_in(&ev.name) {
        let cs = &cand.claimsets[i];
        if defer && cs.owner != me && (cs.cont != ev.name || cs.standing == crate::contrib::Standing::Unsettled) {
            continue;
        }
        let kept = world.derived.claims.iter().find(|r| r.claim_set == cs.name && r.continuity == ev.name && r.entry == cs.owner);
        match kept.filter(|_| cs.owner != me && !changes.affects(&ev.name, Some(&claim_names(cs)))) {
            Some(r) => reports.push((i, r.clone())),
            None => todo.push(i),
        }
    }
    // Marked entity-valued unknowns. The marking that counts is the stricter of the one before this contribution and the
    // one after it, so that a contribution that changes the marking cannot also narrow the unknown under the weaker one.
    let mut marked: Vec<(&loreproof_kernel::Symbol, Marking, Marking, Option<Candidates>)> = vec![];
    for u in ev.view.syms().iter() {
        let now = Marking::of(u);
        let m = match prior.get(&u.name) {
            Some(old) if !now.is_choice() && !old.is_choice() => now.max(*old),
            _ => now,
        };
        if !(m.protected() || m == Marking::Undecided) || !matches!(u.dom, Dom::Set(_)) {
            continue;
        }
        let kept = world.derived.feasible.get(&ev.name).and_then(|f| f.get(&u.name));
        let kept_open = world.derived.undecided.get(&ev.name).and_then(|f| f.get(&u.name)).cloned().unwrap_or_default();
        let kept = kept.filter(|_| !changes.affects(&ev.name, Some(std::slice::from_ref(&u.name)))).map(|k| (k.clone(), kept_open));
        marked.push((u, m, now, kept));
    }
    // The view without expectations and a witness found from nothing for it, shared by the hypotheses of claim lines and
    // the feasibility searches; claim statuses never read the stored witness (spec 6.2, 13.1).
    let mut tasks: Vec<Task> = vec![];
    if !todo.is_empty() {
        tasks.push(Task::Claims);
    }
    tasks.extend(marked.iter().filter(|x| x.3.is_none()).map(|x| Task::Feasible(x.0)));
    let fresh = if tasks.is_empty() { None } else { crate::hypo::fresh_in(&ev.view) };
    let sets: Vec<&crate::canon::ClaimSet> = todo.iter().map(|&i| &cand.claimsets[i]).collect();
    let done = just::par_map(&tasks, |t| match t {
        Task::Claims => (Some(claim_reports(cand, ev, &sets, fresh.as_ref())), None),
        Task::Feasible(u) => (
            None,
            Some(match &fresh {
                Some((w, ok)) => feasible(&ev.view, w, *ok, u),
                None => feasible(&ev.view, &feasibility_start(&ev.view), false, u),
            }),
        ),
    });
    let mut claim_error = None;
    let mut found = vec![];
    for (c, f) in done {
        match c {
            Some(Ok(computed)) => reports.extend(todo.iter().copied().zip(computed)),
            Some(Err(e)) => claim_error = Some(e),
            None => found.extend(f),
        }
    }
    let mut found = found.into_iter();
    let feasible = marked
        .into_iter()
        .map(|(u, m, now, kept)| (u.name.clone(), m, now, kept.unwrap_or_else(|| found.next().expect("one result per unknown searched"))))
        .collect();
    Prepared { reports, claim_error, feasible }
}

/// The reports of claim sets in one continuity, computed: where each atom stands is decided from the view and from
/// witnesses found from nothing, and `refuted` by the hypothesis of the fact alone (spec 6.2, 13.1).
fn claim_reports(
    cand: &Canon,
    ev: &ContEval,
    sets: &[&crate::canon::ClaimSet],
    fresh: Option<&(crate::hypo::Witness, bool)>,
) -> Result<Vec<ClaimReport>, String> {
    let space = crate::hypo::Space::with_start(cand, &ev.name, fresh.map(|x| &x.0), Some(&ev.view)).ok();
    let computed = just::timed("claim statuses", || {
        claims::with_view(&ev.view, sets, &mut |every| {
            let mut ctx = claims::Ctx::new(every, space.as_ref());
            ctx.prescreen(sets);
            sets.iter().map(|cs| claims::statuses(&ctx, cs)).collect::<Vec<_>>()
        })
    })?;
    let mut out = vec![];
    for (cs, facts) in sets.iter().zip(computed) {
        let mut holds = claims::standing_holds(cs.standing, &facts);
        // `mistaken` is also supported by the claim set as a whole being untenable with a certificate (spec 6.3, 6.4).
        let mut untenable = None;
        if cs.standing == crate::contrib::Standing::Mistaken && !holds {
            if let Some((sp, k)) = space.as_ref().and_then(|sp| Some((sp, sp.index(&cs.name)?))) {
                let t = just::timed("mistaken standing", || sp.suppose(&[k]));
                if t.assurance.as_deref() == Some("proved under the hypothesis") {
                    holds = true;
                    let lines: Vec<String> = t.lines.iter().map(|l| format!("line {}: {}", l.line, l.text)).collect();
                    untenable = Some(format!("untenable as a whole (proved under the hypothesis): {}", lines.join("; ")));
                }
            }
        }
        out.push(ClaimReport {
            untenable,
            claim_set: cs.name.clone(),
            entry: cs.owner,
            continuity: ev.name.clone(),
            declared_in: cs.cont.clone(),
            standing: cs.standing,
            standing_holds: holds,
            facts,
            held: claims::held(&ev.view, &cs.name),
        });
    }
    Ok(out)
}

/// Why an expectation that hangs on the unknowns `names` fails (spec 8), the same whichever value the stored witness
/// holds. A sealed or unknowable unknown (by its marking now, or before this contribution) that the entry declares
/// itself may still not be relied on; any other unknown may not be relied on by an entry that does not declare it.
/// `who` names the entry (`this contribution`, `entry 5`) and `own` the unknowns it declares.
fn hangs_note(names: &[String], view: &View, prior: &BTreeMap<String, Marking>, own: &BTreeSet<String>, who: &str) -> String {
    let marking = |n: &str| {
        let now = view.sym(n).map(|k| Marking::of(&view.syms()[k]));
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

/// A certificate of an expectation's atom (unknowns and choices kept), from its row in the model, else by the fallback
/// search.
fn expectation_certificate(cert: &Certifier, model: Option<&Model>, goal: &RAtom, name: &str) -> Option<String> {
    let view = cert.view;
    let Some(model) = model else { return cert.search(goal, false, name) };
    let args: Vec<String> = goal
        .args
        .iter()
        .zip(&view.preds()[goal.pred].cols)
        .map(|(t, ty)| match t {
            // The value the model is under: the witness's for an unknown, the assignment's for a choice.
            T::Sym(u, n) => model.values().get(*u).and_then(|&v| v.checked_add(*n)).map(|v| view.val(*ty, v)).unwrap_or_default(),
            other => view.term(*ty, *other),
        })
        .collect();
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    match loreproof_explain::text::lookup(model, &view.preds()[goal.pred].name, &refs) {
        Some((p, row)) => cert.for_row(model, p, row, goal, false, name),
        None => cert.search(goal, false, name),
    }
}

/// Whether adopting entry `entry`'s open proposal into `canon` now would be accepted (spec 9): its statements are added
/// and its proposed retractions made, as a new entry, and every continuity whose view that changes is searched for a
/// witness, as for a submission. The others are as `canon` has them, consistent under their stored witnesses, so they
/// are not checked again. Returns the status and the diagnostics of the violations it would cause. Proposal content
/// enters only this throwaway copy of the canon.
/// The feasible candidates of each marked entity-valued unknown, by continuity (spec 5.4).
pub type Feasible = BTreeMap<String, BTreeMap<String, Vec<String>>>;

/// What adopting a proposal would be rejected for in one continuity besides its violations (spec 5.4):
/// narrowing an unknowable unknown, or leaving a marked unknown no feasible candidate. Candidates are tried as the
/// pipeline tries them, from the witness found.
fn narrowing_forbidden(cand: &Canon, feasible_now: &Feasible, ev: &ContEval, witness: &BTreeMap<String, String>) -> Vec<String> {
    let mut out = vec![];
    let base = cand.chain(&ev.name).into_iter().find(|k| feasible_now.contains_key(k));
    for u in ev.view.syms().iter() {
        let m = Marking::of(u);
        if !(m.protected() || m == Marking::Undecided) || !matches!(u.dom, Dom::Set(_)) {
            continue;
        }
        let (after, open) = feasible(&ev.view, witness, true, u);
        if after.is_empty() {
            out.push(format!("in {}: no candidate of the {} unknown {} would remain feasible", ev.name, m.word(), u.name));
            continue;
        }
        let before = base.as_ref().and_then(|b| feasible_now.get(b)).and_then(|f| f.get(&u.name));
        if let Some(nw) = narrowing(&ev.name, &u.name, m, before, &after, &[], &open).filter(|nw| nw.forbidden().is_some()) {
            out.push(format!(
                "in {}: adopting it would rule out {} as {}, which is unknowable: narrowing it is rejected at every class",
                ev.name,
                nw.gone().join(", "),
                u.name
            ));
        }
    }
    out
}

/// The candidates of a marked entity-valued unknown that remain feasible in a view (spec 5.4), decided for each
/// candidate separately: the unknown is fixed to it and a witness without world violations is searched for from a
/// witness found from nothing (`start`, `search::from_nothing`), never from the stored one. Returns the candidates that
/// are feasible or `not decided` (the search ran out; such a candidate counts as feasible for every rule that restricts
/// what a contribution may do), and those not decided among them. A candidate is ruled out only when the search showed
/// that no witness exists with it. The one place feasibility is decided: for `unknowns`, `brief`, narrowing and the class
/// rules of a submission and of a proposal alike.
pub(crate) fn feasible(
    view: &View,
    start: &BTreeMap<String, String>,
    start_ok: bool,
    u: &loreproof_kernel::Symbol,
) -> (Vec<String>, Vec<String>) {
    just::timed("feasibility", || feasible_(view, start, start_ok, u))
}

fn feasible_(view: &View, start: &BTreeMap<String, String>, start_ok: bool, u: &loreproof_kernel::Symbol) -> (Vec<String>, Vec<String>) {
    let Dom::Set(cands) = &u.dom else { return (vec![], vec![]) };
    let names: Vec<String> = cands.iter().map(|&cid| view.entities()[cid as usize].0.clone()).collect();
    // Each candidate is decided on its own, from the same start: the searches are independent, so they run side by side.
    let found: Vec<Option<bool>> = just::par_map(&names, |cn| candidate(view, start, start_ok, &u.name, cn));
    let (mut out, mut undecided) = (vec![], vec![]);
    for (cn, f) in names.into_iter().zip(found) {
        match f {
            Some(true) => out.push(cn),
            Some(false) => {}
            None => {
                out.push(cn.clone());
                undecided.push(cn);
            }
        }
    }
    (out, undecided)
}

/// Whether the unknown `u` fixed to the candidate `cn` admits a witness: `Some(true)` when one was found, `Some(false)`
/// when a world violation was shown to occur under every witness, `None` when neither (`not decided`).
fn candidate(view: &View, start: &BTreeMap<String, String>, start_ok: bool, u: &str, cn: &str) -> Option<bool> {
    let none = |_: &Violation| false;
    // The start, when it is a witness, shows its own candidate feasible.
    if start_ok && start.get(u).map(String::as_str) == Some(cn) {
        return Some(true);
    }
    let mut from = start.clone();
    from.insert(u.to_string(), cn.to_string());
    let fixed = BTreeMap::from([(u.to_string(), cn.to_string())]);
    if just::check_hard(view, &from, &is_world)
        .is_ok_and(|x| !x.violations.iter().any(is_world) && (x.counts.is_some() || view.choices().is_empty()))
    {
        return Some(true);
    }
    // A witness with the unknown at this candidate, searched for in the view itself within the full budget.
    let search = || {
        just::timed("feasibility: search", || {
            Search { view, start: &from, fixed: &fixed, hard: &is_world, soft: &none, budget: settings::search_budget() }.run()
        })
        .is_ok_and(|f| f.found)
    };
    // First, whether none can exist: the unknown read as the candidate in every statement, so that a violation that no
    // witness removes is seen as such (the explainer's flags then no longer count the fixed unknown as something a
    // witness could change), checked by a short search, a certificate, or the bounds. These are cheap beside the full
    // search, which a candidate that is ruled out would otherwise spend in vain; the outcome is the same in either order.
    let stmts = view
        .statements()
        .iter()
        .map(|l| loreproof_kernel::syntax::Located { stmt: crate::hypo::fix_stmt(&l.stmt, &fixed), at: l.at.clone() });
    let Ok(fv) = just::timed("feasibility: fixed views", || View::new(stmts.collect())) else {
        return search().then_some(true);
    };
    match (Search { view: &fv, start: &from, fixed: &fixed, hard: &is_world, soft: &none, budget: 4 }).run() {
        Ok(f) if f.found => return Some(true),
        Ok(f)
            if f.definite
                || just::timed("feasibility: certificates", || proved_violated(&fv, f.universal.as_ref()))
                || just::timed("feasibility: bounds", || certainly_violated(&fv, f.universal.as_ref())) =>
        {
            return Some(false)
        }
        _ => {}
    }
    search().then_some(true)
}

/// Whether a world violation the search ended on has a certificate the kernel accepts, with the choices left opaque: it
/// then occurs under every witness and every choice combination, so no witness exists (spec 5.7).
fn proved_violated(view: &View, u: Option<&just::Universal>) -> bool {
    let Some(u) = u else { return false };
    let cert = Certifier::new(view);
    u.violations.iter().filter(|v| is_world(v)).any(|v| {
        let j = just::justify(&u.model, v.pred, v.row);
        let crate::just::Sym::Atom(goal) = &j.sym[0] else { return false };
        cert.for_just(&j, goal, true, "infeasible").or_else(|| cert.search(goal, true, "infeasible")).is_some()
    })
}

/// Whether a world violation the search ended on, of either kind, is a row of the bounds' certain copy under every
/// reachable combination of choices: it then holds in every admissible completion (`bounds.rs`, `every.rs`), so no
/// witness exists. This decides what the explainer's coarse flags leave open, such as a `missing` violation whose absent
/// derived atom no completion could supply.
fn certainly_violated(view: &View, u: Option<&just::Universal>) -> bool {
    let Some(u) = u else { return false };
    let world: Vec<&Violation> = u.violations.iter().filter(|v| is_world(v)).collect();
    let names: BTreeSet<&str> = world.iter().map(|v| v.constraint.as_str()).collect();
    if names.is_empty() {
        return false;
    }
    let read: Vec<&str> = names.iter().copied().collect();
    let Ok(b) = crate::bounds::Bounds::build(view, &|n| names.contains(n), &|_| false, &read, &|_| true) else { return false };
    let Ok(r) = b.read(&read) else { return false };
    world.iter().any(|v| r.certain(&v.constraint, &v.args))
}

/// The witness feasibility searches start from in a view: one found from nothing.
pub(crate) fn feasibility_start(view: &View) -> BTreeMap<String, String> {
    crate::search::from_nothing(view, &BTreeMap::new(), &is_world, settings::search_budget())
        .map(|f| f.witness)
        .ok()
        .filter(|w| !w.is_empty())
        .or_else(|| crate::search::canonical(view, false))
        .unwrap_or_default()
}

/// The narrowing of a marked unknown from the candidates feasible `before` to those `after` (spec 5.4), when it is one:
/// a sealed or unknowable unknown losing any candidate, or an undecided one left with a single one (which settles it).
pub(crate) fn narrowing(
    cont: &str,
    u: &str,
    m: Marking,
    before: Option<&Vec<String>>,
    after: &[String],
    before_open: &[String],
    after_open: &[String],
) -> Option<Narrowing> {
    let before = before?;
    // A candidate shown feasible before whose feasibility is not decided now may have been ruled out: the class rules
    // treat that as narrowing (the stricter class), and no rejection rests on it.
    let unsure: Vec<String> = after_open.iter().filter(|c| before.contains(c) && !before_open.contains(c)).cloned().collect();
    let gone = before.iter().any(|b| !after.contains(b));
    let counts = m.protected() || (after.len() == 1 && before.len() > 1);
    ((counts && gone) || (m.protected() && !unsure.is_empty())).then(|| Narrowing {
        continuity: cont.to_string(),
        unknown: u.to_string(),
        before: before.clone(),
        after: after.to_vec(),
        marking: if m == Marking::Sealed { String::new() } else { m.word().into() },
        not_decided: after_open.to_vec(),
        unsure,
    })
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
    };
    let conflict = |v: Vec<String>, d: Vec<VDiag>| (ProposalState { entry, status: "conflicts".into(), conflicts: v }, d);
    let (eff, problems) = cand.apply(n, &author, &c);
    if !problems.is_empty() {
        return conflict(problems.into_iter().map(|x| x.message).collect(), vec![]);
    }
    // Adopting it would settle an unknowable unknown, which no class allows (spec 5.4).
    let forbidden = authority::classify(canon, &cand, &eff, n, &author, false).1;
    if !forbidden.is_empty() {
        return conflict(forbidden.into_iter().map(|(_, m)| m).collect(), vec![]);
    }
    let touched: BTreeSet<String> =
        canon.proposals.iter().filter(|p| p.owner == entry && p.adopted.is_none()).flat_map(|p| cand.descendants(&p.cont)).collect();
    let (mut lines, mut diags) = (vec![], vec![]);
    // Whether adopting it is shown to fail whatever witness is tried: a problem, a negative cycle, or a violation that is
    // proved or holds whatever the witness. A search that merely ran out decides nothing.
    let mut definite = false;
    // A proposed removal that takes a carried fact out of its strand would quarantine the entry that carried it (spec 4.4).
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
            // From a witness found from nothing, never from the stored one: the status is the same whichever witness is
            // stored (spec 13.1), and a submission that adopts it tries the same search when its own search from the
            // stored witness finds nothing.
            let start = canon
                .cont(&ev.name)
                .and_then(|_| crate::hypo::fresh(canon, &ev.name))
                .map(|x| x.1)
                .or_else(|| crate::search::canonical(&ev.view, false))
                .unwrap_or_default();
            match search_cont(&cand, ev, n, &start, None) {
                Err(m) => lines.push(format!("in {}: {m}", ev.name)),
                Ok(s) if s.found => {
                    let nl = narrowing_forbidden(&cand, feasible, ev, &s.witness);
                    definite |= !nl.is_empty();
                    lines.extend(nl);
                }
                Ok(s) => {
                    definite |= s.definite || s.cycle.is_some();
                    let cert = Certifier::new(&ev.view);
                    for d in violations_of(&cand, ev, &s, &cert, n, &is_world).0 {
                        definite |= !d.unresolved;
                        let assurance = if d.unresolved { "checked: unresolved".to_string() } else { d.assurance.clone() };
                        lines.push(format!(
                            "in {}: {} ({}, {assurance}): {}{}",
                            d.continuity,
                            d.violation,
                            d.kind,
                            d.message_text(),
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
    } else if !definite && !diags.is_empty() {
        (ProposalState { entry, status: "not decided".into(), conflicts: lines }, diags)
    } else {
        conflict(lines, diags)
    }
}
