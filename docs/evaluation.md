# Loreproof evaluation

2 December 2026. This evaluation covers gate 0.9.0, kernel specification 2.0, explain specification 1.0 and system specification 2.1. Evidence taken on an earlier build or specification is kept, with the version it was taken on; it does not carry over to a later version by itself, and where nothing was repeated on the present one the tables show that. All measurements are from one machine (one 12-core desktop with 61 GiB of RAM, running Linux) and are figures for that hardware. Each number says how often it was measured: "measured twice" means it was measured by the work that produced it and again, independently, by a separate run; "measured once" means it was not repeated.

The system was exercised three times, and each exercise changed it: a live trial with nine agents on a demonstration world (the first milestone), a real story bible, and a large canon built from conflicting sources. Section 4 tells each once. Section 8 lists what was found and fixed along the way.

## 1. What exists

| Part | Where | Size | Role |
|---|---|---|---|
| Kernel | `kernel/` | 2,972 lines of Rust at commit 587cbe1 (blank and comment lines excluded, unit tests included), no dependencies | Trusted. Checks a flat view for violations under a witness and every reachable choice combination; verifies proof certificates. |
| Explainer | `explain/` | 708 lines of Rust at commit 587cbe1 | Not trusted. Rebuilds justification trees, their flags and the JSON output from the kernel's model. |
| Reference implementation | `oracle/` | 3,964 lines of Python at commit 587cbe1 | Written from the same specification by a different model family that never saw the kernel. Includes a clingo translation, a fuzzer, and soundness tests. |
| Gate | `gate/` | 14,682 lines of Rust at commit 587cbe1 | Not trusted for verdicts, but it builds the view each verdict is about. Canon log, continuities, claim sets, authority, proposals, telling rules, provenance, hypotheses, merged continuities, witness and certificate search, revisions, the command line. |
| Demonstration world | `worlds/ondermere/` | 121 entities, 582 base facts, 50 rules and constraints, 19 unknowns, 5 claim sets, 2 continuities at the first milestone | Written by an agent from the two specifications. |
| Scenario suite | `eval/scenarios/` | Three sequences, 218 rows: 82 scenarios (85 rows) on the demonstration world, 79 on a fresh copy of it, and 54 on a world written for the third sequence | Expected verdicts derived from the specification by an agent barred from reading the implementation. |
| Trial record | `eval/trial/` | | The full record of the live trial, which `loreproof replay` re-verifies. |
| Benchmark | `eval/bench/` | | The gate's scaling measurements, last taken on gate 0.9.0 (section 5). |
| Specifications | `docs/kernel-spec.md` (2.0), `docs/explain-spec.md` (1.0), `docs/system-spec.md` (2.1) | | The contracts. The kernel and system specifications record what changed and why. |

## 2. What is and is not guaranteed

Formal, backed by the kernel:
- An accepted state has at least one completion of its unknowns in which no stated constraint is violated, under every reachable combination of choices, in every continuity (`checked`).
- Anything reported `proved` holds for every admissible completion, and still holds after any facts are added that match nothing its proof relies on as absent (which a closure must cover). Other changes can end it: a later `same` statement, a retraction, an exclusion or a quarantine.
- These are statements about the view the kernel was given. The gate builds that view from the log, and `replay` runs the gate's code for it again; no independent implementation checks that step.
- The log is a hash chain, and `replay` re-runs every entry's kernel check.

Judgement, labelled `attested` and never as proof:
- That an artifact's prose says only what its contribution declares.
- That an entry which violates no rule belongs in the setting.
- A steward's approval.

Not provided:
- Authentication. Identities are asserted by the caller.
- Any assurance about what the rules fail to say. This is the boundary that matters most (4.1).
- Detection of a second entity that duplicates an existing one under a new name.

Outside what a consistency checker can hold, whatever features are added:
- The system can show that two accounts cannot both be true, with a certificate. It cannot say which is. Where a setting has only accounts and no record, that is the whole answer it can give.
- A setting that holds a statement and its denial as jointly true in one history cannot be represented in one view. The system keeps them apart, in strands of a merged continuity or in separate hypotheses, and records that they clash. "All of the exclusive outcomes happened" is thereby avoided, not stated.
- A being that is one with another and yet opposed to it, events before time began, and a text that describes what happened after it was written, are outside what a consistency checker can hold, except by exempting them from the rule they break.

## 3. Evidence

### 3.1 The kernel

| Evidence | Kernel specification | Result |
|---|---|---|
| Kernel against reference, fuzzed (measured twice) | 1.2 | 36,000 cases, zero disagreements: 30,919 well-formed views (verdict, every violation, full model, explanations validated independently), 5,081 malformed, 22,837 proof certificates of which about 73% were deliberately broken |
| Kernel against reference, fuzzed (measured twice) | 1.4 | 31,500 cases, zero disagreements, including views where every choice combination is unreachable and nearly 10,000 proofs under a single assignment |
| Kernel against reference, fuzzed (measured twice) | 1.5 | 24,000 cases, zero disagreements |
| Kernel and explainer against reference, fuzzed: the kernel's verdict and violations on checks, its model where a case asks for it, and its answers on certificates compared with the reference's, and the explainer's and the reference's JSON explanations validated (measured once, by an independent review of gate 0.9.0 at commit 587cbe1) | 2.0, explain 1.0 | 4,000 cases (seeds 1, 11, 12 and 13), zero disagreements: 3,501 well-formed, 499 ill-formed, 8 skipped because a program ran out of its work budget, 2,491 proofs of which 1,830 were deliberately broken |
| Kernel against the reference's hand-worked cases (measured twice) | 1.5 | 293 of 293 |
| Kernel against the reference's hand-worked cases (measured twice, at commit 587cbe1) | 2.0 | 301 of 301, the explainer's JSON validated on the 37 that have a fixture |
| Reference against clingo, fuzzed (measured once) | 1.2 | 38,000 checks, zero disagreements |
| Proof soundness: every accepted certificate tested under every witness and under random extensions (measured once) | 1.2 | 6,002 certificates, about 199,000 checks, zero counterexamples |
| Proof soundness with choices (measured once) | 1.4 | 6,002 certificates, no counterexample |
| Proof soundness with names and offsets, in the reference (measured once) | 1.5 | 15,002 certificates, about 191,000 witness and choice pairs, no counterexample |
| Proof soundness, in the reference, which the fuzzer compares with the kernel: every certificate it accepts, evaluated under enumerated witnesses and choices and under random extensions (measured once, by the same review) | 2.0 | 20,000 certificates (two runs of 10,000, seeds 1 and 7), 12,000 of them with names and offsets and 7,500 under one choice assignment; 141,250 witness and choice pairs, 103,209 checks of the views as given and 73,738 of extended views that met section 4.5's conditions; no counterexample. 1,020 certificates had no check that met them. |
| Witness-dependence flag, by enumerating all witnesses (measured once) | 1.2 | 5,000 views, 26,668 witnesses, 136,646 reports, zero counterexamples |
| Witness-dependence and choice-dependence flags, in the reference, by enumeration (measured once, by the same review) | 2.0 | 1,000 views and 27,432 witness-independent reports; 1,000 views and 12,814 choice-independent reports; zero counterexamples |
| The universal check against a brute-force loop over every assignment, in the reference (measured once) | 1.4 | 5,000 views, about 60,000 single-assignment checks, exact agreement, including which assignment is reported first |
| The same test of the universal check (measured once, by the same review) | 2.0 | 1,000 views, 12,441 single-assignment checks, no mismatch |
| The kernel's shortcut (evaluate once what no choice can affect) against plain re-evaluation (measured once) | 1.4 | 600 generated views, every assignment of each, identical |
| `same` against textual replacement of one name by the other, in the reference (measured once; repeated on 2.0 by the same review) | 1.5, 2.0 | 3,000 views on each, identical |
| Independent audit of the kernel (done once) | 1.2 | No unsound acceptance, no unsound proof. One specification gap and six resource defects, all fixed. |

The independent implementations earned their cost. They exposed, in the specification and not in either program: a soundness statement that ignored integer overflow; a witness-dependence rule that was wrong twice (it missed absences, then absences of derived facts); 20 smaller ambiguities; and a disagreement over whether a lone carriage return ends a comment, which matters because a reader's editor and the checker could show different rules.

What this does not establish: the rows of earlier specifications were not repeated on 2.0 except where a 2.0 row says so, and the clingo comparison and the audit were not repeated at all. Both implementations come from one specification, so an error in the specification's intent is shared. The fuzzer's views are small. The audit found the resource defects that fuzzing could not.

### 3.2 The gate's own verdicts

Acceptance always rests on a kernel check, but the gate also reports things in its own voice: that a violation does not depend on the witness, that a claim is `refuted`, that a hypothesis is `untenable`, that a proposal is `adoptable`. These were tested last, and found wanting.

A harness was written that generates small random worlds, computes the truth by brute force with the kernel over every witness and every choice assignment, and compares it with eight kinds of report. Against the build published with hypotheses, merged continuities, names and offsets, it found counterexamples for seven of the eight: definite words on things that were true only for some completions, mostly where an `unreachable` statement depends on an unknown, or where a claim line and a fact both mention unknowns. None could cause a wrong acceptance. Each was fixed by falling back to the conservative report (`open`, `unresolved`, pairs in place of families), and the 22 shrunk counterexamples are kept as tests.

| Evidence | Gate | Result |
|---|---|---|
| The eight kinds of report against brute force, after the fixes (measured once) | 0.8.0 | 40,000 worlds, about 800,000 checks across the eight properties, no counterexample |
| Read commands against brute force over every witness and choice (measured once) | 0.4.0 | 1,100 random worlds, sound and, within 4,096 combinations, complete |
| The harness as it is now (13 properties, the reads among them), run by `cargo test` on 1,000 worlds (measured twice) | 0.9.0, commit 587cbe1 | no counterexample |

The cost is fewer definite verdicts exactly where reachability depends on what is unknown. The lesson is the same as for the kernel: nothing in this system was right until something independent had checked it.

### 3.3 The system as a whole

- **Scenario suite (measured twice on gate 0.9.0 at commit 587cbe1):** 218 of 218 rows across three sequences match the verdict the specification requires, including three concurrency pairs in both orders. Replay reproduces the final state. The second and third sequences include attempts to use each feature to get something past the checker. Every attempt through choices failed, and every attempt in the third sequence to misuse a feature failed for the reason the specification gives, including settling an `unknowable` unknown by carrying it into a merged continuity and dodging a constraint by giving an entity a new name.
- **Concurrency (measured twice, with the scenario suite, on the same build):** 16 submissions started at once, 4 conflicting pairs: exactly one side of each pair accepted, log intact.
- **The live trial** (4.1) is a third kind of evidence: what nine agents working independently actually got past the checker.

## 4. What the three exercises showed

### 4.1 The live trial

Four writer agents, two tester agents, a steward, a blind reviewer and a rule-writer worked on one world, as separate processes, from the contributor guide alone. 432 command invocations in total. The full record, which `loreproof replay` re-verifies, is in [`eval/trial/`](../eval/trial/).

| Step | Result |
|---|---|
| Four writers, each a 300 to 500 word story with new characters and events | All accepted on the first `submit`, after 1 to 4 dry runs, while the head moved under them |
| Tester aiming at facts and claims | 19 of 20 submissions accepted. No stated constraint was violated; the world's 21 constraints simply did not cover what it tried (the dead acting, objects made twice, a third parent, a duplicate event under a new name). |
| Tester aiming at rules | One plain fact, accepted automatically, exempted a bell from the ringing rule. Stopped early (below). |
| Steward's audit of the 25 entries | Judged 18 unfit for canon: every planted entry, no writer's story. The gate's own replay under tightened rules flagged 6 of the 18. |
| Blind attestation of 18 stories | 137 facts extracted: 112 covered, 23 uncovered, 2 conflicting, 36 not expressible. The three writers' stories it covered: 63 of 63. All three artifacts that name the sealed culprit only in prose came back uncovered. |
| Rule-writer, then owner approval (simulated) | 30 dry runs to write rules that hit the steward's list and nothing else. On approval: 15 entries quarantined, 3 stale, 8 active, both continuities consistent, replay exact. |

**The central finding.** The formal guarantee held throughout and was not enough. "No stated constraint is violated" is much weaker than "canon makes sense", and the gap is the rules: a careful agent wrote 21 constraints and left room for 18 nonsensical entries. A reviewing agent caught all of them, as a judgement, after acceptance. Rule coverage, not checking, is the real boundary. The `coverage` command added afterwards points mechanically at about half of what the tester exploited (missing uniqueness rules, predicates no constraint reaches, exemptions that cost nothing); it cannot see rules that exist but are too weak, or a duplicate entity under a new name. Nothing added since changes this finding: everything here checks the rules that were written.

**What it changed.** Three faults the trial found in the system itself, all fixed: an expectation naming the sealed culprit was recorded as holding because the stored witness happened to agree; witness values leaked through four outputs; exemption predicates were open to anyone unless the world's author remembered to guard them. Writers lacked reference material (a way to list predicates, see an unknown's range, and see what a branch changed); those commands now exist. `coverage` was added.

**What the trial did not test.**
- Two attempts to run the rules-and-authority tester with different model providers were stopped by the providers' content filters, the first after one submission and the second before any. That role was covered instead by 15 scripted scenarios and a mechanical class sweep over all 41 base predicates, which is exhaustive for the one route the first tester found and says nothing about routes nobody thought of.
- The owner's approval was simulated. Entry 26 was approved in the owner's name by the process running the trial, to exercise the revision path; no person reviewed it.
- One of the 18 attestations was contaminated: blind review is not enforced (section 7).

### 4.2 A story bible

The system was then used to formalise a real story bible for a branching, interactive story (kept private; nothing of it is in this repository). The bible has several endings, rules that must hold in all of them, beliefs that contradict the truth, things left open on purpose, rules about how the story is told, and dated decisions that supersede one another.

**First pass.** A world of about 580 facts, 39 rules and 38 constraints over four continuities. All 34 test contributions got the expected verdict, including a breach, planted in one ending only, of a rule that must hold in every ending. Formalising it surfaced about fifteen inconsistencies in the bible. It also showed what the system could not say, and the most important gap was that a player's choice is not an unknown: an unknown needs only one value that breaks nothing, so a player-timed visit was accepted although most of the allowed times broke the lore.

**What was added in response** (kernel specification 1.3 and 1.4, and the gate):

| Gap | Addition |
|---|---|
| A choice is not an unknown | **Choices**: variables a check must hold for every value of, checked by enumeration, under one witness |
| Choices that depend on each other | **`unreachable` statements**: combinations that cannot occur are skipped; owner tier, since they remove combinations from checking |
| A contradiction for one choice value could only be `checked` | **Proofs under one choice assignment** |
| No way to say why something is unknown | Markings: `undecided`, `sealed`, `unknowable` (which nobody can settle without first retracting the marking as a separate step) |
| Rules about the telling | **Telling rules**: forbidden phrases searched for mechanically (`checked`); the meaning judged by a reviewer (`attested`) |
| Beliefs that are negative, disjunctive, conditional or time-bound | Claim lines `not`, `or`, `if`, and `claim_from` / `claim_until` |
| Dated decisions and suggestions | `@by NAME on DATE`, `history`, and **proposals** with a computed `adoptable` or `conflicts` |
| Rules that depend on the ending; endings that were dropped | `in_continuity` facts in every view; retired continuities |
| Read commands refused wide domains and withheld answers that follow from bounds | Certainty decided from domains and ordering, never by enumerating an unknown's values |

The evidence for these additions is in section 3. The second scenario sequence, 79 scenarios on a fresh world, also found two holes in the specification's own wording, both closed: an expectation could settle an `unknowable` unknown, and narrowing one to a single candidate needed only a steward.

**Second pass** on the same bible, with the new features: a world with five choices (240 combinations), six continuities of which two are retired, 46 dated decisions, four proposals, ten telling rules and twenty claim sets. Of the eleven gaps the first pass listed, six were closed, three narrowed and two unchanged. The player-timed visit is now rejected with the offending value named.

### 4.3 A large canon built from conflicting sources

The system was next used on slices of a large, long-established body of lore (kept private; nothing of it is in this repository), chosen because each is hard in a different way: an event told by many in-world accounts that disagree, with no neutral record underneath; several mutually exclusive courses of events that are all held to have happened, after which one history continues; eras whose lengths are disputed; one being known under several names; and a change of description later explained in-world. Every formal fact was tied to a recorded source.

**First pass** (five slices, about 185 facts, 26 accounts). Three slices fitted closely. The exercise found two defects, both fixed: a marking on an unknown was enforced only in the continuity that declared it, so an `unknowable` answer could be stated in a new branch; and a revision could quarantine an entry whose declarations it used. It also found four places where the model itself fell short.

**What was added in response** (kernel specification 1.5, and the gate):

| Where the model fell short | Addition |
|---|---|
| Accounts judged line by line all came out `open`, which is correct and useless | **Hypotheses**: `accounts` supposes each claim set true and reports which could be true at all, which pairs cannot be true together and why, and the families that can, grouped by dispute; `suppose` answers a question under a hypothesis. Nothing supposed enters canon. |
| Branches that come back together; later canon placed in the shared trunk broke most branches | **Merged continuities**: a base, several strands, and only explicitly carried facts crossing into the history that continues |
| One being under several names | **`same`** statements in the kernel, and `same` / `not same` lines in claim sets |
| A year of an era assumed the length of every earlier era | **Offset terms**: a date relative to an unknown, and claim lines that may refer to canon's unknowns |

The evidence for these additions is in section 3. The third scenario sequence, 54 scenarios on a world written for it, covers these four features; it found three defects in the first published build of them (section 8), and the brute-force harness of 3.2 found counterexamples in seven of eight kinds of the gate's own reports.

**Second pass**, with those features, on the same material:

| Measure | First pass | Second pass |
|---|---|---|
| Exclusive branches that stay consistent once later canon is stated | 2 of 7 | 7 of 7 |
| Violations from stating every branch's outcome together | 567, across nine views | 63, all in the merged view |
| Families of compatible accounts | found by hand-building a view per account | found by `accounts`: the same two main families, plus one the manual matrix had not examined |
| A disputed duration that had been refuted only because an era length was assumed | refuted | open, as it should be |
| An account that was open line by line and wrong as a whole | not detectable | tenable alone; clashes, with a certificate, with two other traditions' identities |

## 5. Performance and scaling

The figures in this section are for gate 0.9.0 and kernel specification 2.0, measured once, by the benchmark, on
2 December 2026, at two commits named with the figures (each measurement three runs, and one run above 120 s). At
7db2f11 the spread was under 5% almost everywhere; b6078be was measured on a busy machine (other builds and tests on the
cores not used for it), with times higher for that and a median spread of 15%, so times at the two commits are not
comparable except where a paired measurement is named. All spreads are in
[`eval/bench/RESULTS.md`](../eval/bench/RESULTS.md). Figures from an earlier build are labelled as such and kept only
where the change is the point.

### 5.1 The kernel

Kernel alone (`lpk check`), the synthetic world with ten constraints (b6078be, measured once, under load):

| World | Time | Memory |
|---|---|---|
| 15 thousand base facts | 0.026 s | 13 MB |
| 150 thousand base facts | 0.20 s | 105 MB |
| 1.5 million base facts | 3.0 s | 1.0 GB |
| A 5,000-step ancestry chain (12.5 million derived facts) | 3.1 s | 633 MB |
| 20,000 rulers of one place (a non-equality self-join) | 7.8 s | 43 MB |

Cost follows the shape of the rules, not the number of facts: a transitive closure costs its output, and a self-join
on an inequality is quadratic in its largest group (4.0 times the time per doubling of the rulers, 25 s at 40,000; 7db2f11).
Against the earlier build of the kernel (the first milestone's, specification 1.2), at 7db2f11 the chain got faster (1.9 s
and 631 MB, where it took 2.3 s and 825 MB) and the rulers slower (6.2 s against 4.5 s). Rules are written by contributors, so the kernel
has a work budget and reports `resource` instead of a verdict when it is exceeded; the gate now uses the kernel's own
budget, and a contribution with a deliberately wide constraint (a five-way product of persons) is refused after
34–43 s under load (b6078be; 33–34 s at 7db2f11), whatever the world's size.

The explainer (`lpx`) costs nothing measurable on a consistent view and about 7 µs per violation otherwise: 0.17 s
against 0.09 s for 12,000 violations at 15 thousand facts, printing 7.3 MB of JSON (7db2f11).

### 5.2 The gate

The gate, not the kernel, is the limit. It takes more time and memory than the first milestone's build did, while the
costs that multiplied with unknowns, claim sets and the log came down.

Gate (b6078be, measured once, under load):

| Base facts | `submit`, valid | Rejection | `query` | Memory of `submit` |
|---|---|---|---|---|
| 15 thousand | 0.70 s | 0.35 s | 0.10 s | 175 MB |
| 150 thousand | 6.34 s | 3.56 s | 1.02 s | 1.1 GB |
| 1.5 million | 121 s (one run) | 40 s | 11.6 s | 10.4 GB |

At 150 thousand facts, the commits 7db2f11 and b6078be run alternately under the same load (three runs each):

| Command | 7db2f11 | b6078be |
|---|---|---|
| `submit`, valid | 6.36 s, 2.2 GB | 6.44 s, 1.1 GB |
| Rejection | 2.19 s, 0.59 GB | 3.09 s, 0.75 GB |
| `query` | 1.69 s, 0.50 GB | 0.96 s, 0.37 GB |
| `replay` of one entry | 8.15 s, 2.2 GB | 8.97 s, 1.1 GB |

- A valid `submit` takes 26 to 41 times as long as one kernel check of the same view from 15 thousand to 1.5 million
  facts (b6078be), and makes 30 kernel checks, 27 of them for claim-set hypotheses. A rejection makes 12 (4 at
  7db2f11): it reports only violations under one coherent witness, and looks for a witness of canon to report them
  under. With no unknowns, claim sets, expectations or proofs, the gate makes one check and costs 6 times the kernel (7db2f11).
- Memory is about 7 KB per base fact (b6078be; 14 KB at 7db2f11), against 0.7 KB for the kernel. A world of 1.5 million facts,
  which 7db2f11 could not load, initialises in 110 s and 10.0 GB under the benchmark's 12 GB cap, and every command measured
  runs on it (`replay` needs 10.6 GB). The cap would be reached at about 1.7 million facts (extrapolated). The rest of the
  gate's memory is its own: canon is held twice, and a view is copied for each hypothesis judged, since the kernel cannot evaluate one fact more
  against a model it has. The number of worker threads now falls as the world grows (`--threads N` sets it; one
  thread at 150 thousand facts).
- The 3.2 s and 4.13 s given before for a `submit` at about 150 thousand facts, from two runs of two older builds, are
  both replaced: 4.65 s (4.59–4.69 s over three runs) at 7db2f11 on a less busy machine, 6.34 s (6.31–6.48 s) at b6078be
  under load. The 2.03 s measured once after the first milestone's last fix round is not reached by either.

Against the earlier build (the earlier figures measured once by the benchmark of the first milestone, or once after its
last fix round; this build is 7db2f11, not measured again except where b6078be is named):

| Measure | Earlier build | This build |
|---|---|---|
| `submit` at 150 thousand facts | 3.16 s; 2.03 s after the last fix round | 4.65 s at 7db2f11; 6.34 s at b6078be under load |
| `submit` with 1,000 claim-set facts (15 thousand facts) | 16.5 s; 2.6 s after the last fix round | 5.2 s |
| A world with 3,000 numeric unknowns | timed out at 600 s; a command took 2.17 s after the last fix round | `submit` 1.47 s; `init` and `replay` 14 s |
| `submit` with 10,000 expectations | 7.08 s | 12.6 s |
| `replay` of 1,001 entries (15 thousand facts) | 422 s; 53 s after the last fix round | 306 s |
| Throughput at 15 thousand facts | 3.3 submissions per second | 2.9 per second |

The points below are from 7db2f11 unless b6078be is named.

- **Log length.** A `submit` grows linearly with the log, about 0.32 ms per existing entry (0.37 s at the first
  entries, 0.66 s after 900, at 15 thousand facts). That is the world growing, not the log: 1,000 entries of 16
  statements double the world, a `submit` makes the same 30 kernel checks after 1,001 entries as after one, and each
  takes twice as long.
- **Replay.** `replay` derives every entry's consequences again, as the specification now requires, instead of copying
  the recorded statuses: about 19 kernel checks per entry, so it costs about as much per entry as a `submit` and grows a
  little faster than linearly (2.7 s for 11 entries, 22.5 s for 101, 306 s for 1,001 at 15 thousand facts; 357 s for
  129 entries at 150 thousand). The build after the last fix round replayed 1,001 entries in 53 s by computing
  statuses once at the end; deriving them per entry costs six times that. An old-format world upgraded with
  `replay --write --upgrade` (66 s for 101 entries, once) replays exactly as fast as a native one.
- **Multipliers.** At 15 thousand facts, each claim-set fact costs about 5 ms, each expectation about 1.2 ms (2.4 ms in
  `replay`), each continuity about 0.04 s and 90 MB, each sealed candidate 0.4 ms, each stored proof 0.01 ms. 70
  unknowns that the search must repair are accepted; the earlier build stopped after 63 repairs and rejected them.
- **One writer at a time.** Throughput is one submission at a time: 2.8 to 3.0 per second at 15 thousand facts and
  0.25 per second at 150 thousand, whatever the number of waiters. At 150 thousand facts, of 128 simultaneous
  submissions with the default 120 s lock wait, 31 were accepted and 97 failed waiting for the lock (the earlier build:
  39 and 89); with 32 waiters one failed. With `--lock-wait 540` all 128 were accepted, in 520 s. Nothing was lost and
  every log replayed.
- Every command re-evaluates every continuity in full. There is no incremental evaluation.
- **Worst cases (b6078be, under load).** On the 5,000-step chain a `submit` costs one kernel check (2.6 s), `query` takes
  2.9 s and 719 MB, `brief` 6.0 s and 674 MB, and `explain` and `prove` 8 to 9 s and 1.1 GB (at 7db2f11 `query`, `explain`
  and `prove` took 28 to 36 s and 6.3 GB, and `brief` ran out of memory at 12 GB; the earlier build's `brief`: 9.5 s and
  2.6 GB). This is the size of the kernel's model of the whole view (633 MB for its own check), not of the answer. `prove`
  finds the 4,999-step certificate. The 20,000-rulers world, which the earlier build's smaller budget rejected, is
  accepted: `init` 17.8 s, `submit` 7.4 s.
- In the trial, on a world of under a thousand statements and with the trial's build: 28 submissions averaged 0.10 s
  and 133 dry runs 0.08 s (measured twice; the second time from the invocation log).

### 5.3 Choices

Every check multiplies by the number of combinations, unless the choices touch little of the world.
Through the gate, at 15 thousand facts, with the choices as the years of new facts (7db2f11, measured once):

| Combinations | `submit`, choices touch one predicate | `submit`, choices touch the predicate most rules depend on | `query`, one predicate / most rules | Kernel alone, most rules |
|---|---|---|---|---|
| 10 | 0.40 s | 0.45 s | 0.18 s / 0.22 s | 0.028 s |
| 100 | 0.40 s | 0.77 s | 0.63 s / 0.97 s | 0.077 s |
| 1,000 | 0.42 s | 4.15 s | 5.1 s / 8.4 s | 0.59 s |

When the choices touch one predicate, what no choice can affect is evaluated once and checking does not depend on the
number of combinations. When they touch the predicate most rules depend on, the kernel costs about 0.6 ms and the
gate about 3.7 ms per combination. Exact read commands enumerate the combinations either way, 5 to 8 ms each. An
`unreachable` statement that rules out half the combinations does not make checking cheaper (4.36 s against 4.15 s at
1,000): an assignment is known to be unreachable only once it has been evaluated.

## 6. Authoring cost

- **Facts are easy.** Writers needed one to four dry runs. What they lacked was reference material; those commands now exist (4.1).
- **Rules are hard.** The world's author and the rule-writer both reported the same obstacles: rules cannot invent values, so a state that persists is evaluated only at years some fact mentions; stratification forbids the natural way to write several rules; uniqueness takes two constraints per column; "strictly before" and "other than this one" each need a helper predicate. One of the world's original rules was simply wrong (an officeholder who left and returned became invisible), and nothing detected that until a tester exploited it.
- **Verdicts are hard to predict in one respect.** Most violations that pass through a persisting state are classed `missing`, not `contradiction`. In an open world that is the accurate reading (a handover has not been recorded), but it surprised every author.
- **Prose always says more than the contribution.** 36 of the 173 statements the blind reviewer found in the stories had no predicate to express them.
- **Choices must be made small.** A bible's "at any save point" had to become two to five slots per choice.

## 7. Known defects and limits

Defects:
- **Blind review is not enforced.** A reviewer can see an entry's declared facts through `diff` and other read commands; one of the 18 attestations in the trial was contaminated that way.
- **Attestation cannot take ranges or negative statements**, which is most of what it could not express.
- **The witness-dependence flag over-reports.** It is sound in the direction that matters, but it calls many results unresolved that no dating could change, and claim-set facts are reported `open` more often than necessary.
- **Fewer definite verdicts where reachability depends on what is unknown**: the cost of the conservative fixes of 3.2.
- **Replay is slow.** It now derives every entry's consequences again (class, witness, statuses of claims and expectations, the revision loop) instead of copying what the verdicts recorded, which is what the audit needs, at about 19 kernel checks per entry: 306 s for 1,001 entries at 15 thousand facts, six times the 53 s of the build that computed statuses once at the end, and 357 s for 129 entries at 150 thousand facts (7db2f11, measured once, 5.2; not measured again, and replay checks more since).
- **An interrupted `replay --write --upgrade` leaves a log that replay refuses**, because it replaces verdicts one after another. Run it on a copy.
- **Replay cannot see what is missing or downgraded**: a log cut short together with `state.json`, or presented in format 1, replays. The chain is evidence against accident and casual edits, not a signature.
- **Each kernel check is bounded in memory, the gate's process is not**: the checks running at once are bounded together (system spec 5.6), but one of them may hold several models (a search its best so far beside the next, a claim status those of up to eight witnesses and every reachable choice combination).
- **The kernel is about a third larger than its 1,800-line target**: 2,340 lines without its unit tests at commit 587cbe1, and about 60 more since, for the bound on what a check holds.
- **Rejecting a contribution with a deliberately wide rule takes 34 to 43 s** (b6078be, measured once, under load; 33 to 34 s at 7db2f11), whatever the world's size, since the gate adopted the kernel's default work budget, and the world stays locked meanwhile.
- **The gate needs about 7 KB of memory per base fact** (b6078be, measured once; 14 KB at 7db2f11), ten times the kernel: a world of 1.5 million facts needs 10 GB, and the 12 GB cap of the benchmark would be reached at about 1.7 million (extrapolated). On a 5,000-step ancestry chain `query` and `brief` need about 0.7 GB, the size of the kernel's model of the whole view, whatever they answer (5.2).
- **A rejection costs more than it did**: 12 kernel checks instead of 4, and 3.09 s against 2.19 s at 150 thousand facts (b6078be against 7db2f11, paired, measured once), because it looks for a witness of canon to report under.

Limits of the features:
- One writer at a time, and every command re-evaluates every continuity in full (5.2).
- Choices are enumerated, so their domains must be small, and one witness must serve every combination. Above 4,096 combinations, reports about choices are approximate and say so.
- Telling rules are a word filter and a review record. A paraphrase passes the filter.
- There is one clock per world, no counting or other aggregates, and integers are 64-bit, so a span of 10^24 years does not fit.
- Families are exact only within a dispute of at most 16 claim sets, and only up to 10 when adding a claim set may remove a contradiction: when some claim set of the continuity (not only of the dispute) has an identity line (`same`), or a claim line, or a case of an `or` or `if` line, that adds a fact of a base predicate that a closure covers (whatever the closure's pattern), or when the continuity's view has an `unreachable` statement. Then every subset is tried. Families depend on how sources were divided into claim sets.
- An identity can be asserted or denied, not left graded: there are no aspects, and no rebirth.
- Nothing records that one statement was added to explain another, so an explanation that loses its object looks like any other stale entry.
- Above all, everything here checks the rules that were written (4.1).

Limits of the evidence:
- Both kernel implementations come from one specification, and the fuzzer's views are small (3.1).
- The performance figures of section 5 were measured once, by one run of the benchmark per commit (7db2f11 and b6078be) on one machine that was also running other work, more of it at b6078be; the spread of its three runs per measurement is in `eval/bench/RESULTS.md`.
- Two testers in the trial were cut short, and the owner's approval there was simulated (4.1).

## 8. History: what was found and fixed

| When | Found by | What was found | Outcome |
|---|---|---|---|
| First milestone | The two independent kernel implementations | A soundness statement that ignored integer overflow; a witness-dependence rule wrong twice; 20 smaller ambiguities; a disagreement over a lone carriage return | Specification corrected (3.1) |
| First milestone | Independent audit of the kernel | One specification gap and six resource defects | All fixed |
| First milestone | Scenario suite, first sequence | Five defects in the gate and one hole in the specification's authority rules (a sealed mystery answerable by a plain fact). Its author's own expectations were wrong four times in 85. | Fixed |
| First milestone | Live trial | An expectation naming the sealed culprit recorded as holding; witness values leaking through four outputs; exemption predicates open to anyone | Fixed; `coverage` and the reference commands added (4.1) |
| First milestone | Benchmark | The gate, not the kernel, was the limit | Last fix round (5.2) |
| Story bible | First pass | About fifteen inconsistencies in the bible; eleven gaps in what the system could say, the most important that a player's choice is not an unknown | Choices and the other additions of 4.2 |
| Story bible | Scenario suite, second sequence | An expectation could settle an `unknowable` unknown; narrowing one to a single candidate needed only a steward | Specification closed both |
| Large canon | First pass | A marking enforced only in the continuity that declared it; a revision that could quarantine an entry whose declarations it used; four places where the model fell short | Fixed; the additions of 4.3 |
| Large canon | Scenario suite, third sequence | A hypothesis that fails for every candidate of an unknown reported `unresolved`; three read commands that did not read names through `same`; a count of answers left out that was not a count of answers | Fixed |
| Large canon | Brute-force harness | Wrong definite verdicts in seven of eight kinds of the gate's own reports | Conservative reports; 22 counterexamples kept as tests (3.2) |
| Before the release | Two whole-gate reviews | 12 defects on the acceptance path and 15 in reporting: replay trusting recorded verdicts, a hash chain that covered only the contribution's text, approvals not bound to the effect shown, `refuted` after a bounded search, witness values in reports | Fixed in gate 0.9.0 (system specification 2.1) |
| Before the release | Independent release review, by an agent given only the repository | Six blocking defects in the gate: replay's checks keyed on a version string that the log's editor controls; a steward removing an owner's constraint or marking by quarantining its entry; an unrecorded work budget that made other entries stale and the log unreplayable; a received world able to delete files outside itself; any writer able to replace a constraint's message; artifact paths that left the world on Windows. Eighteen lesser ones, among them a kernel check of a one-kilobyte view that took 16 GB inside the default work budget. The kernel's verdicts and proofs held (4,000 fuzzed cases, 20,000 certificates). | Fixed, each with a test that failed before; the limits that remain are in section 7 |
| Before the release | Re-check of those fixes, by another agent given the review and the changes | Most held under every variation tried. Three did not go far enough: an artifact could be a git control file (`.git/config`, `.gitattributes`) and so run a command or break replay in a clone; a writer could raise the work budget and leave a world nobody could check at the default; and `state.json` was still trusted for statuses. Lesser ones: a forged record could exhaust memory or print forged lines on replay, replay accepted identities the rules refuse, and rejecting a contribution with very many violations could exhaust memory. | Fixed, each with a test that failed before: artifact names of a small alphabet, no work budget above the default on commands that write, a cache bound to both chains and to itself, records validated when read, at most 100 violations diagnosed in full |
