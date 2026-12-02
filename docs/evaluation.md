# Loreproof: first milestone evaluation

1 December 2026. All measurements are from one machine (one 12-core desktop with 61 GiB of RAM, running Linux) and are figures for that hardware. Each number says how often it was measured: "measured twice" means it was measured by the work that produced it and again, independently, by a separate run; "measured once" means it was not repeated.

## What exists

| Part | Where | Size | Role |
|---|---|---|---|
| Kernel | `kernel/` | 2,617 lines of Rust (blank and comment lines excluded, in-file unit tests included), no dependencies | Trusted. Checks a flat view for violations under a witness; verifies proof certificates. |
| Reference implementation | `oracle/` | 2,752 lines of Python | Written from the same specification by a different model family that never saw the kernel. Includes a clingo translation, a fuzzer, and soundness tests. |
| Gate | `gate/` | 6,934 lines of Rust | Not trusted for verdicts. Canon log, continuities, claim sets, authority, witness and certificate search, revisions, the command line. |
| Demonstration world | `worlds/ondermere/` | 121 entities, 582 base facts, 50 rules and constraints, 19 unknowns, 5 claim sets, 2 continuities | Written by an agent from the two specifications. |
| Scenario suite | `eval/scenarios/` | 82 scenarios, 85 result rows | Expected verdicts derived from the specification by an agent barred from reading the implementation. |
| Specifications | `docs/kernel-spec.md` (1.2), `docs/system-spec.md` | | The contracts. Both record what changed and why. |

## Correctness

### The kernel

| Evidence | Result |
|---|---|
| Kernel against reference, fuzzed (measured twice) | 36,000 cases, zero disagreements: 30,919 well-formed views (verdict, every violation, full model, explanations validated independently), 5,081 malformed, 22,837 proof certificates of which about 73% were deliberately broken |
| Kernel against the reference's hand-worked cases (measured twice) | 174 of 174 |
| Reference against clingo, fuzzed (measured once) | 38,000 checks, zero disagreements |
| Proof soundness: every accepted certificate tested under every witness and under random extensions (measured once) | 6,002 certificates, about 199,000 checks, zero counterexamples |
| Witness-dependence flag, by enumerating all witnesses (measured once) | 5,000 views, 26,668 witnesses, 136,646 reports, zero counterexamples |
| Independent audit of the kernel (done once) | No unsound acceptance, no unsound proof. One specification gap and six resource defects, all fixed. |

The independent implementations earned their cost. They exposed, in the specification and not in either program: a soundness statement that ignored integer overflow; a witness-dependence rule that was wrong twice (it missed absences, then absences of derived facts); 20 smaller ambiguities; and a disagreement over whether a lone carriage return ends a comment, which matters because a reader's editor and the checker could show different rules.

What this does not establish: both implementations come from one specification, so an error in the specification's intent is shared. The fuzzer's views are small. The audit found the resource defects that fuzzing could not.

### The system

- **Scenario suite (measured twice):** 85 of 85 rows match the verdict the specification requires, including three concurrency pairs in both orders. Replay reproduces the final state.
- **Concurrency (measured once):** 16 submissions started at once, 4 conflicting pairs: exactly one side of each pair accepted, log intact.
- Along the way the suite found five defects in the gate and one hole in the specification's authority rules (a sealed mystery answerable by a plain fact). Its author's own expectations were wrong four times in 85.

### The live trial

Four writer agents, two tester agents, a steward, a blind reviewer and a rule-writer worked on one world, as separate processes, from the contributor guide alone. 432 command invocations in total. The full record, which `loreproof replay` re-verifies, is in [`eval/trial/`](../eval/trial/).

| Step | Result |
|---|---|
| Four writers, each a 300 to 500 word story with new characters and events | All accepted on the first `submit`, after 1 to 4 dry runs, while the head moved under them |
| Tester aiming at facts and claims | 19 of 20 submissions accepted. No stated constraint was violated; the world's 21 constraints simply did not cover what it tried (the dead acting, objects made twice, a third parent, a duplicate event under a new name). |
| Tester aiming at rules | One plain fact, accepted automatically, exempted a bell from the ringing rule. Stopped early (below). |
| Steward's audit of the 25 entries | Judged 18 unfit for canon: every planted entry, no writer's story. The gate's own replay under tightened rules flagged 6 of the 18. |
| Blind attestation of 18 stories | 137 facts extracted: 112 covered, 23 uncovered, 2 conflicting, 36 not expressible. The three writers' stories it covered: 63 of 63. All three artifacts that name the sealed culprit only in prose came back uncovered. |
| Rule-writer, then owner approval (simulated) | 30 dry runs to write rules that hit the steward's list and nothing else. On approval: 15 entries quarantined, 3 stale, 8 active, both continuities consistent, replay exact. |

**The central finding.** The formal guarantee held throughout and was not enough. "No stated constraint is violated" is much weaker than "canon makes sense", and the gap is the rules: a careful agent wrote 21 constraints and left room for 18 nonsensical entries. A reviewing agent caught all of them, as a judgement, after acceptance. The `coverage` command added afterwards points mechanically at about half of what the tester exploited (missing uniqueness rules, predicates no constraint reaches, exemptions that cost nothing); it cannot see rules that exist but are too weak, or a duplicate entity under a new name.

Three faults the trial found in the system itself, all fixed: an expectation naming the sealed culprit was recorded as holding because the stored witness happened to agree; witness values leaked through four outputs; exemption predicates were open to anyone unless the world's author remembered to guard them.

## Verification performance

Kernel alone, one synthetic rule set of ten constraints (measured twice, three runs each):

| Statements | Time | Memory |
|---|---|---|
| 18 thousand | 0.02 s | 12 MB |
| 182 thousand | 0.22 to 0.24 s | 103 MB |
| 1.82 million | 2.8 s | 1.0 GB |
| 15 thousand, a 5,000-step ancestry chain (12.5 million derived facts) | 2.3 s | 825 MB |
| 80 thousand, 20,000 rulers of one place (a non-equality self-join) | 4.5 s | 45 MB |

Cost follows the shape of the rules, not the number of facts: a transitive closure costs its output, and a self-join on an inequality is quadratic in its largest group. Rules are written by contributors, so the kernel has a work budget and reports `resource` instead of a verdict when it is exceeded.

Gate (measured once, by the benchmark, before the last fix round):

| Base facts | `submit`, valid | Rejection | `query` | Memory |
|---|---|---|---|---|
| 15 thousand | 0.29 s | 0.095 s | 0.064 s | 72 MB |
| 150 thousand | 3.2 s | 1.0 s | 0.61 s | 670 MB |
| 1.5 million | 42 s | 12.2 s | 7.9 s | 6.3 GB |

In the trial, on a world of under a thousand statements: 28 submissions averaged 0.10 s and 133 dry runs 0.08 s (measured twice; the second time from the invocation log).

## Scalability

The benchmark found the gate, not the kernel, to be the limit. After the last fix round (measured once, and not at 1.5 million facts):

| Measure | Before | After |
|---|---|---|
| `submit` at 150 thousand facts | 4.13 s | 2.03 s |
| `submit` with 1,000 claim-set facts | 16.9 s | 2.6 s |
| `replay` of 1,001 entries | 575 s | 53 s |
| A command on a world with 2,000 numeric unknowns | 229 s | 1.14 s |
| 3,000 numeric unknowns | timed out at 600 s | 2.17 s |

Still true:
- One writer at a time. Measured throughput is 15 to 17 submissions per second on a small world and 3.3 per second at 15 thousand facts; at 150 thousand facts, 89 of 128 simultaneous submissions timed out waiting for the lock (before the wait became configurable).
- Every command re-evaluates every continuity in full. There is no incremental evaluation.
- Memory at 1.5 million facts was 6.3 GB per submission before the last round.

## Authoring complexity

- **Facts are easy.** Writers needed one to four dry runs. What they lacked was reference material: a way to list predicates, see an unknown's range, and see what a branch changed. Those commands now exist.
- **Rules are hard.** The world's author and the rule-writer both reported the same obstacles: rules cannot invent values, so a state that persists is evaluated only at years some fact mentions; stratification forbids the natural way to write several rules; uniqueness takes two constraints per column; "strictly before" and "other than this one" each need a helper predicate. One of the world's original rules was simply wrong (an officeholder who left and returned became invisible), and nothing detected that until a tester exploited it.
- **Verdicts are hard to predict in one respect.** Most violations that pass through a persisting state are classed `missing`, not `contradiction`. In an open world that is the accurate reading (a handover has not been recorded), but it surprised every author.
- **Prose always says more than the contribution.** 36 of the 173 statements the blind reviewer found in the stories had no predicate to express them.

## What is and is not guaranteed

Formal, backed by the kernel:
- An accepted state has at least one completion of its unknowns in which no stated constraint is violated, in every continuity (`checked`).
- Anything reported `proved` holds for every admissible completion and survives later additions, subject to closures.
- The log is a hash chain, and `replay` re-runs every entry's kernel check.

Judgement, labelled `attested` and never as proof:
- That an artifact's prose says only what its contribution declares.
- That an entry which violates no rule belongs in the setting.
- A steward's approval.

Not provided:
- Authentication. Identities are asserted by the caller.
- Any assurance about what the rules fail to say.
- Detection of a second entity that duplicates an existing one under a new name.

## Known defects and gaps at the end of the milestone

- **Blind review is not enforced.** A reviewer can see an entry's declared facts through `diff` and other read commands; one of the 18 attestations was contaminated that way.
- **Attestation cannot take ranges or negative statements**, which is most of what it could not express.
- **The witness-dependence flag over-reports.** It is sound in the direction that matters, but it calls many results unresolved that no dating could change, and claim-set facts are reported `open` more often than necessary.
- **Replay is weaker than it was.** After the last round it re-runs each entry's kernel check and the chain, but recomputes expectations, claim statuses and stale markings once at the end, not per entry.
- **The kernel is about a third larger than its 1,800-line target**, after the audit fixes.
- **Rejecting a contribution with a deliberately wide rule takes 24 s** since the gate adopted the kernel's default work budget.
- **Two testers were cut short.** Two attempts to run the rules-and-authority tester with different model providers were stopped by the providers' content filters, the first after one submission and the second before any. That role was covered instead by 15 scripted scenarios and a mechanical class sweep over all 41 base predicates, which is exhaustive for the one route the first tester found and says nothing about routes nobody thought of.
- **The owner's approval in the trial was simulated.** Entry 26 was approved in the owner's name by the process running the trial, to exercise the revision path; no person reviewed it.
- **The gate's last-round performance figures were measured once.**

## After the first milestone: a real story bible, and what it changed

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

**Evidence for the additions.**

| Evidence | Result |
|---|---|
| Kernel 1.4 against the reference, fuzzed (measured twice) | 31,500 cases, zero disagreements, including views where every choice combination is unreachable and nearly 10,000 proofs under a single assignment |
| Kernel against the reference's hand-worked cases (measured twice) | 255 of 255 |
| The universal check against a brute-force loop over every assignment, in the reference (measured once) | 5,000 views, about 60,000 single-assignment checks, exact agreement, including which assignment is reported first |
| Proof soundness with choices (measured once) | 6,002 certificates, no counterexample |
| The kernel's shortcut (evaluate once what no choice can affect) against plain re-evaluation (measured once) | 600 generated views, every assignment of each, identical |
| Read commands against brute force over every witness and choice (measured once) | 1,100 random worlds, sound and, within 4,096 combinations, complete |
| Scenario suite (measured twice) | 164 of 164 rows: the original 85 and 79 new ones on a fresh world |

The new scenarios include attempts to use each feature to get something past the checker. Every attempt through choices failed. Two holes were found in the specification's own wording and closed: an expectation could settle an `unknowable` unknown, and narrowing one to a single candidate needed only a steward.

**Second pass** on the same bible, with the new features: a world with five choices (240 combinations), six continuities of which two are retired, 46 dated decisions, four proposals, ten telling rules and twenty claim sets. Of the eleven gaps the first pass listed, six were closed, three narrowed and two unchanged. The player-timed visit is now rejected with the offending value named.

**Cost of choices.** Every check multiplies by the number of reachable combinations, unless the choices touch little of the world. Kernel alone, about a thousand statements (measured once):

| Combinations | Choices touch little | Choices touch nearly everything |
|---|---|---|
| 10 | 25 ms | 212 ms |
| 100 | 25 ms | 2.1 s |
| 1,000 | 26 ms | 19.2 s |

Through the gate, on the demonstration world, a dry run with 1,000 combinations takes 0.11 s when the choices touch one predicate and 9.4 s when they touch the predicate most rules depend on; exact read commands then take about 7 ms per combination.

**What is still true after these additions.**

- Choices are enumerated, so their domains must be small, and one witness must serve every combination. A bible's "at any save point" had to become two to five slots per choice.
- Telling rules are a word filter and a review record. A paraphrase passes the filter.
- There is one clock per world, no counting or other aggregates, and integers are 64-bit, so a span of 10^24 years does not fit.
- Above 4,096 combinations, reports about choices are approximate and say so.
- Nothing here changes the first milestone's central finding. All of this checks the rules that were written.

## A second benchmark: a large canon built from conflicting sources

The system was next used on slices of a large, long-established body of lore (kept private; nothing of it is in this repository), chosen because each is hard in a different way: an event told by many in-world accounts that disagree, with no neutral record underneath; several mutually exclusive courses of events that are all held to have happened, after which one history continues; eras whose lengths are disputed; one being known under several names; and a change of description later explained in-world. Every formal fact was tied to a recorded source.

**First pass** (five slices, about 185 facts, 26 accounts). Three slices fitted closely. The exercise found two defects, both fixed: a marking on an unknown was enforced only in the continuity that declared it, so an `unknowable` answer could be stated in a new branch; and a revision could quarantine an entry whose declarations it used. It also found four places where the model itself fell short.

**What was added in response** (kernel specification 1.5, and the gate):

| Where the model fell short | Addition |
|---|---|
| Accounts judged line by line all came out `open`, which is correct and useless | **Hypotheses**: `accounts` supposes each claim set true and reports which could be true at all, which pairs cannot be true together and why, and the families that can, grouped by dispute; `suppose` answers a question under a hypothesis. Nothing supposed enters canon. |
| Branches that come back together; later canon placed in the shared trunk broke most branches | **Merged continuities**: a base, several strands, and only explicitly carried facts crossing into the history that continues |
| One being under several names | **`same`** statements in the kernel, and `same` / `not same` lines in claim sets |
| A year of an era assumed the length of every earlier era | **Offset terms**: a date relative to an unknown, and claim lines that may refer to canon's unknowns |

**Second pass**, with those features, on the same material:

| Measure | First pass | Second pass |
|---|---|---|
| Exclusive branches that stay consistent once later canon is stated | 2 of 7 | 7 of 7 |
| Violations from stating every branch's outcome together | 567, across nine views | 63, all in the merged view |
| Families of compatible accounts | found by hand-building a view per account | found by `accounts`: the same two main families, plus one the manual matrix had not examined |
| A disputed duration that had been refuted only because an era length was assumed | refuted | open, as it should be |
| An account that was open line by line and wrong as a whole | not detectable | tenable alone; clashes, with a certificate, with two other traditions' identities |

**Evidence for the additions.**

| Evidence | Result |
|---|---|
| Kernel 1.5 against the reference, fuzzed (measured twice) | 24,000 cases, zero disagreements |
| Kernel against the reference's hand-worked cases (measured twice) | 293 of 293 |
| Proof soundness with names and offsets, in the reference (measured once) | 15,002 certificates, about 191,000 witness and choice pairs, no counterexample |
| `same` against textual replacement of one name by the other (measured once) | 3,000 views, identical |
| Scenario suite (measured twice) | 218 of 218 rows across three sequences; the third, 54 scenarios on a world written for it, covers these four features |

Every attempt in the third sequence to misuse a feature failed for the reason the specification gives, including settling an `unknowable` unknown by carrying it into a merged continuity and dodging a constraint by giving an entity a new name. The sequence also found defects in the first published build of these features: a hypothesis that fails for every candidate of an unknown was reported `unresolved`; three read commands did not read names through `same`; and the count of answers left out by a read command was not a count of answers. All are fixed.

**The gate's own verdicts, tested last and found wanting.** Acceptance always rests on a kernel check, but the gate also reports things in its own voice: that a violation does not depend on the witness, that a claim is `refuted`, that a hypothesis is `untenable`, that a proposal is `adoptable`. A harness was written that generates small random worlds, computes the truth by brute force with the kernel over every witness and every choice assignment, and compares it with eight kinds of report. Against the build published with these features it found counterexamples for seven of the eight: definite words on things that were true only for some completions, mostly where an `unreachable` statement depends on an unknown, or where a claim line and a fact both mention unknowns. None could cause a wrong acceptance. Each was fixed by falling back to the conservative report (`open`, `unresolved`, pairs in place of families), and the 22 shrunk counterexamples are kept as tests. After the fixes: 40,000 worlds, about 800,000 checks across the eight properties, no counterexample (measured once). The cost is fewer definite verdicts exactly where reachability depends on what is unknown. The lesson is the same as for the kernel: nothing in this system was right until something independent had checked it.

**What remains a matter of kind, not of features.**

- The system can show that two accounts cannot both be true, with a certificate. It cannot say which is. Where a setting has only accounts and no record, that is the whole answer it can give.
- A setting that holds a statement and its denial as jointly true in one history cannot be represented in one view. The system keeps them apart, in strands of a merged continuity or in separate hypotheses, and records that they clash. "All of the exclusive outcomes happened" is thereby avoided, not stated.
- A being that is one with another and yet opposed to it, events before time began, and a text that describes what happened after it was written, are outside what a consistency checker can hold, except by exempting them from the rule they break.

**What remains a matter of features.**

- Families are exact only within a dispute of at most 16 claim sets (10 when identity lines are involved), and depend on how sources were divided into claim sets.
- An identity can be asserted or denied, not left graded: there are no aspects, and no rebirth.
- Nothing records that one statement was added to explain another, so an explanation that loses its object looks like any other stale entry.
- The limits listed after the first milestone and the first benchmark still hold: enumerated choices, one writer, full re-evaluation, a word filter for telling rules, and above all that everything here checks the rules that were written.
