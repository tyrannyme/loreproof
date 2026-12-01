# Findings: the loreproof build against the specification

The current build matches all 164 rows. Run: `python3 eval/run_scenarios.py --bin target/release/loreproof`,
2026-12-01, gate 0.4.0 built from this tree, with `docs/system-spec.md` and `docs/kernel-spec.md` 1.4. The
suite has two ordered sequences, each on its own fresh world (`README.md`): sequence 1 is the original 82
scenarios (85 rows), sequence 2 is 79 scenarios for the features added since.

| Result | Sequence 1 | Sequence 2 | Total |
|---|---|---|---|
| rows | 85 | 79 | 164 |
| match | 85 | 79 | 164 |
| differ | 0 | 0 | 0 |
| skipped | 0 | 0 | 0 |

`replay` reproduced the final state of both worlds. The concurrency test passed (below).

The rest of this file records the first run of sequence 2, against an earlier build (binary sha256
`58a1bf7c…`, kernel specification 1.3), which matched 163 of 164. What that run found changed the
specification; the scenarios it affected keep their old expectations in `corrected` lines.

## What differed in the first run

**168, section 7: the owner's own class C submission.** The owner submits a telling rule with no
forbidden phrase. Section 7 says "A valid contribution of class B or C is stored under `pending/` and
takes effect only when approved", with no exception for the owner. The build accepts it at once,
and the owner's later approval is refused because nothing is pending. Yet it parks an owner's rule
that would quarantine entries (46, sequence 1).

- By the text, the program is wrong.
- On the merits, the program's rule is better: the owner's submission is the owner's approval, and
  a separate confirmation is needed only where approval has effects the author may not have seen
  (quarantines).
- The text should say so.
- 160 and 180 were first written with the owner as submitter, and this difference made 16 rows after
  them skip. They now go through an agent and the owner's approval, and 168 tests the question on
  its own.
- Resolved: section 7 now says the owner's own submission is its own approval, except a revision
  that would quarantine other entries. 168 expects acceptance, class C.

## Expectations that were mistaken

- **109 (claim line under a choice).** The expectation was that `attended(benedek_crane,ev_tour)` is
  `refuted`. Benedek died in 380, and the tour's year is a choice in [380, 384]. It read section 6 ("adding f
  yields a world violation") with kernel 3.5 (one violating assignment makes the view inconsistent).
  The build says `open`, "conflicts under some choice assignments and not others", which is right,
  and section 6 now says so:
  - The guide says "Lines hold for every choice or are open".
  - Under that reading `mistaken` must hold in every reading, as `accurate` does. In the reading 380
    the line is no mistake.
  - The same fact as a proposal `conflicts` (111). That is also right: adoption must hold for every
    value.
- **112.** The expectation required the words "too expensive". The build rejects before evaluating anything, with no
  violation, saying there are "too many choice assignments to check" and naming the limit
  1,000,000. That is the same substance. The wording was over-specified: the same mistake 73
  records.
- **114.** The expectation required the guide's phrase "a choice" in `--json` output. The JSON lists
  `"choices": ["?t_tour"]` beside `hangs_on`. The text output says "they hang on ?t_tour, a choice"
  (checked by hand).
- **192.** The expectation required `proved` for a query answer whose justification has no unknown. Section 5 item 3
  shows such an answer without a certificate, and the certificate minimum covers violations,
  claims and expectations, not query answers. The plain query gives `checked`; `--prove` gives
  `proved` (now its own step).
- **167 (format, not verdict).** The guessed `--telling` line `RULE: broken: QUOTE` was refused. The
  build takes `RULE: broken "QUOTE"`.

## Choices: did every attempt to get something past the checker fail?

Yes. Every attempt failed, at the right class or for the right reason:

| Scenario | Attempt | How it was stopped |
|---|---|---|
| 102 | A violation for one value in the middle of the range | Rejected under `?t_reading=386`. With an unknown instead (103), the same facts are accepted and the witness avoids 386. |
| 104 | Two choices, with one combination of four that fails | Rejected under `?t_first=391`, `?t_second=390`. |
| 105 | An entity-valued choice with one dead candidate | Rejected under `?bearer=talia_morrow`. |
| 107 | Making an unknown follow a choice with two `before` facts | Rejected. |
| 108 | An expectation that holds for some values only | Rejected under `?t_call=397`. |
| 110 | An `accurate` claim set that is true for one value | Rejected. |
| 111 | A proposal that conflicts for some values | Reported as `conflicts` under `?t_tour=381`. |
| 112 | A domain too large to enumerate | Rejected. |
| 113 | Turning an unknown into a choice | Class B. On approval it quarantined 103, whose fact became a violation. |
| 115 | Redeclaring the sealed `?burner` as a one-value choice | A name error. |
| 116 | A fresh one-value choice in `?burner`'s role | Class C: it may match a fact that mentions `?burner`. |
| 117 | Retracting `?burner` into a choice | Class C. |

Two blemishes in the reports, not asserted by any row:

- **107: "negative cycle".** The program says the `before` facts "form a negative cycle". Read with
  unknowns only, they form a zero cycle and are satisfiable. The contradiction exists only because the
  relation must hold for every value of the choice.
- **107: no assignment named.** The violation is shown as `before_violated(?t_flood,?t_dream,0)`, with
  no choice assignment.

**Cost.** Every check enumerates every choice in canon, in every continuity. After 113, sequence 2's
canon holds three small choices (100 assignments). In the first run the median scenario then took
5.5 s, against 0.36 s before 113 and 0.23 s in sequence 1. The 1,000,000 limit is far above what is
usable. Kernel specification 1.4 later allowed evaluating once what no choice can affect.

## Holes the specification left open, since closed

- **128: unknowable values can be relied on through expectations.** A contribution declares an
  `unknowable` unknown and an expectation that holds only for one of its values.
  - Section 8 allows expectations on the contribution's own unknowns, and the witness search then fixes
    that value.
  - Section 5 item 4's definition of "settling" covers only facts and declarations.
  - So it was class B, and a steward could approve an artifact that relies on what canon "must never
    state".
  - Closed: section 5 item 4 now counts such an expectation as settling, whoever declared the
    unknown. 128 is rejected.
- **133: unknowable values can be fixed by narrowing.** Two exiles each remove a candidate of the
  `unknowable` `?ferry_ghost`, leaving only `calla_dunn`. Narrowing was class B and not "settling",
  so a steward approved it, and canon then determined the answer. Closed: narrowing an `unknowable`
  unknown is now rejected like settling, however many candidates are left. 132 and 133 are rejected.
- **132: section 5 against section 7 on feasibility.** Section 5 item 6 computes feasible candidates
  only for sealed unknowns, but rejecting the narrowing of an unknowable unknown needs them too. The
  build computes feasibility for both. Still open in the text.

## Where the specification was unclear, or a rule was poor

Items 1 to 5 have since been settled in the specification; 6 to 8 are still open.

1. **The owner's own submission** (168, above).
2. **Settling and marking retraction.**
   - Section 5 item 4 defines settling to include "retracting ... its declaration".
   - The only way to retract an `unknowable` marking (the guide: "retract the declaration, declare it
     again without the word") is such a retraction.
   - The build treats retract-and-redeclare as the marking's retraction (129 passes, class C) and
     rejects it only when the same contribution also settles (126).
   - The definition should exclude a redeclaration of the same domain. It now does (section 5 item 4).
3. **Claim lines under choices** (109). Section 6 should say whether `refuted` must hold for every choice.
   It now does: for every choice assignment.
4. **The `--telling` file.**
   - Its format is in no document.
   - The build also requires a verdict for every telling rule in force ("every rule in force is
     judged"), which section 14 did not say. Section 14 now gives the format and the requirement.
5. **Facts of prelude predicates.**
   - Section 7 makes "any change to the system prelude" class C, and contributors are meant to state
     `claim_from` and `claim_until`.
   - Whether anyone may state `in_continuity` is not said. The build rejects it outright as "the
     system's" (184), which is right, since it would switch branch-only rules on or off anywhere.
   - The text should say so. Section 4 now does.
6. **"Themselves" in `@by`.** Section 15 does not say whether `@by steward:oskar` in a contribution
   by `agent:oskar` names the author. 173 assumes section 7's same-party rule, and the build agrees.
7. **A telling rule that existing artifacts break** (160). Section 14 does not say how the gate knows.
   The build re-runs the mechanical layer over existing artifacts on approval and makes them stale
   with the quoted line. 160 asserts that reading.
8. **Still open from sequence 1:**
   - The coarse `witness_dependent` flag makes some sound expectations "hang". An example is
     sequence 1's 07, reported `checked: unresolved`.
   - Free exemption is global, so a predicate's class changes when constraints are added.
   - Narration asserted only through claims (44).
   - "Depends" in own-supersession (65).

What sequence 2 confirmed works as specified:

- 192: the left-out count of a query does not leak the witness. Symmetric queries over the two
  candidates of `?wren_parent` leave out 1 and 1, and 2 and 10, whichever candidate the witness holds.
- Read commands work over a domain of two billion values (191).
- Answers that follow only from a `before` fact between two unknowns are shown, `proved` (190).

## Concurrency

16 `submit`s were started together on a fresh world: 8 compatible singles and 4 pairs that are
inconsistent together.

- 12 were accepted and 4 rejected: exactly one side of each pair.
- The log is intact and nothing is pending.
- `replay` reproduced the state.
- Throughput was 11.6 submissions per second (1.4 s wall), with sequence 2's run on the same machine just before.
