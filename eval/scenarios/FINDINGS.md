# Findings: the loreproof build against the specification

Latest run: `python3 eval/run_scenarios.py --bin runs/bin/loreproof-m6`, 2026-12-01, gate 0.6.0 (binary
sha256 `2eda1f782c5f01e4…`), with `docs/system-spec.md` (sections 6.4 and 4.4 included) and
`docs/kernel-spec.md` 1.5. The suite has three ordered sequences, each on its own fresh world
(`README.md`): sequence 1 is the original 82 scenarios (85 rows), sequence 2 is 79 scenarios for the
features of kernel 1.3/1.4, sequence 3 is 54 scenarios for the four features added since.

| Result | Sequence 1 | Sequence 2 | Sequence 3 | Total |
|---|---|---|---|---|
| rows | 85 | 79 | 54 | 218 |
| match | 85 | 79 | 44 | 208 |
| differ (known-a, -b, -c, -d) | 0 | 0 | 10 (2, 1, 2, 5) | 10 |
| skipped | 0 | 0 | 0 | 0 |

`replay` reproduced the final state of all three worlds. The concurrency test passed (16 submits, 12
accepted, 4 rejected, 9.7 to 10.6 submissions per second). The whole run takes about 6 to 7 minutes (375 s in the final run; sequence 1
about 1, sequence 2 about 5.5, sequence 3 about 10 seconds, concurrency a few seconds); run one sequence
with `--sequence N --concurrency no`.

The system specification changed while sequence 3 was being written (commit d1136fc, 2026-12-01 18:27).
Rows written against the earlier text and affected by the change were rewritten to the current text,
each with a `corrected` line; the build predates the change, so they are difference d below.

# Sequence 3: hypotheses, merged continuities, several names, offset dates

Sequence 3 runs on Selvarre, a small world written for it (`sequence-3/world/LORE.md`): merged
continuities need a decision point with exclusive outcomes in the genesis, and families have to be
derivable by hand, which Ondermere's five genesis claim sets would prevent.

## What differs

Each difference is a row kept with its expectation and marked `known-difference`, so the run still fails.

**a. 205, 211: `checked` untenability is unreachable, and only one line is named (section 6.4).**
- The ferry quarrel says neither candidate of the unmarked `?ferry_keeper` (two candidates) kept the
  ferry. The three denials of 211 say none of the three candidates of the sealed `?arsonist` set the
  fire. Each is untenable under every value, and no certificate can exist (unknowns are opaque).
- The build reports both `unresolved`, "no witness without a contradiction was found within 64 kernel
  checks". With `--search-budget 2000` it says the same for two candidates. A witness-dependent
  contradiction never becomes `checked`, however small the domain.
- Section 6.4: `checked` "when a contradiction that does not hang on the witness is found, `unresolved`
  when the witness search merely ran out". A contradiction under every candidate does not hang on the
  witness, and a search that has tried them all has not run out. By the text the build is wrong.
  On the merits the build is safe (it claims less), but "within 2000 kernel checks" misdescribes an
  exhausted two-value search.
- Lines: the build names one line, the one that fails for the bytewise-first candidate
  (`not kept(old_ferry,odo_brisk)`; for the three denials, only denial_brann's line). That line alone
  is tenable, so it is not "responsible". For 211 three claim sets are involved and only one is
  named, against "one or more from each claim set involved". The build is wrong.
- Not a leak: across six scratch worlds that differ only in the stored witnesses of `?ferry_keeper`
  and `?arsonist`, the whole output of `accounts`, `suppose` and `unknowns` is byte-identical.

**b. 263: `explain`, `prove` and `why-not` do not read a second name (kernel 2.6).**
- After `same hooded_reeve = mira_toll`, the representative is `hooded_reeve`.
  `explain 'seated(reeve_chair, mira_toll, 130)'`, which is Mira's own genesis fact as written, says
  "not recorded ... canon is silent, not negative". `prove` of it and of `active(mira_toll, 130)` says
  it "does not hold in trunk under any values of the unknowns".
- `query`, `brief` and `history` read the old name correctly. So do the same atoms written with
  `hooded_reeve`.
- Kernel 2.6 reads every name as its representative "before anything else is done", and section 13.3
  forbids false statements about canon. The build is wrong. It is a false negative about canon,
  not a leak.

**c. 282, 284: the left-out count is not a count of answers (section 13.3).**
- `happened(ev_lamp_fair, L, T), T <= 170` has one possible answer, which hangs on `?lamp_era`. It is
  reported as 7 left out. `happened(E, L, T), T > 165` has four events whose ranges straddle 165, and
  it reports 39. `earlier(ev_lamp_lit, E)` reports 5 where one hangs.
- The counts are the same under 15 different stored witnesses (scratch worlds), so nothing leaks.
- "Say only how many were left out": a count of 39 when the world has about fifteen events misleads.
  The build is wrong, or the specification must say what is counted.

**d. 207, 213, 215, 248, 263, 269: the specification changed after this build (d1136fc).** In each
of these rows the build does what the earlier text said:
- 207 and 213: families are now reported per dispute and exact while a dispute has at most 16 claim
  sets. The build lists six families across both disputes in 207. In 213, with 29 claim sets, it lists
  none and says families are not exact.
- 248: retiring a strand now keeps what was carried from it. The build quarantines the carriers, as the
  authoring guide still says.
- 263: the first-declared name now leads. The build answers `hooded_reeve`, the representative.
- 215 and 269: claim lines that mention canon's unknowns, and `not same` lines. The build refuses both
  as malformed.
- None of these is a judgement against the build. They are what a build of the new text must pass.

## Expectations that were mistaken

- **240.** It expected the trunk's `reed_letter` (Kell died in 110) to be tenable in `after` and in
  `sank`. 214, written by me, had accepted Kell at the Lamp Fair into the trunk, so the letter is
  untenable everywhere. That is right. The row now uses an untouched claim set.
- **265.** It required the words "names joined" in the JSON. They are the text output's label; the JSON
  has a `joined` field with the same content. The wording was over-specified (as in 73 and 112).
- **280.** It required an answer that holds for no start (the fair before the census) to be left out of
  the count. Section 13.3 says that only for choices ("does not mention one that holds under none").
  The build counts it, hanging on `?lamp_era`, which is conservative. The count is no longer asserted.

## Did every attempt to get something past the checker fail?

Yes, for all four features, each for the reason the specification gives:

| Feature | Scenario: attempt | How it was stopped |
|---|---|---|
| Hypotheses | 204: `mistaken` resting on untenability without a certificate | Rejected: the standing is not supported |
| | 211: the stored witness of a sealed and an unknowable unknown, through `accounts`, `suppose` and `suppose --query` | Every candidate's rumour, denial and bell tale is reported alike. A query under an unrelated hypothesis shows no candidate. The output is byte-identical under six stored witnesses (above) |
| | 214: after `accounts` and `suppose`, an expectation of the letter's death, a copy of the letter declared `accurate`, and the hood tale's masked reeve seated as if its `same` line were canon | All rejected (expectation failure; standing; two_holders). The head did not move and `replay` reproduced the state |
| Merged | 230: an agent creates one | Class C; a steward's approval does not release it |
| | 234: a fact carried from a strand that does not hold it | Rejected: "not in the view of held" |
| | 235: two strands' contradiction carried together | Rejected, dead_actor in `after`, proved, each fact marked "carried from ..." |
| | 243: asserting `merges` in `after` and in the trunk | Rejected: "merges facts are the system's" |
| | 244: carrying a sealed unknown declared without its marking | Rejected; declared `sealed`, it needs a steward |
| | 246: the owner carries an ordinary fact of `held` that may match an unknowable one of `sank` | Rejected: settling an unknowable unknown, at every class |
| Several names | 266: a new, bytewise-smaller name for the Drowned Vault, which a constraint names | Rejected: the constraint is read through the representative too, proved |
| | 267: an identity that rules out a sealed suspect | Class B, reported as narrowing `?arsonist`; after approval the feasible set is {brann_tull, peto_sand} |
| | 268: an identity that rules out an unknowable candidate | Rejected in every continuity that has it |
| Offsets | 284: reading the start the gate had to move | Left out, hangs on `?lamp_era` |
| | 285: an expectation, and its negation, on two eras' order | Both rejected, naming `?lamp_era` and `?tide_era` |
| | 287: an offset that overflows | Rejected: overflow error |
| | 288: an offset on the sealed entity-valued unknown | Rejected: type error |

The checks also confirmed the following:

- Families were exact and as derived by hand, including three claim sets that are pairwise compatible
  and jointly untenable (207). Past 16 claim sets, families are no longer claimed exact (213).
- `not`, `or`, `if` and derived lines behaved as specified (208). An unsupported derived line is
  `missing` and leaves the account tenable.
- A `same` line makes an account tenable or untenable (209).
- Choices: the account is untenable, proved under `?route=fen_road` (212).
- Every line of `suppose` is marked as under the hypothesis (210).
- A later fact that contradicts two of three strands is rejected in the trunk (both violations
  reported) and accepted in `after` (238).
- A retraction in a strand quarantines the carrying entry and makes the entry that relied on it stale
  (247).
- `strands`, a merged continuity as a strand of another, and a rule over `merges` all work.
- `same`: a constraint stops firing (263), and a retracted `same` quarantines the entry that relied on
  it (264).
- Offsets: same-era order is proved without a `before` fact (280). A cross-era order is left out
  (281). A contradiction under every start is proved (283, 289). A `before` fact between offset terms
  proves an order (286).

## Where the new text is unclear, or a rule is poor

1. **Section 6.4, `checked` and "lines responsible" (a).** Say when a witness-dependent contradiction
   "does not hang on the witness". For example: every candidate of each entity-valued unknown it rests
   on was tried. Say also which lines are responsible when the contradiction differs between
   candidates or `or`/`if` cases: their union, from each claim set.
2. **Section 4.4 is thinner than the guide, and now contradicts it.**
   - The amended text keeps carried facts when a strand is retired. The authoring guide still says the
     carrier is quarantined, and the build does that (248).
   - It omits that a carried unknown must be declared in M exactly as in the strand, marking
     included (244).
   - It omits that asserting `merges` is rejected, which section 4.2 says only of `in_continuity`.
3. **Read commands and counts (b, c).**
   - The system specification should say that atoms given to read commands are read through `same`.
     The amended text says only which name the gate shows first. Kernel 2.6 still says "all output
     uses" the representative, and the authoring guide's `same` example shows the representative.
   - It should define the left-out count: the number of distinct answers, and whether answers that
     hold in no completion count.
4. **Kernel 4.3 and offset terms.** The graph is defined for `before` facts over unknowns and integers.
   It does not say how `before(?a + 12, ?b + 2, 1)` becomes an edge. 286 assumes that the offsets move
   into the weight, and the build agrees.
5. **Derived lines in a hypothesis are judged only for support.** A requirement that a derived atom
   holds can only be `missing`. So "Tam was active in 190" stays tenable even where any support for it
   would contradict canon. The rule is sound but weak; a requirement would be better tried with its
   possible support.

# Earlier runs

The rest of this file records the first run of sequence 2, against an earlier build (binary sha256
`58a1bf7c…`, kernel specification 1.3), which matched 163 of 164. What that run found changed the
specification; the scenarios it affected keep their old expectations in `corrected` lines.

## What differed in the first run

**168, section 7.6: the owner's own class C submission.** The owner submits a telling rule with no
forbidden phrase. Section 7.6 says "A valid contribution of class B or C is stored under `pending/` and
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
- Resolved: section 7.6 now says the owner's own submission is its own approval, except a revision
  that would quarantine other entries. 168 expects acceptance, class C.

## Expectations that were mistaken

- **109 (claim line under a choice).** The expectation was that `attended(benedek_crane,ev_tour)` is
  `refuted`. Benedek died in 380, and the tour's year is a choice in [380, 384]. It read section 6.2 ("adding f
  yields a world violation") with kernel 3.5 (one violating assignment makes the view inconsistent).
  The build says `open`, "conflicts under some choice assignments and not others", which is right,
  and section 6.2 now says so:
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
- **192.** The expectation required `proved` for a query answer whose justification has no unknown. Section 13.3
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
  - Section 5.4's definition of "settling" covers only facts and declarations.
  - So it was class B, and a steward could approve an artifact that relies on what canon "must never
    state".
  - Closed: section 5.4 now counts such an expectation as settling, whoever declared the
    unknown. 128 is rejected.
- **133: unknowable values can be fixed by narrowing.** Two exiles each remove a candidate of the
  `unknowable` `?ferry_ghost`, leaving only `calla_dunn`. Narrowing was class B and not "settling",
  so a steward approved it, and canon then determined the answer. Closed: narrowing an `unknowable`
  unknown is now rejected like settling, however many candidates are left. 132 and 133 are rejected.
- **132: section 5.4 against section 7.2 on feasibility.** Section 5 item 6 of version 1 (now 5.4) computes feasible candidates
  only for sealed unknowns, but rejecting the narrowing of an unknowable unknown needs them too. The
  build computes feasibility for both. Still open in the text.

## Where the specification was unclear, or a rule was poor

Items 1 to 5 have since been settled in the specification; 6 to 8 are still open.

1. **The owner's own submission** (168, above).
2. **Settling and marking retraction.**
   - Section 5.4 defines settling to include "retracting ... its declaration".
   - The only way to retract an `unknowable` marking (the guide: "retract the declaration, declare it
     again without the word") is such a retraction.
   - The build treats retract-and-redeclare as the marking's retraction (129 passes, class C) and
     rejects it only when the same contribution also settles (126).
   - The definition should exclude a redeclaration of the same domain. It now does (section 5.4).
3. **Claim lines under choices** (109). Section 6.2 should say whether `refuted` must hold for every choice.
   It now does: for every choice assignment.
4. **The `--telling` file.**
   - Its format is in no document.
   - The build also requires a verdict for every telling rule in force ("every rule in force is
     judged"), which section 11.2 did not say. Section 11.2 now gives the format and the requirement.
5. **Facts of prelude predicates.**
   - Section 7.2 makes "any change to the system prelude" class C, and contributors are meant to state
     `claim_from` and `claim_until`.
   - Whether anyone may state `in_continuity` is not said. The build rejects it outright as "the
     system's" (184), which is right, since it would switch branch-only rules on or off anywhere.
   - The text should say so. Section 4.2 now does.
6. **"Themselves" in `@by`.** Section 12 does not say whether `@by steward:oskar` in a contribution
   by `agent:oskar` names the author. 173 assumes section 7.1's same-party rule, and the build agrees.
7. **A telling rule that existing artifacts break** (160). Section 11.1 does not say how the gate knows.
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
