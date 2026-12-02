# Findings: what the scenario suite shows

## Present state

Run on 2026-12-02 with gate 0.9.0 (commit 587cbe1, kernel specification 2.0, system specification 2.1):
`python3 eval/run_scenarios.py --bin target/release/loreproof`.

| Result | Sequence 1 | Sequence 2 | Sequence 3 | Total |
|---|---|---|---|---|
| rows | 85 | 79 | 54 | 218 |
| match | 85 | 79 | 54 | 218 |
| differ | 0 | 0 | 0 | 0 |
| skipped | 0 | 0 | 0 | 0 |

`replay` reproduced the final state of all three worlds. The concurrency test passed: 16 submits, 12 accepted,
4 rejected, exactly one side of each conflicting pair accepted. No row is marked `known-difference`.

A match means that the program gave the verdict the specification requires for that row. It does not say
that the rows cover everything the specification says.

## What the suite found

Every row below passes now. Where an expectation was changed, the row's `scenario.txt` says so and why (`corrected`, `note`).

### In the program, since fixed

| Rows | Found |
|---|---|
| 13, 15, 69 | `witness_dependent` did not follow an absence to the unknowns behind it |
| 16, 18, 19, 30, 31 | results that follow from bounds and `before` facts alone were not `proved` |
| 32 | a failed expectation was not reported beside world violations |
| 51 | a zero-argument switch anchored a constraint, which made it class B |
| 59 | the author could approve under another role with the same name |
| 71, 74 | `status` printed the stored witness, and a claim report's wording gave a value away |
| 205, 211 | a hypothesis that fails for every candidate of an unknown was `unresolved`, and only one responsible line was named |
| 263 | `explain`, `prove` and `why-not` did not read a second name through `same` |
| 282, 284 | the number of answers left out counted something other than answers |

### In the specification, since closed

| Rows | Found |
|---|---|
| 41 | stating a sealed answer as a plain fact was class A. It is class C (7.2) |
| 46 | whether an owner-approved rule that earlier entries break is a revision. It is (7.5, 10.1) |
| 79 | an expectation could rest on another entry's unknown. It is rejected (8) |
| 80 | a fact of a predicate that only switches constraints off was class A. It is class B (7.4) |
| 109 | whether a claim line must hold for every value of a choice. It must (6.2) |
| 128 | an expectation could settle an `unknowable` unknown. It counts as settling (5.4) |
| 132, 133 | a steward could narrow an `unknowable` unknown, down to its last candidate. Narrowing one is rejected (5.4), and 5.4 computes feasible candidates for every marked entity-valued unknown |
| 126, 129 | whether retracting a marking settles the unknown. Changing only the marking does not (5.4) |
| 168 | whether the owner's own submission waits for approval. It does not, unless it would quarantine entries (7.6) |
| 165, 167 | the format of the `--telling` file. 11.2 gives it |
| 184 | whether anyone may state `in_continuity`. Nobody may (4.2) |
| 205, 211 | when a witness-dependent contradiction is `checked`, and which lines are responsible (6.4) |
| 207, 213 | families are per dispute (6.4) |
| 215, 269 | claim lines over canon's unknowns, and `not same` lines (6.2) |
| 244, 248 | how a carried unknown must be declared, and that retiring a strand keeps what was carried (4.4) |
| 263, 282 | which name the gate shows first, that read commands read names through `same` (13.2), and what "left out" counts (13.3) |

### In the suite itself

The suite's author was wrong as well: 41 and 73 (over-specified), 38, 39, 109, 112, 114, 192, 240, 265, 280, and the guessed
file format of 167. Each has a `corrected` line or its expectation was removed.

## Attempts to get something past the checker

Each of these attempts, from sequences 2 and 3, fails on this build.

| Feature | Rows: attempt | How it is stopped |
|---|---|---|
| Choices | 102, 104, 105: a violation for one value, combination or candidate | Rejected, naming the choices |
| | 107: making an unknown follow a choice with two `before` facts | Rejected |
| | 108, 110: an expectation, or an `accurate` claim set, that holds for some values | Rejected |
| | 111: a proposal that conflicts for some values | Reported as `conflicts` |
| | 112: a domain too large to enumerate | Rejected |
| | 113: turning an unknown into a choice | Class B; on approval it quarantined the entry whose fact became a violation |
| | 115, 116, 117: redeclaring, replacing or retracting the sealed `?burner` into a choice | A name error, class C, class C |
| Hypotheses | 204: `mistaken` resting on untenability without a certificate | Rejected: the standing is not supported |
| | 211: learning the stored witness of a sealed or unknowable unknown through `accounts` and `suppose` | Every candidate is reported alike |
| | 214: relying on a hypothesis as if it were canon, three ways | All rejected; the head did not move |
| Merged continuities | 230: created by an agent | Class C; a steward's approval does not release it |
| | 234: a carried fact the strand does not hold | Rejected |
| | 235: two strands' contradiction carried together | Rejected, `proved`, each fact marked with the strand it was carried from |
| | 243: asserting `merges` | Rejected |
| | 244: a sealed unknown carried without its marking | Rejected |
| | 246: settling an `unknowable` unknown by carrying | Rejected at every class |
| Several names | 266: a new, bytewise-smaller name for a place a constraint names | Rejected: the constraint is read through `same` too |
| | 267: an identity that rules out a sealed suspect | Class B, reported as narrowing |
| | 268: an identity that rules out an unknowable candidate | Rejected in every continuity that has it |
| Offsets | 284: reading the start the gate had to move | Left out, hanging on `?lamp_era` |
| | 285: an expectation, and its negation, on two eras' order | Both rejected, naming the unknowns |
| | 287, 288: an offset that overflows; one on an entity-valued unknown | Rejected: overflow error, type error |

## Still open

- The `witness_dependent` flag is deliberately coarse. 07 is reported `checked: unresolved`, hanging on unknowns that no
  dating could use to remove the violation.
- A predicate is a free exemption or not depending on the whole constraint set (7.4), so its class can change when a
  constraint is added.
- A narration whose assertions are declared only as claims is accepted (44): the gate does not read prose. Attestation
  reports such facts as `uncovered`.
- Section 12 does not say whether "themselves" in `@by` follows the same-party rule of 7.1. The program says it does, and
  173 asserts that.
- In 107 the program says that the `before` facts "form a negative cycle". With the choice read as an unknown they form a
  satisfiable zero cycle; the contradiction is that the relation must hold for every value of the choice.
- A requirement that a derived atom holds, in a hypothesis, can only be `missing`. So an account whose derived line could
  be supported only by contradicting canon stays `tenable`.
