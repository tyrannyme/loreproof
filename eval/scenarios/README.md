# Loreproof scenario suite

Three ordered sequences of black-box tests through the command line. Each runs on its own fresh world:
sequences 1 and 2 built from `worlds/ondermere/genesis.lore`, sequence 3 from its own small world,
`sequence-3/world/genesis.lore` (`sequence-3/world/LORE.md` says what is in it and why it is not
Ondermere). `eval/run_scenarios.py` reads them; see its `--help`.
Expectations follow `docs/system-spec.md` and `docs/kernel-spec.md`, never the program. The suite's
author does not read `gate/`, `kernel/` or `oracle/`.

| Sequence | Where | Scenarios | Rows | Specification |
|---|---|---|---|---|
| 1 | `NN-slug/` (or `NNx-slug/`) here | 82 | 85 (3 pairs run in both orders) | kernel 1.2 and the system specification of its time |
| 2 | `sequence-2/NNN-slug/` | 79 | 79 | kernel 1.3 and the current system specification: choices, markings, claim lines, proposals, telling rules, provenance, continuities, read commands (rows the specification changed carry a `corrected` line) |
| 3 | `sequence-3/NNN-slug/` | 54 | 54 | kernel 1.5 and the system specification with sections 6.4 and 4.4: hypotheses, merged continuities, one thing under several names, dates relative to an unknown |

Each sequence applies its directories in numeric order. Sequences 2 and 3 start again from a genesis, not from
the end of the sequence before, so that its expectations can be derived from genesis and the earlier scenarios
of sequence 2 alone. The 82 scenarios of sequence 1 leave a world full of quarantines, branch
exclusions and a pre-empted mystery, and a difference there would otherwise make new rows skip.
`concurrency/` is not a scenario: it holds inputs for the concurrency test (below).

### Sequence 2 by feature

| Feature (specification) | Scenarios | Attempts to get something past the checker |
|---|---|---|
| Choices (system 5.5 and 13.4, kernel 3.5) | 101-117 (17) | 102, 104, 105, 107, 108, 110, 111, 112, 113, 115, 116, 117 |
| Markings on unknowns (5.3, 5.4, 7.2) | 120-133 (14) | 123, 125, 126, 127, 128, 133 |
| Claim lines (6.2, 6.3) | 140-149 (10) | 144, 147, 149 |
| Proposals (9) | 150-158 (9) | 152, 153, 156, 157 |
| Telling rules (11) | 159-168 (10) | 161, 162, 164 |
| Provenance (12) | 170-176 (7) | 172 |
| Continuities (4.2, 4.3) | 180-188 (9) | 184, 187, 188 |
| Read commands (13.3) | 190-192 (3) | 192 (the witness must not leak through counts) |

Scenarios 114, 165-167, 190 and 192 submit nothing: they only run read commands or `attest`.

### Sequence 3 by feature

| Feature (specification) | Scenarios | Attempts to get something past the checker, or to learn what is hidden |
|---|---|---|
| Hypotheses (system 6.4; 6.2, the `same` lines, and 6.3, standing) | 201-215 (15) | 204 (`mistaken` without a certificate), 211 (the stored witness of a sealed and an unknowable unknown, through `accounts` and `suppose`), 214 (three contributions acceptable only if a hypothesis were canon) |
| Merged continuities (4.4; 3, 4.2, 7.2) | 230-248 (19) | 230 (created by an agent), 234 (carrying a fact the strand does not hold), 235 (carrying two strands' contradiction), 243 (asserting `merges`), 244 (carrying a sealed unknown without its marking), 246 (settling an unknowable unknown by carrying) |
| One thing under several names (kernel 2.6; 7.2) | 260-269 (10) | 266 (renaming the place a constraint names), 267 (narrowing a sealed mystery by an identity), 268 (ruling out an unknowable candidate by an identity) |
| Dates relative to an unknown (kernel 2.3, offset terms) | 280-289 (10) | 284 (reading the moved witness), 285 (an expectation on others' eras), 287 (overflow), 288 (an offset on the sealed unknown) |

Scenarios 210, 213, 239, 280 and 281 submit nothing. Each hypothesis test uses its own people, so that
the expected families of 207 can be derived by hand; 213 checks that past 16 claim sets they are no
longer claimed exact. 207, 213, 215, 248, 263 and 269 follow the specification as amended on
2026-12-01 (commit d1136fc: families per dispute, retired strands keep carried facts, the first-declared
name leads, claim lines over canon's unknowns, `not same`), which came after the build they were run on.

## scenario.txt

Line-based, `key: value`. Blank lines and lines starting with `#` are ignored.

Header (before the first `step:`):

| key | meaning |
|---|---|
| `title`, `submitter`, `role`, `category` | who submits it, in what role, and the test category |
| `tests` | what the test is about (repeatable) |
| `depends` | scenario numbers whose outcome this test relies on; if one of them is skipped or its decision differs from its expectation (or equals an `expect-not`), this test is skipped |
| `kind` | `single` (default) or `pair` |
| `file` | the contribution (default `contribution.lore`) |
| `known-difference` | a letter: a mismatch here is a known, recorded program difference (at present a to d in sequence 3; see `FINDINGS.md`). It still makes the run fail |
| `corrected` | an expectation that turned out to be mistaken, or that a specification change altered, and why (kept for the record) |
| `note` | free text |

The lines after the header up to the first `step:` are the expectations of the submission
itself (`submit FILE --as SUBMITTER`). A scenario with no such lines submits nothing. Each later
`step:` line starts a follow-up command, followed by its own expectations:

```
step: review approve|reject --as ID [note]   review this scenario's pending contribution
step: check PATH [--as ID]                    dry-run another scenario's file (relative to this dir)
step: repair-plan @NN                         repair plan for the entry created by scenario NN
step: attest @NN ARTIFACT CLAIMSFILE|- --as reviewer:NAME [--telling FILE]
step: review-packet                           packet for this scenario's pending contribution
step: status                                  state checks; `claim` lines read every claim set's status
step: run CMD ARGS...                         any command on the world: `loreproof CMD WORLD ARGS... --json`
                                              (arguments split as by a shell; `@NN` becomes NN's entry)
step: text CMD ARGS...                        the same without --json, for `every-line`
step: submit FILE --as ID                     submit another file of this scenario (a scenario whose
                                              first lines are steps submits nothing implicitly)
```

A `--telling` file has one line per telling rule in force: `RULE: upheld`, `RULE: not applicable`
or `RULE: broken "QUOTED SENTENCE"` (system specification, section 11.2).

Pairs (`kind: pair`) declare `a: FILE --as ID` and `b: FILE --as ID`; each `order: ab` or
`order: ba` line forks the world as it is when the scenario is reached, and the steps after it
(`step: submit a`, `step: submit b`) run on that fork. Forks never change the main world.

Expectation keys (any number per step):

| key | checks |
|---|---|
| `expect` | `accepted`, `rejected`, `pending-steward` (pending, class B), `pending-owner` (pending, class C), `refused` (command fails, nothing changes) |
| `expect-not` | a decision this step must not have (used where the specification excludes one outcome but does not fix the other) |
| `class` | the computed class |
| `responsible` | `CLASS STATEMENT`: a class reason with that class names that statement |
| `violation` | `ATOM [kind=..] [assurance=..] [continuity=..] [wd=true/false]` |
| `constraint` | `NAME [attrs]`: some violation of that constraint |
| `constraint-any` | `N1\|N2 [attrs]`: some violation of one of them |
| `open-absence` | a pattern listed in some violation's open absences |
| `expectation` | `ATOM holds=.. assurance=..` for one of this contribution's expectations |
| `expectation-failure` | this expectation does not hold |
| `proof-failure` | `NAME step=N` |
| `claim` | `SET LINE status=.. [continuity=..] [hangs_on=?u] [assurance=..] [vacuous=yes\|no]` (the step's own claims; after `step: status`, all claim sets). `LINE` is a fact or a claim line (`not a`, `a or b`, `a if b, not c`), written without spaces inside atoms; `vacuous` checks whether the report says the line is entailed vacuously |
| `claimset-contains` | `SET TEXT`: some report of claim set `SET` contains `TEXT` |
| `claim-same` | `SET CONT FACT1 FACT2`: both facts of the claim set are reported identically (status, assurance, note, hangs_on) |
| `narrowing` | `?u NAME...`: the narrowing report names these |
| `problem` | substring of the reported problems (kernel errors, malformed input) |
| `stale`, `quarantined`, `restored` | `@NN` or `@genesis`: the step's lists include that entry |
| `entry-status` | `@NN STATUS` after the step |
| `feasible` | `CONT ?u NAME...`: exact feasible set after the step |
| `witness` | `CONT ?u OP VALUE` (`OP` one of `= <= >=`) for the stored witness after the step, read from the head entry's `verdict.json` (system-spec 13.1: no command may print it) |
| `contains` | substring of the step's JSON output |
| `lacks` | a substring that must not appear in the step's JSON output |
| `attest` | `FACT covered\|uncovered\|conflicting` |
| `violations` | `N`, `>=N` or `<=N`: the number of violations reported |
| `choice` | `?c=VALUE`: the output names this choice assignment (as `?c=VALUE` or as `{"?c": "VALUE"}`) |
| `exit` | the command's exit status |
| `answer` | `VAR=VAL[,VAR=VAL...] [assurance=..]`: a `query` answer with these bindings |
| `no-answer` | `VAR=VAL[,...]`: no `query` answer has these bindings |
| `answers` | the number of `query` answers shown (`N`, `>=N`, `<=N`) |
| `left-out` | `N\|>=N\|<=N [hangs_on=?u]`: the `query` answers left out, and what they hang on |
| `proposal` | `@NN STATUS`: `proposals` lists entry NN's proposal with that status (`adoptable`, `conflicts`) |
| `proposal-absent` | `@NN`: `proposals` does not list entry NN |
| `history` | `STATEMENT k=v...`: a `history` row for that statement with these fields (`attributed_to`, `date`, `in_canon`) |
| `account` | `NAMES STATUS [assurance=..] [choice=?c=v]`: the hypothesis report (`accounts` singles and pairs, or `suppose`) for exactly these claim sets (`a` or `a+b+c`). `assurance=proved`/`checked` is the first word (`checked` never `unresolved`); `unresolved` may appear anywhere |
| `account-line` | `NAMES LINE`: that report names LINE among the lines responsible |
| `account-contains` | `NAMES TEXT`: that report contains TEXT |
| `account-same` | `S1 S2 ...`: the single reports agree in everything but the names |
| `no-pair` | `S1+S2`: the pair is not listed as untenable |
| `family`, `families`, `no-family` | `S1 S2 ...` is exactly a family; the number of families; no family contains all of `S1 S2 ...` |
| `field` | `PATH=VALUE`: a field of the JSON output (dotted path; booleans `true`/`false`) |
| `hyp-marked` | every `suppose` answer is marked as holding under the hypothesis, with no bare assurance word |
| `every-line` | after `text`: every non-empty output line contains the text |
| `head-unchanged` | the head equals the head at the start of the scenario |
| `strand-answer`, `strand-answers` | `CONT VAR=VAL[,...]`, `CONT N`: `strands` answers in that continuity |

In contribution files, `{HEAD}` is replaced by the current head and `{ENTRY:NN}` by the log entry
that scenario `NN` created.

## Running

```sh
cargo build --release
python3 eval/run_scenarios.py                          # target/release/loreproof, all three sequences and the concurrency test, about 7 minutes
python3 eval/run_scenarios.py --bin PATH --out runs/eval-current
python3 eval/run_scenarios.py --sequence 2 --concurrency no    # sequence 2 alone, about 4 minutes
python3 eval/run_scenarios.py --sequence 3 --concurrency no    # sequence 3 alone, about 10 seconds
```

On Windows, type `python` for `python3` (the runner finds `loreproof.exe` from the same `--bin`).
The runner needs no shell and runs on Linux, macOS and Windows. Every program call has a 120-second
wall-time limit and runs at the lowest priority (nice 19; below normal on Windows), and on Linux
also under a 4,000,000 KiB address-space limit (`RLIMIT_AS`, as `ulimit -v 4000000`); macOS does not
let a process lower that limit and Windows has none in the standard library, so there no memory limit
applies. The first lines of the output name the binary and the limits in force. The run
directory (default `runs/eval-TIMESTAMP/`) holds the worlds (`world/` for sequence 1, `world-2/` for
sequence 2, `world-3/` for sequence 3), the forks for the pairs, every command's JSON output under `outputs/`, and `results.json`.
A row's `match` is `yes`, `no`, `known-a` or `known-b` (a mismatch in a test marked with that known
difference), or `skipped` (a dependency was skipped or its decision differed). After each sequence the
runner runs `replay` on that sequence's world. It exits 1 if any row is `no` or `known-*`, if a replay
does not reproduce its state, or if the concurrency test fails. Findings from the latest run: `FINDINGS.md`.

## Concurrency test

After the ordered run (or alone, with `--concurrency only`; skip it with `--concurrency no`) the runner
builds a second fresh world and starts 16 `submit` processes at the same moment (each waits on a
start file): 8 contributions that are valid alone and together (scenarios 01, 05, 06, 10, 12, 14,
21, 26) and 4 pairs that are each valid alone and inconsistent together (68, 69, 70, and
`concurrency/pell-*.lore`). It then checks, with the program's own `status` and `replay`, that every
process ended with a decision, the singles were all accepted, exactly one side of each pair was
accepted and the other rejected for a world violation, the head and the entries are 1..head with
distinct entry numbers and the right authors, `log/` has exactly those entries, nothing is pending,
and `replay` reproduces the state with the same hash chain. It prints the throughput
(submissions per second over the wall time of the batch) and writes `concurrency/submissions.json`.
