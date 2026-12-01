# Loreproof scenario suite

Two ordered sequences of black-box tests through the command line. Each runs on its own fresh world
built from `worlds/ondermere/genesis.lore`. `eval/run_scenarios.py` reads them; see its `--help`.
Expectations follow `docs/system-spec.md` and `docs/kernel-spec.md`, never the program. The suite's
author does not read `gate/`, `kernel/` or `oracle/`.

| Sequence | Where | Scenarios | Rows | Specification |
|---|---|---|---|---|
| 1 | `NN-slug/` (or `NNx-slug/`) here | 82 | 85 (3 pairs run in both orders) | kernel 1.2 and the system specification of its time |
| 2 | `sequence-2/NNN-slug/` | 79 | 79 | kernel 1.3 and the current system specification: choices, markings, claim lines, proposals, telling rules, provenance, continuities, read commands (rows the specification changed carry a `corrected` line) |

Each sequence applies its directories in numeric order. Sequence 2 starts again from genesis, not from
the end of sequence 1, so that its expectations can be derived from genesis and the earlier scenarios
of sequence 2 alone. The 82 scenarios of sequence 1 leave a world full of quarantines, branch
exclusions and a pre-empted mystery, and a difference there would otherwise make new rows skip.
`concurrency/` is not a scenario: it holds inputs for the concurrency test (below).

### Sequence 2 by feature

| Feature (specification) | Scenarios | Attempts to get something past the checker |
|---|---|---|
| Choices (system 5 item 5, kernel 3.5) | 101-117 (17) | 102, 104, 105, 107, 108, 110, 111, 112, 113, 115, 116, 117 |
| Markings on unknowns (5 item 4, 7) | 120-133 (14) | 123, 125, 126, 127, 128, 133 |
| Claim lines (6) | 140-149 (10) | 144, 147, 149 |
| Proposals (13) | 150-158 (9) | 152, 153, 156, 157 |
| Telling rules (14) | 159-168 (10) | 161, 162, 164 |
| Provenance (15) | 170-176 (7) | 172 |
| Continuities (4) | 180-188 (9) | 184, 187, 188 |
| Read commands (5 item 3) | 190-192 (3) | 192 (the witness must not leak through counts) |

Scenarios 114, 165-167, 190 and 192 submit nothing: they only run read commands or `attest`.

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
| `known-difference` | a letter: a mismatch here is a known, recorded program difference (none at present) |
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
```

A `--telling` file has one line per telling rule in force: `RULE: upheld`, `RULE: not applicable`
or `RULE: broken "QUOTED SENTENCE"` (system specification, section 14).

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
| `witness` | `CONT ?u OP VALUE` (`OP` one of `= <= >=`) for the stored witness after the step, read from the head entry's `verdict.json` (system-spec 5.3: no command may print it) |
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

In contribution files, `{HEAD}` is replaced by the current head and `{ENTRY:NN}` by the log entry
that scenario `NN` created.

## Running

```sh
cargo build --release
python3 eval/run_scenarios.py                          # target/release/loreproof, both sequences, about 5 minutes
python3 eval/run_scenarios.py --bin PATH --out runs/eval-current
python3 eval/run_scenarios.py --sequence 2 --concurrency no    # sequence 2 alone, about 4 minutes
```

Every program call is wrapped as `( ulimit -v 4000000; nice -n 19 timeout 120 ... )`. The run
directory (default `runs/eval-TIMESTAMP/`) holds the worlds (`world/` for sequence 1, `world-2/` for
sequence 2), the forks for the pairs, every command's JSON output under `outputs/`, and `results.json`.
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
