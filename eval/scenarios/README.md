# Loreproof milestone-1 scenario suite

Each directory `NN-slug/` (or `NNx-slug/`) is one test, applied in order of directory name to a fresh
world built from `worlds/ondermere/genesis.lore`. `eval/run_scenarios.py` reads them; see its `--help`.
Expectations follow `docs/system-spec.md` and `docs/kernel-spec.md` (version 1.2), never the program.
`concurrency/` is not a scenario: it holds inputs for the concurrency test (below).

## scenario.txt

Line-based, `key: value`. Blank lines and lines starting with `#` are ignored.

Header (before the first `step:`):

| key | meaning |
|---|---|
| `title`, `submitter`, `role`, `category` | who submits it, in what role, and the test category |
| `tests` | what the test is about (repeatable) |
| `depends` | scenario numbers whose outcome this test relies on; if one of them is skipped or its decision differs from its expectation, this test is skipped |
| `kind` | `single` (default) or `pair` |
| `file` | the contribution (default `contribution.lore`) |
| `known-difference` | a letter: a mismatch here is a known, recorded program difference (none at present) |
| `corrected` | an expectation that turned out to be mistaken, or that a specification change altered, and why (kept for the record) |
| `note` | free text |

The lines after the header up to the first `step:` are the expectations of the submission
itself (`submit FILE --as SUBMITTER`). Each later `step:` line starts a follow-up command,
followed by its own expectations:

```
step: review approve|reject --as ID [note]   review this scenario's pending contribution
step: check PATH [--as ID]                    dry-run another scenario's file (relative to this dir)
step: repair-plan @NN                         repair plan for the entry created by scenario NN
step: attest @NN ARTIFACT CLAIMSFILE --as reviewer:NAME
step: review-packet                           packet for this scenario's pending contribution
step: status                                  state checks; `claim` lines read every claim set's status
```

Pairs (`kind: pair`) declare `a: FILE --as ID` and `b: FILE --as ID`; each `order: ab` or
`order: ba` line forks the world as it is when the scenario is reached, and the steps after it
(`step: submit a`, `step: submit b`) run on that fork. Forks never change the main world.

Expectation keys (any number per step):

| key | checks |
|---|---|
| `expect` | `accepted`, `rejected`, `pending-steward` (pending, class B), `pending-owner` (pending, class C), `refused` (command fails, nothing changes) |
| `class` | the computed class |
| `responsible` | `CLASS STATEMENT`: a class reason with that class names that statement |
| `violation` | `ATOM [kind=..] [assurance=..] [continuity=..] [wd=true/false]` |
| `constraint` | `NAME [attrs]`: some violation of that constraint |
| `constraint-any` | `N1\|N2 [attrs]`: some violation of one of them |
| `open-absence` | a pattern listed in some violation's open absences |
| `expectation` | `ATOM holds=.. assurance=..` for one of this contribution's expectations |
| `expectation-failure` | this expectation does not hold |
| `proof-failure` | `NAME step=N` |
| `claim` | `SET FACT status=.. [continuity=..] [hangs_on=?u] [assurance=..]` (the step's own claims; after `step: status`, all claim sets) |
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

In contribution files, `{HEAD}` is replaced by the current head and `{ENTRY:NN}` by the log entry
that scenario `NN` created.

## Running

```sh
cargo build --release
python3 eval/run_scenarios.py                          # target/release/loreproof
python3 eval/run_scenarios.py --bin PATH --out runs/eval-current
```

Every program call is wrapped as `( ulimit -v 4000000; nice -n 19 timeout 120 ... )`. The run
directory (default `runs/eval-TIMESTAMP/`) holds the world, the forks for the pairs, every command's
JSON output under `outputs/`, and `results.json`. A row's `match` is `yes`, `no`, `known-a` or
`known-b` (a mismatch in a test marked with that known difference), or `skipped` (a dependency
was skipped or its decision differed). The runner exits 1 if any row is `no` or `known-*`, if replay does not reproduce
the state, or if the concurrency test fails. Findings from one earlier run: `FINDINGS.md`.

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
