# Findings: the loreproof snapshot against the specification

This records one run of the suite against an earlier build. The current build matches all 85 rows; see
[`docs/evaluation.md`](../../docs/evaluation.md).

Run: `python3 eval/run_scenarios.py --out runs/eval-final`, 2026-12-01, binary `runs/bin/loreproof-snap`
(sha256 `f11f85d8…`, built 05:18). Specification: `docs/system-spec.md` as of 05:33:56 (sha256
`17d032a1…`) and `docs/kernel-spec.md` 1.2. **The system specification changed during this run**,
after the build (see "Specification newer than the build"). There are 82 scenario directories: 79 single
tests and 3 pairs, each pair run in both orders, for 85 rows.

| Result | Rows |
|---|---|
| match | 80 |
| differ: specification text newer than the build | 5 (46, 71, 74, 79, 80) |
| differ: other program defects | 0 |
| skipped | 0 |

`replay` reproduced the final state. The concurrency test passed (below).

## Fixed since the earlier build (history)

The earlier build matched 64 of 74 rows. These differences are gone, and their expectations are unchanged:

- Anchored constraints: in 51, a zero-argument switch is now class C.
- `witness_dependent` through absences: 13 is now accepted after a search over `?t_survey`, and 15 reports `wd=true`. 69 now also asserts `wd=true`.
- Certificates from bounds and `before` facts: 16, 18, 19, 30 and 31 are now `proved`.
- Failed expectations reported next to world violations: 32.
- The same NAME under another role can no longer approve its own contribution: 59.

## Specification newer than the build

Each of these rows follows text added at 05:33. The build predates that text, so these are unimplemented
rules, not regressions.

- **46**: section 9 now treats "an owner-approved contribution that adds rules" as a revision. Expected: parked for the owner, then on approval accepted with 45 quarantined (`unborn_actor(gil_reed,260)`). The build rejects it at submission.
- **79**: section 8 says an expectation may not hang on an unknown the contribution does not declare. `happened(ev_survey,the_sluice,100)` holds only because the stored `?t_survey` is 100. The build accepts it.
- **80**: section 7, free exemption. `unbound(bell_cardo)` should be class B; the build gives class A and accepts it.
- **71 and 74**: section 5.3 says no output may show the witness or let it be inferred.
  - `status` prints `state.witness`. The runner now reads witnesses from `verdict.json`, which is the audit record.
  - The claim report gives `died(anselm_crane,322)` (the stored value) the note "holds only under the value the stored witness gives", but gives `died(anselm_crane,323)` "neither stated nor contradicted". Their status and `hangs_on` agree.
- Not covered by rows: the usage text has no `vocab`, `unknowns`, `diff` or `coverage` (section 11).

## Expectations corrected

- **39, 39b, 41** (specification change): under the new section 7, a fact that may match a fact mentioning a sealed unknown is class C. 39 is still rejected, now as class C. 39b and 41 are now `pending-owner`, and the owner rejects them.
- **41b, new**: the owner approves the same statement. Genesis becomes stale, the feasible set is unchanged, and 36's rumour becomes `entailed`. **42** now depends on 41b and restores genesis as before.
- **41** (the suite's mistake): the suite expected a steward's approval of a class C contribution to be `refused`. The specification only says class C needs the owner, and that a steward's approval is recorded as attested. The build keeps it pending (exit 3), which is all the specification requires.
- **46** (specification change): see above.
- **73** (the suite's mistake): the suite required the code word `resource`. The specification asks for "too expensive to check". The build says that and names the line of the rule.
- Strengthened to the new certificate minimum: 31 and 33 now require `proved`.
- History: 38 and 39 were corrected in the earlier round.

## Unclear or poor rules

- **Spec edited during the run.** It has no per-section version, so a suite cannot say which text it follows (compare kernel 1.2's change list).
- **"Hangs on a witness value"** (sections 5.3, 6 and 8) is not defined operationally. By kernel 3.4's coarse test, the justifications of 04, 26, 61 and 75 are `witness_dependent`, because they rest on derived absences over predicates that have facts with unknowns. Yet those expectations hold in every completion. If section 8 were enforced through that flag, it would reject sound expectations.
- **Derived absences.** Because the test is coarse, 07 ("Hester never learned the stair") is reported `checked: unresolved`, hanging on 11 unknowns including `?burner`. No dating can remove it.
- **Review authority.**
  - A steward can reject a class C contribution (the build allowed it in 39b's old form).
  - A steward's approval of class C silently re-parks it, without saying the owner is needed.
  - The specification says neither who may reject nor what an insufficient approval does.
- **Section 7 against section 9.** The new section 7 paragraph says "adds a constraint". Section 9 says "rules or constraints".
- **Free exemption is global.** It depends on the whole constraint set, so a predicate's class changes when constraints are added. In Ondermere, `records` is a free exemption.
- **Still open from before:**
  - "Depends" in own-supersession (65).
  - `@witness` for an undeclared unknown (40).
  - A narration artifact asserted only through claims (44).
  - An attested `missing` fact counts as `uncovered` (02).
- **Revision verdict labels (78).** A quarantined entry's fact is labelled "this contribution", while the revision's own fact is labelled by its entry number.

## Concurrency

16 `submit`s were started together on a fresh world: 8 compatible singles and 4 pairs that are inconsistent together.

- Every process ended with a decision. 12 were accepted and 4 rejected: exactly one side of each pair, each rejected for the pair's violation.
- `status` shows entries 1..13 with distinct numbers and the right authors, and nothing pending. `log/` holds exactly those entries.
- `replay` reproduced the state with the same hash chain.
- Throughput: 15–17 submissions per second (about 1.0 s wall). Another benchmark was running on the machine at the same time.
