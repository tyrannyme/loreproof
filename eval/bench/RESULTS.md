# Loreproof gate: scaling measurements

> **Note, 1 December 2026.** Every figure below is from the first milestone's snapshot build (kernel specification 1.2,
> the binaries named under Method), and the benchmark has not been re-run since. Later changes altered them: the last fix
> round of the first milestone (its effect is in [`docs/evaluation.md`](../../docs/evaluation.md), "Scalability"), and the
> choices of kernel specification 1.3 and 1.4 with gate 0.4.0, which multiply the cost of a check by the number of reachable
> choice combinations (same document, "After the first milestone").

Measured 1 December 2026. All numbers are for one machine and one build. Raw records, per-group summaries and
the sampled profiles are in [`results.json`](results.json) beside this file.

## Method

- **Machine.** One 12-core desktop (24 threads) with 61 GiB of RAM, running Linux. Another test (the live trial recorded in
  [`eval/trial/`](../trial/)) was running on the machine for the whole benchmark, so there is background load.
- **Binaries.** Snapshot builds of `loreproof` (sha256 `f11f85d8b341f3c5…`) and `lpk` (`6461b8838290…`), kernel spec 1.2,
  copied to `runs/bin/` and not rebuilt during the benchmark. The current gate classes the small valid contribution below as B
  (its `member` and `told` facts are free exemptions, a rule added after the trial), so with today's build `check` and
  `submit` of it exit 3 and hold it for review instead of storing it; the `submit ok` figures are for the snapshot.
- **Worlds.** [`gen_world.py`](gen_world.py) writes gate contributions. It starts from the synthetic benchmark world
  ([`synthetic/gen.py`](synthetic/), about 15 base facts per person) with the ten constraints of `kernel/bench/tsv_to_lore.py`, and
  adds what the gate's own machinery acts on. The default extras: 10 numeric unknowns (births of new persons, each
  with a recorded parent; 3 start with a value that violates `parent_too_young`, so the witness search has to repair them),
  10 `before` facts, 3 entity-valued unknowns (one sealed, 4 candidates), 10 closures, 5 claim sets with 10 facts in all (one
  `accurate`, one `mistaken`, three `unsettled`; half the facts are copies of canon facts and half are `told` facts not in
  canon, which the gate has to check hypothetically), a second continuity `b1` inheriting `trunk` with one exclusion, 10
  expectations and 10 stored proofs. The genesis statement counts are 1.9k, 18k, 182k and 1.82M, the same sizes as
  the kernel-only figures. Tables label worlds by base facts (1,434 / 14,989 / 150,169 / 1,503,579).
  The small valid contribution has 18 statements: three new persons, their lineage, a membership, two attendances, a telling
  chain and a claim of knowledge that the chain justifies. The invalid one adds a claim one year early (a `missing`) and an
  overlapping reign (a `contradiction`). Worst cases: a 5,000-step parent chain (15k statements), and N rulers of one place
  (4 statements each). The wide contribution is one constraint over `person(A), …, person(E)`.
- **Timing.** [`bench.py`](bench.py) runs every measured command as
  `bash -c 'ulimit -v 12000000; exec nice -n 19 timeout 600 /usr/bin/time -f "%M %U %S" CMD'`, one at a time. Wall time is
  taken around the process. Peak memory is GNU time's maximum resident set size. For the concurrency runs, which are a shell
  script, it is the largest single process. Each measurement was repeated three times; every `submit` ran on a fresh copy of the world. Tables show
  the median and, in brackets, min–max. A run that took over 120 s or timed out was not repeated; those cells show one number.
- **lpk comparison.** `view.lore` holds the trunk view as plain kernel text (vocabulary, claim-set entities, data, unknowns,
  `before` facts) with a valid witness. It does not include the gate's expectation constraints. So `lpk check` is one parse
  and one evaluation of what the gate's trunk check sees.
- **Profiles.** No `perf` here, so [`sample.py`](sample.py) takes an `eu-stack` sample every 3–50 ms and reports the share of
  samples whose stack contains a function (inclusive). The profiled runs were separate from the timed ones.
- **Noise.** The spread across repetitions was under 5% in almost every group. Exceptions: one many-rulers `init` took
  4.4 s against 2.4 s for the other two, and single submits in the log series reach 1.0 s against a bucket median of 0.73 s.
- **Excluded.** Three `lpk check` runs on the chain view used a view file that lacked the `claimset` sort (a generator
  bug, exit 2). They are in `runs/bench/raw-excluded.jsonl`, and the chain view was rerun after the fix. The "1,000 unknowns" point of
  the first unknowns sweep has only 873: the generator ran out of eligible parents at 10^4. The fixed generator reuses
  parents, and the 2,000 and 3,000 points were run with it.

## 1. Per-operation cost against world size

| operation | 1,434 facts | 14,989 facts | 150,169 facts | 1,503,579 facts |
|---|---|---|---|---|
| `init` | 0.037 s (0.037–0.040) | 0.288 s (0.284–0.296) | 3.19 s (3.17–3.20) | 43.1 s (43.0–44.0) |
| `check` ok | 0.036 s (0.033–0.036) | 0.272 s (0.269–0.285) | 3.15 s (3.14–3.15) | 42.3 s (42.2–42.7) |
| `submit` ok | 0.037 s (0.037–0.038) | 0.294 s (0.291–0.295) | 3.16 s (3.16–3.18) | 42.4 s (42.2–43.0) |
| `submit` bad (to rejection) | 0.014 s (0.014–0.014) | 0.095 s (0.094–0.100) | 0.998 s (0.993–0.998) | 12.2 s (12.1–12.3) |
| `query` | 0.010 s (0.009–0.010) | 0.064 s (0.061–0.066) | 0.606 s (0.600–0.606) | 7.87 s (7.84–7.88) |
| `explain` | 0.008 s (0.008–0.009) | 0.052 s (0.052–0.053) | 0.518 s (0.513–0.523) | 6.25 s (6.24–6.27) |
| `brief` | 0.009 s (0.009–0.009) | 0.067 s (0.063–0.069) | 0.640 s (0.634–0.644) | 8.34 s (8.29–8.40) |
| `prove` | 0.009 s (0.008–0.009) | 0.055 s (0.054–0.059) | 0.521 s (0.519–0.524) ✗ | 6.24 s (6.24–6.27) ✗ |
| `replay` (1 entry) | 0.032 s (0.031–0.033) | 0.277 s (0.268–0.280) | 3.11 s (3.09–3.13) | 41.7 s (41.6–41.9) |
| `lpk check` | 0.005 s (0.005–0.006) | 0.023 s (0.023–0.023) | 0.224 s (0.223–0.224) | 2.74 s (2.71–2.74) |

✗: `prove ancestor(grandparent, grandchild)` exits 1, "the search found no certificate within its budget", at 150k and 1.5M facts.
It succeeds at the two smaller sizes.

Peak memory (MB, median):

| operation | 1,434 | 14,989 | 150,169 | 1,503,579 |
|---|---|---|---|---|
| `init` / `check` / `submit` ok | 11 | 70–72 | 659–672 | 6,162–6,463 |
| `submit` bad | 10 | 55 | 512 | 5,061 |
| `query` / `explain` / `brief` / `prove` | 6–7 | 31–32 | 262–272 | 2,514–2,614 |
| `replay` | 11 | 72 | 684 | 6,499 |
| `lpk check` | 3 | 12 | 101 | 976 |

Gate time as a multiple of `lpk check` on the same view:

| base facts | `submit` ok | `submit` bad | `query` | `replay` |
|---|---|---|---|---|
| 1,434 | 7.3× | 2.8× | 2.0× | 6.2× |
| 14,989 | 12.9× | 4.2× | 2.8× | 12.1× |
| 150,169 | 14.1× | 4.4× | 2.7× | 13.9× |
| 1,503,579 | 15.5× | 4.5× | 2.9× | 15.2× |

Bare worlds (one continuity; no unknowns, claim sets, closures, expectations or proofs):

| world | `init` | `submit` ok | `replay` | `lpk check` |
|---|---|---|---|---|
| 14,989 facts | 0.074 s (0.073–0.084) | 0.071 s (0.070–0.074) | 0.066 s (0.065–0.070) | 0.024 s (0.023–0.024) |
| 150,169 facts | 0.718 s (0.713–0.720) | 0.715 s (0.714–0.735) | 0.674 s (0.671–0.674) | 0.222 s (0.220–0.224) |

The rejection diagnostic does not grow with the world: 4.3–4.5 KB of text and 10.9–11.2 KB with `--json` at every size.
It reports both violations in both continuities, with justification, canon and own facts, bounds and, for the contradiction,
a certificate.

**Reading.** Every command grows about linearly with world size: from 10^4 to 10^5 to 10^6 facts, `submit` goes
0.29 → 3.2 → 42 s, slightly worse than linear at the top. Commands that change or verify canon cost 13–15 times one kernel
check and need 6.5 times its memory (6.3 GB against 1.0 GB at 1.5M facts). Read-only commands cost about 2.8 kernel checks
and 2.6 times its memory. The gate's floor, with one continuity and none of the extras, is about 3 kernel checks
(0.72 s against 0.22 s at 150k). With the default extras it is 14. A profile of `submit` at 150k facts puts the difference here:
62% of samples are in claim-set status (`claims::statuses`), 49% in `claims::hypothetical`, and 49% in the kernel's parser.
For each claim-set fact that is not in the model, in each continuity that has it, the gate rebuilds the whole view as text,
re-parses it and checks it. Ten claim facts give 10 such rebuilds per command. Rejection is a third of the cost of
acceptance because the gate stops before claim sets, sealed candidates and expectations. One oddity in the output: the
`missing` violation is reported as "checked: unresolved (no witness found within the search budget)" even though the search
stopped after 0.1 s because the other violation does not depend on the witness. The budget did not run out.

## 2. Cost against log length (14,989 facts)

1,000 small valid contributions applied in sequence, three times from a fresh `init`.

| log entries before the submit | submits | median | per-rep medians | min–max | peak MB |
|---|---|---|---|---|---|
| 1–10 | 30 | 0.292 s | 0.291 / 0.295 / 0.289 | 0.278–0.310 | 72 |
| 11–100 | 270 | 0.302 s | 0.302 / 0.302 / 0.316 | 0.284–0.352 | 76 |
| 101–200 | 300 | 0.342 s | 0.342 / 0.339 / 0.352 | 0.313–0.383 | 81 |
| 201–400 | 600 | 0.399 s | 0.395 / 0.399 / 0.405 | 0.347–0.685 | 91 |
| 401–600 | 600 | 0.490 s | 0.490 / 0.504 / 0.489 | 0.432–0.796 | 106 |
| 601–800 | 600 | 0.600 s | 0.600 / 0.599 / 0.600 | 0.533–0.692 | 118 |
| 801–1000 | 600 | 0.730 s | 0.730 / 0.734 / 0.730 | 0.654–1.014 | 134 |

| entries | `replay` | `check` bad | `status` | `replay` peak MB |
|---|---|---|---|---|
| 11 | 2.55 s (2.54–2.56) | 0.095 s (0.094–0.100) | 0.034 s (0.034–0.038) | 81 |
| 101 | 24.3 s (24.3–25.1) | 0.107 s (0.106–0.107) | 0.038 s (0.036–0.038) | 90 |
| 1,001 | 422 s (418–423) | 0.243 s (0.241–0.251) | 0.072 s (0.069–0.074) | 155 |

The 1,000 submits took 509–514 s in total per repetition.

**Reading.** Per-submit time is linear in the log: about 0.29 s + 0.45 ms per existing entry, so it is 2.5 times higher at
1,000 entries. Memory grows the same way (72 → 134 MB). A rejected contribution grows less (0.095 → 0.243 s), and `status`
barely grows. Profiles of a submit at 1,001 entries (3 runs, 455 samples) show where the growth is. `Canon::build` takes
31% of samples, against 14% at entry 1, nearly all of it in `Built::add`. `Built::add` finds its output file with a linear search of a list
that has one file per log entry, for every statement, and the view is built once per continuity and once per hypothetical claim
fact. `Store::load`, which reads every entry's verdict, takes 13%. `replay` is quadratic overall: it runs the full
acceptance pipeline once per entry, and each of those runs is itself linear in the log. That is 0.23 s per entry at 11
entries, 0.24 s at 101 and 0.42 s at 1,001. In its profile (101 entries), 68% of samples are claim-set status and 51% the
kernel parser, the same split as a submit. At 1,001 entries, a full replay takes 7 minutes on a world of only 15k facts.

## 3. Cost against the things that multiply work (14,989 facts, others at the defaults)

Numeric unknowns, each with a `before` fact; 3 need repair by the search:

| unknowns | `before` facts | `init` | `submit` ok | `replay` | `submit` peak MB | `lpk check` |
|---|---|---|---|---|---|---|
| 0 | 0 | 0.289 s (0.286–0.292) | 0.292 s (0.277–0.294) | 0.273 s (0.272–0.275) | 72 | 0.023 s |
| 10 | 10 | 0.300 s (0.288–0.303) | 0.300 s (0.292–0.301) | 0.275 s (0.266–0.277) | 71 | 0.023 s |
| 100 | 100 | 0.332 s (0.331–0.339) | 0.330 s (0.317–0.340) | 0.308 s (0.307–0.311) | 75 | 0.026 s |
| 873 | 1,000 | 15.0 s (15.0–15.0) | 14.9 s (14.9–15.0) | 14.9 s (14.9–14.9) | 98 | 0.029 s |
| 873 | 3,000 | 15.1 s (15.1–15.1) | 15.1 s (15.0–15.1) | 15.0 s (15.0–15.0) | 106 | 0.032 s |
| 2,000 | 2,000 | 229 s (1 run) | 228 s (1 run) | 228 s (1 run) | 172 | 0.037 s |
| 3,000 | 3,000 | timeout at 600 s | not run | not run | – | – |

Unknowns whose starting value violates a constraint (100 unknowns, 100 `before` facts):

| repairs needed | `init` | `init` verdict | later `submit` ok |
|---|---|---|---|
| 0 | 0.322 s (0.321–0.325) | accepted | 0.326 s |
| 10 | 0.356 s (0.351–0.359) | accepted | 0.325 s |
| 30 | 0.401 s (0.395–0.401) | accepted | 0.315 s |
| 60 | 0.484 s (0.477–0.484) | accepted | 0.318 s |
| 70 | 0.290 s (0.288–0.292) | **rejected** | – |

Candidates of the sealed unknown:

| candidates | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 2 | 0.286 s (0.285–0.294) | 0.275 s (0.273–0.291) | 0.273 s (0.267–0.274) | 71 |
| 8 | 0.311 s (0.309–0.324) | 0.308 s (0.303–0.313) | 0.292 s (0.287–0.293) | 71 |
| 32 | 0.423 s (0.421–0.432) | 0.416 s (0.412–0.422) | 0.409 s (0.402–0.414) | 71 |
| 128 | 0.865 s (0.851–0.874) | 0.862 s (0.855–0.864) | 0.841 s (0.840–0.849) | 72 |

Continuities (each a child of `trunk`):

| continuities | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 1 | 0.178 s (0.176–0.179) | 0.170 s (0.169–0.176) | 0.167 s (0.162–0.169) | 58 |
| 2 | 0.287 s (0.282–0.293) | 0.291 s (0.291–0.291) | 0.272 s (0.271–0.274) | 72 |
| 4 | 0.521 s (0.512–0.529) | 0.516 s (0.511–0.521) | 0.506 s (0.497–0.511) | 98 |
| 8 | 0.976 s (0.955–0.987) | 0.978 s (0.965–0.979) | 0.949 s (0.941–0.950) | 150 |

Claim-set facts (half found in the model, half hypothetical):

| claim-set facts | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 10 | 0.292 s (0.290–0.301) | 0.291 s (0.286–0.291) | 0.272 s (0.272–0.277) | 72 |
| 100 | 1.75 s (1.73–1.75) | 1.75 s (1.75–1.75) | 1.72 s (1.71–1.73) | 71 |
| 1,000 | 16.5 s (16.4–16.5) | 16.5 s (16.5–16.6) | 16.5 s (16.4–16.7) | 72 |

Expectations (two fifths base facts, two fifths derived `ancestor` facts, one fifth absences):

| expectations | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 10 | 0.296 s (0.294–0.298) | 0.292 s (0.292–0.296) | 0.287 s (0.284–0.290) | 71 |
| 100 | 0.333 s (0.333–0.340) | 0.334 s (0.334–0.335) | 0.316 s (0.316–0.317) | 72 |
| 1,000 | 0.754 s (0.752–0.761) | 0.740 s (0.738–0.753) | 0.731 s (0.726–0.733) | 75 |
| 10,000 | 7.33 s (7.32–7.34) | 7.08 s (7.05–7.09) | 7.02 s (6.99–7.03) | 112 |

Stored proofs (two-step `ancestor` certificates):

| proofs | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 10 | 0.303 s (0.302–0.303) | 0.292 s (0.291–0.297) | 0.282 s (0.279–0.284) | 72 |
| 100 | 0.298 s (0.297–0.305) | 0.296 s (0.294–0.301) | 0.274 s (0.270–0.281) | 72 |
| 1,000 | 0.300 s (0.298–0.304) | 0.305 s (0.300–0.312) | 0.283 s (0.282–0.286) | 73 |
| 10,000 | 0.390 s (0.388–0.400) | 0.391 s (0.391–0.392) | 0.371 s (0.370–0.373) | 104 |

**Reading.** In every sweep the kernel's own time hardly moves (0.023–0.037 s), so all the growth is the gate's. The cost
per item, at 15k facts:

- **Numeric unknowns** are worst: cubic. 100 cost 0.04 s, 873 cost 15 s and 2,000 cost 229 s, and 3,000 did not finish
  in 600 s. The extra `before` facts cost almost nothing (873 unknowns with 3,000 of them: 15.1 s against 15.0 s). The
  profile (282 samples) puts 97% of the time in `prover::Prover::new`. It computes all-pairs shortest paths over every unknown of
  the view (n³), and it does so again for every certificate attempt: each positive expectation and each entailed or refuted claim
  fact, in each continuity. The witness search itself (Bellman-Ford) is 1–1.4% of samples.
- **Repairs** are cheap (about 3 ms each), but the search repairs one violation per kernel check and stops after 64 checks.
  So 70 independently repairable unknowns are rejected as "checked: unresolved, no witness found", although a witness exists.
- **Sealed candidates** cost about 4.6 ms each: 2.3 ms per candidate in each of the two continuities, one bounded search on the already-loaded view.
- **Continuities** cost about 0.115 s each, linear.
- **Claim-set facts** cost about 16 ms per fact, linear. About 400 of the 1,000 are hypothetical, and each is checked in both
  continuities: about 20 ms per check, a full re-parse and evaluation, close to one `lpk check` (23 ms).
- **Expectations** cost about 0.7 ms each (a certificate search each), linear.
- **Stored proofs** cost about 0.01 ms each.

## 4. Throughput under concurrency

N `submit` processes started at the same moment, each with a different valid contribution.

| world | processes | total wall | submits/s (per rep) | accepted | failed | `replay` afterwards |
|---|---|---|---|---|---|---|
| 14,989 facts | 8 | 2.40 s (2.38–2.42) | 3.36 / 3.34 / 3.31 | 8 / 8 / 8 | 0 | 2.09 s (2.08–2.10) |
| 14,989 facts | 32 | 9.54 s (9.24–9.59) | 3.35 / 3.46 / 3.34 | 32 / 32 / 32 | 0 | 7.63 s (7.61–7.65) |
| 14,989 facts | 128 | 39.0 s (38.7–39.6) | 3.28 / 3.31 / 3.23 | 128 / 128 / 128 | 0 | 31.5 s (31.4–31.5) |
| 150,169 facts | 32 | 101 s (1 run) | 0.32 | 32 | 0 | 90.1 s |
| 150,169 facts | 128 | 123 s (1 run) | 1.04 (39 accepted) | 39 | **89** | 106 s |

**Reading.** The lock serialises completely. Throughput is one submit at a time, 3.3/s at 15k facts, whatever the number
of waiters, and nothing is lost through 128 processes there. A waiting process takes the lock before loading the world, so
waiters use almost no memory: the peak stayed that of one submit (81 MB at 15k, 700 MB at 150k). The limit is the fixed
120 s lock wait. At 150k facts (3.1 s a submit), 39 of 128 got through. The other 89 ended with exit 2, "the world is
locked by another command … and was not released within 120 s", and nothing of theirs was recorded. Every log was
consistent afterwards: `replay` succeeded on all of them.

## 5. Worst cases through the gate

| world | operation | wall | peak MB | exit | output |
|---|---|---|---|---|---|
| chain, 5,000 steps | `init` | 4.69 s (4.67–4.75) | 829 | 0 | |
| chain | `check` / `submit` one more generation | 4.70 s (4.65–4.72) | 827 | 0 | |
| chain | `query ancestor(c2500, D)` | 5.14 s (5.13–5.15) | 822 | 0 | 62 KB |
| chain | `explain ancestor(c0, c4999)` | 14.2 s (14.2–14.4) | 930 | 0 | **50 MB** |
| chain | `explain … --json` | 15.6 s (15.6–15.7) | 1,103 | 0 | **951 MB** |
| chain | `brief c2500` | 9.46 s (9.44–9.52) | **2,628** | 0 | 119 KB |
| chain | `prove ancestor(c0, c50)` | 2.35 s (2.33–2.36) | 818 | **1** | no certificate |
| chain | `prove ancestor(c0, c4999)` | 2.36 s (2.33–2.38) | 823 | **1** | no certificate |
| chain | `replay` | 4.69 s (4.64–4.70) | 832 | 0 | |
| chain | `lpk check` | 2.30 s (2.30–2.30) | 805 | 0 | |
| 20,000 rulers | `init` | 2.42 s (2.41–4.44) | 161 | **1** | too expensive to check |
| 20,000 rulers | `lpk check` (default budget 2·10^9) | 4.49 s (4.46–4.49) | 41 | 0 | |
| 20,000 rulers | `lpk check --max-work 200000000` | 2.28 s (2.28–2.28) | 41 | 2 | `resource` |

Many rulers of one place, around the gate's work budget:

| rulers | `init` | `submit` ok | `replay` | `lpk check` |
|---|---|---|---|---|
| 5,000 | 0.633 s (0.631–0.638) | 0.631 s (0.629–0.635) | 0.625 s (0.617–0.627) | 0.298 s |
| 10,000 | 2.35 s (2.35–2.38) | 2.37 s (2.36–2.37) | 2.34 s (2.33–2.36) | 1.14 s |
| 14,000 | 4.54 s (4.51–4.54) | 4.51 s (4.51–4.51) | 4.50 s (4.49–4.51) | 2.20 s |
| 16,000 | rejected, 2.38 s (2.37–2.38) | – | – | 2.89 s |

A deliberately wide constraint (`person(A), …, person(E)`, five-way product):

| world | operation | time to verdict | peak MB | exit | output |
|---|---|---|---|---|---|
| 14,989 facts | `check` | 2.46 s (2.45–2.46) | 43 | 1 | 457 bytes |
| 14,989 facts | `submit` | 2.46 s (2.45–2.46) | 43 | 1 | 457 bytes |
| 150,169 facts | `check` | 3.04 s (3.02–3.04) | 384 | 1 | 457 bytes |
| 150,169 facts | `submit` | 3.04 s (3.04–3.06) | 384 | 1 | 457 bytes |

**Reading.**

- **Ancestry chain.** The chain costs the gate twice the kernel (4.7 s against 2.3 s, same memory, 0.83 GB).
  The output commands are where it breaks. `explain` of the end-to-end ancestor prints 9,999 lines with indentation growing to
  10,001 characters, 50 MB of text. With `--json` it prints 951 MB, in 15.6 s. `brief` needs 2.6 GB. The certificate search
  finds no proof even for a 50-step ancestor, nor, in the synthetic world at 150k facts and up, for a grandparent.
- **Many rulers.** The gate's work budget is 2·10^8, ten times below `lpk`'s default 2·10^9. The 20,000-rulers
  world, which `lpk` checks in 4.5 s and 41 MB, cannot even be initialised: the gate rejects it in 2.4 s, "too expensive to
  check … at this contribution, line 44" (the `two_rulers` constraint). The cut-off lies between 14,000 rulers (accepted,
  4.5 s) and 16,000. Below it the gate costs twice `lpk`.
- **Wide constraint.** It is rejected in 2.5–3.0 s with a 457-byte message that names the budget ("too expensive to check:
  the work budget ran out …") and the contribution's line, but not the constraint's text or name. Memory stays at the
  view's size, so the work budget does bound memory as the kernel specification requires.

## Practical limits

These are for this machine, with the default extras unless stated. Values between measured points are interpolated on a log-log
scale. Values beyond the measured range are marked as extrapolated.

| operation | passes 1 s | passes 10 s |
|---|---|---|
| `init`, `check`, `submit` ok (default extras) | about 50k facts | about 400k facts |
| same, bare world (one continuity, no extras) | about 210k facts | about 2M facts (extrapolated) |
| `submit` bad (time to rejection) | about 150k facts | about 1.2M facts |
| `query`, `explain`, `brief`, `prove` | about 240k facts | about 1.9M facts (extrapolated) |
| `lpk check` alone | about 600k facts | about 5M facts (extrapolated) |
| `submit` against log length, at 15k facts | about 1,600 entries (extrapolated from the linear fit) | not reached; about 20,000 if it stays linear (extrapolated) |
| `submit` against log length, at 150k facts | already 3.2 s at entry 1 | not measured |
| `replay`, at 15k facts | about 4 entries | about 43 entries; 7 minutes at 1,001 |
| `replay`, at 150k facts | 1 entry (3.1 s) | about 4 entries (90 s at 33) |
| numeric unknowns, at 15k facts | between 100 and 873 (about 320 on a cubic fit) | about 760 on the same fit |
| claim-set facts, at 15k facts | about 45 | about 600 |
| expectations, at 15k facts | about 1,400 | about 14,000 (extrapolated) |
| continuities, at 15k facts | about 8 | about 85 (extrapolated) |
| sealed candidates, at 15k facts | about 160 (extrapolated) | not reached |
| concurrent submitters before lock-wait failures | none failed with 128 at 15k facts; about 400 by arithmetic (120 s / 0.3 s), not measured | at 150k facts, 39 of 128 got through and 89 failed |

Hard walls rather than slopes:

- The search repairs at most 63 violations per command (budget of 64 kernel checks).
- The gate's work budget (2·10^8) rejects worlds the kernel checks in seconds.
- `explain --json` output grows with the square of derivation depth (951 MB at depth 5,000).
- Memory is about 4.3 KB per base fact for the commands that change canon (6.3 GB at 1.5M facts). A world of
  about 2.5M facts would not fit under the 12 GB cap used here (extrapolated).

## The three changes that would move these limits most

1. **Parse and resolve each continuity's view once per command, and derive the hypothetical views from it.** Today
   every claim-set fact that is not in the model, in each continuity, triggers a full text rebuild (`Canon::build`), a re-parse and a fresh
   check, and the parse alone is half of all samples. Building the hypothetical view by adding one resolved fact to the
   already-resolved view would remove most of the gap between the bare world (3× `lpk`) and the default world (14× `lpk`). The
   same goes for the claim-set term (16 ms per fact) and for half of `replay`'s per-entry cost.
2. **Take log length out of the per-command cost.** `Built::add` finds its file by linear search over one file per
   log entry, for every statement and every build. `Store::load` re-reads every verdict. `replay` runs the full pipeline
   (search, certificates, claim statuses) once per entry, so it is quadratic. Indexing the files by name, caching the loaded log,
   and letting replay check each entry under its recorded witness without rebuilding everything from scratch would make
   `submit` flat in the log and `replay` linear.
3. **Share one difference-constraint closure per view, and repair many violations per search step.**
   `Prover::new` recomputes an n³ all-pairs shortest-path table over all unknowns for every certificate attempt. That is
   97% of the time at 873 unknowns, and it makes 3,000 unknowns infeasible. Computing it once per view, or only over the
   unknowns a goal touches, would remove the cubic wall. Learning all independent violated guards from one check would
   remove the 63-repair ceiling of the witness search.

Not covered by the three: the lock's fixed 120 s wait, the work budget set ten times below the kernel's, and the size of
`explain` output on deep derivations.

## Files

- [`synthetic/`](synthetic/): the synthetic base world, its generator and a reference checker.
- [`gen_world.py`](gen_world.py): world and contribution generator.
- [`bench.py`](bench.py): the measurements (`ops`, `log`, `multipliers`, `concurrency`, `worst`, `rulers`). Build with
  `cargo build --release` first; the smallest run is `PERSONS=100 python3 eval/bench/bench.py ops --reps 1`.
- [`sample.py`](sample.py): stack-sampling profiler.
- [`aggregate.py`](aggregate.py): writes `results.json`.
- [`tables.py`](tables.py): prints the tables from it.
- `results.json`: every record (3,778), per-group summaries, the log-length series and the profiles.
- Generated worlds, logs and the raw `raw.jsonl` are under `runs/bench/` (git-ignored, regenerable).
