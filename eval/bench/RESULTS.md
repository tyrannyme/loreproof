# Loreproof gate: scaling measurements

Measured 2 December 2026 on gate 0.9.0 (kernel specification 2.0), on one machine, at two commits. Every table names the
commit it was measured on:

- **b6078be**: section 1 except its bare worlds, the chain, 20,000-rulers and wide-constraint tables of section 5, and
  the merged continuities of section 7. Measured under load (see Noise).
- **7db2f11**: everything else, not measured again. Between the two, a rejection came to report one coherent witness,
  the gate's memory was brought down, and later every write is synced to disk, `replay` checks more and the kernel
  bounds the facts it holds, so the 7db2f11 figures are not b6078be's.

The times of the two are not comparable across tables, as the machine was busier for b6078be; the paired measurement in
section 1 is the comparison. Raw records (each with its commit, `build`), per-group summaries and the per-phase breakdowns
are in [`results.json`](results.json) beside this file. The figures of the previous version of this file, from the first
milestone's snapshot build, are quoted below only where the change is the point, and are labelled "earlier build".

## Method

- **Machine.** One 12-core desktop with 61 GiB of RAM, running Linux. The desktop was in use, and another task was
  building and testing on it for the whole benchmark, so there is background load (see Noise). At b6078be the benchmark
  was pinned to 12 of the 24 hardware threads (`taskset -c 0-5,12-17`).
- **Binaries.** Release builds of `loreproof 0.9.0 (gate)`, `lpk` and `lpx`, kernel specification 2.0, copied before the
  first measurement and not rebuilt while it ran: at 7db2f11 sha256 `1f228209f4ba…`, `d3cfa03ca039…`, `3dd59ee176cd…`, at
  b6078be `39c1be8b1ec4…`, `920e0c464a5b…`, `9c5f5b679055…`. The old-format worlds of section 9 were written by a
  development build of gate 0.8.0 from before the log format changed; it was used for nothing else.
- **Worlds.** [`gen_world.py`](gen_world.py) writes gate contributions on the synthetic world of
  [`synthetic/gen.py`](synthetic/) with the ten constraints of `kernel/bench/tsv_to_lore.py`, plus what the gate's own
  machinery acts on. The default extras: 10 numeric unknowns (births with a recorded parent; 3 start with a value
  that violates `parent_too_young`, so the witness search has to repair them), 10 `before` facts, 3 entity-valued
  unknowns (one sealed, 4 candidates), 10 closures (over `member`), 5 claim sets with 10 facts (half copies of canon
  facts, half `told` facts not in canon, which the gate checks hypothetically), a second continuity `b1` with one
  exclusion, 10 expectations and 10 stored proofs. Tables label worlds by base facts (1,434 / 14,989 / 150,169 /
  1,503,579). New options: choices (section 6), a dispute of claim sets and strands with a merged continuity
  (section 7). The worst cases are a 5,000-step parent chain and N rulers of one place.
- **Contributions.** The small valid contribution has 16 statements, all class A: three new persons and their
  lineage, three attendances (one at the event where a secret originates) and a claim of knowledge that the attendance
  justifies. The small invalid one moves the claim a year early (a `missing`) and adds an overlapping reign without a
  membership (a `contradiction` and a second `missing`); it is also class A. The wide one is a constraint over
  `person(A), …, person(E)`.
- **Timing.** [`bench.py`](bench.py) runs every measured command as
  `bash -c 'ulimit -v 12000000; exec nice -n 19 timeout 600 /usr/bin/time -f "%M %U %S" CMD'`, one at a time. Wall
  time is taken around the process; peak memory is GNU time's maximum resident set size (for the concurrency script,
  the largest single process). Each measurement was repeated three times, every `submit` on a fresh copy of the
  world. Cells show the median and, in brackets, the minimum and maximum; † marks, in the 7db2f11 tables, a spread of more than a fifth of the
  median. A run over 120 s was not repeated ("1 run"). Every record also keeps the exit status and the first word of
  the output, and a run whose status or first word is not what its name says (a `submit ok` that was parked, for
  instance) is flagged rather than counted.
- **Where the time goes.** The gate prints, when the environment variable `LP_TIME` is set, its number of kernel checks
  and the time and kernel checks of each named part of a command. One extra run with it was made per point, apart
  from the timed runs. Parts can overlap, as some run side by side on worker threads, so their times can add up to
  more than the wall time. [`sample.py`](sample.py), a stack sampler, was used for the profile in section 2.
- **`lpk` and `lpx`.** `view.lore` is the trunk view as plain kernel text with a valid witness, without the gate's
  expectation constraints: one parse and one evaluation of what the gate's trunk check sees. `view-bad.lore` adds the
  invalid contribution's statements to it.
- **Noise (7db2f11).** The spread was under 5% in nearly every group. The exceptions were the first runs of the
  continuity, claim-set and expectation sweeps, which ran while the other task was busiest (spreads up to 75%); those
  three sweeps, the 8-process concurrency run with the long lock wait (spread 2.8–6.2 s) and the two 7-strand worlds were
  measured again later, and only the second measurements are reported; so were three groups with a single outlier run
  each (128 processes at 15k facts with the default wait, 44–53 s; the 3-strand worlds; the 20,000-rulers `check`). In
  the 8-continuities row (†) one `replay` in three took twice as long with a third of the memory: two parallel parts of
  the statuses raced for the worker threads, a difference of scheduling and not of output (12 replays of a 7-strand
  world, two of them slow, printed the same bytes). Both now run from one pool. `lpk check` at about 20 ms varies by up
  to 9 ms between runs.
- **Noise (b6078be).** Other builds and tests ran on the remaining cores throughout (load average 7 to 14 on 24 hardware
  threads), so its times are higher than an idle machine would give, by an amount not measured; peak memory is not
  affected. Over the 102 groups of three runs the spread (maximum less minimum, over the median) is 15% at the median,
  at most 30% in 85 of them, and over 50% in five: `init` of the 3-strand world (142%), `check` (128%) and the two
  kernel commands (88%, 52%) at 1,434 facts, and the paired `init` at 150k (53%). `lpk check` and `lpx check` run the same code as at 7db2f11 apart from the bound on facts held.
- **Set aside.** The first many-rulers runs used a contribution with a `member` fact, which is a free exemption in this
  rule set and so class B: `check` and `submit` parked it instead of applying it. They are kept apart, and the rulers
  contribution is now submitted by the owner, whose submission is its own approval. Both sets of set-aside records are
  in `runs/bench2/data/` (git-ignored).

## 1. Per-operation cost against world size

Commit b6078be, under load (Noise). `check ok` and `submit ok` at 1.5 million facts took over 120 s and were not
repeated, nor was `replay`.

| operation | 1,434 facts | 14,989 facts | 150,169 facts | 1,503,579 facts |
|---|---|---|---|---|
| `init` | 0.131 s (0.098–0.147) | 0.633 s (0.473–0.777) | 6.20 s (5.96–7.14) | 110 s (98.2–121) |
| `check` ok | 0.103 s (0.057–0.189) | 0.603 s (0.525–0.758) | 6.65 s (5.78–6.84) | 138 s (1 run) |
| `submit` ok | 0.088 s (0.083–0.089) | 0.696 s (0.561–0.753) | 6.34 s (6.31–6.48) | 121 s (1 run) |
| `submit` bad (to rejection) | 0.040 s (0.036–0.042) | 0.350 s (0.310–0.381) | 3.56 s (3.08–3.71) | 40.1 s (39.0–45.3) |
| `query` | 0.015 s (0.015–0.019) | 0.097 s (0.094–0.103) | 1.02 s (0.971–1.04) | 11.6 s (11.0–11.8) |
| `explain` | 0.018 s (0.018–0.020) | 0.176 s (0.152–0.178) | 1.60 s (1.56–1.79) | 23.9 s (21.7–31.6) |
| `brief` | 0.020 s (0.018–0.021) | 0.117 s (0.116–0.118) | 1.17 s (1.17–1.20) | 23.0 s (17.0–24.4) |
| `prove` | 0.019 s (0.018–0.022) | 0.122 s (0.119–0.124) | 1.42 s (1.36–1.42) | 21.1 s (17.9–22.8) |
| `replay` (1 entry) | 0.090 s (0.076–0.095) | 0.574 s (0.505–0.674) | 8.07 s (7.96–9.06) | 133 s (1 run) |
| `lpk check` | 0.008 s (0.006–0.010) | 0.026 s (0.026–0.027) | 0.204 s (0.201–0.206) | 2.98 s (2.85–3.10) |
| `lpx check --json` | 0.009 s (0.008–0.016) | 0.021 s (0.021–0.025) | 0.208 s (0.204–0.211) | 2.87 s (2.79–3.56) |

Peak memory (MB, median; b6078be):

| operation | 1,434 | 14,989 | 150,169 | 1,503,579 |
|---|---|---|---|---|
| `init` / `check` / `submit` ok | 26–27 | 171–175 | 1,040–1,080 | 9,989–10,361 |
| `submit` bad | 15 | 82 | 747 | 7,179 |
| `query` / `explain` / `brief` / `prove` | 10–12 | 43–55 | 365–508 | 3,622–4,742 |
| `replay` | 29 | 184 | 1,109 | 10,625 |
| `lpk check` / `lpx check --json` | 4 | 13 | 104–105 | 1,024–1,025 |

Gate time as a multiple of `lpk check` on the same view (b6078be):

| base facts | `submit` ok | `submit` bad | `query` | `replay` |
|---|---|---|---|---|
| 1,434 | 11.2× | 5.0× | 1.9× | 11.5× |
| 14,989 | 26.4× | 13.2× | 3.7× | 21.7× |
| 150,169 | 31.1× | 17.5× | 5.0× | 39.6× |
| 1,503,579 | 40.6× | 13.5× | 3.9× | 44.7× |

The two commits side by side: the 7db2f11 and b6078be binaries run alternately at 150,169 facts (the default world, a
fresh copy each), under the same load (average 10 to 14), three runs each. The memory is the change; a `submit` costs
what it did, a `query` less, and a rejection more, as it now searches for a witness of canon to report under:

| operation | 7db2f11 | b6078be |
|---|---|---|
| `init` | 5.67 s (5.12–6.19), 2,166 MB | 6.35 s (5.64–9.00), 1,040 MB |
| `submit` ok | 6.36 s (5.02–6.39), 2,165 MB | 6.44 s (6.32–9.15), 1,080 MB |
| `submit` bad | 2.19 s (1.74–2.20), 593 MB | 3.09 s (2.88–3.93), 746 MB |
| `query` | 1.69 s (1.25–1.78), 496 MB | 0.96 s (0.93–1.22), 365 MB |
| `replay` | 8.15 s (6.49–8.94), 2,238 MB | 8.97 s (8.87–9.97), 1,109 MB |

Bare worlds (one continuity; no unknowns, claim sets, closures, expectations or proofs; commit 7db2f11) and the default
world held to one core (`taskset -c 0`; commit b6078be). Without `--threads`, the gate uses the cores it may, at most
eight, and at most one per 200,000 statements of the largest view, so at 150k facts it runs on one thread anyway:

| world | commit | `init` | `submit` ok | `replay` | `lpk check` | `submit` peak MB |
|---|---|---|---|---|---|---|
| bare, 14,989 facts | 7db2f11 | 0.097 s (0.096–0.114) | 0.116 s (0.115–0.118) | 0.138 s (0.134–0.141) | 0.020 s | 51 |
| bare, 150,169 facts | 7db2f11 | 0.964 s (0.963–0.970) | 1.22 s (1.20–1.22) | 1.48 s (1.47–1.49) | 0.198 s | 457 |
| default, 14,989 facts, one core | b6078be | – | 0.679 s (0.644–0.885) | 0.739 s (0.684–0.777) | – | 116 |
| default, 150,169 facts, one core | b6078be | – | 6.45 s (6.37–7.99) | 10.6 s (8.68–11.0) | – | 1,081 |

Where the time goes (`LP_TIME`, one run; `check`; b6078be except the bare world's row):

| base facts | kernel checks | wall | largest parts (time / kernel checks) |
|---|---|---|---|
| 14,989 | 30 | 0.440 s | claim statuses 0.36 s / 32, claim hypotheses 0.26 s / 28, statuses 0.24 s / 28 |
| 150,169 | 30 | 5.64 s | statuses 3.97 s / 28, claim statuses 2.81 s / 16, claim hypotheses 2.14 s / 14, demonstration 0.43 s / 1 |
| 1,503,579 | 30 | 109 s | statuses 89.2 s / 28, claim statuses 67.8 s / 16, claim hypotheses 50.2 s / 14, demonstration 9.63 s / 1 |
| 150,169, invalid contribution | 12 | 2.94 s | final check 1.28 s / 12, fresh witnesses 0.76 s / 4, views 0.51 s, apply 0.24 s |
| 150,169, bare world (7db2f11) | 1 | – | views 0.19 s, apply 0.16 s, final check 0.03 s / 1 (at 14,989 facts: same parts, a tenth of the time) |

A rejection now reports only violations of the candidate state under one coherent witness: here the contribution's own
three per continuity (two that no witness removes, and one that hangs on the witness), and none of canon's. Its size
hardly grows with the world: 5.7–5.9 KB of text and 15.5–15.8 KB with `--json` from 1,434 to 1.5 million facts.

**Reading.** Memory is about 7 KB per base fact (6.9 to 7.2) for the commands that change or verify canon (14 KB at 7db2f11), against 0.7 KB
for the kernel, and the read commands need 2.4–3.4 KB. A world of 1.5 million facts, which 7db2f11 could not load under
the 12 GB cap, loads in 110 s and 10.0 GB, and every command measured runs on it. What is left is in the gate's own copies, with
one thread at these sizes: the canon is held twice (as loaded and as the candidate), each with every statement both in
its entry's parsed contribution and in the list of statements; one view, one index of its facts and one model per
continuity; and, for each hypothesis being judged, a copy of the view with the fact added, since the kernel checks a
view as a whole. (The shares are from a profile of live allocations taken while the change was made, not from this
commit.) Every command grows slightly faster than linearly with the world. The multiples of `lpk check` in the
table are larger than at 7db2f11 (23.7 for `submit` at 150k), which the paired runs show to be the load and not the
gate: the two commits take the same time for a `submit` side by side. The 30 kernel checks of a default `check` are unchanged; 27 of them
are for claim-set hypotheses. A rejection makes 12 kernel checks (4 before) and at most 1.3 s of a 2.9 s run in the final check, where it
looks for a witness of canon and then for the contribution's own unknowns.

## 2. Cost against log length (14,989 facts; commit 7db2f11)

1,000 small valid contributions applied in sequence, three times from a fresh `init`.

| log entries before the submit | submits | median | per-repetition medians | min–max | peak MB |
|---|---|---|---|---|---|
| 1–10 | 30 | 0.367 s | 0.360 / 0.367 / 0.373 | 0.352–0.391 | 227 |
| 11–100 | 270 | 0.374 s | 0.381 / 0.374 / 0.373 | 0.350–0.501 | 238 |
| 101–200 | 300 | 0.410 s | 0.414 / 0.404 / 0.410 | 0.377–0.685 | 257 |
| 201–400 | 600 | 0.455 s | 0.456 / 0.451 / 0.458 | 0.407–0.783 | 282 |
| 401–600 | 600 | 0.525 s | 0.528 / 0.520 / 0.525 | 0.471–0.711 | 320 |
| 601–800 | 600 | 0.591 s | 0.592 / 0.583 / 0.593 | 0.541–0.945 | 351 |
| 801–1000 | 600 | 0.657 s | 0.657 / 0.664 / 0.655 | 0.602–1.000 | 387 |

| entries | `replay` | `check` bad | `status` | `replay` peak MB | kernel checks in `replay` |
|---|---|---|---|---|---|
| 11 | 2.70 s (2.70–2.72) | 0.106 s (0.106–0.110) | 0.043 s (0.041–0.046) | 333 | 243 |
| 101 | 22.5 s (22.3–24.2) | 0.114 s (0.114–0.117) | 0.045 s (0.045–0.047) | 395 | 1,953 |
| 1,001 | 306 s (304–307) | 0.226 s (0.222–0.232) | 0.092 s (0.090–0.092) | 620 | not measured |

The 1,000 submits took 525–533 s in all per repetition.

**Where the growth goes.** The 1,000 contributions add 16,000 statements (13,000 facts) to a world of 15k base
facts, so by the end the world has nearly doubled. A `check` of the same new contribution against the world after its first entry and after 1,001
entries (one run each, with `LP_TIME` and with the stack sampler) makes the same 30 kernel checks at both points, and
every part takes twice as long (claim statuses 0.31 → 0.62 s, statuses 0.22 → 0.44 s, views 0.03 → 0.06 s; wall
0.34 → 0.67 s). The samples fall in the same functions in the same proportions, with the building of a kernel view for
each hypothesis (`View::new`) in 40–46% of them, and no part of the gate that reads the log shows. The growth of a
`submit` with the log is the growth of the world; the log itself costs nothing measurable.

**Reading.** Per-submit time is linear in the log: about 0.36 s plus 0.32 ms per existing entry, so 1.8 times higher
at 1,000 entries than at 1 (the earlier build: 0.29 s plus 0.45 ms, 2.5 times). Memory grows the same way (227 →
387 MB). The number of kernel checks of a submit does not grow (30 at 10, 100 and 1,001 entries); each costs more
because the world has grown, as above. A rejected contribution grows from 0.106 to 0.226 s
and `status` from 0.043 to 0.092 s. `replay` derives every entry's consequences again: it re-runs each entry's
classification, witness search, statuses of claims and expectations and revision loop, and compares them with what
was recorded. That is about 19 kernel checks per entry (1,953 for 101 entries), and 0.25 s per entry at 11 entries,
0.22 s at 101 and 0.31 s at 1,001, so it grows a little faster than linearly, as each entry it replays is checked
against a larger world. A full replay of 1,001 entries on a world of 15k facts takes 5 minutes; at 150k facts, 129
entries took 6 minutes (section 4).

## 3. Cost against the things that multiply work (14,989 facts, others at the defaults; commit 7db2f11)

Numeric unknowns, each with a `before` fact; 3 need repair by the search:

| unknowns | `init` | `submit` ok | `replay` | `submit` peak MB | `lpk check` |
|---|---|---|---|---|---|
| 0 | 0.353 s (0.352–0.355) | 0.384 s (0.374–0.385) | 0.469 s (0.465–0.472) | 234 | 0.020 s |
| 10 | 0.390 s (0.378–0.394) | 0.407 s (0.390–0.420) | 0.492 s (0.488–0.493) | 227 | 0.022 s |
| 100 | 0.567 s (0.557–0.568) | 0.429 s (0.426–0.430) | 0.695 s (0.691–0.701) | 243 | 0.021 s |
| 1,000 | 3.29 s (3.28–3.32) | 0.676 s (0.655–0.685) | 3.57 s (3.56–3.57) | 402 | 0.027 s |
| 3,000 | 14.1 s (13.8–14.2) | 1.47 s (1.46–1.47) | 13.9 s (13.8–13.9) | 736 | 0.037 s |

Unknowns whose starting value violates a constraint (100 unknowns, 100 `before` facts):

| repairs needed | `init` | `init` verdict | later `submit` ok |
|---|---|---|---|
| 0 | 0.554 s (0.550–0.558) | accepted | 0.424 s |
| 10 | 0.584 s (0.570–0.596) | accepted | 0.424 s |
| 30 | 0.593 s (0.591–0.609) | accepted | 0.434 s |
| 60 | 0.662 s (0.661–0.664) | accepted | 0.486 s |
| 70 | 0.673 s (0.668–0.675) | accepted | 0.474 s |

Candidates of the sealed unknown:

| candidates | `init` | `submit` ok | `replay` | kernel checks in `check` |
|---|---|---|---|---|
| 2 | 0.380 s (0.375–0.385) | 0.395 s (0.382–0.404) | 0.494 s (0.485–0.496) | 26 |
| 8 | 0.384 s (0.380–0.388) | 0.387 s (0.379–0.399) | 0.503 s (0.499–0.512) | 38 |
| 32 | 0.412 s (0.407–0.413) | 0.409 s (0.395–0.412) | 0.522 s (0.519–0.532) | 86 |
| 128 | 0.483 s (0.483–0.490) | 0.446 s (0.446–0.448) | 0.596 s (0.595–0.603) | 278 |

Continuities (each a child of `trunk`):

| continuities | `init` | `submit` ok | `replay` | peak MB | kernel checks in `check` |
|---|---|---|---|---|---|
| 1 | 0.321 s (0.320–0.334) | 0.337 s (0.336–0.339) | 0.427 s (0.426–0.447) | 134 | 16 |
| 2 | 0.387 s (0.383–0.395) | 0.380 s (0.378–0.382) | 0.490 s (0.480–0.501) | 226 | 30 |
| 4 | 0.476 s (0.475–0.482) | 0.461 s (0.458–0.483) | 0.624 s (0.622–0.634) | 404 | 58 |
| 8 | 0.660 s (0.656–0.668) | 0.627 s (0.626–0.629) | 0.886 s (0.882–2.01) † | 763 | 114 |

Claim-set facts (half found in the model, half hypothetical):

| claim-set facts | `init` | `submit` ok | `replay` | peak MB | kernel checks in `check` |
|---|---|---|---|---|---|
| 10 | 0.374 s (0.370–0.377) | 0.378 s (0.378–0.379) | 0.488 s (0.486–0.498) | 227 | 30 |
| 100 | 0.810 s (0.805–0.817) | 0.803 s (0.798–0.816) | 0.918 s (0.912–0.918) | 227 | 102 |
| 1,000 | 5.16 s (5.04–5.18) | 5.20 s (5.18–5.21) | 5.23 s (5.20–5.27) | 233 | 822 |

Expectations (two fifths base facts, two fifths derived `ancestor` facts, one fifth absences):

| expectations | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 10 | 0.378 s (0.376–0.391) | 0.386 s (0.383–0.393) | 0.489 s (0.484–0.491) | 224 |
| 100 | 0.423 s (0.416–0.432) | 0.442 s (0.439–0.450) | 0.655 s (0.652–0.662) | 238 |
| 1,000 | 1.47 s (1.46–1.51) | 1.49 s (1.47–1.49) | 2.79 s (2.79–2.79) | 265 |
| 10,000 | 12.7 s (12.5–12.7) | 12.6 s (12.6–12.7) | 24.8 s (24.8–24.8) | 312 |

Stored proofs (two-step `ancestor` certificates):

| proofs | `init` | `submit` ok | `replay` | peak MB |
|---|---|---|---|---|
| 10 | 0.404 s (0.395–0.409) | 0.400 s (0.397–0.409) | 0.498 s (0.496–0.501) | 226 |
| 100 | 0.391 s (0.390–0.391) | 0.402 s (0.398–0.406) | 0.493 s (0.492–0.500) | 226 |
| 1,000 | 0.407 s (0.395–0.410) | 0.427 s (0.410–0.428) | 0.503 s (0.500–0.505) | 228 |
| 10,000 | 0.458 s (0.453–0.460) | 0.507 s (0.504–0.515) | 0.607 s (0.602–0.607) | 255 |

**Reading.** The kernel's own time hardly moves in any sweep (0.020–0.037 s), so all the growth is the gate's. Per
item, at 15k facts:

- **Numeric unknowns** no longer make `submit` infeasible: 3,000 cost 1.1 s more than none, about 0.36 ms each.
  `init` and `replay`, which search for a witness of the whole world, still grow faster than linearly: 3.3 s at 1,000
  and 14 s at 3,000 (the parts `decide` and `apply` take 6.3 and 5.9 s of a 14 s replay; the 30 kernel checks of a
  `check` do not change).
- **Repairs** cost about 1.7 ms each. 70 repairs are accepted, which the earlier build rejected (it stopped after 63);
  more were not tried.
- **Sealed candidates** cost about 0.4 ms each in `submit`, and two kernel checks each.
- **Continuities** cost about 0.04–0.05 s and about 14 kernel checks each, and about 90 MB each in memory.
- **Claim-set facts** cost about 4.9 ms each, about 0.8 kernel checks each: about 400 of the 1,000 are hypothetical and
  each is checked in both continuities (the parts `claim hypotheses` 1,563 checks, `claim statuses` 1,614, overlapping).
- **Expectations** cost about 1.2 ms each in `submit` and 2.4 ms each in `replay`, almost all of it in `statuses` and
  `demonstration`; the number of kernel checks does not change.
- **Stored proofs** cost about 0.01 ms each.

## 4. Throughput under concurrency (commit 7db2f11)

N `submit` processes started at the same moment, each with a different valid contribution, with the default lock wait
(120 s) and with `--lock-wait 540` (the most that fits under the 600 s cap of the whole run).

| world | processes | lock wait | total wall | accepted per second (per run) | accepted | failed | `replay` afterwards (1 run) |
|---|---|---|---|---|---|---|---|
| 14,989 facts | 8 | 120 s | 2.80 s (2.80–2.82) | 2.86 / 2.83 / 2.86 | 8 / 8 / 8 | 0 | 2.33 s |
| 14,989 facts | 32 | 120 s | 10.7 s (10.7–11.0) | 2.99 / 2.91 / 3.00 | 32 / 32 / 32 | 0 | 7.46 s |
| 14,989 facts | 128 | 120 s | 44.1 s (44.0–44.6) | 2.91 / 2.87 / 2.90 | 128 / 128 / 128 | 0 | 28.6 s |
| 14,989 facts | 8 | 540 s | 2.73 s (2.64–2.78) | 2.88 / 3.03 / 2.93 | 8 / 8 / 8 | 0 | 2.34 s |
| 14,989 facts | 32 | 540 s | 11.2 s (10.9–13.0) | 2.47 / 2.85 / 2.93 | 32 / 32 / 32 | 0 | 7.77 s |
| 14,989 facts | 128 | 540 s | 46.4 s (45.2–46.9) | 2.73 / 2.76 / 2.83 | 128 / 128 / 128 | 0 | 29.2 s |
| 150,169 facts | 8 | 120 s | 32.7 s (32.4–32.8) | 0.24 / 0.25 / 0.24 | 8 / 8 / 8 | 0 | 29.6 s |
| 150,169 facts | 32 | 120 s | 125 s (125–125) | 0.25 each | 31 / 31 / 31 | **1 / 1 / 1** | 92.1 s |
| 150,169 facts | 128 | 120 s | 128 s (127–129) | 0.24 each | 31 / 31 / 31 | **97 / 97 / 97** | 92.9 s |
| 150,169 facts | 8 | 540 s | 32.8 s (32.7–33.3) | 0.24 each | 8 / 8 / 8 | 0 | 29.8 s |
| 150,169 facts | 32 | 540 s | 129 s (129–130) | 0.25 each | 32 / 32 / 32 | 0 | 94.8 s |
| 150,169 facts | 128 | 540 s | 520 s (520–520) | 0.25 each | 128 / 128 / 128 | 0 | 357 s |

**Reading.** The lock serialises completely: throughput is one submit at a time, 2.8–3.0 per second at 15k facts and
0.25 per second at 150k, whatever the number of waiters, and nothing is lost through 128 processes at 15k facts.
Waiters take the lock before loading the world, so the largest process stays the size of one submit (228–261 MB at
15k, 2.17–2.18 GB at 150k). At 150k facts a submit takes 4.1 s, so the default 120 s wait lets about 31 through: with
32 processes one failed, and with 128 processes 97 failed with exit 2 ("the world is locked by another command … and
was not released within 120 s (--lock-wait SECONDS waits longer)"), nothing of theirs recorded. With a 540 s wait all
128 got through in 520 s; a 129th would not have. Every log was intact afterwards: `replay` succeeded on all of them,
and took 357 s for the 129 entries at 150k facts.

## 5. Worst cases (commit named per table)

Commit b6078be, under load (Noise):

| world | operation | wall | peak MB | exit | output |
|---|---|---|---|---|---|
| chain, 5,000 steps | `init` | 5.30 s (5.02–6.33) | 677 | 0 | |
| chain | `check` / `submit` one more generation | 2.50 s (2.46–2.51) / 2.59 s (2.55–2.77) | 679 | 0 | |
| chain | `query ancestor(c2500, D)` | 2.89 s (2.87–3.80) | 719 | 0 | 62 KB |
| chain | `explain ancestor(c0, c4999)` | 8.05 s (7.78–8.97) | 1,143 | 0 | 27 KB (200 nodes, the default limit) |
| chain | `brief c2500` | 6.01 s (5.88–6.16) | 674 | 0 | 120 KB |
| chain | `prove ancestor(c0, c50)` | 9.08 s (8.55–10.6) | 1,133 | 0 | certificate, 5 KB |
| chain | `prove ancestor(c0, c4999)` | 9.04 s (7.80–9.88) | 1,142 | 0 | certificate, 617 KB |
| chain | `replay` | 8.28 s (8.08–9.33) | 684 | 0 | |
| chain | `lpk check` | 3.14 s (2.60–3.21) | 633 | 0 | |
| 20,000 rulers | `init` | 17.8 s (13.8–17.8) | 246 | 0 | accepted |
| 20,000 rulers | `check` / `submit` one more ruler (by the owner) | 6.94 s (6.92–7.11) / 7.35 s (7.26–7.56) | 208 / 235 | 0 | |
| 20,000 rulers | `query` / `explain` / `brief` / `prove` | 0.50–0.70 s | 221–280 | 0 | |
| 20,000 rulers | `replay` | 34.5 s (27.9–39.0) | 268 | 0 | |
| 20,000 rulers | `lpk check` | 7.82 s (7.21–8.15) | 43 | 0 | |

Many rulers of one place (commit 7db2f11):

| rulers | `init` | `submit` ok (by the owner) | `replay` | `lpk check` | `replay` peak MB |
|---|---|---|---|---|---|
| 5,000 | 0.861 s (0.859–0.861) | 0.511 s (0.508–0.524) | 1.30 s (1.28–1.31) | 0.404 s | 69 |
| 10,000 | 3.25 s (3.24–3.27) | 1.78 s (1.77–1.79) | 4.89 s (4.89–4.90) | 1.57 s | 134 |
| 20,000 | 12.6 s (12.6–12.6) | 6.65 s (6.61–6.68) | 18.9 s (18.9–21.2) | 6.18 s | 261 |
| 40,000 | 49.7 s (49.7–49.8) | 25.5 s (25.5–25.6) | 74.7 s (74.5–74.7) | 24.6 s | 535 |

A deliberately wide constraint (`person(A), …, person(E)`, five-way product), time to the work-budget rejection (commit
b6078be, under load):

| world | operation | time to verdict | peak MB | exit | output |
|---|---|---|---|---|---|
| 14,989 facts | `check` | 34.9 s (34.1–37.7) | 64 | 1 | 457 bytes |
| 14,989 facts | `submit` | 37.1 s (33.6–37.6) | 64 | 1 | 457 bytes |
| 150,169 facts | `check` | 36.1 s (35.4–37.1) | 574 | 1 | 457 bytes |
| 150,169 facts | `submit` | 36.0 s (35.5–43.4) | 575 | 1 | 457 bytes |

**Reading.**

- **Ancestry chain.** `submit` costs about one kernel check (2.6 s against 3.1 s; the extras are absent, so the gate makes
  one check). At 7db2f11 the read commands were the worst case of the gate: `query`, `explain` and `prove` took 28–36 s
  and 6.3 GB, and `brief` ran out of memory at 12 GB. Now `query` needs 719 MB and `brief` 674 MB, little more than the
  633 MB of the kernel's own check of the world, and `explain` and `prove` 1.1 GB. That is not memory in proportion to
  the output (62 KB and 120 KB): the kernel evaluates the view as a whole, 12.5 million `ancestor` facts here whatever
  is asked, so its model is the floor until it can answer one question without evaluating everything. What the gate no
  longer does is hold each predicate twice, hold every row as text, or evaluate the bounds twice. `explain` still prints
  200 justification nodes by default (27 KB). `prove` finds certificates up to the full 4,999-step ancestry (617 KB).
- **Many rulers.** The gate uses the kernel's own work budget (2·10⁹), so the 20,000-rulers world, which the earlier
  build rejected as too expensive, is accepted, and so is a world of 40,000. The quadratic constraint dominates and the
  gate adds little to it: at 7db2f11 `submit` cost 1.04–1.27 times `lpk check`, `init` about 2 times, and `replay`
  about 3 times, and the kernel's time grew with the square of the rulers (4.0 times per doubling). At b6078be, under
  load, `submit` and `lpk check` of the 20,000-rulers world are within the spread of each other, and the spread of
  `init` and `replay` is too wide to compare.
- **Wide constraint.** It is rejected in 34–43 s at b6078be (33–34 s at 7db2f11, on a less busy machine), whatever the
  world's size, with a 457-byte message that names the budget and the contribution's line but not the constraint. The
  time is the work budget: a contribution can hold the world's lock for over half a minute before it is refused. Memory
  stays at the view's size, so the budget does bound memory as the kernel specification requires.

## 6. Choices (14,989 facts; commit 7db2f11)

The choices are years of 1, 2 or 3 new facts, each choice with 10 values (one value for 1 combination). Touching one
predicate: the facts are of a new predicate `visit` that one new constraint reads. Touching the predicate most rules
depend on: the facts are new events, and `event` is read by `learns` (and so `knew`) and by three constraints.

| combinations | touches | `init` | `check` ok | `submit` ok | `query` | `lpk check` |
|---|---|---|---|---|---|---|
| 1 | one predicate | 0.400 s (0.386–0.430) | 0.366 s (0.357–0.377) | 0.399 s (0.398–0.404) | 0.136 s (0.135–0.137) | 0.023 s |
| 10 | one predicate | 0.404 s (0.403–0.406) | 0.360 s (0.358–0.366) | 0.403 s (0.403–0.416) | 0.181 s (0.179–0.186) | 0.019 s |
| 100 | one predicate | 0.408 s (0.391–0.408) | 0.364 s (0.360–0.366) | 0.398 s (0.396–0.404) | 0.628 s (0.622–0.630) | 0.021 s |
| 1,000 | one predicate | 0.408 s (0.403–0.410) | 0.367 s (0.366–0.369) | 0.417 s (0.406–0.421) | 5.12 s (5.12–5.26) | 0.021 s |
| 1 | most rules | 0.400 s (0.398–0.406) | 0.353 s (0.352–0.360) | 0.408 s (0.397–0.408) | 0.154 s (0.142–0.159) | 0.022 s |
| 10 | most rules | 0.435 s (0.432–0.443) | 0.396 s (0.391–0.411) | 0.446 s (0.445–0.457) | 0.218 s (0.218–0.222) | 0.028 s |
| 100 | most rules | 0.831 s (0.830–0.833) | 0.729 s (0.729–0.750) | 0.771 s (0.768–0.794) | 0.967 s (0.958–0.970) | 0.077 s |
| 1,000 | most rules | 4.74 s (4.72–4.77) | 4.10 s (4.06–4.12) | 4.15 s (4.12–4.16) | 8.41 s (8.37–8.44) | 0.586 s |

With an `unreachable` statement that rules out the upper half of the first choice (half the combinations):

| combinations (reachable) | touches | `init` | `check` ok | `submit` ok | `query` | `lpk check` |
|---|---|---|---|---|---|---|
| 100 (50) | one predicate | 0.397 s (0.394–0.405) | 0.363 s (0.358–0.369) | 0.410 s (0.403–0.413) | 0.636 s (0.625–0.637) | 0.020 s |
| 1,000 (500) | one predicate | 0.409 s (0.404–0.415) | 0.372 s (0.364–0.377) | 0.413 s (0.408–0.415) | 5.11 s (5.08–5.13) | 0.024 s |
| 100 (50) | most rules | 0.863 s (0.859–0.878) | 0.754 s (0.754–0.761) | 0.803 s (0.795–0.804) | 0.815 s (0.814–0.871) | 0.084 s |
| 1,000 (500) | most rules | 4.99 s (4.97–5.14) | 4.34 s (4.26–4.41) | 4.36 s (4.34–4.40) | 6.98 s (6.92–6.98) | 0.617 s |

**Reading.** When the choices touch one predicate, checking does not depend on the number of combinations: what no
choice can affect is evaluated once, and 1,000 combinations cost `submit` nothing measurable. When they touch the
predicate most rules depend on, `lpk check` costs about 0.56 ms per combination and the gate's `check` about 3.7 ms
(the same 33 kernel checks as with one combination, each of them now over every combination: `claim hypotheses`
takes 4.2 s of the 4.1 s wall, side by side with `claim statuses` and `statuses`). Exact read commands enumerate the
combinations whatever the choices touch: `query` costs about 5 ms per combination when they touch one predicate and
8 ms when they touch most rules. An `unreachable` statement that removes half the combinations does not make checking
cheaper, and makes it slightly dearer (4.34 s against 4.10 s at 1,000): an assignment is known to be unreachable only
after it has been evaluated. It makes `query` cheaper only where the choices touch most rules (6.98 s against 8.41 s).

## 7. Hypotheses and merged continuities (14,989 facts; commit named per table)

Commit 7db2f11: `accounts` on one dispute: N claim sets, each naming a different ruler of a new place for overlapping spans, so that
each clashes with the next (the families of a path of N claim sets).

| claim sets | `accounts`, default world (closures over `member`) | `accounts`, no closures | `submit` ok, default world |
|---|---|---|---|
| 4 | 0.477 s (0.460–0.490) | 0.359 s (0.357–0.360) | 0.378 s (0.370–0.388) |
| 8 | 7.70 s (7.61–7.79) | 1.24 s (1.22–1.24) | 0.454 s (0.452–0.456) |
| 16 | 3.44 s (3.41–3.57): families not computed | 5.68 s (5.65–5.70) | 0.648 s (0.642–0.650) |

The claim sets state `member` facts, and the default world closes `member` for ten persons. With a closure over a
supposed predicate, adding a claim set may remove a contradiction, so the gate tries every subset, which it does only
up to 10 claim sets: at 8 sets it made 1,014 kernel checks; at 16 it computed no families, reported singles and pairs
only and said so (410 kernel checks), which is why it is faster than at 8. Without closures the gate computes
families exactly up to 16 claim sets, and the cost grows three- to fivefold per doubling (0.36 → 1.24 → 5.68 s).
`accounts` needs 59 MB, a quarter of `submit`'s memory. Claim sets that nobody queries cost `submit` little:
0.378 → 0.648 s from 4 to 16 sets.

Commit b6078be, under load (Noise). A merged continuity over 3 and over 7 strands (each strand a different ruler of one
place for the same span, so no two can share a view; the merged continuity `after` carries the first strand's two facts),
against the same strands without it:

| strands | merged | `init` | `check` ok | `submit` ok | `strands after 'reign(P, plm, F, T)'` | `replay` | `submit` peak MB |
|---|---|---|---|---|---|---|---|
| 3 | no | 0.600 s (0.558–1.41) | 0.485 s (0.459–0.565) | 0.560 s (0.558–0.628) | – | 0.824 s (0.747–0.829) | 355 |
| 3 | yes | 0.618 s (0.599–0.678) | 0.526 s (0.520–0.705) | 0.665 s (0.632–0.785) | 0.134 s (0.134–0.134) | 0.822 s (0.813–0.873) | 417 |
| 7 | no | 0.874 s (0.852–0.911) | 0.696 s (0.688–0.701) | 0.816 s (0.769–0.879) | – | 1.17 s (1.16–1.24) | 550 |
| 7 | yes | 0.923 s (0.872–0.947) | 0.831 s (0.737–0.878) | 1.07 s (0.878–1.13) | 0.321 s (0.286–0.352) | 1.89 s (1.55–2.00) | 564 |

**Reading.** Memory of `submit` is 28–30% less than at 7db2f11 (495, 585, 780 and 793 MB), and the spread of `replay`
over worlds with many continuities is ordinary: the twelve runs of these four worlds used 356 to 567 MB, within 12 MB, 1 MB, 1 MB
and 1 MB of each other in the four, so none ran as 7db2f11's slow ones did (see Noise). The times of the merged row of 7
strands scatter more than the unmerged one, under load; there is no sign in the rest that the merging costs more than one
more continuity. At 7db2f11, each strand cost about 0.07 s and 70–90 MB in `submit`, and `strands` about 0.04 s per
strand.

## 8. What an explanation costs (`lpx check --json` against `lpk check`; commit 7db2f11)

Kernel views of the synthetic world with K injected cases of all ten violations (12 violations per case):

| world | violations | `lpk check` | `lpx check --json` | `lpk` / `lpx` output | `lpk` / `lpx` peak MB |
|---|---|---|---|---|---|
| 14,989 facts | 0 | 0.020 s (0.019–0.022) | 0.018 s (0.018–0.019) | 18 B / 57 B | 12 / 12 |
| 14,989 facts | 120 | 0.020 s (0.019–0.020) | 0.021 s (0.020–0.021) | 5.2 KB / 72 KB | 13 / 14 |
| 14,989 facts | 1,200 | 0.028 s (0.027–0.028) | 0.033 s (0.033–0.033) | 52 KB / 725 KB | 16 / 20 |
| 14,989 facts | 12,000 | 0.090 s (0.090–0.091) | 0.170 s (0.169–0.172) | 524 KB / 7.3 MB | 57 / 87 |
| 150,169 facts | 0 | 0.199 s (0.198–0.201) | 0.192 s (0.188–0.192) | 18 B / 57 B | 104 / 105 |
| 150,169 facts | 120 | 0.192 s (0.192–0.201) | 0.199 s (0.196–0.200) | 5.4 KB / 74 KB | 105 / 109 |
| 150,169 facts | 1,200 | 0.206 s (0.204–0.207) | 0.215 s (0.210–0.218) | 54 KB / 742 KB | 108 / 114 |
| 150,169 facts | 12,000 | 0.273 s (0.270–0.274) | 0.349 s (0.349–0.357) | 537 KB / 7.4 MB | 144 / 176 |

**Reading.** An explanation costs about 7 µs and 0.6 KB of JSON per violation, independent of the world's size, and
nothing when there are no violations. The same holds on the benchmark's own views (section 1): `lpx` and `lpk` take
the same time to within noise. Separating explanations from the kernel cost nothing measurable.

## 9. Replay of an upgraded old-format world (14,989 facts; commit 7db2f11)

A world written by the earlier gate (log format 1: the chain covers the contribution only) with N small valid
contributions, against a world with the same entries written by the build measured (7db2f11):

| entries | `replay` of the format-1 world (read-only, earlier rules) | `replay --write --upgrade` | `replay` after the upgrade | `replay` of the native world |
|---|---|---|---|---|
| 11 | 2.70 s (2.69–2.70) | 8.00 s (7.98–8.00) | 2.72 s (2.70–2.74) | 2.73 s (2.72–2.74) |
| 101 | 22.1 s (22.0–22.2) | 66.3 s (66.1–66.4) | 22.2 s (22.2–22.2) | 22.3 s (22.3–22.3) |

**Reading.** An upgraded world replays exactly as fast as a native one, and a format-1 world replays read-only as fast
as both. The upgrade itself costs three times a replay, 66 s for 101 entries, once.

## What changed since the published figures

Earlier build: the first milestone's snapshot (kernel specification 1.2), from the previous version of this file. 7db2f11
was measured on a less busy machine than b6078be, whose times are higher for that alone (section 1 has the two side by
side); memory is comparable. "–": not measured at that commit.

| measure | earlier build | 7db2f11 | b6078be (under load) |
|---|---|---|---|
| `submit` ok, 15k facts | 0.294 s, 72 MB | 0.403 s, 225 MB | 0.696 s, 175 MB |
| `submit` ok, 150k facts | 3.16 s, 670 MB | 4.65 s, 2,165 MB | 6.34 s, 1,080 MB |
| rejection, 150k facts | 0.998 s | 1.60 s, 593 MB | 3.56 s, 747 MB |
| `query`, 150k facts | 0.606 s | 1.18 s, 496 MB | 1.02 s, 365 MB |
| 1.5M facts | `submit` 42 s, 6.3 GB | cannot be loaded under 12 GB | `init` 110 s, 10.0 GB; `submit` 121 s (1 run), 10.4 GB |
| `lpk check`, 150k / 1.5M facts | 0.224 s / 2.74 s | 0.196 s / 2.57 s | 0.204 s / 2.98 s |
| bare world, `submit` at 150k facts | 0.715 s | 1.22 s | – |
| per-submit time at 801–1,000 entries | 0.730 s | 0.657 s | – |
| `replay` of 1,001 entries | 422 s | 306 s | – |
| 3,000 numeric unknowns | timed out at 600 s | `submit` 1.47 s, `init` 14.1 s | – |
| 70 repairs needed | rejected | accepted, 0.67 s | – |
| 128 sealed candidates, `submit` | 0.862 s | 0.446 s | – |
| 8 continuities, `submit` | 0.978 s | 0.627 s | – |
| 1,000 claim-set facts, `submit` | 16.5 s | 5.20 s | – |
| 10,000 expectations, `submit` | 7.08 s | 12.6 s | – |
| 10,000 stored proofs, `submit` | 0.391 s | 0.507 s | – |
| throughput, 15k facts | 3.3 submits/s | 2.9 submits/s | – |
| 128 submits at 150k facts, 120 s wait | 39 accepted, 89 failed | 31 accepted, 97 failed | – |
| chain, `submit` | 4.70 s | 1.98 s | 2.59 s |
| chain, `query` | 5.14 s, 822 MB | 28.4 s, 6.3 GB | 2.89 s, 719 MB |
| chain, `brief` | 9.46 s, 2.6 GB | out of memory at 12 GB | 6.01 s, 674 MB |
| chain, `prove` | no certificate | certificate in 32–36 s, 6.4 GB | certificate in 9 s, 1.1 GB |
| 20,000 rulers | rejected by the gate's budget | accepted, `init` 12.6 s | accepted, `init` 17.8 s (13.8–17.8) |
| wide constraint, time to rejection | 2.5–3.0 s | 33–34 s | 34–43 s |

## Practical limits

For this machine, with the default extras unless stated. Values between measured points are interpolated on a
log-log scale; values beyond the measured range are marked as extrapolated.

The rows from b6078be are for the busy machine described under Noise.

| operation | commit | passes 1 s | passes 10 s |
|---|---|---|---|
| `init`, `check`, `submit` ok | b6078be | about 22k–24k facts | about 205k–220k facts |
| same, bare world | 7db2f11 | about 125k facts | about 1.2M facts (extrapolated; memory would reach about 3.6 GB) |
| `submit` bad (time to rejection) | b6078be | about 43k facts | about 400k facts |
| `query`, `explain`, `brief`, `prove` | b6078be | about 92k–147k facts | about 720k–1.3M facts |
| `replay` of one entry | b6078be | about 24k facts | about 180k facts |
| `lpk check` alone | b6078be | about 590k facts | about 4.3M facts (extrapolated) |
| memory of a `submit` (the 12 GB cap used here) | b6078be | – | about 1.7M facts (extrapolated at 6.9 KB per fact; 10.4 GB at 1.5M) |
| `submit` against log length, at 15k facts, 16 statements per entry | 7db2f11 | about 2,000 entries (extrapolated) | about 30,000 entries if it stays linear (extrapolated) |
| `replay`, at 15k facts | 7db2f11 | about 3 entries | about 45 entries; 5 minutes at 1,001 |
| `replay`, at 150k facts | 7db2f11 | 1 entry (6.1 s) | about 3 entries; 6 minutes at 129 |
| numeric unknowns, at 15k facts | 7db2f11 | `submit`: about 1,700; `init`: about 210; `replay`: about 170 | `init` and `replay`: about 2,300 |
| claim-set facts, at 15k facts | 7db2f11 | about 130 | about 2,200 (extrapolated) |
| expectations, at 15k facts | 7db2f11 | about 470 (`replay`: about 200) | about 8,000 (`replay`: about 4,000) |
| continuities, at 15k facts | 7db2f11 | about 17 (extrapolated) | not reached; memory (about 90 MB each) would pass the 12 GB cap first, at about 130 (extrapolated) |
| sealed candidates, at 15k facts | 7db2f11 | about 1,500 (extrapolated) | about 24,000 (extrapolated) |
| choices touching most rules, at 15k facts | 7db2f11 | about 150 combinations | about 3,300 combinations (extrapolated) |
| `query` over choices touching one predicate | 7db2f11 | about 170 combinations | about 2,000 combinations (extrapolated) |
| `accounts`, no closures, one dispute | 7db2f11 | between 4 and 8 claim sets | not reached at 16 (5.7 s), beyond which families are not computed |
| many rulers (a quadratic constraint) | 7db2f11 | about 7,000 rulers | about 25,000 rulers |
| concurrent submitters before lock-wait failures | 7db2f11 | none failed with 128 at 15k facts; about 330 by arithmetic (120 s / 0.36 s), not measured | at 150k facts, 31 got through in 120 s: failures from about 32 waiters |

Hard walls rather than slopes:

- Memory (b6078be): about 7 KB per base fact for the commands that change canon, so under 12 GB the gate loads a world of 1.5M
  facts with little to spare (10.6 GB for `replay`).
- A contribution that runs out the work budget holds the lock for 34 s or more before it is refused (b6078be; 33 s at
  7db2f11).
- `replay` re-derives every entry's consequences and so costs about as much per entry as a `submit` does (0.22–0.31 s
  per entry at 15k facts, 2.8 s at 150k; 7db2f11).

## The three changes that would move these limits most

1. **Evaluate a claim-set fact against the model already built, instead of a fresh kernel check of the whole view per
   fact.** 27 of the 30 kernel checks of a default `submit` are claim-set hypotheses, and 1,000 claim-set facts make
   822 checks and 5.2 s at 15k facts, and building a kernel view per hypothesis is 40–46% of a `check`'s samples.
   With the extras removed the gate makes one check. Most claim-set facts touch little; adding one fact to an
   evaluated model, or checking many independent facts in one evaluation, goes at the gap between the bare world
   (6 times `lpk`) and the default world (18 to 24 times), and at the 5 ms that each claim-set fact costs (7db2f11).
2. **Hold one copy of canon, and judge a hypothesis without a copy of the view.** Between 7db2f11 and b6078be the gate came
   down from 14 to about 7 KB per base fact: the base view is no longer built again for each part that needs it, the bounds
   copy only the predicates read and keep one copy of a predicate with nothing open beneath it, rows are read from the
   model when asked for, and the threads are bounded by the size of the world (`--threads N` sets them). What is left is
   ten times the kernel: canon held twice, with every statement in two forms, and a whole view copied for each
   hypothesis, since the kernel cannot evaluate one fact more against a model it has. That is where the 12 GB cap at about
   1.7M facts comes from.
3. **Let replay carry forward what an entry cannot affect.** `replay` now re-derives every entry's statuses, witness and
   revision loop from scratch, about 19 kernel checks per entry, so it costs a `submit` per entry: 5 minutes for 1,001
   entries at 15k facts, 6 minutes for 129 at 150k. `submit` already knows which open proposals, claim sets and
   candidates a contribution cannot affect and does not search them again; replay could use the same analysis per
   entry, take each entry's unaffected statuses from the entry before, and still derive everything an entry changes.

Not covered by the three: the lock's 120 s default wait, the half minute that a contribution exhausting the work budget
holds the lock, the cost of expectations in `statuses` and `demonstration` (2.4 ms each in `replay`, 7db2f11), the time
a rejection spends looking for a witness of canon to report under (b6078be: 3.09 s against 2.19 s at 150k facts in the
paired measurement), and read commands on deep derivations, whose memory is the kernel's model of the whole view.

## Files

- [`synthetic/`](synthetic/): the synthetic base world, its generator and a reference checker.
- [`gen_world.py`](gen_world.py): world and contribution generator.
- [`bench.py`](bench.py): the measurements (`ops`, `log`, `multipliers`, `concurrency`, `worst`, `rulers`,
  `rulers_submit`, `choices`, `accounts`, `merged`, `explainer`, `upgrade`, `cores`, and `opsparts` for the per-phase
  breakdowns of section 1). Build with `cargo build --release` first; the smallest run is
  `PERSONS=100 python3 eval/bench/bench.py ops --reps 1`.
- [`sample.py`](sample.py): stack-sampling profiler.
- [`aggregate.py`](aggregate.py): writes `results.json`.
- [`tables.py`](tables.py): prints the tables from it.
- `results.json`: every record (with its commit, `build`), per-group summaries, the log-length series and the per-phase
  breakdowns. It merges the records of the two commits; `aggregate.py` writes one run's.
- Generated worlds, logs and the raw records (`raw.jsonl`) are under `runs/` (git-ignored, regenerable).
