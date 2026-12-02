# Loreproof gate: scaling measurements

Measured 2 December 2026 on gate 0.9.0 (kernel specification 2.0). All numbers are for one machine and one build. Raw
records, per-group summaries and the per-phase breakdowns are in [`results.json`](results.json) beside this file. The
figures of the previous version of this file, from the first milestone's snapshot build, are quoted below only where
the change between the two builds is the point, and are labelled "earlier build".

## Method

- **Machine.** One 12-core desktop with 61 GiB of RAM, running Linux. The desktop was in use, and another task was
  building and testing on it for the whole benchmark, so there is background load (see Noise).
- **Binaries.** The release build of the tree that is about to be released: `loreproof 0.9.0 (gate)`, `lpk` and `lpx`,
  kernel specification 2.0 (sha256 `1f228209f4ba…`, `d3cfa03ca039…`, `3dd59ee176cd…`), copied before the first
  measurement and not rebuilt while the benchmark ran. The old-format worlds of section 9 were written by a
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
  world. Cells show the median and, in brackets, the minimum and maximum; † marks a spread of more than a fifth of the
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
- **Noise.** The spread was under 5% in nearly every group. The exceptions were the first runs of the continuity,
  claim-set and expectation sweeps, which ran while the other task was busiest (spreads up to 75%); those three
  sweeps, the 8-process concurrency run with the long lock wait (spread 2.8–6.2 s) and the two 7-strand worlds were
  measured again later, and only the second measurements are reported; so were three groups with a single outlier
  run each (128 processes at 15k facts with the default wait, 44–53 s; the 3-strand worlds; the 20,000-rulers
  `check`). In the worlds with 7 or more continuities one of the three `replay` runs took about twice as long as the
  other two with about a third of the memory (for instance 2.28 s and 282 MB against 1.10 s and 786 MB), as if it had
  run without its worker threads; it happened in both measurements of those worlds but not in three back-to-back
  replays of one of them run by hand (1.11 s each), and it is left in the tables, marked †. `lpk check` at about
  20 ms varies by up to 9 ms between runs.
- **Set aside.** The first many-rulers runs used a contribution with a `member` fact, which is a free exemption in this
  rule set and so class B: `check` and `submit` parked it instead of applying it. They are kept apart, and the rulers
  contribution is now submitted by the owner, whose submission is its own approval. Both sets of set-aside records are
  in `runs/bench2/data/` (git-ignored).

## 1. Per-operation cost against world size

| operation | 1,434 facts | 14,989 facts | 150,169 facts | 1,503,579 facts |
|---|---|---|---|---|
| `init` | 0.047 s (0.046–0.049) | 0.392 s (0.381–0.394) | 4.62 s (4.50–4.63) | **fails**: out of memory at the 12 GB cap after 48 s (48–53) |
| `check` ok | 0.041 s (0.041–0.045) | 0.350 s (0.345–0.354) | 4.36 s (4.35–4.41) | not run |
| `submit` ok | 0.048 s (0.047–0.049) | 0.403 s (0.394–0.405) | 4.65 s (4.59–4.69) | not run |
| `submit` bad (to rejection) | 0.021 s (0.021–0.021) | 0.146 s (0.144–0.151) | 1.60 s (1.57–1.61) | not run |
| `query` | 0.014 s (0.014–0.014) | 0.100 s (0.100–0.103) | 1.18 s (1.18–1.18) | not run |
| `explain` | 0.016 s (0.016–0.017) | 0.134 s (0.130–0.138) | 1.54 s (1.54–1.54) | not run |
| `brief` | 0.015 s (0.014–0.015) | 0.112 s (0.109–0.115) | 1.31 s (1.29–1.36) | not run |
| `prove` | 0.017 s (0.017–0.019) | 0.136 s (0.130–0.136) | 1.63 s (1.61–1.63) | not run |
| `replay` (1 entry) | 0.060 s (0.058–0.062) | 0.508 s (0.500–0.510) | 6.12 s (6.04–6.18) | not run |
| `lpk check` | 0.005 s (0.005–0.005) | 0.023 s (0.021–0.023) | 0.196 s (0.196–0.201) | 2.57 s (2.50–2.57) |
| `lpx check --json` | 0.005 s (0.005–0.005) | 0.019 s (0.018–0.019) | 0.190 s (0.188–0.196) | 2.49 s (2.43–2.52) |

Peak memory (MB, median):

| operation | 1,434 | 14,989 | 150,169 | 1,503,579 |
|---|---|---|---|---|
| `init` / `check` / `submit` ok | 33–34 | 223–225 | 2,162–2,169 | 10,947 when it failed |
| `submit` bad | 12 | 66 | 593 | – |
| `query` / `explain` / `brief` / `prove` | 12–13 | 56–67 | 496–605 | – |
| `replay` | 34 | 231 | 2,237 | – |
| `lpk check` / `lpx check --json` | 4 | 13 | 104–105 | 1,024 |

Gate time as a multiple of `lpk check` on the same view:

| base facts | `submit` ok | `submit` bad | `query` | `replay` |
|---|---|---|---|---|
| 1,434 | 10.0× | 4.3× | 3.0× | 12.4× |
| 14,989 | 17.8× | 6.4× | 4.4× | 22.4× |
| 150,169 | 23.7× | 8.2× | 6.0× | 31.2× |

Bare worlds (one continuity; no unknowns, claim sets, closures, expectations or proofs) and the default world held to
one core (`taskset -c 0`; the gate sizes its pool of worker threads, at most eight, from the cores it may use):

| world | `init` | `submit` ok | `replay` | `lpk check` | `submit` peak MB |
|---|---|---|---|---|---|
| bare, 14,989 facts | 0.097 s (0.096–0.114) | 0.116 s (0.115–0.118) | 0.138 s (0.134–0.141) | 0.020 s | 51 |
| bare, 150,169 facts | 0.964 s (0.963–0.970) | 1.22 s (1.20–1.22) | 1.48 s (1.47–1.49) | 0.198 s | 457 |
| default, 14,989 facts, one core | – | 0.599 s (0.597–0.612) | 0.743 s (0.729–0.762) | – | 146 |
| default, 150,169 facts, one core | – | 7.33 s (7.29–7.34) | 8.89 s (8.88–8.89) | – | 1,351 |

Where the time goes (`LP_TIME`, `check` of the valid contribution):

| base facts | kernel checks | wall | largest parts (time / kernel checks) |
|---|---|---|---|
| 14,989 | 30 | 0.345 s | claim statuses 0.31 s / 32, statuses 0.22 s / 28, claim hypotheses 0.20 s / 27 |
| 150,169 | 30 | 4.26 s | claim statuses 4.09 s / 31, statuses 2.93 s / 28, claim hypotheses 2.59 s / 27, claim bounds 1.06 s / 4 |
| 150,169, invalid contribution | 4 | 1.27 s | views 0.34 s, apply 0.22 s, final check 0.17 s / 4 |
| 150,169, bare world | 1 | – | views 0.19 s, apply 0.16 s, final check 0.03 s / 1 (at 14,989 facts: same parts, a tenth of the time) |

The rejection grows only slightly with the world: 10.3–10.5 KB of text and 23.0–23.2 KB with `--json` at every size.
It reports twelve violations, six per continuity, and only three per continuity are the contribution's: the other
three are the canon violations that the witness search repaired at `init` (`parent_too_young` on the three unknowns
that start with a bad value). They are reported as `checked: unresolved (no witness found within the search budget)`,
and their justification is withheld because "it holds only under the values the stored witness gives" the unknowns,
but the stored witness satisfies them (in the 15k world it gives `?bx0` the value 15, and the violation needs less
than 15). They hold under a witness the search tried, not under the stored one: the search cannot succeed because the
contribution's own contradiction does not depend on the witness. The verdict is right; the report blames canon for
violations it does not have.

**Reading.** Every command grows slightly faster than linearly with the world: from 15k to 150k facts, `submit` goes
0.40 → 4.65 s (11.5 times for 10 times the facts), and its multiple of one kernel check grows from 18 to 24. A
world of 1.5 million facts cannot be loaded at all under the 12 GB cap: `init` aborts on a failed memory allocation
(exit 134) after 48–53 s at 10.8–11.0 GB resident, while `lpk` checks the same view in 2.6 s and 1.0 GB. The gate's
memory is 14 KB per base fact for the commands that change or verify canon, against 0.7 KB for the kernel. Two causes
were separated. The worker threads account for about a third: held to one core, `submit` at 150k facts needs 1.35 GB
instead of 2.17 GB and takes 7.3 s instead of 4.65 s (so the threads buy 1.6 times the speed for 1.6 times the
memory). The rest is the gate's own: even the bare world needs 457 MB at 150k facts for one kernel check that needs
104 MB in `lpk`. In time, a default `check` makes 30 kernel checks where `lpk` makes one; 27 of them are made for
claim-set hypotheses (the gate checks the view with each claim-set fact that is not in the model added to it), and the
parts for claim statuses, hypotheses and the statuses of expectations, run side by side, cover nearly all of the wall
time. With none of the extras the gate makes one kernel check and costs 6 times `lpk` (0.116 s against 0.020 s at
15k facts; 1.22 s against 0.198 s at 150k); the parts it times (building and applying the views, the check) account
for 0.42 s of the 1.22 s, and the rest is spent outside them. A rejection stops after 4 kernel checks, before claim
sets and expectations, which is why it costs a third of an acceptance. Read commands cost 4 to 8 times a kernel check
and a quarter of the memory of `submit`. `prove ancestor(grandparent, grandchild)` now finds a certificate at every
size (the earlier build found none at 150k facts and above).

## 2. Cost against log length (14,989 facts)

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

## 3. Cost against the things that multiply work (14,989 facts, others at the defaults)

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

## 4. Throughput under concurrency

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

## 5. Worst cases

| world | operation | wall | peak MB | exit | output |
|---|---|---|---|---|---|
| chain, 5,000 steps | `init` | 3.93 s (3.93–3.93) | 663 | 0 | |
| chain | `check` / `submit` one more generation | 1.98 s (1.95–2.06) | 678 | 0 | |
| chain | `query ancestor(c2500, D)` | 28.4 s (28.4–29.3) | **6,270** | 0 | 62 KB |
| chain | `explain ancestor(c0, c4999)` | 35.7 s (35.4–36.1) | **6,364** | 0 | 27 KB (200 nodes, the default limit) |
| chain | `brief c2500` | **fails**: out of memory at the 12 GB cap after 64 s (64.0–64.8) | 11,290 | 134 | |
| chain | `prove ancestor(c0, c50)` | 31.9 s (31.9–32.1) | 6,359 | 0 | certificate, 5 KB |
| chain | `prove ancestor(c0, c4999)` | 35.7 s (34.9–36.1) | 6,363 | 0 | certificate, 617 KB |
| chain | `replay` | 5.89 s (5.83–5.89) | 686 | 0 | |
| chain | `lpk check` | 1.92 s (1.91–1.96) | 631 | 0 | |
| 20,000 rulers | `init` | 12.6 s (12.6–12.7) | 241 | 0 | accepted |
| 20,000 rulers | `check` / `submit` one more ruler (by the owner) | 6.56 s (6.54–6.56) / 6.72 s (6.63–6.72) | 203 | 0 | |
| 20,000 rulers | `query` / `explain` / `brief` / `prove` | 0.61–0.75 s | 288–330 | 0 | |
| 20,000 rulers | `replay` | 18.9 s (18.9–19.0) | 262 | 0 | |
| 20,000 rulers | `lpk check` | 6.18 s (6.17–6.21) | 44 | 0 | |

Many rulers of one place:

| rulers | `init` | `submit` ok (by the owner) | `replay` | `lpk check` | `replay` peak MB |
|---|---|---|---|---|---|
| 5,000 | 0.861 s (0.859–0.861) | 0.511 s (0.508–0.524) | 1.30 s (1.28–1.31) | 0.404 s | 69 |
| 10,000 | 3.25 s (3.24–3.27) | 1.78 s (1.77–1.79) | 4.89 s (4.89–4.90) | 1.57 s | 134 |
| 20,000 | 12.6 s (12.6–12.6) | 6.65 s (6.61–6.68) | 18.9 s (18.9–21.2) | 6.18 s | 261 |
| 40,000 | 49.7 s (49.7–49.8) | 25.5 s (25.5–25.6) | 74.7 s (74.5–74.7) | 24.6 s | 535 |

A deliberately wide constraint (`person(A), …, person(E)`, five-way product), time to the work-budget rejection:

| world | operation | time to verdict | peak MB | exit | output |
|---|---|---|---|---|---|
| 14,989 facts | `check` | 33.0 s (33.0–33.1) | 62 | 1 | 457 bytes |
| 14,989 facts | `submit` | 33.1 s (33.0–33.1) | 62 | 1 | 457 bytes |
| 150,169 facts | `check` | 33.9 s (33.9–33.9) | 558 | 1 | 457 bytes |
| 150,169 facts | `submit` | 34.3 s (34.2–34.4) | 558 | 1 | 457 bytes |

**Reading.**

- **Ancestry chain.** Changing canon got cheaper: `submit` costs the same as one kernel check (1.98 s against 1.92 s;
  the extras are absent, so the gate makes one check). The read commands got much worse: `query`, `explain` and
  `prove` each take 28–36 s and 6.3 GB, 15 to 19 times a kernel check, and `brief` of an entity in the middle of the
  chain cannot finish under 12 GB. `explain` now prints 200 justification nodes by default (27 KB) where the earlier
  build printed all of them (50 MB). `prove` now finds certificates the earlier build could not, up to the full
  4,999-step ancestry (617 KB).
- **Many rulers.** The gate now uses the kernel's own work budget (2·10⁹), so the 20,000-rulers world, which the earlier
  build rejected as too expensive, is accepted, and so is a world of 40,000. The quadratic constraint dominates and
  the gate adds little to it: `submit` costs 1.04–1.27 times `lpk check`, `init` about 2 times, and `replay` about 3
  times. The kernel's time grows with the square of the rulers (4.0 times per doubling).
- **Wide constraint.** It is rejected in 33–34 s, whatever the world's size, with a 457-byte message that names the
  budget and the contribution's line but not the constraint. The time is the work budget: a contribution can hold the
  world's lock for half a minute before it is refused. Memory stays at the view's size, so the budget does bound
  memory as the kernel specification requires.

## 6. Choices (14,989 facts)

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

## 7. Hypotheses and merged continuities (14,989 facts)

`accounts` on one dispute: N claim sets, each naming a different ruler of a new place for overlapping spans, so that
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

A merged continuity over 3 and over 7 strands (each strand a different ruler of one place for the same span, so no two
can share a view; the merged continuity `after` carries the first strand's two facts), against the same strands
without it:

| strands | merged | `init` | `check` ok | `submit` ok | `strands after 'reign(P, plm, F, T)'` | `replay` | `submit` peak MB |
|---|---|---|---|---|---|---|---|
| 3 | no | 0.531 s (0.528–0.545) | 0.474 s (0.457–0.479) | 0.514 s (0.511–0.534) | – | 0.701 s (0.690–0.702) | 495 |
| 3 | yes | 0.577 s (0.573–0.578) | 0.504 s (0.502–0.505) | 0.548 s (0.538–0.552) | 0.228 s (0.226–0.231) | 0.761 s (0.760–0.768) | 585 |
| 7 | no | 0.881 s (0.881–0.888) | 0.771 s (0.756–0.771) | 0.814 s (0.805–0.824) | – | 1.13 s (1.10–2.28) † | 780 |
| 7 | yes | 0.933 s (0.925–0.948) | 0.812 s (0.797–0.819) | 0.844 s (0.837–0.850) | 0.387 s (0.381–0.408) | 1.20 s (1.19–2.50) † | 793 |

**Reading.** A merged continuity costs what one more continuity costs (0.03–0.04 s in `submit`, up to 90 MB); there is
no cost for the merging itself. Each strand is a continuity, about 0.07 s and 70–90 MB each in `submit` at this size.
`strands` costs about 0.04 s per strand.

## 8. What an explanation costs (`lpx check --json` against `lpk check`)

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

## 9. Replay of an upgraded old-format world (14,989 facts)

A world written by the earlier gate (log format 1: the chain covers the contribution only) with N small valid
contributions, against a world with the same entries written by this build:

| entries | `replay` of the format-1 world (read-only, earlier rules) | `replay --write --upgrade` | `replay` after the upgrade | `replay` of the native world |
|---|---|---|---|---|
| 11 | 2.70 s (2.69–2.70) | 8.00 s (7.98–8.00) | 2.72 s (2.70–2.74) | 2.73 s (2.72–2.74) |
| 101 | 22.1 s (22.0–22.2) | 66.3 s (66.1–66.4) | 22.2 s (22.2–22.2) | 22.3 s (22.3–22.3) |

**Reading.** An upgraded world replays exactly as fast as a native one, and a format-1 world replays read-only as fast
as both. The upgrade itself costs three times a replay, 66 s for 101 entries, once.

## What changed since the published figures

Earlier build: the first milestone's snapshot (kernel specification 1.2), from the previous version of this file.

| measure | earlier build | this build | |
|---|---|---|---|
| `submit` ok, 15k facts | 0.294 s, 72 MB | 0.403 s, 225 MB | worse |
| `submit` ok, 150k facts | 3.16 s, 670 MB | 4.65 s, 2,165 MB | worse |
| rejection, 150k facts | 0.998 s | 1.60 s | worse |
| `query`, 150k facts | 0.606 s | 1.18 s | worse |
| 1.5M facts | `submit` 42 s, 6.3 GB | cannot be loaded under 12 GB | worse |
| `lpk check`, 150k / 1.5M facts | 0.224 s / 2.74 s | 0.196 s / 2.57 s | better |
| bare world, `submit` at 150k facts | 0.715 s | 1.22 s | worse |
| per-submit time at 801–1,000 entries | 0.730 s | 0.657 s | better |
| `replay` of 1,001 entries | 422 s | 306 s | better |
| 3,000 numeric unknowns | timed out at 600 s | `submit` 1.47 s, `init` 14.1 s | better |
| 70 repairs needed | rejected | accepted, 0.67 s | better |
| 128 sealed candidates, `submit` | 0.862 s | 0.446 s | better |
| 8 continuities, `submit` | 0.978 s | 0.627 s | better |
| 1,000 claim-set facts, `submit` | 16.5 s | 5.20 s | better |
| 10,000 expectations, `submit` | 7.08 s | 12.6 s | worse |
| 10,000 stored proofs, `submit` | 0.391 s | 0.507 s | worse |
| throughput, 15k facts | 3.3 submits/s | 2.9 submits/s | worse |
| 128 submits at 150k facts, 120 s wait | 39 accepted, 89 failed | 31 accepted, 97 failed | worse |
| chain, `submit` | 4.70 s | 1.98 s | better |
| chain, `query` | 5.14 s, 822 MB | 28.4 s, 6.3 GB | worse |
| chain, `brief` | 9.46 s, 2.6 GB | out of memory at 12 GB | worse |
| chain, `prove` | no certificate | certificate in 32–36 s | better |
| 20,000 rulers | rejected by the gate's budget | accepted, `init` 12.6 s | better |
| wide constraint, time to rejection | 2.5–3.0 s | 33–34 s | worse |

## Practical limits

For this machine, with the default extras unless stated. Values between measured points are interpolated on a
log-log scale; values beyond the measured range are marked as extrapolated.

| operation | passes 1 s | passes 10 s |
|---|---|---|
| `init`, `check`, `submit` ok | about 35k facts | about 310k facts (extrapolated) |
| same, bare world | about 125k facts | about 1.2M facts (extrapolated; memory would reach about 3.6 GB) |
| `submit` bad (time to rejection) | about 95k facts | about 870k facts (extrapolated) |
| `query`, `explain`, `brief`, `prove` | about 95k–130k facts | about 800k–1.1M facts (extrapolated) |
| `replay` of one entry | about 28k facts | about 240k facts (extrapolated) |
| `lpk check` alone | about 650k facts | about 5M facts (extrapolated) |
| memory of a `submit` (the 12 GB cap used here) | – | reached at about 800k facts (extrapolated at 14 KB per fact); 1.5M fails |
| `submit` against log length, at 15k facts, 16 statements per entry | about 2,000 entries (extrapolated) | about 30,000 entries if it stays linear (extrapolated) |
| `submit` at 150k facts | 4.6 s at entry 1 | not measured |
| `replay`, at 15k facts | about 3 entries | about 45 entries; 5 minutes at 1,001 |
| `replay`, at 150k facts | 1 entry (6.1 s) | about 3 entries; 6 minutes at 129 |
| numeric unknowns, at 15k facts | `submit`: about 1,700; `init`: about 210; `replay`: about 170 | `init` and `replay`: about 2,300 |
| claim-set facts, at 15k facts | about 130 | about 2,200 (extrapolated) |
| expectations, at 15k facts | about 470 (`replay`: about 200) | about 8,000 (`replay`: about 4,000) |
| continuities, at 15k facts | about 17 (extrapolated) | memory (about 90 MB each) would pass the 12 GB cap first, at about 130 (extrapolated) |
| sealed candidates, at 15k facts | about 1,500 (extrapolated) | about 24,000 (extrapolated) |
| choices touching most rules, at 15k facts | about 150 combinations | about 3,300 combinations (extrapolated) |
| `query` over choices touching one predicate | about 170 combinations | about 2,000 combinations (extrapolated) |
| `accounts`, no closures, one dispute | between 4 and 8 claim sets | not reached at 16 (5.7 s), beyond which families are not computed |
| many rulers (a quadratic constraint) | about 7,000 rulers | about 25,000 rulers |
| concurrent submitters before lock-wait failures | none failed with 128 at 15k facts; about 330 by arithmetic (120 s / 0.36 s), not measured | at 150k facts, 31 got through in 120 s: failures from about 32 waiters |

Hard walls rather than slopes:

- Memory: 14 KB per base fact for the commands that change canon, so under 12 GB the gate cannot load a world of 1.5M
  facts, and `brief` cannot finish on a 5,000-step ancestry chain.
- A contribution that runs out the work budget holds the lock for about 33 s before it is refused.
- `replay` re-derives every entry's consequences and so costs about as much per entry as a `submit` does (0.22–0.31 s
  per entry at 15k facts, 2.8 s at 150k).

## The three changes that would move these limits most

1. **Evaluate a claim-set fact against the model already built, instead of a fresh kernel check of the whole view per
   fact.** 27 of the 30 kernel checks of a default `submit` are claim-set hypotheses, and 1,000 claim-set facts make
   822 checks and 5.2 s at 15k facts, and building a kernel view per hypothesis is 40–46% of a `check`'s samples.
   With the extras removed the gate makes one check. Most claim-set facts touch little; adding one fact to an
   evaluated model, or checking many independent facts in one evaluation, goes at the gap between the bare world
   (6 times `lpk`) and the default world (18 to 24 times), and at the 5 ms that each claim-set fact costs.
2. **Hold one copy of each view and model per command.** The gate needs 14 KB per base fact against the kernel's
   0.7 KB, 1.35 GB at 150k facts even on one core, and its worker threads add 60% to that. Memory, not time, is what
   stops a world of 1.5M facts, and it grows by about 90 MB per continuity at 15k facts. Sharing the parsed view and the
   evaluated model across the parts and threads of a command (and bounding the threads by memory rather than by cores)
   goes at the difference between 2.2 GB for a `submit` at 150k facts and the 457 MB of the bare world or the 104 MB
   of the kernel, which is where the 12 GB wall at about 800k facts comes from.
3. **Let replay carry forward what an entry cannot affect.** `replay` now re-derives every entry's statuses, witness and
   revision loop from scratch, about 19 kernel checks per entry, so it costs a `submit` per entry: 5 minutes for 1,001
   entries at 15k facts, 6 minutes for 129 at 150k. `submit` already knows which open proposals, claim sets and
   candidates a contribution cannot affect and does not search them again; replay could use the same analysis per
   entry, take each entry's unaffected statuses from the entry before, and still derive everything an entry changes.

Not covered by the three: the lock's 120 s default wait, the 33 s that a contribution exhausting the work budget holds
the lock, the cost of expectations in `statuses` and `demonstration` (2.4 ms each in `replay`), and the read commands
on deep derivations (`query` 28 s and 6.3 GB on the chain).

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
- `results.json`: every record, per-group summaries, the log-length series and the per-phase breakdowns.
- Generated worlds, logs and the raw records (`raw.jsonl`) are under `runs/` (git-ignored, regenerable).
