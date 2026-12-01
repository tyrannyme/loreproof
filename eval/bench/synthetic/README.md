# Synthetic benchmark world

A synthetic world of persons, places, factions, events and secrets, with ten constraints, used to measure checking cost at known sizes. The kernel benchmark ([`kernel/bench/tsv_to_lore.py`](../../../kernel/bench/tsv_to_lore.py)) converts it into one kernel view; the gate benchmark ([`../gen_world.py`](../gen_world.py)) builds gate contributions on top of it. A world generated with no injected violations is consistent by construction, and one generated with injected violations comes with the exact list of matches a correct checker must report.

Files:

- [`gen.py`](gen.py): the generator. Standard-library Python only, deterministic for a given `--seed`.
- [`ref_check.py`](ref_check.py): a naive reference checker that evaluates the rules below directly. It is slow but simple enough to read in full, and it is what the generator's expected output is checked against.

## Scales

`P` is the number of persons. Base facts total roughly `10 × P`.

| Scale | P | Base facts (approx.) |
|---|---|---|
| s | 100 | 10^3 |
| m | 1,000 | 10^4 |
| l | 10,000 | 10^5 |
| xl | 100,000 | 10^6 |

## Data layout

`<out>/<predicate>.tsv`, tab-separated, no header, one fact per line. Identifiers are lower-case ASCII tokens (`p17`, `pl3`, `e204`); years are integers. The default output directory is `runs/synthetic/<scale>/`, which is git-ignored; the data is regenerated on demand.

## Base predicates

| Predicate | Columns | Meaning |
|---|---|---|
| `person` | p | p is a person |
| `born` | p, year | exactly one per person |
| `died` | p, year | at most one per person; about 70% have one |
| `parent` | parent, child | 80% of non-founders have one recorded parent, 20% have two; a parent is 18 to 45 years older than the child |
| `place` | pl | about P/20 places |
| `faction` | f | about P/50 factions |
| `member` | p, f, from, to | p belongs to f during the closed interval [from, to] |
| `reign` | p, pl, from, to | p rules pl during [from, to] |
| `event` | e, kind, pl, year | about 2 × P events |
| `attended` | p, e | about 3 attendees per event |
| `secret` | s | about P/10 secrets |
| `origin` | s, e | secret s comes into being at event e; one per secret |
| `told` | a, b, s, year | a tells b secret s in that year |
| `claims_knows` | p, s, year | content asserts that p acts on knowledge of s in that year |

## Derived predicates

```
ancestor(A, D) :- parent(A, D).
ancestor(A, D) :- parent(A, X), ancestor(X, D).

learns(P, S, Y)  :- origin(S, E), attended(P, E), event(E, _, _, Y).
learns(B, S, Y)  :- told(A, B, S, Y), learns(A, S, Y0), Y0 <= Y.

knew(P, S, Y)        :- claims_knows(P, S, Y), learns(P, S, Y0), Y0 <= Y.
affiliated(P, Y)     :- reign(P, _, Y, _), member(P, _, A, B), A <= Y, Y <= B.
```

## Constraints

A world is consistent when none of these has a match.

```
V1 death_before_birth     :- born(P, B), died(P, D), D < B.
V2 parent_too_young       :- parent(A, C), born(A, YA), born(C, YC), YC < YA + 12.
V3a attended_before_birth :- attended(P, E), event(E, _, _, Y), born(P, B), Y < B.
V3b attended_after_death  :- attended(P, E), event(E, _, _, Y), died(P, D), Y > D.
V4 two_rulers             :- reign(P1, PL, F1, T1), reign(P2, PL, F2, T2), P1 != P2, F1 < T2, F2 < T1.
V5a ruler_too_young       :- reign(P, _, F, _), born(P, B), F < B + 16.
V5b ruler_dead            :- reign(P, _, _, T), died(P, D), T > D.
V6 own_ancestor           :- ancestor(X, X).
V7 unexplained_knowledge  :- claims_knows(P, S, Y), not knew(P, S, Y).
V8 unaffiliated_ruler     :- reign(P, _, Y, _), not affiliated(P, Y).
```

V7 and V8 use negation over a derived predicate, so they need stratified negation. V6 and `learns` need recursion. V4 is a self-join that two individually valid contributions can violate together.

## Generator

```
python3 eval/bench/synthetic/gen.py --scale s|m|l|xl [--seed 1] [--inject K] [--out DIR]
```

- With `--inject 0` (the default) the world has zero violations by construction.
- With `--inject K` it adds K violations of each of the ten kinds above, each isolated so it triggers only the intended constraint (V6 is the exception, below), and writes `expected_violations.tsv` listing exactly the matches a correct checker must report.
- It also writes two small contributions against the consistent world, each a directory of TSV files in the same layout:
  - `delta_ok/` (13 facts): two new persons with births, parent links, event attendance, a membership, a `told` chain of length 3 and a `claims_knows` that the chain justifies. Adding it keeps the world consistent.
  - `delta_bad/` (17 facts): the same pattern with three new persons, except that the `claims_knows` year is one year before the chain reaches the person, and it adds a `reign` overlapping an existing one. Adding it must produce exactly one V7 and one V4 match, listed in `delta_bad/expected_violations.tsv`.

### Details a checker must match

1. **Output format of a match.** One line per match: constraint code, then the rule's variables in order of first appearance in the body (anonymous `_` omitted), tab-separated. Per code: V1 `P B D`; V2 `A C YA YC`; V3a `P E Y B`; V3b `P E Y D`; V4 `P1 PL F1 T1 P2 F2 T2`; V5a `P F B`; V5b `P T D`; V6 `X`; V7 `P S Y`; V8 `P Y`. Matches are a set (duplicates collapse). Files are sorted as plain text lines (bytewise).
2. **V4 is reported once per unordered pair.** As literally written, `P1 != P2` matches both (P1, P2) and (P2, P1). Checkers use `P1 < P2` (bytewise string order of the identifiers) instead, so each overlap is one match. The "exactly one V4 match" for `delta_bad` depends on this.
3. **V6 cannot be injected in isolation.** Any parent cycle needs births to increase by at least 12 around the cycle, which is impossible, so it always also violates V2. Each injected V6 is a 2-cycle x ↔ y: the expected output is `V6 x`, `V6 y` and one `V2` for the back edge.
4. **Delta identifiers** use the prefix `q` (`q0`, `q1`, `q2`), disjoint from base and injected identifiers. The deltas are generated from the consistent world, so the same delta content is written whatever `--inject` is. `delta_*/expected_violations.tsv` lists only the matches the delta adds.
5. **Identifiers** are not ordered by birth year. Years lie in [0, 330]; `ancestor` has about 8 facts per person on average at scale m.

## Checking the generator

From the repository root, for scale `s` (scale `m` works the same way and takes a few seconds):

```sh
python3 eval/bench/synthetic/gen.py --scale s --out runs/synthetic/s
python3 eval/bench/synthetic/gen.py --scale s --inject 3 --out runs/synthetic/s-inj
python3 eval/bench/synthetic/ref_check.py runs/synthetic/s | wc -l          # 0
python3 eval/bench/synthetic/ref_check.py runs/synthetic/s-inj | diff - runs/synthetic/s-inj/expected_violations.tsv
python3 eval/bench/synthetic/ref_check.py runs/synthetic/s runs/synthetic/s/delta_ok | wc -l     # 0
python3 eval/bench/synthetic/ref_check.py runs/synthetic/s runs/synthetic/s/delta_bad | diff - runs/synthetic/s/delta_bad/expected_violations.tsv
```

`ref_check.py` prints the size of `ancestor` on standard error; the `diff` commands print nothing when the generator and checker agree.
