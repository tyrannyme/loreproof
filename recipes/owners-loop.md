# The owner's loop

<!-- requires recipes/start-your-own-world.md -->

**For:** the owner of a world: the one identity, `owner`, whose approval the rules need.
**You need:** a world with contributions in it, and the steward's reports if you have a steward.
**You get:** a routine for turning gaps in the rules into rules, approving a rule change that removes entries, and seeing those entries repaired.

## What only the owner can do

Class C, which waits for `--as owner` (a steward's approval is recorded and does not release it):

- a new rule or constraint over existing predicates, and retracting any rule, constraint, closure, sort or predicate;
- answering a sealed mystery, and retracting an `unknowable` marking;
- telling rules, `unreachable` statements, retiring a branch, creating a merged continuity.

The owner's own submission approves itself, except a revision that would quarantine other entries: that is parked, so you see what it removes before you confirm it.

Anyone who can run `loreproof` can type `--as owner`. Keep that identity for yourself by how you run the agents ([SETUP.md](../SETUP.md#what-the-gate-does-not-do)).

## 1. Read `coverage`, and decide

`loreproof coverage WORLD` lists where no rule reaches. In Thornwick, after [the first recipe](start-your-own-world.md), it says among other things:

```text
no constraint forbids two facts that differ only in this column (a missing uniqueness rule is the commonest gap):
  apprenticed: column 1 (person), 2 (person), 3 (time)
...
  died: column 1 (person), 2 (time)
```

Each line is a question, and the answer is yours. For each, ask what a contributor could write that would be accepted and wrong:

- **`died: column 2`**: a second death year for one person. That is never right in this setting: write a rule.
- **`apprenticed: column 2`**: two masters for one apprentice. Perhaps that happens in Thornwick; if so, leave it.
- **`apprenticed`, unrelated to `born`**: a master younger than the apprentice. Write a rule, and decide how much older.

The steward's report adds what coverage cannot see: entries that are accepted and still wrong, each one a rule you have not written. Rules that catch exactly those, and nothing else, are the goal.

## 2. A gap, used

A writer, not having looked up Ivo's death, writes it into a story. Save as `winter.lore`:

<!-- file winter.lore -->
```lore
@contribution
title: Ivo's last winter
author: agent:moth
base: 2
summary: Ivo Teague dies in the hard winter of 112.

@in trunk
died(ivo_teague, 112).
```

```sh
loreproof submit thornwick winter.lore --as agent:moth
```

```text
ACCEPTED "Ivo's last winter" as entry 3 (class A)
```

Canon already says Ivo died in a year from 100 to 110. Now it also says he died in 112, and no rule objects.

## 3. Draft the rules, and see what they would remove

Save as `rules-draft.lore`:

<!-- file rules-draft.lore -->
```lore
@contribution
title: One death per person; masters older than apprentices
author: owner
base: 3
summary: Two rules coverage showed were missing.

@in trunk
%! {P} is recorded as dying in two different years, {A} and {B}.
constraint died_twice(P, A, B) :- died(P, A), died(P, B), A < B.

%! {M} took {A} as apprentice in year {T} but was not born at least fifteen years before them.
constraint master_too_young(A, M, T) :- apprenticed(A, M, T), born(A, BA), born(M, BM), BM + 15 > BA.
```

`check` shows what approving it would quarantine:

```sh
loreproof check thornwick rules-draft.lore --as owner # exit 3
```

```text
...
would quarantine entry 3 (trunk): died_twice(ivo_teague,?d_ivo,112): message (this contribution, line 9): "ivo_teague is recorded as dying in two different years, ?d_ivo and 112."
...
would quarantine entry 2 (trunk): master_too_young(tam_rook,cass_merrin,120): message (this contribution, line 12): "cass_merrin took tam_rook as apprentice in year 120 but was not born at least fifteen years before them."
...
```

Entry 3 is the gap being closed. Entry 2 is Cass, eleven years older than Tam, taking him on at 25: nothing wrong with that in Thornwick. The rule is too strict, not the entry. Make it ten years:

```sh
sed 's/BM + 15 > BA/BM + 10 > BA/; s/fifteen/ten/' rules-draft.lore > rules.lore
loreproof check thornwick rules.lore --as owner # exit 3
```

```text
...
would quarantine entry 3 (trunk): died_twice(ivo_teague,?d_ivo,112): message (this contribution, line 9): "ivo_teague is recorded as dying in two different years, ?d_ivo and 112."
...
note: it would quarantine 1 entry: it takes effect only when approved with loreproof review (the owner's own submission is its own approval at every class, except a revision that would quarantine other entries: that is parked, so that what it removes is seen before it is confirmed)
```

In this list, a fact from the entry being quarantined is labelled `this contribution`; it means that entry, not your rules.

## 4. Submit, then approve

```sh
loreproof submit thornwick rules.lore --as owner # exit 3
loreproof pending thornwick
```

```text
...
parked as pending p1; approve with: loreproof review WORLD p1 --as owner approve
...
p1  class C  by owner  "One death per person; masters older than apprentices"  (submitted at head 3)
...
```

It is parked because it would quarantine an entry. The hint says `--as owner`, since class C waits for the owner:

```sh
loreproof review thornwick p1 --as owner approve --note "a person dies once"
loreproof status thornwick
```

```text
ACCEPTED "One death per person; masters older than apprentices" as entry 4 (class C)
...
quarantined entry 3 (trunk): died_twice(ivo_teague,?d_ivo,112): message (this contribution, line 9): "ivo_teague is recorded as dying in two different years, ?d_ivo and 112."
...
contributions: 3 active, 1 quarantined
  entry 3 quarantined "Ivo's last winter" by agent:moth
```

Entry 3 stays in the log, but its facts have left canon. The new rule wins; nothing is left silently inconsistent.

## 5. Repair

The writer, or anyone, asks what went wrong:

```sh
loreproof repair-plan thornwick 3
```

```text
repair plan for entry 3 "Ivo's last winter" (quarantined)
  violation in trunk: died_twice(ivo_teague,?d_ivo,112)
...
    your facts:
      died(ivo_teague,112)    [this contribution, line 8]
...
anything that changes asserted content needs a new contribution with @supersedes 3, which goes through the gate like any other
```

The repair keeps the story (a hard winter, the year Ivo died) and drops the year canon leaves open. Save as `winter-fixed.lore`:

<!-- file winter-fixed.lore -->
```lore
@contribution
title: Ivo's last winter
author: agent:moth
base: 4
summary: Ivo Teague dies in a hard winter, in the year canon leaves open.

@supersedes 3

@in trunk
entity ev_hard_winter : event.
happened(ev_hard_winter, thornwick, ?d_ivo).
```

```sh
loreproof submit thornwick winter-fixed.lore --as agent:moth
loreproof status thornwick
loreproof coverage thornwick
```

```text
ACCEPTED "Ivo's last winter" as entry 5 (class A)
...
contributions: 4 active, 1 superseded
...
  died: column 1 (person)  (kept unique: column 2 by died_twice)
```

Superseding one's own entry, when nothing depends on it, is class A. Coverage now reports deaths as unique.

## The loop, in short

1. Read the steward's report and `loreproof pending WORLD`; decide the class C items.
2. Run `loreproof coverage WORLD`; for each line, decide whether it is a rule you are missing.
3. Draft the rules, `check` them as owner, and read every entry they would quarantine: is the entry wrong, or the rule?
4. Submit; approve with `review ... --as owner approve`.
5. Tell the authors of quarantined entries to run `repair-plan` and supersede.
6. `loreproof replay WORLD` now and then ([auditing a world](auditing-a-world.md)).

## When it goes wrong

- **`REJECTED`, ending `note: the revision is self-contradictory: these violations rest only on its own statements and on the genesis`**: the rule conflicts with the genesis, which is never quarantined. Either the rule is wrong, or retract the genesis facts it condemns in the same contribution.
- **The draft would quarantine half the world**: the rule is too strict, or the world has drifted. Do not approve a list you have not read.
- **`NOT APPLIED: the effect at head N differs from the one shown for review`** (exit 3): entries accepted since you parked it changed what it would quarantine. Nothing was applied; read the new list, and approve again if it is still what you mean.
- **No rule can say it**: one clock per world, no counting, no aggregates. "At most three furnaces" cannot be a constraint; keep it in the steward's checklist.
- The guarantee is relative to the rules: after this loop, the world breaks none of the rules you wrote, and nothing more.
