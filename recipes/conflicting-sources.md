# Conflicting sources

<!-- requires recipes/start-your-own-world.md -->

**For:** a world whose sources disagree: chronicles, letters, songs, testimony, an unreliable narrator.
**You need:** a world ([start your own](start-your-own-world.md)) with a predicate for who holds a belief (Thornwick's `holds_belief`).
**You get:** each source recorded as what it is, a claim set that never becomes canon, and an answer to which sources can be true, alone and together.

## 1. Record each source as a claim set

One source, one claim set: the grouping of the results depends on how you divide them. Who holds or wrote each one is an ordinary fact in canon. Save as `accounts.lore`:

<!-- file accounts.lore -->
```lore
@contribution
title: Three accounts of Ivo's end
author: agent:moth
base: 2
summary: The parish roll, a letter of Cass Merrin's, and a children's song disagree about Ivo Teague's last years.

@claims parish_roll in trunk standing unsettled
died(ivo_teague, 101).
attended(ivo_teague, ev_swarming).

@claims cass_letter in trunk standing unsettled
apprenticed(cass_merrin, ivo_teague, 109).
not died(ivo_teague, 101).

@claims combe_song in trunk standing unsettled
attended(tam_rook, ev_swarming).
attended(ivo_teague, ev_swarming).

@in trunk
holds_belief(bryn_holloway, parish_roll, 115).
holds_belief(cass_merrin, cass_letter, 115).
```

```sh
loreproof submit thornwick accounts.lore --as agent:moth
```

```text
ACCEPTED "Three accounts of Ivo's end" as entry 3 (class A)
claim set parish_roll in trunk (declared unsettled in trunk):
  died(ivo_teague,101)  open    [holds under some values canon leaves open and not others; hangs on ?d_ivo]
  attended(ivo_teague,ev_swarming)  entailed (proved)    [stated in canon]
claim set cass_letter in trunk (declared unsettled in trunk):
  apprenticed(cass_merrin,ivo_teague,109)  open    [neither stated nor contradicted by canon]
  not died(ivo_teague,101)  open    [holds under some values canon leaves open and not others; hangs on ?d_ivo]
claim set combe_song in trunk (declared unsettled in trunk):
  attended(tam_rook,ev_swarming)  refuted (proved)    [adding it violates unborn_actor(tam_rook,100)]
  attended(ivo_teague,ev_swarming)  entailed (proved)    [stated in canon]
```

Line by line, most of it is `open`: canon leaves Ivo's death year between 100 and 110, so it neither confirms nor denies 101. That is the point of an unknown, and it is why the next command asks a better question.

A claim set is class A: anyone may record what someone in the world believes. Its content never enters canon, and no rule reads it, so a belief cannot be used to get around a rule. `standing` is the author's claim about the source (`accurate`, `mistaken`, `unsettled`) and the gate enforces it: `accurate` with an open line would be rejected.

## 2. Which can be true, alone and together

```sh
loreproof accounts thornwick
```

```text
...
alone:
  fair_gossip: untenable (proved under the hypothesis)
...
  parish_roll: tenable
  cass_letter: tenable
  combe_song: untenable (proved under the hypothesis)
    contradiction: unborn_actor(tam_rook,100): message (entry 1 line 35): "tam_rook is recorded doing something in year 100, before they were born." [proved, under the hypothesis]
    line combe_song line 16: attended(tam_rook,ev_swarming)
...
pairs that cannot be true together (1):
  parish_roll + cass_letter: untenable (proved under the hypothesis)
    contradiction: dead_actor(ivo_teague,109): message (entry 1 line 38): "ivo_teague is recorded doing something in year 109, after they died." [proved, under the hypothesis]
...
disputes: claim sets grouped by the clashes that connect them (1):
  dispute 1: parish_roll, cass_letter
    families: the largest sets of its claim sets that can be true together (2):
      {parish_roll}
      {cass_letter}
...
this says which accounts can be true, alone and together; it does not choose between tenable accounts
```

Read it as:

- **Alone**: the song cannot be true at all (Tam was not born yet), nor can the gossip from the genesis. The roll and the letter each can.
- **Pairs**: the roll and the letter cannot both be true: the roll has Ivo dead in 101, the letter has him teaching Cass in 109. The lines responsible are listed with a certificate.
- **Families**: within each dispute, the largest groups of sources that can be true together. Here each family has one member: the question the sources really disagree on is whether Ivo lived past 101.

## 3. Suppose one is true

`suppose` answers a question as if the named claim sets were true. Nothing it says is canon:

```sh
loreproof suppose thornwick cass_letter --query 'apprenticed(cass_merrin, M, T)'
loreproof suppose thornwick parish_roll cass_letter
```

```text
under the hypothesis cass_letter: supposing cass_letter true in trunk (a hypothesis: not canon, and nothing in canon can read it)
under the hypothesis cass_letter: the hypothesis is tenable
under the hypothesis cass_letter: 2 answer(s) to apprenticed(cass_merrin, M, T):
under the hypothesis cass_letter: M = bryn_holloway, T = 108    [holds under the hypothesis: every completion of the hypothesis view]
under the hypothesis cass_letter: M = ivo_teague, T = 109    [holds under the hypothesis: every completion of the hypothesis view]
...
under the hypothesis parish_roll, cass_letter: the hypothesis is untenable (proved under the hypothesis)
...
```

## 4. When the owner decides

If the owner rules that the letter is right, that is a decision about canon, made in canon: here, that Ivo was alive in 109. Save as `ruling.lore`:

<!-- file ruling.lore -->
```lore
@contribution
title: Ivo lived to teach Cass
author: owner
base: 3
summary: The owner sides with Cass's letter: Ivo died in 109 or later.

@in trunk
before(109, ?d_ivo, 0).
```

```sh
loreproof submit thornwick ruling.lore --as owner
loreproof accounts thornwick
```

```text
ACCEPTED "Ivo lived to teach Cass" as entry 4 (class A)
...
  parish_roll: tenable
  cass_letter: tenable
...
```

The roll is still tenable. Supposing it true adds `died(ivo_teague, 101)` beside canon's `died(ivo_teague, ?d_ivo)`, and nothing in Thornwick says a person dies once: under the hypothesis Ivo simply has two deaths. The gate is right about the rules it has; the rule is missing (coverage lists it, and [the owner's loop](owners-loop.md) adds it). Add it here. Save as `once.lore`:

<!-- file once.lore -->
```lore
@contribution
title: A person dies once
author: owner
base: 4
summary: Coverage showed nothing kept deaths unique.

@in trunk
%! {P} is recorded as dying in two different years, {A} and {B}.
constraint died_twice(P, A, B) :- died(P, A), died(P, B), A < B.
```

```sh
loreproof submit thornwick once.lore --as owner
loreproof accounts thornwick
```

```text
ACCEPTED "A person dies once" as entry 5 (class C)
...
  parish_roll: untenable (proved under the hypothesis)
    contradiction: died_twice(ivo_teague,101,?d_ivo): message (entry 5 line 9): "ivo_teague is recorded as dying in two different years, 101 and ?d_ivo." [proved, under the hypothesis]
...
  cass_letter: tenable
...
pairs that cannot be true together (0):
```

The claim sets are unchanged: the roll still says what it said. What changed is canon, and so what canon says about the roll. Every verdict about sources is relative to the rules written.

## Limits

- The gate says which accounts can be true, alone and together. It never says which one is.
- Families are exact while a dispute has at most 16 claim sets, or 10 when the world has an `unreachable` statement or any claim set has a `same` line or a line that adds a fact of a predicate some closure covers; a larger dispute gets singles and pairs only, and the report says so.
- `or` and `if` lines are tried case by case, at most 64 combinations per hypothesis.
- A world in which a statement and its denial are both true cannot be one view. Keep such accounts as claim sets, or as [branches](branching-stories.md).

## When it goes wrong

- **`REJECTED` with `standing accurate` and a line that is `open`**: `accurate` needs every line entailed. Use `unsettled` unless canon really confirms every line.
- **`name error ... undeclared entity`** in a claim set line: a claim set may declare its own entities (`entity tam_twin : person.` inside `@claims`); they exist only there and show as `alleged`. A fact in `@in` may not name them.
- **Everything is `open`**: expected, where canon leaves things open. Use `accounts` and `suppose`.
