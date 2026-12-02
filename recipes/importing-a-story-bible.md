# Importing an existing story bible

**For:** an owner who already has a setting written down (a bible, a wiki, a folder of notes) and wants it under Loreproof.
**You need:** `loreproof` on your `PATH`, the bible, and an afternoon per few pages.
**You get:** a world whose every statement says who decided it and when, suggestions on record without being canon, what was left open marked as such, and an honest list of what did not fit.

The example bible is for the Mirror Fens, a marsh town of lens-makers. An excerpt:

```text
1. The world (decided by the owner, 14 Feb). Years count from the founding of Fen Town.
   The Great Lens was first lit in year 12, at the Lens House. It was broken in year 61.
2. Characters (from Juno's character notes, 9 Mar). Orla Finch, born 20, lit the Lens.
   Dov Amsel, born 33. Pell Cray, born 40. Pell and Orla are rivals.
3. Open questions (owner, 2 Apr). Who broke the Lens: keep it a mystery, one of Orla, Dov, Pell.
   When did the first flood come: not decided, some time in the first ten years.
   Who narrates the books: Orla or Dov, never to be revealed.
4. Writers' room (11 Apr, not decided): Dov was at the breaking. Pell was born in the Lens House.
5. Tone: the Fens smell of iron. There were never more than three lens-masters at once.
```

## 1. Sort every statement

Before writing anything, put each statement of the bible in one of five piles:

| Pile | Becomes |
|---|---|
| Decided | `@in trunk`, under `@by WHO on DATE` saying who decided it and when |
| Suggested, not decided | `@proposed trunk`, under its own `@by` |
| Left open on purpose | an unknown with a marking: `sealed` (a mystery the owner keeps), `undecided` (open, a steward may settle it), `unknowable` (never to be settled) |
| Something someone in the world believes | a claim set |
| Cannot be expressed | a notes file, kept beside the world |

## 2. Write the genesis

Save as `fens.lore`:

<!-- file fens.lore -->
```lore
@contribution
title: The Mirror Fens, from the bible
author: owner
base: 0
summary: Import of the story bible: decided canon, with three questions left open on purpose.
date: 2026-05-20

@in trunk
@by owner on 2026-02-14 from the bible, section 1
sort person.
sort place.
sort event.
pred born(person, time).
pred died(person, time).
pred happened(event, place, time).
pred attended(person, event).
pred culprit(event, person).
pred active(person, time).
active(P, T) :- attended(P, E), happened(E, _, T).
active(P, T) :- culprit(E, P), happened(E, _, T).
%! {P} is recorded doing something in year {T}, before they were born.
constraint unborn_actor(P, T) :- active(P, T), born(P, B), T < B.
%! {P} is recorded doing something in year {T}, after they died.
constraint dead_actor(P, T) :- active(P, T), died(P, D), T > D.
entity fen_town : place.
entity lens_house : place.
entity ev_lens_lit : event.
entity ev_lens_broken : event.
happened(ev_lens_lit, lens_house, 12).
happened(ev_lens_broken, lens_house, 61).

@by agent:juno on 2026-03-09 from the character notes
entity orla_finch : person.
entity dov_amsel : person.
entity pell_cray : person.
born(orla_finch, 20).
born(dov_amsel, 33).
born(pell_cray, 40).
attended(orla_finch, ev_lens_lit).

@by owner on 2026-04-02 from the open-questions page
unknown ?breaker : person in {orla_finch, dov_amsel, pell_cray} sealed.
culprit(ev_lens_broken, ?breaker).
entity ev_first_flood : event.
unknown ?t_first_flood : time in [0, 10] undecided.
happened(ev_first_flood, fen_town, ?t_first_flood).
unknown ?narrator : person in {orla_finch, dov_amsel} unknowable.
```

`date:` is when the import was decided; each `@by` is when its part of the bible was. Only the owner may attribute statements to someone else.

## 3. The first pass

```sh
loreproof init fens fens.lore # exit 1
```

```text
REJECTED "The Mirror Fens, from the bible" (verified against head 0)
...
  violation in trunk: unborn_actor(orla_finch,12)
    message (this contribution, line 22): "orla_finch is recorded doing something in year 12, before they were born."
...
      attended(orla_finch,ev_lens_lit)    [this contribution, line 39, attributed to agent:juno on 2026-03-09]
      happened(ev_lens_lit,lens_house,12)    [this contribution, line 29, attributed to owner on 2026-02-14]
...
```

The bible contradicts itself: Orla lit the Lens in year 12 and was born in 20. This is common, and finding it is the first use of an import. The decision is the owner's. Here the owner keeps the timeline and treats "Orla lit the Lens" as what the town tells, not as what happened: take the line out of canon, and record it as a belief in the next step.

```sh
grep -v '^attended(orla_finch, ev_lens_lit)\.$' fens.lore > fens-2.lore
loreproof init fens fens-2.lore
```

```text
ACCEPTED "The Mirror Fens, from the bible" as entry 1 (class B)
continuities consistent (checked): trunk
...
```

## 4. Suggestions, beliefs, and the record of the decision

The writers' room's ideas go on record as a proposal, and the old version of the lighting as a claim set, both under `@by`. Save as `room.lore`:

<!-- file room.lore -->
```lore
@contribution
title: The writers' room, and the town's story of the lighting
author: owner
base: 1
summary: Undecided suggestions from 11 April, and the lighting story the import took out of canon.
date: 2026-05-20

@proposed trunk
@by agent:juno on 2026-04-11 from the writers' room
attended(dov_amsel, ev_lens_broken).
entity pell_birth : event.
happened(pell_birth, lens_house, 40).
attended(pell_cray, pell_birth).

@claims lighting_story in trunk standing mistaken
@by owner on 2026-05-20 when importing: the character notes put Orla at the lighting, eight years before her birth
attended(orla_finch, ev_lens_lit).
```

```sh
loreproof submit fens room.lore --as owner
loreproof proposals fens
```

```text
ACCEPTED "The writers' room, and the town's story of the lighting" as entry 2 (class A)
proposal (entry 2): adoptable
claim set lighting_story in trunk (declared mistaken in trunk):
  attended(orla_finch,ev_lens_lit)  refuted (proved)    [adding it violates unborn_actor(orla_finch,12)]
entry 2 "The writers' room, and the town's story of the lighting" by owner: adoptable
  attended(dov_amsel,ev_lens_broken).  in trunk    [line 10, attributed to agent:juno on 2026-04-11]
...
```

A proposal is not canon, and nothing reads it. `adoptable` means adopting it now would be accepted; a later contribution `@adopts 2` (a steward at least) makes it canon, keeping the writers' room as its source.

## 5. Check what the import says

```sh
loreproof unknowns fens
loreproof history fens orla_finch
```

```text
unknowns in trunk (a value exists and is not known; the stored witness is never shown):
  ?breaker : person in {orla_finch, dov_amsel, pell_cray} sealed    [entry 1 line 41]
...
  ?narrator : person in {orla_finch, dov_amsel} unknowable    [entry 1 line 46]
...
  ?t_first_flood : time in [0, 10] undecided    [entry 1 line 44]
...
born(orla_finch,20).  in trunk (in canon)
  attributed to agent:juno on 2026-03-09 (entry 1 line 36), with the note "from the character notes"
...
attributions are asserted by contributors, not authenticated
```

The three open questions keep their reasons: a writer who names the breaker needs the owner; one who settles the flood year needs a steward; nobody, the owner included, may narrow the narrator until the owner retracts `unknowable` in a contribution of its own.

## 6. Write down what did not fit

Keep a notes file beside the world, and be specific. For this bible, `import-notes.md`:

<!-- file import-notes.md -->
```text
Not imported, and why:
- "The Fens smell of iron": not a fact about anything the vocabulary has. Prose guidance; could be a telling rule.
- "Never more than three lens-masters at once": a count. The language has no counting or aggregates.
- "Pell and Orla are rivals": no predicate yet. Add pred rivals(person, person) when stories need it.
Changed on import:
- "Orla Finch lit the Lens" (character notes) contradicts the timeline (lit in 12, Orla born 20).
  Kept as the claim set lighting_story, standing mistaken. Owner to confirm, or to change the dates instead.
```

The first pass is honest when the notes list every statement that is not in the world exactly as the bible had it. Then run `loreproof coverage fens` and read it as in [the first recipe](start-your-own-world.md#4-ask-what-the-rules-do-not-cover): a bible states facts, rarely rules, so the rules are what an import most often lacks.

## When it goes wrong

- **`REJECTED` on `init`**: the bible contradicts itself. Do not edit the numbers until it passes; decide which source wins, and record the loser as a claim set or in the notes.
- **`@by` names someone else and is rejected**: only the owner may attribute statements to others. Import as `owner`.
- **A date on a `@by` line is refused**: dates are `YYYY-MM-DD`.
- **Too much at once**: import in several contributions, one bible section each, so each rejection points at one section.
- **Attributions are asserted.** `history` shows what the importer wrote, not proof that Juno decided it on 9 March.
