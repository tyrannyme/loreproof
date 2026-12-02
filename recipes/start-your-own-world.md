# Start your own world

**For:** the person who will own a world, setting one up for the first time.
**You need:** `loreproof` on your `PATH` ([SETUP.md](../SETUP.md)), an empty directory, ten minutes.
**You get:** a world of your own with a few rules, one open question and one belief, a first contribution on top, and a list of the rules you have not written yet.

The example is Thornwick, a hill village of beekeepers, small enough to read in one sitting. Replace it with your own setting once you have seen it work. The language is described in [docs/authoring.md](../docs/authoring.md); this recipe only uses it.

## 1. Write the genesis

The genesis is the first contribution: the vocabulary, the rules, and what is true at the start. Save this as `genesis.lore`:

<!-- file genesis.lore -->
```lore
@contribution
title: Thornwick
author: owner
base: 0
summary: A hill village of beekeepers, its keepers, and the Great Swarming of year 100.

@in trunk
% One unit is one year, counted from the founding of Thornwick.

sort person.
sort place.
sort event.

pred born(person, time).
pred died(person, time).
pred happened(event, place, time).
pred attended(person, event).
pred apprenticed(person, person, time).   % apprenticed(Apprentice, Master, Year)
pred sworn(person, time).                 % took the keepers' oath in that year
pred hive_guest(person).                  % a guest the keepers allow into the Combe
pred culprit(event, person).              % who caused what happened
pred holds_belief(person, claimset, time).
pred active(person, time).
pred sworn_by(person, time).

active(P, T) :- attended(P, E), happened(E, _, T).
active(P, T) :- apprenticed(P, _, T).
active(M, T) :- apprenticed(_, M, T).
active(P, T) :- sworn(P, T).
active(P, T) :- holds_belief(P, _, T).
active(P, T) :- culprit(E, P), happened(E, _, T).
sworn_by(P, T) :- sworn(P, S), happened(_, _, T), S <= T.

%! {P} is recorded doing something in year {T}, before they were born.
constraint unborn_actor(P, T) :- active(P, T), born(P, B), T < B.

%! {P} is recorded doing something in year {T}, after they died.
constraint dead_actor(P, T) :- active(P, T), died(P, D), T > D.

%! {P} is recorded as born in two different years, {A} and {B}.
constraint born_twice(P, A, B) :- born(P, A), born(P, B), A < B.

%! {P} went into the Combe at {E} without having sworn the keepers' oath, and is no guest of the keepers.
constraint unsworn_in_combe(P, E) :- attended(P, E), happened(E, the_combe, T), not sworn_by(P, T), not hive_guest(P).

entity thornwick : place.
entity the_combe : place.

entity ev_swarming : event.
entity ev_honey_fair : event.
happened(ev_swarming, the_combe, 100).
happened(ev_honey_fair, thornwick, 120).

entity ivo_teague : person.
entity bryn_holloway : person.
entity cass_merrin : person.
born(ivo_teague, 40).
born(bryn_holloway, 70).
born(cass_merrin, 95).
unknown ?d_ivo : time in [100, 110].
died(ivo_teague, ?d_ivo).

% Someone left the Combe gate open and let the swarm out. The story never says who: a mystery for the owner to keep.
unknown ?gate_left_open : person in {ivo_teague, bryn_holloway} sealed.
culprit(ev_swarming, ?gate_left_open).

sworn(ivo_teague, 60).
sworn(bryn_holloway, 92).
apprenticed(bryn_holloway, ivo_teague, 85).
apprenticed(cass_merrin, bryn_holloway, 108).
attended(ivo_teague, ev_swarming).
attended(bryn_holloway, ev_swarming).
attended(bryn_holloway, ev_honey_fair).
attended(cass_merrin, ev_honey_fair).

@claims fair_gossip in trunk standing mistaken
attended(ivo_teague, ev_honey_fair).

@in trunk
holds_belief(cass_merrin, fair_gossip, 120).

@telling no_moral
text: No story ends by stating its moral.
forbid: the moral of
```

What is in it:

- **Sorts and predicates**: the kinds of things and the facts you can state about them. `active` and `sworn_by` are derived by rules; the rest are stated as facts.
- **Constraints**: what must never be true. The `%!` line above each is the message a contributor sees.
- **Two unknowns**: Ivo Teague died some year from 100 to 110, and canon does not say which. Who left the Combe gate open before the Swarming is `sealed`: a mystery that only the owner may settle.
- **One claim set**: village gossip that Ivo was at the Honey Fair of 120. It is a belief, so it never becomes canon; `standing mistaken` says the gossip is wrong, and the gate checks that it is.
- **One telling rule**: a rule about how stories are written, not about the world. Its `forbid:` phrase is checked mechanically; its meaning is judged by a reviewer.

## 2. Create the world

```sh
loreproof init thornwick genesis.lore
```

```text
ACCEPTED "Thornwick" as entry 1 (class C)
continuities consistent (checked): trunk
...
claim set fair_gossip in trunk (declared mistaken in trunk):
  attended(ivo_teague,ev_honey_fair)  refuted (proved)    [adding it violates dead_actor(ivo_teague,120)]
note: class C: the owner's own submission is its own approval, so it is applied at once (it quarantines nothing)
```

`thornwick/` is now the world: an append-only log with one entry. The gossip is `refuted (proved)`: Ivo died by 110 whatever the exact year, so he cannot have been at a fair in 120.

Look at what you made:

```sh
loreproof vocab thornwick
loreproof unknowns thornwick
loreproof brief thornwick bryn_holloway
```

```text
...
  hive_guest(person)    base, 0 fact(s); free exemption: only switches off unsworn_in_combe    % "a guest the keepers allow into the Combe" (entry 1)
...
  ?d_ivo : time in [100, 110]    [entry 1 line 60]
...
  ?gate_left_open : person in {ivo_teague, bryn_holloway} sealed    [entry 1 line 64]
    candidates still feasible: ivo_teague, bryn_holloway
...
derived, in every completion of the unknowns (checked):
  active(bryn_holloway,T)  T: 85, 92, 100, 108, 120
...
```

## 3. Add a first contribution

A contributor writes a file that declares what their story asserts. Save this as `tam.lore`:

<!-- file tam.lore -->
```lore
@contribution
title: Tam comes to the Honey Fair
author: agent:wren
base: 1
summary: Tam Rook, a boy from the hill farms, starts as Cass Merrin's apprentice at the Honey Fair.

@in trunk
entity tam_rook : person.
born(tam_rook, 106).
apprenticed(tam_rook, cass_merrin, 120).
attended(tam_rook, ev_honey_fair).
```

Dry-run it with `check`, which stores nothing, then `submit` it. `--as` must match the `author:` line.

```sh
loreproof check thornwick tam.lore --as agent:wren
loreproof submit thornwick tam.lore --as agent:wren
```

```text
ACCEPTED "Tam comes to the Honey Fair" as entry 2 (class A)
dry run: nothing stored
ACCEPTED "Tam comes to the Honey Fair" as entry 2 (class A)
```

Class A means plain facts about existing things: accepted with no one's approval. Now one the rules forbid, Tam at the Swarming of year 100, six years before he was born. Save it as `early.lore`:

<!-- file early.lore -->
```lore
@contribution
title: Tam at the Swarming
author: agent:wren
base: 2
summary: Tam watches the Great Swarming.

@in trunk
attended(tam_rook, ev_swarming).
```

```sh
loreproof check thornwick early.lore --as agent:wren # exit 1
```

```text
REJECTED "Tam at the Swarming" (verified against head 2)
violations:
  violation in trunk: unborn_actor(tam_rook,100)
    message (entry 1 line 35): "tam_rook is recorded doing something in year 100, before they were born."
    kind: contradiction   assurance: proved   witness_dependent: no
...
  violation in trunk: unsworn_in_combe(tam_rook,ev_swarming)
    message (entry 1 line 44): "tam_rook went into the Combe at ev_swarming without having sworn the keepers' oath, and is no guest of the keepers."
    kind: missing   assurance: checked   witness_dependent: no
...
    open absences: sworn_by(tam_rook,100), hive_guest(tam_rook)
```

Exit status 1 is a rejection. `contradiction` means the facts conflict; `missing` means something the rules require has not been recorded.

## 4. Ask what the rules do not cover

```sh
loreproof coverage thornwick
```

```text
...
free exemptions: a fact can only switch constraints off, and nothing checks it (1):
  hive_guest: switches off unsworn_in_combe
...
no constraint forbids two facts that differ only in this column (a missing uniqueness rule is the commonest gap):
  apprenticed: column 1 (person), 2 (person), 3 (time)
...
  born: column 1 (person)  (kept unique: column 2 by born_twice)
...
  died: column 1 (person), 2 (time)
...
coverage cannot see an entity that duplicates another under a new name, nor a rule that is present but too weak; it shows where the rules are silent, not that they are adequate.
```

The gate guarantees one thing: no constraint you wrote is broken. Everything else is accepted unquestioned, so read each line of `coverage` as a question for you:

- **`hive_guest` is a free exemption.** A fact of it can only switch a rule off, and nothing checks it. The gate already sends such facts to a steward, but you may want a rule about who can be a guest.
- **`died: column 2`.** Nothing stops a second `died` fact for Ivo with another year. Births have `born_twice`; deaths have nothing.
- **`apprenticed`.** Nothing says a master must be older than the apprentice, or alive, or sworn. `active` covers alive; age and oath are open.
- What it cannot list: a second "Ivo" under a new name, or a rule that exists but is too weak. Those need a person (see [the steward recipe](steward-agent.md)).

Deciding which of these become rules, and adding them, is [the owner's loop](owners-loop.md).

## When it goes wrong

- **`error: thornwick already exists and is not empty`** (exit 2): `init` makes a new world only. Pick another directory name.
- **`malformed contribution ... parse error: genesis.lore:N: ...`** (exit 2): a syntax error on line N. Every statement ends with `.`; names are lowercase; variables start with a capital.
- **`REJECTED` on `init`** (exit 1): your genesis breaks its own rules. The report names the constraint and the facts on both sides, with line numbers; fix one side and run `init` again (nothing was created).
- **`name error ... undeclared predicate`** or **`undeclared entity`**: declare it with `pred` or `entity` first, or check the spelling with `loreproof vocab`.
- **`the contribution's author field is ... but it is submitted as ...`** (exit 2): `--as` must equal the `author:` line.
