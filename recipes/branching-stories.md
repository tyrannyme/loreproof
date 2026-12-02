# Branching stories

<!-- requires recipes/start-your-own-world.md -->

**For:** a world with more than one course of events: alternative endings, a player's decisions, a sequel that follows several endings.
**You need:** a world ([start your own](start-your-own-world.md)) and the owner's identity for the steps that create or remove branches.
**You get:** each kind of branching written the way the gate can check it, and the limit of each.

Three tools, for three different things:

| You have | Use | Checked how |
|---|---|---|
| Alternatives that differ in many facts: endings, "what if" | continuities (`@continuity`) | each branch is its own consistent world |
| A reader's or player's decision with a few possible values | a `choice` | every rule must hold for every value |
| A history that continues after several exclusive branches | a merged continuity | it carries only the facts it names from each |

## 1. Endings: continuities

Two endings for Tam: he stays and swears the keepers' oath, or he leaves for the lowlands and Cass dies while he is away. New branches are class B, and the owner's own submission approves itself. Save as `endings.lore`:

<!-- file endings.lore -->
```lore
@contribution
title: Two endings for Tam
author: owner
base: 2
summary: Tam stays and swears the oath in 125, or leaves for the lowlands, where he hears that Cass died in 124.

@in trunk
entity the_lowlands : place.
entity ev_tam_oath : event.
entity ev_lowland_market : event.
entity ev_harvest_140 : event.
happened(ev_harvest_140, thornwick, 140).

@continuity tam_stays from trunk
@in tam_stays
happened(ev_tam_oath, thornwick, 125).
sworn(tam_rook, 125).
attended(cass_merrin, ev_tam_oath).

@continuity tam_leaves from trunk
@in tam_leaves
happened(ev_lowland_market, the_lowlands, 124).
attended(tam_rook, ev_lowland_market).
died(cass_merrin, 124).
```

```sh
loreproof submit thornwick endings.lore --as owner
loreproof status thornwick
loreproof diff thornwick tam_leaves
```

```text
ACCEPTED "Two endings for Tam" as entry 3 (class B)
...
continuities:
  trunk: 59 statements, consistent (checked) under a stored witness
  tam_stays (from trunk): 62 statements, consistent (checked) under a stored witness
  tam_leaves (from trunk): 62 statements, consistent (checked) under a stored witness
...
adds (3):
  happened(ev_lowland_market,the_lowlands,124).    [entry 3 line 22]
  attended(tam_rook,ev_lowland_market).    [entry 3 line 23]
  died(cass_merrin,124).    [entry 3 line 24]
```

Each branch inherits the trunk. Rules and constraints are global; facts belong to the branch they are written in.

## 2. Writing into one ending

What is in the trunk must hold in every branch. A writer who puts Cass at the harvest of 140 in the trunk is rejected, because in `tam_leaves` she died in 124. Save as `harvest.lore`:

<!-- file harvest.lore -->
```lore
@contribution
title: Cass at the harvest
author: agent:wren
base: 3
summary: Cass Merrin brings the last honey to the harvest of 140.

@in trunk
attended(cass_merrin, ev_harvest_140).
```

```sh
loreproof check thornwick harvest.lore --as agent:wren # exit 1
```

```text
REJECTED "Cass at the harvest" (verified against head 3)
violations:
  violation in tam_leaves: dead_actor(cass_merrin,140)
...
```

The violation names the branch. The scene belongs to the ending where Cass lives: change `@in trunk` to `@in tam_stays`.

```sh
sed 's/^@in trunk$/@in tam_stays/' harvest.lore > harvest-stays.lore
loreproof submit thornwick harvest-stays.lore --as agent:wren
loreproof query thornwick 'attended(cass_merrin, ev_harvest_140)' --in tam_stays
```

```text
ACCEPTED "Cass at the harvest" as entry 4 (class A)
1 answer(s) in tam_stays:
...
```

`query`, `explain`, `why-not`, `prove`, `brief`, `unknowns`, `accounts` and `suppose` take `--in BRANCH`; without it, they read the trunk.

## 3. A player's decision: choices

The player chooses Bryn's way to the Combe, ridge or river, and the year of the walk, 121 to 123. A `choice` is chosen, not unknown: every rule must hold for every value. Save as `walk.lore`:

<!-- file walk.lore -->
```lore
@contribution
title: The walk to the Combe
author: agent:wren
base: 4
summary: The player chooses Bryn's way to the Combe and the year of the walk.

@in trunk
entity ev_ridge_walk : event.
entity ev_river_walk : event.
choice ?way : event in {ev_ridge_walk, ev_river_walk}.
choice ?t_walk : time in [121, 123].
happened(ev_ridge_walk, the_combe, ?t_walk).
happened(ev_river_walk, the_combe, ?t_walk).
attended(bryn_holloway, ?way).
```

```sh
loreproof submit thornwick walk.lore --as agent:wren
```

```text
ACCEPTED "The walk to the Combe" as entry 5 (class A)
```

Now a writer has Bryn die in 122. Some player's walk is in 123, so it is rejected, and the report says under which choices. Save as `bryn-dies.lore`:

<!-- file bryn-dies.lore -->
```lore
@contribution
title: Bryn's death
author: agent:moth
base: 5
summary: Bryn Holloway dies in 122.

@in trunk
died(bryn_holloway, 122).
```

```sh
loreproof check thornwick bryn-dies.lore --as agent:moth # exit 1
```

```text
REJECTED "Bryn's death" (verified against head 5)
violations:
  violation in trunk: dead_actor(bryn_holloway,?t_walk)
    message (entry 1 line 38): "bryn_holloway is recorded doing something in year ?t_walk, after they died."
    kind: contradiction   assurance: proved under ?t_walk=123, ?way=ev_ridge_walk   witness_dependent: no
    under 2 of 6 reachable choice combinations: ?t_walk=123, ?way=ev_ridge_walk; ?t_walk=123, ?way=ev_river_walk   choice_dependent: yes
...
```

With `unknown` in place of `choice`, the same facts would be accepted: an unknown needs one value that works, a choice needs all of them.

## 4. Combinations that cannot occur: `unreachable`

After 121 the river path is flooded, so a river walk can only be in 121. An `unreachable` statement removes combinations from checking, which relaxes every rule, so it is the owner's (class C). Save as `flood.lore`:

<!-- file flood.lore -->
```lore
@contribution
title: The river path floods after 121
author: owner
base: 5
summary: After 121 the river path is under water, so a river walk can only be in 121.

@in trunk
unreachable river_flooded(T) :- attended(bryn_holloway, ev_river_walk), happened(ev_river_walk, the_combe, T), T > 121.
```

```sh
loreproof submit thornwick flood.lore --as owner
loreproof check thornwick bryn-dies.lore --as agent:moth # exit 1
```

```text
ACCEPTED "The river path floods after 121" as entry 6 (class C)
choice combinations in trunk: 4 of 6 reachable (the unreachable statements rule out the rest; every constraint and expectation holds under each reachable one)
...
    under 1 of 4 reachable choice combinations: ?t_walk=123, ?way=ev_ridge_walk   choice_dependent: yes
```

## 5. A history after both endings: a merged continuity

Some stories hold that exclusive courses of events both happened, and one history continues after them: a sequel written to follow either ending, a world that lived a year twice. A merged continuity inherits a common base and nothing from the branches except the facts it carries, one by one. Creating one is the owner's (class C). Save as `after.lore`:

<!-- file after.lore -->
```lore
@contribution
title: After both endings
author: owner
base: 6
summary: The harvest of 140 follows both endings; it carries Tam's oath from one and his journey from the other.

@continuity after_both from trunk merges tam_stays, tam_leaves
@in after_both
attended(tam_rook, ev_harvest_140).
@carry tam_stays
happened(ev_tam_oath, thornwick, 125).
sworn(tam_rook, 125).
@carry tam_leaves
happened(ev_lowland_market, the_lowlands, 124).
attended(tam_rook, ev_lowland_market).
```

```sh
loreproof submit thornwick after.lore --as owner
loreproof strands thornwick after_both 'sworn(tam_rook, T)'
```

```text
ACCEPTED "After both endings" as entry 7 (class C)
...
sworn(tam_rook, T) in after_both (from trunk) and in each continuity it merges; each column shows only what holds there in every completion of the unknowns:
           after_both  tam_stays  tam_leaves
  T = 125  checked     checked    -
```

A merged continuity cannot hold a fact and its denial. Carrying Cass's presence at Tam's oath in 125 from one ending and her death in 124 from the other is rejected. Save as `both.lore`:

<!-- file both.lore -->
```lore
@contribution
title: Cass in both
author: owner
base: 7
summary: Carry Cass at the oath and Cass's death.

@in after_both
@carry tam_stays
attended(cass_merrin, ev_tam_oath).
@carry tam_leaves
died(cass_merrin, 124).
```

```sh
loreproof check thornwick both.lore --as owner # exit 1
```

```text
REJECTED "Cass in both" (verified against head 7)
...
  violation in after_both: dead_actor(cass_merrin,125)
...
```

What the endings disagree on stays in the endings.

## Limits

- **Choices are enumerated.** Domains multiply: two ways and three years are six combinations, each checked. Keep domains small. Above 4,096 combinations reports about choices are approximate and say so; above 1,000,000 the check is refused.
- **One witness serves every choice**, so if what is unknown depends on what is chosen, use continuities instead.
- **Every command re-evaluates every continuity**, so many branches make every check slower.
- Retiring a branch (`@retire BRANCH`, owner) stops checking it and accepts nothing more into it; its entries stay in the log.

## When it goes wrong

- **`violation in BRANCH`** for a fact you put in the trunk: it contradicts something in that branch. Write it into the branch where it belongs.
- **`under N of M reachable choice combinations`**: your facts work for some of the player's choices and not others. Change them so every choice works, or ask the owner for an `unreachable` statement if those combinations really cannot occur.
- **A carry is rejected, naming a declaration to add**: a carried fact's entities and unknowns must be declared in the merged continuity exactly as in the branch. Declaring them in the trunk, as here, avoids that.
- **`no choice combination is reachable (0 of 6)`**: the `unreachable` statement rules out every combination; its body is wrong (a body that does not mention the choices at all rules out everything).
