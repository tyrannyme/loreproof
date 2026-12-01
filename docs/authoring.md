# Writing for a Loreproof world

This guide is for an agent who adds to a fictional world kept by `loreproof`: canon is a set of logical statements, and a gate checks every contribution with a small trusted kernel. Every example runs against the Ondermere world in a directory called `ondermere`.

## The four assurance words

Every statement the tools make about a claim carries exactly one of these words.

| Word | Means |
|---|---|
| `proved` | Holds for every value of the unknowns, and no later addition can break it: the kernel accepted a certificate. |
| `checked` | Holds in canon now. A later addition may change it. |
| `attested` | A reviewer judged it. It is not a formal result. |
| `unreviewed` | Nobody and nothing has examined it. |

"Consistent" always means `checked`: at least one choice of the unknowns' values breaks no world constraint.

## The language

A world is a flat set of statements, each ending with `.`. Names are lowercase, variables start with a capital letter, `_` is "anything", `%` starts a comment.

```
sort person.                          % a kind of thing
pred died(person, time).              % column types: a sort, int, or time
entity alda : person.
died(alda, 340).                      % a fact
knew(P, S, T) :- learned(P, S, L), moment(T), L <= T.     % a rule
constraint dead_actor(P, T) :- active(P, T), died(P, D), T > D.   % must never match
closed rang(_, bell_ommer, _).        % complete: absence is knowledge
unknown ?t : time in [300, 320].      % exists, not known
unknown ?who : person in {a, b}.      % one of several candidates
```

Rules and constraints apply to every continuity. A fact that is not stated is unknown, not false. Ondermere counts years from 0; its present is 412. Who burned the Spire is a `sealed` unknown, a deliberate mystery.

### Order: `before(A, B, N)`

`before(A, B, N)` says that A is at least N years before B: `A + N <= B`. Either side may be a year or an unknown: `before(?t, 395, 2)` puts `?t` at 393 or earlier; `before(390, ?t, 0)` at 390 or later.

### Moments: why a state at an in-between year is not found

Rules cannot invent values, so a persisting state such as `in_office(O, P, T)` is evaluated only at years some fact mentions. In Ondermere these are the *moments*, `moment(T) :- active(_, T)`: years in which someone did something. No fact dates anything to 305 for certain, so no office is held "in 305", though nobody left one:

```sh
loreproof query ondermere 'in_office(O, P, 305)'
```

The answer names the nearest evaluated years (303 and 309). To speak about 305, record something that happens in 305.

## Look before you write

```sh
loreproof vocab ondermere
loreproof vocab ondermere attuned_by
loreproof unknowns ondermere
loreproof brief ondermere wren_vane --at 412
loreproof query ondermere 'knew(P, s_stair, 301)'
loreproof query ondermere 'died(ysolde_vane, D)'
loreproof explain ondermere 'knew(wren_vane, s_deep_chord, 412)'
loreproof why-not ondermere 'knew(sabeth_morrow, s_deep_chord, 301)'
loreproof prove ondermere 'ancestor(ysolde_vane, wren_vane)'
loreproof diff ondermere unburnt
```

- `vocab` lists sorts and predicates with column types, markings and their author's comment; `vocab NAME` adds the rules and constraints that mention NAME, with messages. Never guess a predicate's name or column order.
- `unknowns` lists each unknown's range or candidates, sealing, feasible candidates, and the facts that mention it.
- `brief ENTITY`: everything recorded and derived about an entity (`--at T`, `--in C`, `--claims`).
- `query 'BODY'` answers a rule body (`--prove` for certificates); `explain` shows why an atom holds (`--limit 0` for all of it), `why-not` the first failing condition of each rule, `prove` a certificate.
- `diff C` shows what branch `C` excludes from its parent and what it adds.

The gate keeps one sample value per unknown (the *witness*) as evidence that canon is consistent; it is never shown, and no answer depends on it. Reads show what holds for every value of the unknowns; what holds for some values only is left out, counted, with the unknowns it hangs on. `died(ysolde_vane, D)` has no answer: 13 are left out, hanging on `?d_ysolde`, and the fact is shown as written, `died(ysolde_vane,?d_ysolde)`. If your story needs a definite year, add a fact or a `before` fact.

## A contribution

A contribution is one text file. Lines starting with `@` are directives, and everything else is in the language above.

<!-- example vigil.lore: check 0 -->
```lore
@contribution
title: Mira at the Vigil
author: agent:mira
base: 1
summary: A scribe from the Reedmarch attends the Vigil of 412.

@in trunk
entity mira_quell : person.
born(mira_quell, 380).
attended(mira_quell, ev_vigil).

@expect trunk
attended(mira_quell, ev_vigil).
knew(wren_vane, s_deep_chord, 412).
```

| Directive | Body |
|---|---|
| `@contribution` | `title:`, `author:` (your `--as` identity), `base:` (the head you read), `summary:`. First. |
| `@in C` | Statements added to continuity `C`; sorts, predicates, rules and constraints only in `trunk`. |
| `@exclude` | After `@in C` for a branch: inherited facts it leaves out. |
| `@continuity C from P` | A new branch inheriting `P`. |
| `@retract C` / `@supersedes N` | Remove statements of `C` (matched exactly), or all of entry `N`. |
| `@expect C` | `atom.` or `not atom.` lines your story relies on. |
| `@claims S in C standing X` | What someone in the world believes or wrote. |
| `@witness C` | Optional `?u = v.` values for unknowns you declare. |
| `@proof C` | Proof certificates. |
| `@artifact PATH stance narration` | Your story, in `artifacts/PATH`; `stance in-world S` for a document whose content is claim set `S`. |

Put into `@in` and `@expect` everything your story asserts as fact. Expectations tell the world what your story depends on: if a later contribution breaks one, your entry becomes `stale`. A fact that is already in canon is accepted with a notice; restating it adds nothing.

An event you can only date roughly:

<!-- example fair.lore: check 0 -->
```lore
@contribution
title: The Tide Fair
author: agent:mira
base: 1
summary: Oriel Morrow at a fair in Saltgate in the early 390s.

@in trunk
entity ev_tide_fair : event.
unknown ?t_fair : time in [380, 400].
happened(ev_tide_fair, saltgate, ?t_fair).
attended(oriel_morrow, ev_tide_fair).
before(?t_fair, 395, 2).
before(390, ?t_fair, 0).
```

## Dry run, then submit

```sh
loreproof check ondermere vigil.lore
```

`check` stores nothing; `submit WORLD FILE --as agent:NAME` stores the result; `--json` gives JSON. Exit status: 0 accepted, 1 rejected, 3 pending, 2 usage error or unparsable file. Submissions take turns, so yours is checked against the world when it is applied, not against your `base`.

## Reading a rejection

Every world violation and failed expectation is reported, in every branch, with its constraint and message, kind, assurance word, justification, your facts and canon's (with entry and line), open absences, and any bound your number would need. A justification that would reveal the witness is withheld, naming the unknowns it hangs on.

<!-- example masque.lore: check 1 -->
```lore
@contribution
title: Anselm at the Masque
author: agent:mira
base: 1
summary: Anselm Crane attends the Masque of 371.

@in trunk
attended(anselm_crane, ev_masque).
```

This reports `dead_actor(anselm_crane,371)`, kind `contradiction`, `proved`: Anselm died in 301. Fix your own facts, not canon's.

<!-- example reeve.lore: check 1 -->
```lore
@contribution
title: Ilse as Harbor Reeve
author: agent:mira
base: 1
summary: Ilse Crane serves as Harbor Reeve.

@in trunk
took(harbor_reeve, ilse_crane, 310).
left(harbor_reeve, ilse_crane, 318).
```

This reports `unsworn_officer`, kind `missing`, with the open absence `member_at(ilse_crane,salt_compact,310)`. Nothing contradicts you; something required is not recorded. The next example adds it.

<!-- example reeve-fixed.lore: check 0 -->
```lore
@contribution
title: Ilse as Harbor Reeve
author: agent:mira
base: 1
summary: Ilse Crane joins the Salt Compact and serves as Harbor Reeve.

@in trunk
joined(ilse_crane, salt_compact, 305).
took(harbor_reeve, ilse_crane, 310).
left(harbor_reeve, ilse_crane, 318).
```

What to do with each kind of report:

- **contradiction**: your facts conflict with canon. Change yours, or ask for a revision.
- **missing**: record the absent fact, or a fact that derives it.
- **witness_dependent**, `hangs on ?u`: the conflict exists for some values of `?u`; `checked: unresolved` means the bounded search found none without it, which proves nothing. Pin the unknown with facts or `before`.
- **bound**: `the value 115 ... would need to be <= 110` says what to change.
- **expectation failure**: the hints come from `why-not` and name the nearest moments.
- **depends on ?u, which this contribution does not declare**: see below.
- **negative cycle**: your `before` facts and ranges cannot all hold, a `proved` contradiction.
- **proof failure**, **kernel errors** (`name`, `type`, `parse`), **too expensive to check**: each names the step, line, or rule.

## Expectations and proofs

An expectation must not rely on values canon leaves open in other contributions' unknowns, such as who burned the Spire, so this is rejected whatever the witness holds:

<!-- example burner.lore: check 1 -->
```lore
@contribution
title: The burner named
author: agent:mira
base: 1
summary: A ledger that says Corin set the fire.

@expect trunk
culprit(ev_burning, corin_vell).
```

It may rely on unknowns you declare; the gate then picks values that satisfy it. The gate rejects only when it finds values, consistent with canon, under which the expectation's truth differs; one that survives is `checked`, naming the unknowns tried.

An expectation is `proved` when a certificate establishes it. You may write one yourself:

<!-- example gil.lore: check 0 -->
```lore
@contribution
title: Gil receives the Reed Crown
author: agent:mira
base: 1
summary: The story of the Crown's passing in 300.

@expect trunk
active(gil_reed, 300).

@proof trunk
proof gil_active: active(gil_reed, 300).
  1: fact passed(reed_crown, morwen_reed, gil_reed, 300).
  2: derive active(gil_reed, 300) with P = gil_reed, T = 300 from 1.
qed.
```

The gate also searches for certificates; it always finds one when the reasoning needs only ranges, `before` facts and closed absences. A proof cannot use the absence of a derived fact or of anything no closure covers, which is why `in_office(...)` stays `checked`: silence about leaving is not knowledge. A `checked` expectation can be broken by a later contribution, which is still accepted; yours becomes `stale`.

## Saying that something did not happen

Canon is open: "Oriel never attended the Burning" or "nobody else was there" cannot be a plain fact, because no fact says what is absent. Your options:

- **Rely on it**: an expectation `not attended(oriel_morrow, ev_burning).` (below). Nobody is stopped from adding the fact, but your entry becomes `stale` if someone does.
- **Close the list**: `closed attended(_, ev_masque).` declares the listed facts complete; class B, a steward.
- **Make it a belief**: a claim set records that a character says so.
- **Ask for a rule**: a constraint, class C, the owner.

<!-- example never.lore: check 0 -->
```lore
@contribution
title: Oriel stayed home
author: agent:mira
base: 1
summary: A letter that relies on Oriel's absence from the Burning.

@expect trunk
not attended(oriel_morrow, ev_burning).
```

## Claim sets: beliefs, rumours, documents

A claim set records what someone in the world believes or says. Its content never becomes canon; its holder and source are ordinary facts.

<!-- example rumour.lore: check 0 -->
```lore
@contribution
title: A tavern rumour
author: agent:mira
base: 1
summary: Talk in the Drowned Quarter that Anselm saw the Masque.

@claims masque_rumour in trunk standing mistaken
attended(anselm_crane, ev_masque).

@in trunk
holds_belief(ezra_holm, masque_rumour, 405).
```

Each fact is `entailed` (canon states it, whatever the unknowns), `refuted` (adding it contradicts canon), `alleged` (it names something declared only inside the claim set), or `open`, like a rumour naming one candidate of a sealed mystery: every candidate gets the same words. The standing is enforced only in the continuity named in `@claims S in C`: `accurate` needs every fact entailed, `mistaken` one refuted, `unsettled` nothing. Branches inherit claim sets and compute their own statuses without rejecting anything. Here the rumour is refuted with a proof, so `mistaken` is accepted.

## Authority

The gate computes the class from the content; wording and statement order do not change it.

- **Class A, accepted automatically:** entities, facts of existing predicates, `before` facts, unsealed unknowns, claim sets, expectations, proofs, artifacts.
- **Class B, needs a steward who is not you** (`steward:mira` is still `agent:mira`): new sorts and predicates, with their rules and *anchored* constraints; closures; facts of `guarded` predicates or matching a closure; facts of a *free exemption*, a predicate constraints read only negatively, so a fact of it can only switch them off (Ondermere's `unbound`, `bell_born`, `records`; `vocab` marks them); anything touching a sealed unknown; new branches and exclusions; retracting or superseding facts, entities or unknowns (your own entry, when nothing depends on it, is class A).
- **Class C, needs the owner:** rules for existing predicates and constraints that are not anchored; retracting rules, constraints, closures, sorts or predicates; resolving a sealed unknown, even by a fact that may match one mentioning it, such as `culprit(ev_burning, corin_vell)` beside `culprit(ev_burning, ?burner)`.

<!-- example guild.lore: check 3 -->
```lore
@contribution
title: The tide-readers
author: agent:mira
base: 1
summary: A new kind of record keeper.

@in trunk
pred tide_reader(person).
tide_reader(oriel_morrow).
```

Classes B and C are parked as `pending` and take effect when approved, after being verified again. Reviewers see `review-packet`, which shows new predicates beside similar ones: a synonym of a constrained predicate is the easiest way around a rule. A steward's approval is `attested`; on class C the owner's is still needed.

## Revisions and repair

A revision retracts or supersedes, or, at class C with the owner's approval, adds a rule that earlier entries break. When approved, the most recent contributions it conflicts with are `quarantined` (their facts leave the view); entries whose expectations or standings break become `stale`. `status` lists both; `repair-plan WORLD N` splits each failure into that entry's facts and canon's. Fix it with a new contribution with `@supersedes N`.

## Where the rules are silent

```sh
loreproof coverage ondermere
```

The gate guarantees only that no stated constraint is violated; what no constraint reaches is accepted unquestioned. `coverage` lists, per predicate and column, the constraints that can fire on it, then predicates nothing reaches, free exemptions, time and entity columns no constraint relates, columns no uniqueness rule protects (a second death year, a second maker), and unconstrained unknowns. It is a list of questions for the owner, not a licence: a story that duplicates a person under a new name passes every check and is still wrong.
