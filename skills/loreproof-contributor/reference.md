# Loreproof language: a contributor's reference

Condensed from the full guide (`docs/authoring.md` in the Loreproof repository). Everything here is what a contributor needs; the rest of that guide is about rules, branches and administration.

## The four assurance words

| Word | Means |
|---|---|
| `proved` | Holds for every value of the unknowns and choices: the kernel accepted a certificate. No added fact can break it, unless it matches something a closure made certain is absent; a later `same`, retraction, exclusion or quarantine can. |
| `checked` | Holds in canon now. A later addition may change it. |
| `attested` | A reviewer judged it. Not a formal result. |
| `unreviewed` | Nobody and nothing has examined it. |

## Statements

Every statement ends with `.`. Names are lowercase; variables start with a capital letter; `_` is "anything"; `%` starts a comment.

```
sort person.                          % a kind of thing
pred died(person, time).              % column types: a sort, int, or time
entity alda : person.                 % a new thing
died(alda, 340).                      % a fact
unknown ?t : time in [300, 320].      % a year that exists but is not known
unknown ?who : person in {a, b}.      % one of several candidates
choice ?c : time in [1, 3].           % decided by the reader: every value must work
before(?t, 395, 2).                   % ?t is at least 2 years before 395
happened(ev_flood, saltgate, ?t + 40).    % a year relative to an unknown
same grey_cantor = alda.              % two names, one being (needs a steward)
```

As a contributor you write entities, facts, unknowns and `before` facts. Sorts, predicates, rules and constraints belong to whoever owns the rules; adding them needs a steward or the owner.

A fact not stated is unknown, not false. "X never happened" cannot be a plain fact: rely on it with an expectation `not atom.`, or record it as someone's belief in a claim set.

Rules derive facts only at years some fact mentions. A state such as "in office" is evaluated at those years only; to speak about another year, record something happening in it.

## Directives

| Directive | Body |
|---|---|
| `@contribution` | `title:`, `author:` (your identity), `base:` (the head you read), `summary:`, optionally `date:` (`YYYY-MM-DD`). First. |
| `@in C` | Statements added to continuity `C` (`trunk` is the main line). |
| `@expect C` | `atom.` or `not atom.` lines your story relies on. |
| `@claims S in C standing X` | A claim set: what someone in the world believes or wrote. `X` is `accurate`, `mistaken` or `unsettled`. |
| `@artifact PATH stance narration` | Your story, read from `artifacts/PATH` next to the contribution file. `PATH` is relative, and each part of it is ASCII letters, digits, `-`, `_` and `.` (a dot not first or last, a hyphen not first). `stance in-world S` for a document whose content is claim set `S`. |
| `@supersedes N` | Replace entry `N` entirely (all its statements are retracted). |
| `@proposed C` | Statements offered, not canon; someone else adopts them. |
| `@by NAME on DATE` | Inside `@in`, `@proposed` or `@claims`: who decided what follows. You may name only yourself. |
| `@witness C` | Optional sample values `?u = v.` for unknowns you declare. Never shown to anyone. |

## Unknowns, choices and branches

- An **unknown** has one true value canon does not record. Your facts must be consistent with at least one value. Facts that use an unknown declared by someone else are allowed, and may narrow it.
- A **marking** says why an unknown is open: `undecided` (a steward may approve settling it), `sealed` (a mystery: only the owner settles it), `unknowable` (never settled, by anyone). Settling includes stating a fact that answers it, relying on its value in an expectation, or ruling out candidates.
- A **choice** is decided by the reader or player. Every constraint and expectation must hold for every reachable combination of choice values. Reads say `hangs on ?c, a choice`.
- A **continuity** is a branch: an alternative ending, a "what if". Facts in `trunk` hold in every branch, so a fact that only one ending needs goes in `@in BRANCH`. `loreproof diff WORLD BRANCH` shows what a branch changes.

## Claim sets

A claim set holds a belief, rumour, legend or in-world document. Its content never enters canon; the gate computes the status of each line:

- `entailed`: canon states it, whatever the unknowns.
- `refuted`: adding it would contradict canon.
- `open`: canon does not settle it (for example a rumour naming one candidate of a sealed mystery).
- `alleged`: it names something declared only inside the claim set.

The standing is checked: `accurate` needs every line entailed, `mistaken` at least one refuted, `unsettled` nothing. Lines may also be `not atom.`, `atom or atom.`, `atom if atom, not atom.`, and `same a = b.`. The claim set needs no `entity` line. Who holds it is an ordinary fact in `@in`; `claim_from(S, T).` and `claim_until(S, T).` say when it was held.

<!-- file work/rumour.lore -->
```lore
@contribution
title: What the fair says
author: agent:wren
base: 2
summary: Talk at the Honey Fair that Bryn left the Combe gate open before the Swarming.

@claims fair_talk in trunk standing unsettled
culprit(ev_swarming, bryn_holloway).

@in trunk
holds_belief(tam_rook, fair_talk, 120).
```

```sh
loreproof check thornwick work/rumour.lore --as agent:wren
```

```text
ACCEPTED "What the fair says" as entry 3 (class A)
dry run: nothing stored
claim set fair_talk in trunk (declared unsettled in trunk):
  culprit(ev_swarming,bryn_holloway)  open    [holds under some values canon leaves open and not others; hangs on ?gate_left_open]
```

The rumour names one candidate of a sealed mystery, so it is `open`, and it is accepted at class A: a belief does not settle anything. The same line as a fact in `@in trunk` would answer the mystery and need the owner.

## Classes: who must approve

The gate computes the class from the content.

- **A, accepted at once**: entities, facts of existing predicates, `before` facts, unmarked unknowns, choices (up to 4,096 combinations), claim sets, proposals, expectations, artifacts, superseding your own entry when nothing depends on it.
- **B, a steward who is not you**: new sorts and predicates; facts of `guarded` predicates or of a *free exemption* (a predicate that can only switch rules off; `vocab` marks it); closures; `same`; marking an unknown; facts mentioning a sealed or unknowable unknown; narrowing a sealed one; settling an undecided one; new branches; retracting or superseding others' statements.
- **C, the owner**: new rules for existing predicates; removing rules, constraints or markings, also by a revision that quarantines the entry holding them; answering a sealed mystery; making a reachable choice combination unreachable; telling rules; retiring a branch.

## Reading a diagnostic

For each violation: the constraint and its message (quoted, with the entry that wrote it), `kind` (`contradiction` or `missing`), the assurance word, `witness_dependent` (the conflict hangs on an unknown's value), the justification tree, `your facts` and `canon facts` with their entries and lines, `open absences` (what a `missing` violation needs), and sometimes `bound:` (what your number would need to be). With choices, `under N of M reachable choice combinations` lists where it arises. An expectation failure is reported with hints from `why-not`. Past 100 violations in a continuity, the rest are counted by constraint (`undiagnosed` with `--json`).

Exit status of `check` and `submit`: 0 accepted, 1 rejected, 3 held for review, 2 usage error or malformed file, 4 no world at that path, 5 the world stayed locked (try again).
