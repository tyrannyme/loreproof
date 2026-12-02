# Authoring notes: Ondermere genesis

## Awkward or error-prone

- **There is no "every year".** Because the language cannot invent values, "in office at T" needs a source for T. The genesis uses `moment(T) :- active(_, T)`, so states are evaluated only in years when someone acts. A dead officeholder is caught only if a later year has activity.
- **Stratification blocks the obvious design.** `active(P,T) :- in_office(_,P,T)` would have let `dead_actor` cover the dead in office, but it closes a cycle through negation (`moment`, `in_office`, `not left_by`). It needs separate `dead_officeholder` and `dead_keeper` constraints instead.
- **Interval conventions are hidden and differ.** For an office, the successor alone holds it in the handover year. For custody, both people hold the object that year, otherwise `keyless` and `custody_gap` conflict. Only comments say so.
- **No second terms.** `took` and `left` are keyed by (office, person), so nobody can hold an office twice or rejoin a faction unless each tenure becomes an entity.
- **Budget.** With no disjunction, eleven `active` rules exist only to list ways of acting. `%!` messages name head variables only.

## First attempts that were wrong

- The first check failed: `name: undeclared predicate active`. Derived predicates need `pred`. Section 2.6 implies this, but the statement table never says it.
- A probe returned `unexplained_teller`: it wrongly assumed Hester knew the stair.
- The first exile rule, `X <= T`, would have made Dace's own trial a breach. This was caught in design.
- The first LORE.md said "every Sluicewarden but one is a Vane" and "the first Archcantor". Neither follows, because `of_house` and the Archcantor roll are open. It also used "son", "her" and "father", though canon has no sex, so `?wren_father` became `?wren_parent`. The no-colour rule makes the prose dry, and what a bell *does* cannot be said.

## Not expressible, and workarounds

- "Old Ommer has not rung since the Flood" became `closed rang(_, bell_ommer, _)`.
- "One place at a time" means nothing with whole years; "exactly one culprit" and "at most two parents" were dropped for the budget.
- **A branch cannot say an event never happened.** The branch excludes its `happened` fact, so the event's other facts no longer join to anything. The branch still inherits Vey's testimony about it. Unknowns cannot be excluded, so the branch still needs a value for the unused sealed `?burner`.

## Ambiguities and suspected design mistakes

1. **"Missing" swallows contradictions.** Closures cover only base predicates, so every negated derived atom counts as an open absence. Adding `told(anselm, sabeth, s_stair, 297)` reports `in_office(sluicewarden,sabeth_morrow,297)` as open, though the Sluicewarden roll is closed. Most real violations here classify as `missing`, and no claim-set fact can be `refuted` through a rule with negation. The genesis uses the chronicle's error instead, to avoid negation.
2. **Entailment under the stored witness leaks witness values.** With `?burner = sabeth_morrow`, the rumour would be "entailed (checked)", contrary to section 13.1. The genesis uses another witness: a dodge, not a fix.
3. **Alleged entities cannot be refuted.** Adding `bell(bell_ninth)` is a `name` error, not a violation, so a legend about an alleged thing can never be `mistaken`, even against `closed bell(_)`.
4. **Branch witness.** `@witness C` covers "unknowns this contribution declares in C". The genesis gives only the branch's own unknown and merges it with the trunk witness.
5. **Inherited claim sets.** Section 4.2 adds `entity S` only for claim sets "in C", but the branch inherits `wrote(vey_hythe, testimony_of_vey, 303)`. Ancestors' claim sets have to be included; otherwise the result is a `name` error.
6. When the genesis was written, the reference implementation lacked `check --json`, so `open_absences` were compared only through `lpk`.
