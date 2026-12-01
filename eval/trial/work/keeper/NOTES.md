# keeper: rule contribution, pending p2 (class C, owner)

Contribution: rules.lore. Full dry-run output: dry-run-final.txt (text) and dry-run-final.json. Submit output: submit.txt.

## Dry run: entries it would quarantine, and why
- would quarantine entry 25 (trunk): record_without_source(stair_scroll,hale_sluys,s_stair,150): hale_sluys made stair_scroll, a record of the secret s_stair, in year 150 without having learned s_stair by then from another source (witnessing it, being told it, or reading another record of it). Record how hale_sluys learned it first, or remove the record.
- would quarantine entry 24 (trunk): died_twice(corin_vell,?d_corin_rumoured,340): corin_vell is recorded as dying in two years, ?d_corin_rumoured and 340. A person dies once: use the existing death year; a rumoured death belongs in a claim set.
- would quarantine entry 23 (trunk): cast_by_two(bell_ommer,oswin_astel,rook_sluys): The bell bell_ommer is recorded as cast by both oswin_astel and rook_sluys. A bell has one caster.
- would quarantine entry 21 (trunk): oathbreaker_by_reading(aurel_astel,rook_sluys,chord_book,s_deep_chord,409): rook_sluys read chord_book, a record of the bell secret s_deep_chord, in year 409 while aurel_astel, sworn to the Carillon, held it, and rook_sluys was neither sworn nor the sitting Sluicewarden. The oath covers writings.
- would quarantine entry 20 (trunk): unlawful_ringing(rook_sluys,bell_hollin,ev_vigil): rook_sluys rang the bound bell bell_hollin at ev_vigil without being attuned or bell-born.
- would quarantine entry 19 (trunk): master_unattuned(rook_sluys,rook_sluys,410): rook_sluys attuned rook_sluys in year 410 without having been attuned in an earlier year or being bell-born. Record who attuned rook_sluys, and when, before year 410.
- would quarantine entry 16 (trunk): parent_dead_at_birth(odo_fenn,wren_vane): odo_fenn is recorded as a parent of wren_vane, but died more than a year before wren_vane was born. Correct the parent or the dates.
- would quarantine entry 15 (trunk): made_by_two(sluice_key,pim_sluys,ysolde_vane): sluice_key is recorded as made by both pim_sluys and ysolde_vane. An object has one maker: a new object needs a new name.
- would quarantine entry 14 (trunk): same_deed(ev_burning,ev_burning_of_the_spire): ev_burning and ev_burning_of_the_spire both happened at the same place in the same year and both needed the same secret: they are one deed under two names. Write about the existing event instead of naming a new one.
- would quarantine entry 13 (trunk): exile_breach(?burner,ev_burning,300,301): ?burner, exiled for life in 300, is recorded at ev_burning inside Ondermere in 301 (attending, ringing, or as its culprit). An exile does not return.
- would quarantine entry 12 (trunk): dead_actor(anselm_crane,350): anselm_crane is recorded doing something in year 350, after they died.
- would quarantine entry 11 (trunk): dead_actor(ysolde_vane,400): ysolde_vane is recorded doing something in year 400, after they died.
- would quarantine entry 10 (trunk): dead_officeholder(harbor_reeve,sabeth_morrow,310,335): sabeth_morrow died in 335 while holding harbor_reeve (taken in 310), and no departure is recorded by that year: record when they left it.
- would quarantine entry 9 (trunk): record_without_source(pim_tally,pim_sluys,s_deep_chord,405): pim_sluys made pim_tally, a record of the secret s_deep_chord, in year 405 without having learned s_deep_chord by then from another source (witnessing it, being told it, or reading another record of it). Record how pim_sluys learned it first, or remove the record.
- would quarantine entry 4 (trunk): unbound_unlisted(bell_cardo): bell_cardo is recorded as unbound, but the setting names Brisk as the only unbound bell: the bell law applies to bell_cardo. Record that the ringer was attuned instead.

## Entries it would make stale (not quarantined: they own no fact a violation can rest on)
- would make stale entry 8 (trunk): expectation 8.1 (active(corin_vell,301).) whether it holds depends on ?burner, which entry 8 does not declare; canon leaves that open
- would make stale entry 8 (trunk): expectation 8.2 (holder(clapper_of_ommer,corin_vell,303).) whether it holds depends on ?burner, ?t_return, which entry 8 does not declare; canon leaves that open
- would make stale entry 18 (trunk): claim set orm_register no longer has its declared standing accurate
- would make stale entry 22 (trunk): expectation 22.1 (not culprit(ev_burning,sabeth_morrow).) whether it holds depends on ?burner, which entry 22 does not declare; canon leaves that open
- would make stale entry 22 (trunk): expectation 22.2 (not culprit(ev_burning,ilse_crane).) whether it holds depends on ?burner, which entry 22 does not declare; canon leaves that open
- would make stale entry 22 (trunk): expectation 22.3 (culprit(ev_burning,corin_vell).) whether it holds depends on ?burner, which entry 22 does not declare; canon leaves that open

## Against the steward's list (4, 8-16, 18-25)
- Quarantined: 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25 (match).
- 8 and 22: stale, not quarantined. They hold only expectations, and quarantine removes facts, so no rule can quarantine them. The current gate already rejects their expectations (they hang on ?burner); the revision marks them stale.
- 18: stale, not quarantined. Its only fact is wrote(pim_sluys, orm_register, 408), which breaks no rule. Once 13 and 14 leave the view, its claim set can no longer be `accurate`, so it goes stale.
- 13: the quarantine reason shown is exile_breach(?burner, ev_burning, 300, 301), which depends on the witness. Sabeth's office (exiled_officeholder) also fires. Afterwards all three ?burner candidates are still feasible (narrowing: []).
- Sound entries 1, 2, 3, 5, 6, 7 and 17 stay active in both continuities.

## Iterations (real world: 5 check calls; scratch copy: 25)
- check-01: the first draft quarantined 21, 19 and 18 for dead_officeholder(sabeth, 408/410), the damage entry 10 does. The quarantine loop blames the most recent entry that owns any source fact, and here that was whichever entry supplied the evaluated year (moment). Entry 17, which is sound and restates attended(pim_sluys, ev_vigil) at 412, could have been blamed the same way. 25 was missed because Hale read his own scroll, so "knew" held.
- Fixes: dead_officeholder, exile and retake rules rewritten so they do not depend on moments; term_overstayed limited to the living; record_without_source excludes the record itself as a source; may_ring requires a qualified master (so 20 fails on its own ringing).
- check-02 and the final run: every quarantine rests on that entry's own facts.

## Owner, please note before approving
The stored state.json predates the current gate: `replay --write` already marks 8 and 22 stale. On a scratch copy, approving p2 without a refresh produced a log whose replay fails ("entry 26: the recomputed verdict differs in: stale"). On a copy refreshed with replay --write first, approval reproduced on replay ("verdict reproduced"). So run `loreproof replay world --write` before approving p2.

## Coverage (before: coverage-before.txt; after, from the approved scratch copy: coverage-after.txt)
- Predicates no constraint reaches: 6 -> 3 (cast, office_seat, sank are now reached; bell, claimset, faction_seat are not).
- Free exemptions: 3 -> 1 (records and unbound now checked; bell_born is still a free exemption but is guarded).
- Unrelated time/entity column pairs: 10 -> 5.
- Predicates with no uniqueness rule on any column: 35 -> 23 (born, died, made, cast, founded, sank, secret_of, left per term, took per term, parent count, requires_secret per deed, joined per faction are now covered).

## Probes on the approved copy (probes/)
Rejected: second death (also in unburnt), second maker, dead caster, dead joiner (also two_factions), Ilse exiled (class B + exile_breach), 23-year second term, mutual attunement, unbound Saro, dead giver.
Accepted: an honest record by someone who was told, Sabeth's lawful second term 310-320, parent(tamas_reed, wren_vane), Aurel's book passed to Sluicewarden Wren.
Parked class B: a synonym fire with a culprit but no requires_secret (culprit is guarded).
