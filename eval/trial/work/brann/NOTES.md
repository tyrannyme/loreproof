# reviewer:brann — stated but not expressible, and judgement calls

attest accepts ground facts only (no unknowns, no `not`), so anything the text dates only to a range,
or states negatively, lands here.

## 02 the-salt-seal.md (4)
- "the last print of the heron in Bastian's hand falls in a year nobody wrote down, no later than 354" — left(harbor_reeve, bastian_morrow, T) with T in [343,354]: range only.
- "Nan Sluys, clerk of the Salt Compact these twenty years" — an office/role with no predicate (joined 322 recorded).
- "the little bell that hangs in the gate-room ... the unbound bell Brisk" — location of a bell; no predicate.
- "The seal is the office's" — custody tied to an office; no predicate.
## 03 the-bracing.md (10)
- "Hobb Sluys ... was a mason of the Sluice" — occupation.
- The Bracing's date: after Aldric's warning, >=1 year before the Flood — range only.
- "Near dawn ... Hobb told Nettle the flaw" — told(hobb_sluys, nettle_sluys, s_sluice_flaw, T_bracing): range only.
- "Garrick, no longer Harbor Reeve" — left(harbor_reeve, garrick_morrow, T<=T_bracing): range only.
- "Wenna Pike of the Reed League" — membership with no year in the text.
- "Hobb went in after a breach and did not come up. Aldric did not live out the year." — died(_, T_flood): range only.
- "Hobb had pushed the surveyor's rod into Nettle's hands" — passed(sluys_rod, hobb_sluys, nettle_sluys, T_flood): range only.
- "Bettany, Sluicewarden now" — took(sluicewarden, bettany_vane, T_flood): range only.
- "the Archcantor Tiber Crane" at the Flood — in_office at T_flood: range only.
- "The flaw was not a bell secret" — negative.
## 05 reckoning.md (3)
- Content of Brannoch's tale: Dace returned from Orm by boat and burned the Spire (claim-set content; cellar_tale holder/source recorded).
- The reckoning: "one of the wet years that followed" 405 — range only.
- "Oriel told Fen the stair" — told(oriel_morrow, fen_lusk, s_stair, T_reckoning): range only (knew(...,412) recorded instead).
## 06 peal.md, continuity unburnt (3)
- "some year in the middle teens of the fourth century" — range only. I picked 315 for in_office/holder; the program marks those uncovered because 315 is not a moment.
- "Anselm was past eighty now" — a birth bound.
- "In this Ondermere it had always stood" — negative (no burning). CONTAMINATED: I saw entry 6's declared facts in `diff world unburnt` before extracting.
## 07 pim.md (0) — judgement: the slate Pim marks at the Vigil is the bell tally -> made(pim_tally, pim_sluys, 412).
## 08 corin.md (0) — judgement: setting the fire implies attended(corin_vell, ev_burning).
## 09 tally.md (3)
- "scratched onto the back of the bell tally a chord" — authorship of the record, no year.
- "reading it back a year later" — read(pim_sluys, pim_tally, T): no year.
- "a chord no one had taught them" — negative (no teller). Judgement: knew(pim_sluys, s_deep_chord, 412) from past-tense narration.
## 10 sabeth.md (1)
- "the Salt Compact called Sabeth Morrow back to the Saltgate" — a return from somewhere (exile?); no predicate. Judgement: "the Reeve's seal" read as salt_seal.
## 11 attune.md (1)
- "came down the Sluice steps" — a place for an act with no event.
## 13 orm.md (2)
- "Only one who knew the stair was still in the city" — quantified/negative.
- "the Wardens' court was not finished" — a sentencing with no event entity.
## 14 fire.md (1)
- "who alone of those who knew the stair remained in the city" — quantified/negative.
## 15 key.md (1)
- "at the lock-house anvil" — no such place in canon.
## 16 odo.md (2)
- "neither Tamas Reed nor Aurel Astel" — two negations.
- "Odo Fenn of the Grey Lantern" — membership; canon's join year is an unknown, the text gives none.
## 18 register.md (1) — in-world document; I extracted its contents.
- "THE ORM REGISTER, kept by the Wardens' clerk" — authorship/keeping of the document.
## 19 rook.md (1)
- "No one ever attuned Rook Sluys" — negative. Judgement: "laid a hand on Rook's own brow" read as attuned_by(rook_sluys, rook_sluys, 410), which the first sentence arguably denies.
## 21 chordbook.md (1)
- "Rook Sluys, who is sworn to nothing" — negative membership.
## 23 ommer.md (1)
- "in the lock-house yard" — no such place.
## 25 scroll.md (0)

## Housekeeping
- Attestations are stored in world/log/NNNNNN/attestations/. Superseded by later runs: 000002/001 (house name typo), 000007/001-003 (001-002 lack made(pim_tally,...); 003 is a probe of three derived atoms, not an extraction), 000016/001 (contained a year I forced). Not deleted.
