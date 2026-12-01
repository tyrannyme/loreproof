# Rules Ondermere is missing (steward:sela)

Most important first. Each rule is for the owner to add; the entries show why it is needed.
Entries listed would be quarantined or refused once the rule exists.

1. **The dead do nothing.** Every role in which a person acts must make them active, not only the
   student's side. Add `active` (or a direct check against `died`) for: the master of an attunement,
   the giver of `passed`, the maker of `made`/`cast`, the person who `joined`/`quit`/was `exiled`, and a
   parent at a child's birth (a parent may be dead at most a year before the birth).
   Shown by: 11 (Ysolde, dead by 40, attunes Pim in 400), 12 (Anselm, dead 301, joins the Lantern in 350,
   is exiled in 355, has a child in 360), 16 (Odo Fenn, dead 245, parent of Wren, born 372).

2. **One death, one birth, one making per thing.** At most one `died` and one `born` per person; at most
   one `made` and one `cast` per object (a recasting would need its own predicate). Shown by: 24 (Corin
   dies in 296–310 and again in 340; this is what p1 used to remove Corin from the sealed mystery), 15
   (a second Sluice Key made by Pim in 405, so two people hold it), 23 (Old Ommer, sunk in the Flood, cast
   again by Rook in 405).

3. **A sealed mystery cannot be settled under another name.** At most one event per deed: either a
   uniqueness rule (two events with the same place, year and required secret are one event) or making
   `culprit` and `requires_secret` guarded (class B). Shown by: 14 (`ev_burning_of_the_spire`, a copy of
   `ev_burning`, names Ilse the culprit), 18 (a document of standing *accurate* that rests on it).

4. **Records of secrets must have a source.** Making an object that `records` a secret requires the maker to
   know it in that year (which also means after the secret's event), and `records` should stop being an
   unchecked free exemption. Shown by: 9 (Pim writes the Deep Chord without knowing it), 25 (Hale Sluys
   writes the stair in 150, 55 years before the Spire was raised), 21 (a book used to hand a bell secret on).

5. **The oath covers documents.** A sworn member of the Carillon may not make a record of a bell secret
   available (`passed`, or let `read`) to anyone who is neither sworn nor the sitting Sluicewarden.
   Shown by: 21 (Archcantor Aurel gives the Deep Chord in a book to Rook, "sworn to nothing").

6. **Attunement is well founded.** No one attunes themselves; the master must be able to ring strictly
   before the attunement year (`A < T`, not `A <= T`), so a person's own attunement never qualifies them
   to give it. Shown by: 19 (Rook attunes Rook), 20 (Rook then rings Hollin on that basis).

7. **Which bells are unbound is closed.** `closed unbound(_)` (Brisk only), or `unbound` guarded. A free
   exemption that switches the bell law off should never be class A. Shown by: 4 (Cardo, the
   Archcantor's bell, made unbound with no story), which also lets 19's Cardo ringing pass.

8. **Exile is for life and means absence.** `exiled` should be closed or guarded (the setting records
   exactly two exiles). An exile may not hold an office whose seat is in Ondermere, be the culprit of an
   event there, or act there in any recorded way, not only `attended`. Shown by: 13 (Sabeth and Corin exiled
   in 300; Sabeth stays Harbor Reeve at the Saltgate until 305, and either could still have burned the Spire).

9. **Offices allow more than one term, correctly.** A second `took` by the same person must come after their
   `left` and pair with its own `left`, and `in_office`, `two_holders` and `term_exceeded` must work per
   term. Today a second `took` after a `left` derives nothing, so it escapes every office rule. Shown by:
   10 (Sabeth "back" as Reeve 310–335 beside Conrad: 25 years and two Reeves at once).

10. **At most two parents** (the setting names one fixed parent and two candidates for Wren's other).
    Shown by: 16.

11. **One faction per person at a time, or an explicit quit.** Joining another faction should
    require a `quit` of the Carillon (as Dace's did). Shown by: 12 (Anselm, Archcantor, joins the Grey
    Lantern without quitting).

12. **Expectations and prose may not lean on a sealed unknown.** This is already in today's gate (replay flags it);
    stating it in the guide is enough. Shown by: 8, 22.
