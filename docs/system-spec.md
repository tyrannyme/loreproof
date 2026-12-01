# Loreproof system specification

Version 1, first milestone. The kernel (`docs/kernel-spec.md`) decides two things: whether a flat world view has violations under a witness, and whether a proof certificate is valid. This document specifies everything around it: the canon store, contributions, continuities, subjective claim sets, incomplete knowledge, authority, revisions, and the command line that agents use. The program is `loreproof`, in the crate `gate/`.

Nothing in this layer may weaken what the kernel establishes. Every accept decision is backed by a kernel check that anyone can repeat with `loreproof replay`.

## 1. Assurance vocabulary

Every statement the system makes about a claim carries exactly one of these words, in every output format. They are never merged or paraphrased.

| Word | Meaning | Established by |
|---|---|---|
| `proved` | Holds for every admissible completion of the unknowns and survives any later addition of facts (subject to closures). | A certificate accepted by the kernel's proof checker. |
| `checked` | Holds in canon at a stated revision under the stored witness. A later addition may change it. | Kernel evaluation. |
| `attested` | A reviewing agent judged it. Not a formal result. | A recorded review. |
| `unreviewed` | Nobody and nothing has examined it. | Default. |

"Consistent" always means `checked`: at least one completion of the unknowns exists in which no world constraint is violated.

## 2. Canon store

A world is a directory:

```
<world>/
  log/000001/contribution.lore     accepted contributions, in order, append-only
  log/000001/verdict.json
  log/000001/artifacts/...
  pending/<id>/...                 valid contributions awaiting approval
  state.json                       cache; always reproducible from log/ by replay
```

- The **head** is the number of the last log entry. Entry 1 is the genesis contribution, accepted with owner authority.
- Each `verdict.json` records: entry number; the SHA-256 of the contribution bytes chained with the previous entry's hash; the kernel version; the SHA-256 of the canonical text of all rules and constraints in force; author; the authorities that approved it; the class (section 7) with reasons; per continuity, the witness used; the assurance word for each expectation and claim; and the contributions it made stale.
- A contribution has a **status**: `active`, `stale` (section 8), `quarantined` (its facts are out of the active view, section 9), or `superseded`.
- `loreproof replay` rebuilds the state from entry 1, re-running every kernel check with the recorded witnesses and verifying the hash chain. It must reach the same state. It is the audit path and trusts nothing in `state.json`. Each verdict records the version of the gate that produced it; replay re-establishes consistency and the chain for every entry whatever version accepted it, and separately lists entries that the current version's rules would have classed or decided differently, without changing them.

## 3. Contribution format

One text file. Lines starting with `@` are directives handled by this layer; everything between directives is kernel-language text (or proof or witness text) passed to the kernel's parser unchanged. A `%!` comment immediately before a constraint is its human-readable message, with `{Var}` placeholders for the constraint's head variables.

```
@contribution
title: The Salt Road treaty
author: agent:mira
base: 14
summary: One line.

@in trunk
entity treaty_salt : event.
happened(treaty_salt, saltmere, 412).

@expect trunk
knew(alda, s_vault, 410).
not attended(_, treaty_salt).

@claims ferry_rumor in trunk standing mistaken
drowned(alda, 409).

@witness trunk
?t_signing = 412.

@proof trunk
proof alda_knew: knew(alda, s_vault, 410).
  ...
qed.

@artifact stories/salt-road.md stance narration
```

Directives:

| Directive | Body | Meaning |
|---|---|---|
| `@contribution` | `key: value` lines: `title`, `author`, `base` (the head it was written against), `summary`, and optionally `date` (`YYYY-MM-DD`, when the content was decided, if not when it was submitted) | Required, first. |
| `@in C` | Kernel statements | Added to continuity `C`. Sorts, predicates, rules and constraints are allowed only in `trunk` and apply to every continuity. Entities, unknowns, facts and closures may be added to any continuity. |
| `@exclude` | Facts | Directly after an `@in C` for a non-trunk `C`: facts inherited from ancestors that `C`'s view leaves out. Each must exist in an ancestor's view. |
| `@continuity C from P` | none | Creates continuity `C` whose view inherits `P`'s. |
| `@continuity M from B merges E1, E2, ...` | none | Creates a merged continuity (section 17): `M` inherits `B`, which must be an ancestor of every `Ei`, and may carry facts from each `Ei`. |
| `@carry E` | Facts | In a contribution to a merged continuity `M`: facts of `E`'s view, one of the continuities `M` merges, that also hold in `M`. |
| `@retract C` | Kernel statements | Removes those statements (matched on canonical text) from `C`. Replacing something is a retraction plus an addition in the same contribution. |
| `@supersedes N` | none | This contribution replaces contribution `N` entirely: all of `N`'s statements are retracted. |
| `@expect C` | Lines `atom.` or `not atom.`; terms are constants, unknowns, and `_` (in `not` lines only) | Things the contribution's artifacts rely on being true in `C` (section 8). |
| `@claims S in C standing X` | Entity declarations and claim lines (section 6): `atom.`, `not atom.`, `atom or atom.`, `atom if atom, not atom.`, `same e1 = e2.`, `not same e1 = e2.`; atoms are ground and may mention unknowns and choices that `C`'s view declares, with offsets, but a claim set declares none of its own | A subjective claim set (section 6). `standing` is `accurate`, `mistaken` or `unsettled` and may be omitted (`unsettled`). |
| `@witness C` | `?u = v.` lines | Proposed values for unknowns this contribution declares in `C`. Optional. |
| `@proof C` | Proof certificates | Each is verified against `C`'s view. An invalid proof rejects the contribution. |
| `@artifact PATH stance narration` or `@artifact PATH stance in-world S` | none | A file under the contribution's `artifacts/` directory. `narration` means the artifact speaks as fact, so what it asserts must appear in the `@in` and `@expect` sections. `in-world S` means it is a document inside the world whose content is claim set `S`. |
| `@proposed C` | Kernel statements, as for `@in C` | A proposal (section 13): statements offered for `C` that are not canon. They are not part of any view. |
| `@adopts N` | none | Moves every proposed statement of entry `N` into canon, as if this contribution's `@in` sections contained them. |
| `@telling NAME` | `text:` one line; then zero or more `forbid: PHRASE` lines | A rule about how the world is told, not about the world (section 14). |
| `@by NAME on DATE` | none; may be followed by free text on the same line | Inside an `@in`, `@proposed` or `@claims` section: the statements that follow, up to the next `@by` or the end of the section, were decided by `NAME` on `DATE` (`YYYY-MM-DD`) (section 15). |
| `@retire C` | none | Retires continuity `C` and its descendants (section 4). |
| `@proposed-retract C` | Kernel statements | Part of a proposal: statements of `C` that adopting the proposal would retract. Nothing is retracted until then. |

## 4. Views

The view of continuity `C` at a state is: the system prelude; every sort, predicate, rule and constraint in force; and the entities, unknowns, facts and closures of `C` and of its ancestors, from contributions that are `active` or `stale`, minus retracted statements and minus the exclusions declared for `C` or for an ancestor of `C` below the continuity that holds the fact.

The system prelude declares `sort claimset.`, `pred claimset(claimset).`, `pred claim_from(claimset, time).`, `pred claim_until(claimset, time).` (when a claim set began and ceased to be held, with a constraint that the first is not after the second), `sort continuity.` and `pred in_continuity(continuity).` For each claim set `S` in `C` the view contains `entity S : claimset.` and the fact `claimset(S).` Every continuity is an entity of sort `continuity`, and the view of `C` contains `in_continuity(X).` for `C` itself and for each of its ancestors (these facts belong to the system: a contribution that asserts or retracts one is rejected), so a rule can say that something holds only in one ending, or everywhere below a branch point.

A retired continuity (`@retire C`) is no longer evaluated and accepts no contributions; neither do its descendants. Its entries stay in the log with the status `retired`. Retiring is how a world drops an ending without pretending it never existed. World rules use ordinary predicates over these entities to say who holds a claim set, since when, and where they got it, and may constrain them like anything else.

Expectations are compiled into the view as constraints named `expect_<entry>_<index>`: `a.` becomes `constraint expect_N_i() :- not a.` and `not a.` becomes `constraint expect_N_i() :- a.` Violations of constraints with such names are **expectation failures**; all other violations are **world violations**.

A state is **consistent** when, for every continuity, a witness is stored under which the view has no world violations. No accepted state is ever inconsistent.

## 5. Incomplete knowledge

Four distinct things, never conflated:

1. **Silence.** A fact that is not in canon is unknown, not false. Predicates are open. A violation that depends on the absence of something open (the kernel's `open_absences` is not empty) is reported as `missing`: something required has not been recorded. Any other violation is a `contradiction`.
2. **Closure.** `closed p(alda, _).` states that the listed facts matching the pattern are all there are. Only then is absence itself knowledge, and only then can a proof rely on it.
3. **Bounded unknowns.** `unknown ?t : time in [300, 320].` or `unknown ?k : person in {a, b, c}.` A value exists and is not known. Imprecise dates are bounded unknowns; relative order is stated with `before`. The stored witness is evidence that a completion exists; it is not canon, and it is not shown. No command prints the value the witness gives any unknown, and no output may let it be inferred: base facts are shown with their unknowns; `query`, `brief`, `explain`, `why-not` and `prove` read every entity they are given through the view's `same` statements, so a question asked under any of a thing's names has one answer. `query`, `brief`, `explain` and `why-not` show an answer only when it holds for every admissible completion of the unknowns and every choice, and otherwise say only how many were left out and which unknowns or choices they hang on. The number left out counts distinct answers (distinct bindings of the question's variables) that hold for some admissible completion and not for all; an answer that holds for none is not an answer and is not counted. All read commands agree: what one of them shows as holding, another does not leave out. Whether an answer holds for every completion is decided without enumerating values, so the size of a domain never matters: an answer is shown when its justification involves no unknown or choice, or when a certificate for it is found (the certificate search of this section, which uses declared domains and `before` facts). In particular an answer that follows from an unknown's bounds must be shown: if a death is bounded before an event, what follows from that order is not uncertain; reports about claim sets and expectations use the same wording for every candidate value of an unknown. (The witness is recorded in each `verdict.json` so that `replay` can repeat the check; that file is an audit record, not an answer about the world.)
4. **Why something is unknown.** An unknown carries at most one marking, and the three mean different things:
   - `undecided`: nobody has decided yet. It is an invitation: a steward may approve a contribution that settles it.
   - `sealed`: left open on purpose, for now. Only the owner may settle it.
   - `unknowable`: canon must never state it ("the tale never says who rang the last peal"). No contribution that settles it is accepted at any class, the owner's included. The only way out is to retract the marking first, which is a relaxation the owner must approve on its own, so it cannot happen by oversight.
   An unmarked unknown is simply a value nobody recorded. A marking protects the unknown in every continuity whose view contains it, including branches created later or by the same contribution. "Settling" means, for all three, anything after which canon, in any such continuity, says or relies on what the value is: excluding from a branch a fact that mentions the unknown; retracting a fact that mentions the unknown, or its declaration; adding a fact that may match a fact mentioning it (section 7); an expectation whose truth differs between the unknown's feasible values, whoever declared the unknown; and narrowing an entity-valued unknown to a single feasible candidate. Narrowing that leaves two or more candidates is not settling: for a `sealed` unknown it needs a steward, and for an `unknowable` one it is rejected like settling, since each candidate ruled out is something canon was never to state. Changing only the marking (retracting the declaration and declaring the same unknown again with the same type and domain and a different marking, in a contribution that does nothing else to it) is not settling either; it is the relaxation that section 7 puts at class C.
5. **Choices.** `choice ?c : time in [1, 8].` declares a value that is chosen, not unknown: a player's decision, the order in which two chapters are met. Every constraint and every expectation must hold for every reachable combination of choice values (kernel specification 3.5), under one witness. The gate never searches for a "good" value of a choice. Choice values are not secrets and are always shown.
   - **Dependent choices.** `unreachable NAME(...) :- BODY.` rules out combinations that cannot occur (the hour of a visit that is never made). Because it removes combinations from checking, adding, changing or removing one is a relaxation and belongs to the owner (section 7). Every verdict on a world with such statements says how many combinations are reachable out of how many, and a contribution that leaves none reachable is rejected.
   - **Reporting.** While the number of combinations is at most 4,096, the gate reports exactly: a violation is described as occurring under every reachable combination, or under the listed ones (the first few, and the count); a read command shows an answer when it holds under every reachable combination, leaves out and counts an answer that holds under some, and does not mention one that holds under none. Above that number it falls back to the kernel's `choice_dependent` flag and says that it did.
   - **Proof.** A contradiction that arises for particular choice values is `proved` when a certificate is accepted for that combination (kernel specification 4.4), and the report names the combination: "proved under ?t_visit=6".
6. **Sealed unknowns in detail.** `sealed` marks a deliberate mystery. See section 7 for who may touch it. For a sealed entity-valued unknown, the gate computes, before and after each contribution, which candidates are still feasible (a witness exists with that candidate). A contribution that eliminates a candidate is reported as narrowing the mystery and needs steward approval; one that eliminates every candidate is rejected.

### Witness search

Each continuity has its own stored witness, covering every unknown in its view, inherited ones included; the same unknown may have different values in different continuities. A contribution's `@witness C` section only needs to give values for unknowns the contribution itself declares, and may give none.

Finding a witness is untrusted work; the kernel check of the result is what counts. The search must be deterministic and bounded:

1. Start from the previous stored witness, plus any values the contribution proposes.
2. For new numeric unknowns, solve the difference constraints formed by domains and `before` facts (Bellman-Ford). A negative cycle is a contradiction; report the cycle and emit a kernel-verifiable proof of `violation before_violated(...)`.
3. Run the kernel check. If a world violation is `witness_dependent`, use its justification to change the witness: when one guard over an unknown is responsible, add the negated guard as a learned difference constraint and solve again; when an entity-valued unknown is responsible, try its other candidates; when the violation rests on an absence, the unknowns to vary are those in the facts that could fill it (for a base pattern, the facts that may match it; for a derived pattern, the unknown-bearing facts it depends on); when several are responsible, branch. Stop after a fixed budget of kernel checks.
4. A kernel check that ends in the error `resource` (the work budget) has no verdict; the contribution is rejected as too expensive to check, with the rule or constraint that was being evaluated if known.
5. If the budget runs out, the result is `no witness found`, reported as `checked: unresolved`, never as a proved contradiction. A contradiction is `proved` only with a certificate.

### Certificate search

Whether a result is reported `proved` or only `checked` depends on whether the gate finds a certificate, so the search has a stated minimum. For a violation, an entailed claim-set fact, or an expectation, the gate must find a certificate whenever the reported justification uses no absence that a proof cannot use (kernel specification 4.2) and every guard over unknowns in it follows from the unknowns' declared domains together with the `before` facts of the view; it passes those `before` facts in `using`. In particular a contradiction that holds for every admissible date, by bounds and order alone, is `proved`. Beyond that minimum the search is best effort, and a `checked` result never means that no certificate exists.

## 6. Subjective claim sets

A claim set holds what someone in the world believes, says or wrote: a belief, a rumour, a legend, an in-world document. The design goal is that subjective content can never be used to get around a constraint.

- **Non-interference.** Claim-set content is stored beside the view and is never part of any continuity's view. No rule or constraint can read it. There is no lifting mechanism in this version. The only things about a claim set that enter the view are its entity and whatever ordinary facts the author asserts about it (holder, time, source), which are subject to every world constraint like any other fact.
- **Alleged entities.** Entities declared inside a claim set exist only there. A fact in a continuity that names one is a kernel `name` error.
- **Derived predicates.** A plain claim line may name a derived predicate. It is `entailed` when the atom holds for every admissible completion, never `refuted`, and otherwise `open`.
- **Computed status.** For each content fact `f`, against the continuity `C` it lives in, the gate computes and reports:
  - `alleged`: `f` names an entity declared only inside the claim set. Canon has no such thing, so the fact can be neither entailed nor refuted.
  - `entailed`: `f` is in `C`'s model and that does not hang on a witness value. `proved` when a certificate is found; otherwise `checked`, which requires a justification that is not `witness_dependent`.
  - `refuted`: adding `f` to `C`'s view yields a world violation of kind `contradiction`. `proved` when a certificate for the violation is found; otherwise `checked`, which requires that the violation is not `witness_dependent`, or that it persists after a witness search.
  - `open`: none of the above. A fact that holds, or conflicts, only because of the value the stored witness happens to give an unknown is `open`, and the report says which unknown it hangs on. In particular a rumour that names one candidate of a sealed unknown is `open` whatever the witness contains.
  Status is always computed, never taken from the author, and recomputed whenever canon changes.
- **Claim lines.** Besides a plain fact, a claim set may hold:
  - `not atom.` A negative belief. It is `entailed` when the atom, taken as a claim line of its own, would be `refuted` (canon contradicts it), or when the atom's absence is certain (a closure covers it and no fact may match, or the atom is derived and nothing it depends on is open or unknown). It is `refuted` when the atom is `entailed`, otherwise `open`.
  - `atom or atom.` (two or more). `entailed` when any disjunct is, `refuted` when all are, otherwise `open`.
  - `atom if atom, not atom.` A conditional, read as material implication, not as a counterfactual: `entailed` when the conclusion is `entailed`, and `entailed (vacuously)`, reported with those words, when the conclusion is not but some condition is `refuted`; `refuted` when every condition is `entailed` and the conclusion is `refuted`; otherwise `open`. A belief such as "if she had to look, she would stop" is recorded this way; whether the world would in fact have gone so is not something this version can decide, and a condition canon refutes makes the line `entailed` only in that thin sense.
  When a claim set began and ceased to be held is stated with the ordinary facts `claim_from(S, T).` and `claim_until(S, T).` in the continuity; reports show them.
  With choices in the view, a line is `entailed` or `refuted` only when that holds for every choice assignment; a line that canon contradicts for some choices only is `open`, since for the others the belief may be true.
- **Identity lines.** A claim set may hold `same e1 = e2.`: this source takes the two names for one being. On its own such a line has no status; it takes effect when the claim set is supposed true (section 16). `not same e1 = e2.` is the denial: it is `refuted` when canon states the identity, and otherwise takes effect only under supposition, where it makes any hypothesis that joins the two names untenable.
- **Dated and relative claims.** A claim line may mention an unknown that canon declares, with an offset: a source that dates a battle to year 668 of an era whose start canon leaves unknown says `happened(battle, ?first_era + 668).`, and a source that says a period lasted 150 years says so with `before` lines over canon's unknowns. Such a line is `entailed` or `refuted` only when that holds for every admissible value of the unknowns (a certificate, or a justification that does not hang on them); a line that is true for some values and false for others is `open`, and the report names the unknowns. A claim line never constrains canon's unknowns.
- **Declared standing.** `accurate` requires every claim line to be `entailed`; `mistaken` requires at least one to be `refuted`, or the claim set as a whole to be `untenable` with a certificate (section 16); `unsettled` requires nothing. Standing is enforced in the continuity the claim set was declared in. A mismatch there rejects the contribution, and a later change in canon that breaks a declared standing makes the contribution `stale`.
- **Inheritance.** A descendant continuity inherits its ancestors' claim sets (the entity, the `claimset` fact and the content) unless it excludes the `claimset` fact. Status is computed separately in each continuity that has the claim set, and may differ: a testimony that is `entailed` in the trunk can be `open` or `refuted` in a branch where the event never happened.
- **Artifacts.** An artifact with stance `in-world S` may assert only the content of `S`. Generated output (`query`, `brief`, `render`) never includes claim-set content unless asked for explicitly, and then always attributed to the claim set with its computed status.

## 7. Authority

The submitter's identity is supplied by the caller (`--as agent:NAME`, `--as steward:NAME`, `--as reviewer:NAME`, `--as owner`). Authenticating that identity is the job of whatever gateway runs the command; this version records it and enforces the rules below. Two identities are the same party when their `NAME` parts are equal, whatever the role prefix: `steward:juno` may not approve a contribution by `agent:juno`.

The gate computes each contribution's **class** from its content. The author cannot declare it. The class is the highest that any statement requires.

**Class A, accepted automatically when valid:**
- entity declarations; facts of existing predicates that are not `guarded`, match no closure and do not fall under class B or C below; `before` facts;
- unmarked unknown declarations and facts that use them; choice declarations and facts that use them;
- proposals (`@proposed`): they do not change canon;
- claim sets; expectations; proofs; artifacts.

**Class B, needs approval by a steward who is not the author:**
- new sorts and predicates, together with rules whose head predicate is new in the same contribution and constraints that are *anchored* on the new vocabulary. A constraint is anchored when it has a positive body atom that depends on a base predicate new in the same contribution and shares a variable with the rest of the body. An atom of a new derived predicate depends on a new base predicate only if every rule for it has a positive body atom that does. So a constraint can fire only where a fact of the new vocabulary says so; a zero-argument switch, or a new derived predicate that merely renames existing ones, does not anchor anything and makes the constraint class C;
- closures; facts of `guarded` predicates; facts matching an existing closure;
- facts of a *free exemption* predicate, whether or not it is marked `guarded`. A base predicate is a free exemption when some constraint depends on it negatively (directly, or through derived predicates, counting the parity of negations) and no constraint depends on it positively. Asserting such a fact can only switch constraints off and brings no obligation of its own: `unbound(bell_cardo).` exempts a bell from the ringing rule and nothing checks it. Predicates like `attended` or `left`, which other constraints also check, are not free exemptions;
- `undecided`, `sealed` and `unknowable` unknown declarations; any fact or `before` fact that mentions a sealed or unknowable unknown; any contribution that narrows a sealed unknown and leaves two or more feasible candidates (narrowing it to one is settling, class C; narrowing an `unknowable` unknown at all is rejected, section 5); narrowing an `undecided` unknown to a single candidate, which settles it;
- settling an `undecided` unknown (section 5);
- adopting a proposal (`@adopts`), at least; the class is otherwise that of the adopted statements;
- a `same` statement between entities (it changes what every existing fact about either name means); carrying facts into a merged continuity (`@carry`);
- turning an unknown into a choice or a choice into an unknown;
- new continuities and exclusions;
- retraction or supersession of facts, entities and unknowns (revisions), except an author superseding their own contribution when nothing else depends on it.

**Class C, needs approval by the owner:**
- a constraint that is not anchored on new vocabulary, or a rule whose head predicate already exists (a foundational rule: it changes what existing vocabulary means or allows);
- retraction or replacement of any rule, constraint, closure, sort or predicate, or of a `guarded` or `sealed` marking (a relaxation);
- resolving a sealed unknown: retracting a fact that mentions it, or its declaration; or adding a fact that may match (kernel specification 4.2, rule 2) an existing fact that mentions a sealed unknown, since stating `culprit(ev_burning, corin_vell).` beside `culprit(ev_burning, ?burner).` answers the mystery, or pre-empts it, without touching the unknown;
- any change to the system prelude;
- retiring a continuity; creating a merged continuity;
- adding, changing or removing a telling rule (section 14);
- retracting an `unknowable` marking;
- adding, changing or removing an `unreachable` statement.

Settling an `unknowable` unknown is rejected at every class.

A contribution that adds a constraint which accepted content violates is rejected at class B. At class C, with the owner's approval, it is treated as a revision (section 9): the new rule wins and the entries that violate it are quarantined.

A valid contribution of class B or C is stored under `pending/` and takes effect only when approved, at which point it is verified again against the current head. The owner's own submission is its own approval at every class and is applied at once, with one exception: a revision by the owner that would quarantine other entries is parked like anyone's, so that the list of what it removes is seen before it is confirmed. Reviewers get a **review packet** (`loreproof review-packet ID`): the statements by class with the reason for each, new predicates alongside existing predicates of the same signature or similar name (a new predicate that duplicates a constrained one is the simplest way around a constraint, and no formal check detects a synonym), new constraints with the existing predicates they reach and the number of current facts they touch (an anchored constraint still lets facts of the new predicate forbid things in the old vocabulary, which is usually the point and sometimes an abuse; the reviewer decides, and can require the new predicate to be `guarded`), and closures with what they would freeze. A steward's approval is an `attested` judgement and is recorded as such. A steward or the owner may reject a pending contribution of any class. A steward's approval of a class C contribution is recorded but does not release it, and the reply says that the owner's approval is still required.

## 8. Expectations and affected content

An expectation is something an artifact relies on. Expectations are how the system knows what depends on what.

- At submission, every expectation of the contribution must hold, or the contribution is rejected.
- An expectation must not hang on the value of a `sealed` or `unknowable` unknown at all, even one the contribution declares itself (that would be settling it, section 5), nor on the value of any other unknown that the contribution does not itself declare. If it holds, or fails, only because of what the stored witness happens to give someone else's unknown, the contribution is rejected with the unknowns named: canon leaves that open, so an artifact cannot rely on it. (Otherwise `@expect culprit(ev_burning, corin_vell).` would be recorded as holding whenever the witness happened to say so.) An expectation that hangs only on the contribution's own unknowns is allowed and constrains them: the witness search must find values that satisfy it.
- The kernel's `witness_dependent` flag is deliberately coarse and would condemn most expectations about states that persist, so this rule is decided by demonstration, not by the flag. The gate rejects an expectation only when it has found a second witness, valid and free of world violations, under which the expectation's truth differs. For every sealed entity-valued unknown the test is exhaustive: the expectation is evaluated under a witness for each feasible candidate. For other unknowns that the coarse flag names, the gate tries the ends of each one's feasible range and each other candidate, within the search budget. An expectation that survives is `checked`; the report says which unknowns were tried, and does not claim independence.
- An expectation with a valid proof is `proved`: no addition can break it. Otherwise it is `checked`.
- Expectations are **soft** toward others: a later valid contribution is not rejected for breaking someone else's `checked` expectation. Instead the owner of the broken expectation becomes `stale`, and the verdict of the breaking contribution lists it. (Nobody closes the world implicitly. To forbid additions, use a closure, which needs a steward.)
- After every accepted contribution the gate re-evaluates all continuities, all expectations, all stored proofs and all claim-set standings, and updates statuses. A `stale` contribution whose expectations all hold again returns to `active`.

## 9. Revisions

An approved revision (a contribution with `@retract` or `@supersedes`, or an owner-approved contribution that adds rules or constraints) may contradict content accepted earlier. The revision wins; what depended on the old state is invalidated, never left silently inconsistent.

1. Apply the revision to get the candidate state and search for witnesses.
2. If world violations remain whose justifications involve only statements from the revision itself and statements nobody else contributed, the revision is self-contradictory: reject it.
3. Otherwise repeat until no world violation remains: among the contributions other than the revision that own a source fact in some remaining violation's justification, quarantine the most recently accepted one. Quarantining removes its statements from the view, which may break other contributions' justifications or expectations; the loop continues.
4. Accept the revision. Its verdict lists every contribution it quarantined or made stale, each with the violation or failed expectation and its justification.

### Repair

`loreproof repair-plan N` gives, for a stale or quarantined contribution: each failed expectation or violation, its justification split into "yours" and "canon" facts with the owning entries, the open absences that would resolve a `missing` violation, and for a failed numeric guard with one operand from the contribution's own fact, the bound that value would need to satisfy. Mechanical repair that changes nothing an artifact asserts is done automatically: a new witness, or a new proof for an expectation that still holds. Anything that changes asserted content is done by an agent, who submits a contribution with `@supersedes N`; that goes through the gate like any other.

## 10. Diagnostics

A rejection must let the author fix the contribution without guessing. Every world violation and every failed expectation is reported, never only the first kind found. For each violation: the constraint's name and message; the kind (`contradiction` or `missing`); whether it is `proved` or `checked`; whether it is `witness_dependent`; the justification tree; the source facts split into those from this contribution and those from canon with the entry that added each; the open absences; and, where computable, the bound a numeric value of the contribution would need. For a failed proof, the kernel's step and reason. For a class above A, the statements responsible. Output is human-readable by default and the same content as JSON with `--json`.

## 11. Commands

```
loreproof init WORLD GENESIS.lore            create a world from a genesis contribution (owner authority)
loreproof check WORLD FILE                   dry run: full verdict, nothing stored
loreproof submit WORLD FILE --as ID          verify; accept, park as pending, or reject
loreproof pending WORLD                      list pending contributions with class and reasons
loreproof review-packet WORLD ID             material for a reviewer
loreproof review WORLD ID --as ID approve|reject [--note TEXT]
loreproof status WORLD                       head, continuities, counts by status, stale and quarantined list
loreproof query WORLD 'BODY' [--in C] [--prove]     answers to a rule body, each with its assurance word and flags
loreproof explain WORLD 'ATOM' [--in C]      justification tree
loreproof why-not WORLD 'ATOM' [--in C]      which rules could derive it and the first literal that fails in each
loreproof prove WORLD 'ATOM' [--in C]        search for a certificate and print it
loreproof brief WORLD ENTITY [--in C] [--at T]      everything recorded and derived about an entity, with claim sets attributed
loreproof repair-plan WORLD N
loreproof vocab WORLD [NAME]                 sorts, predicates with column types and markings, and the rules and constraints that mention NAME
loreproof unknowns WORLD [--in C]            every unknown and choice with its domain and marking, and the facts and `before` facts that mention it (never a witness value)
loreproof proposals WORLD                    every open proposal with its computed status
loreproof accounts WORLD [--in C]            each claim set supposed true: tenable or not, and which can be true together (section 16)
loreproof suppose WORLD S [S ...] [--in C] [--query 'BODY']   what follows if those claim sets were true (section 16)
loreproof strands WORLD M 'BODY'             a rule body answered in a merged continuity and in each continuity it merges (section 17)
loreproof telling WORLD                      the telling rules in force
loreproof history WORLD 'ATOM' | ENTITY      who decided each matching statement and when, and what later retracted or superseded it
loreproof diff WORLD C                       what continuity C excludes from and adds to its parent
loreproof coverage WORLD                     what the rules do not constrain (see below)
loreproof attest WORLD N --artifact PATH --claims FILE [--telling FILE] --as reviewer:NAME
loreproof replay WORLD                       rebuild and re-verify from the log
```

`coverage` reports, mechanically, where the rules leave canon unprotected. The kernel guarantees only that no stated constraint is violated, so everything no constraint reaches is accepted without question. For each base predicate and each of its columns it lists the constraints that can fire on a fact of that predicate (directly or through derived predicates), and it lists separately: predicates no constraint reaches at all; free exemption predicates; predicates with a time column and an entity column where no constraint relates that time to anything else known about that entity; predicates for which no constraint forbids two facts that differ in only one column (a missing uniqueness rule is the commonest gap); and unknowns that no constraint mentions. It is a list of questions for whoever owns the rules, not a verdict.

`attest` records a blind review of one artifact. `FILE` holds the facts a reviewer extracted from the artifact without seeing the contribution's own sections. The gate compares them mechanically with what the contribution declared: each extracted fact is `covered` (asserted by the contribution, or in the model), `uncovered` (the artifact says something the contribution did not declare), or `conflicting` (adding it would be a contradiction). The result is stored with the assurance word `attested` and the reviewer's name. The extraction is a judgement; only the comparison is mechanical, and the output says so.

## 12. Deliberate limits of this version

- Identities are asserted by the caller, not authenticated.
- The kernel reads every name of one thing as the bytewise smallest of them. The gate shows an entity under the name it was first declared with, followed by its other names; which name leads is presentation only.
- The guarantee is relative to the rules. A contribution that violates no stated constraint is accepted however implausible it is, including a second entity that duplicates an existing one under a new name. `coverage` shows where the rules are silent; it cannot show that they are adequate.
- One writer: submissions are verified and applied one at a time against the current head. Two contributions written against the same base are each verified against the head at the moment they are applied, so the second sees the first.
- Every check re-evaluates every continuity in full. There is no incremental evaluation.
- Narrowing is detected only for sealed entity-valued unknowns, not for sealed numeric ones.
- A violation that relies on the absence of a derived fact is always classed `missing`, even when every base predicate beneath that derived fact is closed. So a claim can be `refuted` only through rules that use no negation over derived predicates.
- Rules cannot invent values, so a state that persists over time is evaluated only at instants that some fact mentions. Worlds that need "what held at time T" for arbitrary T state the instants of interest as facts.
- No lifting from claim sets into canon, no nested claim sets, no inference inside a claim set. A conditional claim is material implication, not a counterfactual.
- Choices are checked by enumeration and one witness must serve every choice, so choice domains must be small and a world in which what is unknown depends on what is chosen needs separate continuities.
- A telling rule is checked mechanically only for its forbidden phrases. Whether an artifact honours its meaning is a reviewer's judgement.
- The system can say which accounts cannot be true together; it cannot say which one is. A world in which a statement and its denial are both true is not something a consistency checker can hold in one view: it can only keep them in separate views (continuities, strands of a merged continuity, hypotheses).
- Witness search is bounded; `no witness found` is not a proof of inconsistency.

## 13. Proposals

A bible grows by suggestions that are accepted, changed or discarded. A proposal is a set of statements that is on record and not canon.

- `@proposed C` statements are stored beside the view, like claim-set content, and never enter it. No rule, constraint or expectation can read them. A proposal may also propose removals with `@proposed-retract C`; its status is computed for the additions and removals together, and adopting it is then a revision (section 9).
- For each proposal the gate computes, and recomputes whenever canon changes, whether adopting it now would be accepted: `adoptable`, or `conflicts` with the violations it would cause, shown as for a rejected contribution. `loreproof proposals` lists them. A proposal that conflicts is still accepted as a proposal; that it conflicts is the information.
- A proposal is adopted by a contribution with `@adopts N`, which goes through the gate like any other with the adopted statements counted as its own, and needs at least a steward. Adopted statements keep the provenance of the proposal (who proposed, when) and gain that of the adoption. A contribution may also `@supersedes N` a proposal to withdraw it.

## 14. Telling rules

Some rules are about the telling, not the world: nobody in any text says a certain name; no narrator judges the ending. No formal check can read prose, so these are handled in two layers, labelled differently.

- A telling rule has a name, one line of text, and optionally phrases that no artifact may contain. Telling rules are global, like rules, and belong to the owner (class C).
- **Mechanical layer (`checked`).** At submission the gate searches every artifact of the contribution for each forbidden phrase, case-insensitively and on word boundaries. A match rejects the contribution, quoting the line. This establishes only that the text does not contain the phrase.
- **Judgement layer (`attested`).** `attest --telling FILE` records a reviewer's verdict on each telling rule for one artifact: `upheld`, `broken` (with the sentence quoted) or `not applicable`. A reviewer may not attest an artifact of an entry they wrote (identities are compared by name, as in section 7). A `broken` verdict stands until the entry is superseded or a steward or the owner records an overruling verdict; another reviewer's `upheld` does not clear it. The file has one line per rule in force, `NAME: upheld`, `NAME: broken "QUOTATION"` or `NAME: not applicable`; every rule in force must be judged, and a quotation must occur in the artifact. A `broken` verdict makes the entry `stale`, with the rule and the quotation as the reason.
- A new telling rule that existing artifacts break is accepted with the owner's approval and makes those entries `stale`; their facts stay in canon, since nothing is wrong with the world they describe.

## 15. Provenance

Every statement in canon answers "who decided this, and when".

- By default a statement is attributed to its contribution's author and to the contribution's `date`, or to the time of submission when no date is given.
- `@by NAME on DATE` attributes the statements that follow it to a named decision. An author may attribute statements only to themselves; the owner may attribute to anyone, which is how an existing bible is imported with its history. Like every identity in this version, an attribution is asserted, not authenticated, and is displayed as "attributed to".
- `explain`, `brief` and diagnostics show the attribution beside the entry and line. `loreproof history` shows, for a statement or everything about an entity: who decided it and when, and each later retraction or supersession with who decided that and when. Nothing is deleted from the log, so the history of a decision that was later changed stays answerable.

## 16. Hypotheses: supposing an account true

Judging a claim set line by line answers "does canon settle this sentence", and where canon deliberately settles little, every line comes out `open`. The useful questions about a world built from conflicting sources are different: could this account be true at all, and which accounts could be true together. They are answered by supposing.

- The **hypothesis view** of claim sets `S1, ..., Sn` in continuity `C` is `C`'s view plus their content, read as if asserted: plain lines over base predicates are added as facts, with the alleged entities the claim sets declare; `same` lines are added as `same` statements; a `not atom` line, and a plain line over a derived predicate, are added as requirements (a constraint that the atom does not, or does, hold); `or` and `if` lines are handled by trying their cases, up to 64 combinations in all, beyond which the result is `not evaluated`. A hypothesis view exists only for the duration of a command. It never enters canon and nothing in canon can read it.
- A hypothesis is **`tenable`** when its view has a witness under which no world violation of kind `contradiction` occurs, for every reachable choice combination. Violations of kind `missing` do not make it untenable; they are listed as what the account leaves unsupported. It is **`untenable`** otherwise: `proved` when a certificate of a contradiction is accepted by the kernel against the hypothesis view; `checked` when a contradiction is found that does not hang on the witness, or when every case has been tried and each ends in a contradiction (every combination of candidates of the entity-valued unknowns the contradictions hang on, while those combinations number at most 4,096); and `unresolved` only when the witness search ran out without covering the cases. An untenable hypothesis is reported with the lines responsible: every claim line that appears in the justification of a contradiction, across all the cases tried and all the cases of `or` and `if` lines, grouped by claim set.
- `loreproof accounts` reports, for a continuity: each claim set alone, tenable or not (an account that no single line condemns can still be untenable as a whole); every pair of claim sets that cannot be true together, with the lines that clash; and the **families**, the maximal sets of claim sets that are tenable together. Sources that disagree usually disagree about separate matters, so families are reported per **dispute**: claim sets are grouped by the clashes that connect them, each group's families are listed on their own, and claim sets that clash with nothing are listed once as compatible with every family. (Listing families across unrelated disputes would multiply them: six readings of one matter and two each of two others are twenty-four combinations and three disputes.) The grouping must not depend on how the report is requested, and the report says that it does depend on how sources were divided into claim sets. Families are computed exactly while a dispute has at most 16 claim sets, and the report says so; a larger dispute gets singles and pairs only.
- `loreproof suppose S ... --query 'BODY'` answers a rule body in the hypothesis view. Every line of its output is marked as holding under the hypothesis, names the claim sets supposed, and is never given an assurance word that could be mistaken for a statement about canon.
- Nothing here reveals a witness value: a hypothesis is tenable or not, and the report is the same whichever witness is stored.
- What this gives and what it does not: it shows which accounts are compatible with canon and with each other, and so which questions the sources really disagree on. It does not choose between tenable accounts.

## 17. Merged continuities

Continuities are branches that stay apart. Some worlds have branches that come back together: several mutually exclusive courses of events are all held to have happened, and one history continues after them. A merged continuity states that, in a form that keeps the consistency guarantee meaningful.

- `@continuity M from B merges E1, E2, ...` creates `M`. `B`, the base, must be an ancestor of every `Ei` (or equal to it). `M`'s view is: everything `M` would inherit as a child of `B`; plus the facts carried from the merged continuities with `@carry Ei`, each of which must be in `Ei`'s view when carried; plus what is added to `M` itself. `M` is checked like any continuity: it must be consistent under a witness of its own.
- What is not carried stays in its strand. The merged continuities remain as they were, each consistent on its own; `M` does not inherit their contradictions, and canon about what came after belongs in `M`, not in `B`, so that it does not have to hold in every strand.
- The system prelude declares `pred merges(continuity, continuity).`, and `M`'s view contains `merges(M, Ei).` for each strand, so a rule can refer to them. These facts belong to the system: a contribution that asserts or retracts one is rejected.
- A carried fact may mention only entities and unknowns that `M`'s view declares. An unknown must be declared in `M` exactly as in the strand, marking included, so that its protection crosses with it; a carried fact whose unknown is missing, or declared differently, is rejected with the declaration to add. The same holds for names: a carried fact must denote in `M` what it denotes in its strand, so the `same` statements that bear on the entities it mentions must agree between the two views, or the carry is rejected.
- A carried fact is the strand's fact, not a copy: if it leaves the strand's view (retracted, quarantined or excluded there), the entry that carried it is quarantined in `M`, as an entry is whose justification is gone. Retiring a strand does not remove its facts: a retired strand is closed to contributions and is no longer checked, but it remains what happened, and what was carried from it stands.
- `loreproof strands M 'BODY'` answers a rule body in `M` and in each strand, side by side.
- Creating a merged continuity is the owner's decision (class C): it declares that incompatible branches are jointly the past. Carrying further facts into one needs a steward.
- What this does not give: `M` cannot hold a fact and its denial. If the setting insists that both are true in the one history, the two stay in their strands and `M` records only what does not conflict.
