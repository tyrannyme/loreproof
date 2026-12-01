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
| `@contribution` | `key: value` lines: `title`, `author`, `base` (the head it was written against), `summary` | Required, first. |
| `@in C` | Kernel statements | Added to continuity `C`. Sorts, predicates, rules and constraints are allowed only in `trunk` and apply to every continuity. Entities, unknowns, facts and closures may be added to any continuity. |
| `@exclude` | Facts | Directly after an `@in C` for a non-trunk `C`: facts inherited from ancestors that `C`'s view leaves out. Each must exist in an ancestor's view. |
| `@continuity C from P` | none | Creates continuity `C` whose view inherits `P`'s. |
| `@retract C` | Kernel statements | Removes those statements (matched on canonical text) from `C`. Replacing something is a retraction plus an addition in the same contribution. |
| `@supersedes N` | none | This contribution replaces contribution `N` entirely: all of `N`'s statements are retracted. |
| `@expect C` | Lines `atom.` or `not atom.`; terms are constants, unknowns, and `_` (in `not` lines only) | Things the contribution's artifacts rely on being true in `C` (section 8). |
| `@claims S in C standing X` | Entity declarations and ground facts over base predicates, no unknowns | A subjective claim set (section 6). `standing` is `accurate`, `mistaken` or `unsettled` and may be omitted (`unsettled`). |
| `@witness C` | `?u = v.` lines | Proposed values for unknowns this contribution declares in `C`. Optional. |
| `@proof C` | Proof certificates | Each is verified against `C`'s view. An invalid proof rejects the contribution. |
| `@artifact PATH stance narration` or `@artifact PATH stance in-world S` | none | A file under the contribution's `artifacts/` directory. `narration` means the artifact speaks as fact, so what it asserts must appear in the `@in` and `@expect` sections. `in-world S` means it is a document inside the world whose content is claim set `S`. |

## 4. Views

The view of continuity `C` at a state is: the system prelude; every sort, predicate, rule and constraint in force; and the entities, unknowns, facts and closures of `C` and of its ancestors, from contributions that are `active` or `stale`, minus retracted statements and minus the exclusions declared for `C` or for an ancestor of `C` below the continuity that holds the fact.

The system prelude declares `sort claimset.` and `pred claimset(claimset).`; for each claim set `S` in `C` the view contains `entity S : claimset.` and the fact `claimset(S).` World rules use ordinary predicates over these entities to say who holds a claim set, since when, and where they got it, and may constrain them like anything else.

Expectations are compiled into the view as constraints named `expect_<entry>_<index>`: `a.` becomes `constraint expect_N_i() :- not a.` and `not a.` becomes `constraint expect_N_i() :- a.` Violations of constraints with such names are **expectation failures**; all other violations are **world violations**.

A state is **consistent** when, for every continuity, a witness is stored under which the view has no world violations. No accepted state is ever inconsistent.

## 5. Incomplete knowledge

Four distinct things, never conflated:

1. **Silence.** A fact that is not in canon is unknown, not false. Predicates are open. A violation that depends on the absence of something open (the kernel's `open_absences` is not empty) is reported as `missing`: something required has not been recorded. Any other violation is a `contradiction`.
2. **Closure.** `closed p(alda, _).` states that the listed facts matching the pattern are all there are. Only then is absence itself knowledge, and only then can a proof rely on it.
3. **Bounded unknowns.** `unknown ?t : time in [300, 320].` or `unknown ?k : person in {a, b, c}.` A value exists and is not known. Imprecise dates are bounded unknowns; relative order is stated with `before`. The stored witness is evidence that a completion exists; it is not canon, and it is not shown. No command prints the value the witness gives any unknown, and no output may let it be inferred: base facts are shown with their unknowns; `query`, `brief`, `explain` and `why-not` leave out every answer that is `witness_dependent` and say only how many were left out and which unknowns they hang on; reports about claim sets and expectations use the same wording for every candidate value of an unknown. (The witness is recorded in each `verdict.json` so that `replay` can repeat the check; that file is an audit record, not an answer about the world.)
4. **Sealed unknowns.** `sealed` marks a deliberate mystery. See section 7 for who may touch it. For a sealed entity-valued unknown, the gate computes, before and after each contribution, which candidates are still feasible (a witness exists with that candidate). A contribution that eliminates a candidate is reported as narrowing the mystery and needs steward approval; one that eliminates every candidate is rejected.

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
- **Computed status.** For each content fact `f`, against the continuity `C` it lives in, the gate computes and reports:
  - `alleged`: `f` names an entity declared only inside the claim set. Canon has no such thing, so the fact can be neither entailed nor refuted.
  - `entailed`: `f` is in `C`'s model and that does not hang on a witness value. `proved` when a certificate is found; otherwise `checked`, which requires a justification that is not `witness_dependent`.
  - `refuted`: adding `f` to `C`'s view yields a world violation of kind `contradiction`. `proved` when a certificate for the violation is found; otherwise `checked`, which requires that the violation is not `witness_dependent`, or that it persists after a witness search.
  - `open`: none of the above. A fact that holds, or conflicts, only because of the value the stored witness happens to give an unknown is `open`, and the report says which unknown it hangs on. In particular a rumour that names one candidate of a sealed unknown is `open` whatever the witness contains.
  Status is always computed, never taken from the author, and recomputed whenever canon changes.
- **Declared standing.** `accurate` requires every content fact to be `entailed`; `mistaken` requires at least one to be `refuted`; `unsettled` requires nothing. Standing is enforced in the continuity the claim set was declared in. A mismatch there rejects the contribution, and a later change in canon that breaks a declared standing makes the contribution `stale`.
- **Inheritance.** A descendant continuity inherits its ancestors' claim sets (the entity, the `claimset` fact and the content) unless it excludes the `claimset` fact. Status is computed separately in each continuity that has the claim set, and may differ: a testimony that is `entailed` in the trunk can be `open` or `refuted` in a branch where the event never happened.
- **Artifacts.** An artifact with stance `in-world S` may assert only the content of `S`. Generated output (`query`, `brief`, `render`) never includes claim-set content unless asked for explicitly, and then always attributed to the claim set with its computed status.

## 7. Authority

The submitter's identity is supplied by the caller (`--as agent:NAME`, `--as steward:NAME`, `--as reviewer:NAME`, `--as owner`). Authenticating that identity is the job of whatever gateway runs the command; this version records it and enforces the rules below. Two identities are the same party when their `NAME` parts are equal, whatever the role prefix: `steward:juno` may not approve a contribution by `agent:juno`.

The gate computes each contribution's **class** from its content. The author cannot declare it. The class is the highest that any statement requires.

**Class A, accepted automatically when valid:**
- entity declarations; facts of existing predicates that are not `guarded`, match no closure and do not fall under class B or C below; `before` facts;
- unsealed unknown declarations and facts that use them;
- claim sets; expectations; proofs; artifacts.

**Class B, needs approval by a steward who is not the author:**
- new sorts and predicates, together with rules whose head predicate is new in the same contribution and constraints that are *anchored* on the new vocabulary. A constraint is anchored when it has a positive body atom that depends on a base predicate new in the same contribution and shares a variable with the rest of the body. An atom of a new derived predicate depends on a new base predicate only if every rule for it has a positive body atom that does. So a constraint can fire only where a fact of the new vocabulary says so; a zero-argument switch, or a new derived predicate that merely renames existing ones, does not anchor anything and makes the constraint class C;
- closures; facts of `guarded` predicates; facts matching an existing closure;
- facts of a *free exemption* predicate, whether or not it is marked `guarded`. A base predicate is a free exemption when some constraint depends on it negatively (directly, or through derived predicates, counting the parity of negations) and no constraint depends on it positively. Asserting such a fact can only switch constraints off and brings no obligation of its own: `unbound(bell_cardo).` exempts a bell from the ringing rule and nothing checks it. Predicates like `attended` or `left`, which other constraints also check, are not free exemptions;
- sealed unknown declarations; any fact or `before` fact that mentions a sealed unknown; any contribution that narrows a sealed unknown;
- new continuities and exclusions;
- retraction or supersession of facts, entities and unknowns (revisions), except an author superseding their own contribution when nothing else depends on it.

**Class C, needs approval by the owner:**
- a constraint that is not anchored on new vocabulary, or a rule whose head predicate already exists (a foundational rule: it changes what existing vocabulary means or allows);
- retraction or replacement of any rule, constraint, closure, sort or predicate, or of a `guarded` or `sealed` marking (a relaxation);
- resolving a sealed unknown: retracting a fact that mentions it, or its declaration; or adding a fact that may match (kernel specification 4.2, rule 2) an existing fact that mentions a sealed unknown, since stating `culprit(ev_burning, corin_vell).` beside `culprit(ev_burning, ?burner).` answers the mystery, or pre-empts it, without touching the unknown;
- any change to the system prelude.

A contribution that adds a constraint which accepted content violates is rejected at class B. At class C, with the owner's approval, it is treated as a revision (section 9): the new rule wins and the entries that violate it are quarantined.

A valid contribution of class B or C is stored under `pending/` and takes effect only when approved, at which point it is verified again against the current head. Reviewers get a **review packet** (`loreproof review-packet ID`): the statements by class with the reason for each, new predicates alongside existing predicates of the same signature or similar name (a new predicate that duplicates a constrained one is the simplest way around a constraint, and no formal check detects a synonym), new constraints with the existing predicates they reach and the number of current facts they touch (an anchored constraint still lets facts of the new predicate forbid things in the old vocabulary, which is usually the point and sometimes an abuse; the reviewer decides, and can require the new predicate to be `guarded`), and closures with what they would freeze. A steward's approval is an `attested` judgement and is recorded as such. A steward or the owner may reject a pending contribution of any class. A steward's approval of a class C contribution is recorded but does not release it, and the reply says that the owner's approval is still required.

## 8. Expectations and affected content

An expectation is something an artifact relies on. Expectations are how the system knows what depends on what.

- At submission, every expectation of the contribution must hold, or the contribution is rejected.
- An expectation must not hang on the value of an unknown that the contribution does not itself declare. If it holds, or fails, only because of what the stored witness happens to give someone else's unknown, the contribution is rejected with the unknowns named: canon leaves that open, so an artifact cannot rely on it. (Otherwise `@expect culprit(ev_burning, corin_vell).` would be recorded as holding whenever the witness happened to say so.) An expectation that hangs only on the contribution's own unknowns is allowed and constrains them: the witness search must find values that satisfy it.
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
loreproof unknowns WORLD [--in C]            every unknown with its domain, sealed marking, and the facts and `before` facts that mention it (never its witness value)
loreproof diff WORLD C                       what continuity C excludes from and adds to its parent
loreproof coverage WORLD                     what the rules do not constrain (see below)
loreproof attest WORLD N --artifact PATH --claims FILE --as reviewer:NAME
loreproof replay WORLD                       rebuild and re-verify from the log
```

`coverage` reports, mechanically, where the rules leave canon unprotected. The kernel guarantees only that no stated constraint is violated, so everything no constraint reaches is accepted without question. For each base predicate and each of its columns it lists the constraints that can fire on a fact of that predicate (directly or through derived predicates), and it lists separately: predicates no constraint reaches at all; free exemption predicates; predicates with a time column and an entity column where no constraint relates that time to anything else known about that entity; predicates for which no constraint forbids two facts that differ in only one column (a missing uniqueness rule is the commonest gap); and unknowns that no constraint mentions. It is a list of questions for whoever owns the rules, not a verdict.

`attest` records a blind review of one artifact. `FILE` holds the facts a reviewer extracted from the artifact without seeing the contribution's own sections. The gate compares them mechanically with what the contribution declared: each extracted fact is `covered` (asserted by the contribution, or in the model), `uncovered` (the artifact says something the contribution did not declare), or `conflicting` (adding it would be a contradiction). The result is stored with the assurance word `attested` and the reviewer's name. The extraction is a judgement; only the comparison is mechanical, and the output says so.

## 12. Deliberate limits of this version

- Identities are asserted by the caller, not authenticated.
- The guarantee is relative to the rules. A contribution that violates no stated constraint is accepted however implausible it is, including a second entity that duplicates an existing one under a new name. `coverage` shows where the rules are silent; it cannot show that they are adequate.
- One writer: submissions are verified and applied one at a time against the current head. Two contributions written against the same base are each verified against the head at the moment they are applied, so the second sees the first.
- Every check re-evaluates every continuity in full. There is no incremental evaluation.
- Narrowing is detected only for sealed entity-valued unknowns, not for sealed numeric ones.
- A violation that relies on the absence of a derived fact is always classed `missing`, even when every base predicate beneath that derived fact is closed. So a claim can be `refuted` only through rules that use no negation over derived predicates.
- Rules cannot invent values, so a state that persists over time is evaluated only at instants that some fact mentions. Worlds that need "what held at time T" for arbitrary T state the instants of interest as facts.
- No lifting from claim sets into canon, no nested claim sets, no inference inside a claim set.
- Witness search is bounded; `no witness found` is not a proof of inconsistency.
