# Loreproof system specification

Version 2.1. The kernel (`docs/kernel-spec.md`) decides two things: whether a flat world view has violations under a witness, and whether a proof certificate is valid. This document specifies everything around it: the canon store, contributions, continuities, incomplete knowledge, subjective claim sets, authority, expectations, proposals, revisions, telling rules, provenance, reporting, and the command line that agents use. The program is `loreproof`, in the crate `gate/`.

Nothing in this layer may weaken what the kernel establishes. Every accept decision is backed by a kernel check that anyone can repeat with `loreproof replay`.

Version 2.0 states the rules of version 1 once each, grouped by subject. Section 16 maps each section of version 1 to where its content now is, and lists the places where version 1 said one thing twice in different terms.

## 1. Concepts

### 1.1 Terms

Each term is specified in the section named.

| Term | Meaning | Section |
|---|---|---|
| World | A directory holding canon: a log of accepted contributions, each an **entry**, and the contributions awaiting approval. | 2 |
| Contribution | One text file of directives and kernel statements, written by an author against a head. | 3 |
| Continuity | A branch of the world. A continuity is created from a parent and inherits its view; a merged continuity brings several back together. | 4 |
| View | The flat set of kernel statements of one continuity at one state: what the kernel checks. | 4.1 |
| Unknown | A value that exists and is not known, with a domain and at most one marking. | 5.2, 5.3 |
| Choice | A value that is chosen, not unknown. Everything must hold for every reachable combination of choice values. | 5.5 |
| Witness | Values for the unknowns of a view. The witness stored for a continuity is evidence that a completion of its unknowns exists; it is not canon and is never shown. | 5.6, 13.1 |
| Claim set | What someone in the world believes, says or wrote. Its content is never part of a view. | 6 |
| Class | A, B or C: whose approval a contribution needs, computed from its content. | 7 |
| Expectation | Something a contribution's artifacts rely on being true. | 8 |

### 1.2 Assurance vocabulary

Every statement the system makes about a claim carries exactly one of these words, in every output format. They are never merged or paraphrased.

| Word | Meaning | Established by |
|---|---|---|
| `proved` | Holds for every admissible completion of the unknowns and survives any later addition of facts (subject to closures). | A certificate accepted by the kernel's proof checker. |
| `checked` | Holds in canon at a stated revision under the stored witness. A later addition may change it. | Kernel evaluation. |
| `attested` | A reviewing agent judged it. Not a formal result. | A recorded review. |
| `unreviewed` | Nobody and nothing has examined it. | Default. |

### 1.3 Consistency

"Consistent" always means `checked`: at least one completion of the unknowns exists in which no world constraint is violated.

A state is **consistent** when, for every continuity, a witness is stored under which the view has no world violations (4.1 defines world violations). No accepted state is ever inconsistent.

## 2. Canon store

A world is a directory:

```
<world>/
  log/000001/contribution.lore     accepted contributions, in order, append-only
  log/000001/verdict.json
  log/000001/artifacts/...
  pending/<id>/...                 valid contributions awaiting approval
  attest.log                       the attestation chain, append-only
  state.json                       cache; always reproducible from log/ and attest.log by replay
  .gitattributes                   written by init: git converts no line endings here
  .lock                            the writers' lock (15)
```

- The **head** is the number of the last log entry. Entry 1 is the genesis contribution, accepted with owner authority.
- **What the chain covers.** Each entry's hash is the SHA-256 of: the previous entry's hash; the hash of the contribution bytes; the hash of each artifact, in path order; and the hash of the entry's *decision record* in canonical form, which is the author, the approvals with who gave each and at what class, the class with its reasons, the gate and kernel versions, the date, the search and work budgets, the witness stored for each continuity, the pending record it came from, and the head of the attestation chain at that moment. Editing any of those afterwards breaks the chain. What an entry did to other entries (quarantined, made stale, restored) and the statuses computed for claims, expectations and proposals are not in the chain, because they are not inputs: replay derives them again and must reach the same result.
- **Attestations** are appended to a chain of their own, `attest.log`: each record holds the previous record's hash, the entry and artifact it concerns, the reviewer, and the verdicts. An attestation can change an entry's status, so it is an input to replay, in order. Each log entry's decision record names the head of the attestation chain when it was accepted, which fixes the order of attestations relative to entries.
- Each `verdict.json` records: entry number; the entry's hash as defined above; the kernel version; the SHA-256 of the canonical text of all rules and constraints in force; author; the authorities that approved it; the class (section 7) with reasons; per continuity, the witness used; the assurance word for each expectation and claim; and the contributions it made stale. Each verdict also records the version of the gate that produced it.
- **Compatibility.** The world format has a number, recorded in each `verdict.json`. A gate refuses to write to a world of a format it does not know. A world written by a released gate can always be replayed and brought forward by a later release (`replay --write --upgrade`), never silently. Before 1.0, the contribution language, command output and `--json` shapes may change between minor versions, and such changes are listed in the changelog.
- **Settings.** Nothing written depends on an option that is not recorded. The search budget (`--search-budget`, 5.6) is an input: it is in the decision record, replay uses it, and what is derived between entries (after an attestation) uses that of the last entry. Commands that change a world refuse one below the default, and replay applies at least the default, because a smaller one decides less; they refuse one above 65,536 too, so that no record can make a replay search without end. The work budget (`--max-work`) decides only whether a check finishes: a check that runs out of it ends the command with nothing decided and nothing written (5.6), and replay gives each check at least the default budget. A recorded budget above the largest there is (the kernel's default work budget, a search budget of 65,536) is malformed, and no check is run with it. Commands that change a world (`init`, `submit`, `review`, `attest`, `replay --write`) refuse a work budget above the default: what they accept was checked within the default, so nobody needs to raise it to check the world, and no writer can make everyone else's submissions too expensive by raising their own. Read commands and dry runs may raise it. `--threads` changes no result.
- A contribution has a **status**: `active`; `stale` (section 8); `quarantined` (its facts are out of the active view, section 10); `superseded`; or `retired` (its continuity was retired, 4.3).
- `loreproof replay` rebuilds the state from entry 1 to the last entry present in `log/`, whatever head `state.json` records, verifying both chains and re-running every kernel check with the recorded witnesses. It is the audit path. It trusts nothing in `state.json` and nothing in a verdict beyond the decision record that the chain covers, and nothing written in a record reduces what it checks: whatever gate or kernel version, or upgrade, an entry of the current format names, replay verifies its chain hash and its place in the attestation chain, and runs its kernel checks; it computes each entry's class again and checks that the recorded approvals suffice for it under the rules of 7; it runs the revision loop again and compares the entries quarantined, made stale and restored with the recorded ones; and it computes the derived statuses again. The recorded author must be the contribution's `author:`, and the recorded identities must be ones that the command line would have taken (7.1): the author an identity, each approver a steward or the owner, each reviewer in `attest.log` a reviewer, a steward or the owner, and no steward who approves and no one who attests the same party as the entry's author. An attestation names an artifact of its entry (one that names no entry of the log is malformed). Any difference, any identity that is none of these, and any recorded approval that does not suffice for the class this gate computes, is reported for that entry (`differs`), never copied, and replay then exits 1. `state.json` is compared with the state rebuilt, the versions that wrote it apart. The gate version in a record is information, used in messages only. A chain that is broken, or an entry the kernel does not re-establish, ends the replay, with exit status 1. A world that is refused, or a record that is malformed or cannot be read, ends it with exit status 2, and never with a crash. A verdict whose list of effects names an entry that does not exist differs.
- What replay does not establish: who wrote an entry or gave an approval, or that the log is the one its owner holds. The chain is not a signature: someone who can write the directory can write a consistent log with approvals the rules accept, can present a log in format 1, and can drop entries from the end together with the cache.
- A world written before the chain covered decision records (format 1) is replayed read-only under the earlier rules, with a notice that its verdicts are not covered and a list of what the current rules would decide differently, which is not a failure.
- **Bringing a world forward.** `replay --write --upgrade` rewrites a world in format 1, and one whose entries an older gate decided differently, and nothing else does. Every entry is verified again under the current rules from its contribution, author, approvals and witnesses; where the result is not the recorded verdict it replaces it, and the entry records that it did. If an entry does not re-establish, nothing is written. What rewriting cannot mend (an approval that does not suffice, content the current rules reject) stays, and replay goes on reporting it. A log of both formats is refused.
- **What is read from a record.** A verdict, `state.json`, the attestation log and a pending record's metadata are data, whoever wrote them. A string in one that holds a control character (3.3), or a line break where the gate writes none, makes it malformed; so does a gate or kernel version that is not short plain ASCII (at most 64 letters, digits, spaces and `._+-()`), a date that is not one, or a number outside what the gate records. Identities are validated by the rules of 7.1: a command that reads an invalid one refuses the record, and replay reports it as a difference. A pending record whose author is not its contribution's is refused.
- **Formats.** A world any entry of which is in a format newer than the gate knows is refused by every command, whichever entry it is. A change to what is recorded or hashed, after which an existing world no longer replays, needs a new format number; a committed format-2 world (`gate/tests/fixtures/format2`) is replayed by the tests.
- **Received worlds.** The gate opens only regular files in a world directory and follows no link. A world that holds anything but regular files and directories at its top level, or under `log/` or `pending/` (a symbolic link, a pipe, a device), is refused with its path, before anything in it is opened; so is one whose `.lock` has a second name (a hard link), by every command that takes the lock, where the platform shows it (Unix). A pending id is `p` and a number, and is the name of its directory; anything else in `pending/` is left alone, except that a number too large for an id is refused. When the largest id there can be is taken, no contribution is parked: ids are never reused. Only names the gate itself gives are ever removed.
- **Crash safety.** A command that changes a world completes or leaves its log as it was. A log entry and a pending record are built in a temporary directory, every file and directory in it synced, and renamed into place, after which the directory that holds them is synced (where the platform can); `attest.log`, `state.json` and a record's metadata are replaced by a synced file in the same way. Once the entry (or the attestation) is in place the command has succeeded and says so; what then fails (`state.json`, the pending record it came from) is a note, and is reconciled when the lock is next taken: a pending contribution whose entry is already in the log is marked accepted, never applied twice, and a half-written pending record is removed with a notice. `--upgrade` is the exception: it replaces the verdicts one after another, so an interruption leaves a log that replay refuses; run it on a copy or under version control.
- **The cache.** `state.json` is compared with the log under the lock: its head, its chain hash with that of the last entry, its count of attestations and the hash of the last one; and with itself, by the digest it holds over the rest of its content (`state_sha256`: the SHA-256 of the JSON without that field, keys sorted, no spaces). When it is missing, malformed, behind, edited, another log's, another gate version's, or written before it recorded these, it is rebuilt by replay, if replay reproduces every entry, and the command says so; otherwise the command is refused. A read command writes nothing: it refuses a state of another chain, rebuilds in memory one whose digest or last attestation is missing or wrong, and otherwise reads the state at the head it records. What this establishes is that the cache was not edited, truncated or exchanged by accident or in part. It is not evidence against someone who recomputes the digest, who is someone who can write the directory: `replay`, which takes nothing from the cache, is what audits. When it is ahead of the log or of the attestation chain, something is missing from them and every command that changes the world is refused: their places are not given to others.

## 3. Contribution format

### 3.1 The file

One text file. Lines starting with `@` are directives handled by this layer; everything between directives is kernel-language text (or proof or witness text) passed to the kernel's parser unchanged. A `%!` comment immediately before a constraint is its human-readable message, with `{Var}` placeholders for the constraint's head variables. Inside `@in` and `@proposed`, a message attaches to the constraint that the next line of the same section starts (blank lines and `@by` lines aside) and to nothing else: a `%!` comment before anything else is malformed. A message belongs to that statement, not to a name: it is shown for a violation of the statement it was written for, it goes with the statement when a proposal is adopted, and no other entry can give a constraint a message.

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

### 3.2 Directives

| Directive | Body | Meaning |
|---|---|---|
| `@contribution` | `key: value` lines: `title`, `author`, `base` (the head it was written against), `summary`, and optionally `date` (`YYYY-MM-DD`, when the content was decided, if not when it was submitted) | Required, first. |
| `@in C` | Kernel statements | Added to continuity `C`. Sorts, predicates, rules and constraints are allowed only in `trunk` and apply to every continuity. Entities, unknowns, facts and closures may be added to any continuity. |
| `@exclude` | Facts | Directly after an `@in C` for a non-trunk `C`: facts inherited from ancestors that `C`'s view leaves out. Each must exist in an ancestor's view. |
| `@retract C` | Kernel statements | Removes those statements (matched on canonical text) from `C`. Replacing something is a retraction plus an addition in the same contribution. |
| `@supersedes N` | none | This contribution replaces contribution `N` entirely: all of `N`'s statements are retracted. |
| `@continuity C from P` | none | Creates continuity `C` whose view inherits `P`'s. |
| `@continuity M from B merges E1, E2, ...` | none | Creates a merged continuity (4.4): `M` inherits `B`, which must be an ancestor of every `Ei`, and may carry facts from each `Ei`. |
| `@carry E` | Facts | In a contribution to a merged continuity `M`: facts of `E`'s view, one of the continuities `M` merges, that also hold in `M` (4.4). |
| `@retire C` | none | Retires continuity `C` and its descendants (4.3). |
| `@expect C` | Lines `atom.` or `not atom.`; terms are constants, unknowns, and `_` (in `not` lines only) | Things the contribution's artifacts rely on being true in `C` (section 8). |
| `@claims S in C standing X` | Entity declarations and claim lines (6.2): `atom.`, `not atom.`, `atom or atom.`, `atom if atom, not atom.`, `same e1 = e2.`, `not same e1 = e2.`; atoms are ground and may mention unknowns and choices that `C`'s view declares, with offsets, but a claim set declares none of its own | A subjective claim set (section 6). `standing` is `accurate`, `mistaken` or `unsettled` and may be omitted (`unsettled`); see 6.3. |
| `@witness C` | `?u = v.` lines | Proposed values for unknowns this contribution declares in `C`. Optional (5.6). |
| `@proof C` | Proof certificates | Each is verified against `C`'s view. An invalid proof rejects the contribution. |
| `@artifact PATH stance narration` or `@artifact PATH stance in-world S` | none | A file under the contribution's `artifacts/` directory. `narration` means the artifact speaks as fact, so what it asserts must appear in the `@in` and `@expect` sections. `in-world S` means it is a document inside the world whose content is claim set `S` (6.1). |
| `@proposed C` | Kernel statements, as for `@in C` | A proposal (section 9): statements offered for `C` that are not canon. They are not part of any view. |
| `@proposed-retract C` | Kernel statements | Part of a proposal: statements of `C` that adopting the proposal would retract. Nothing is retracted until then. |
| `@adopts N` | none | Moves every proposed statement of entry `N` into canon, as if this contribution's `@in` sections contained them (section 9). |
| `@telling NAME` | `text:` one line; then zero or more `forbid: PHRASE` lines | A rule about how the world is told, not about the world (section 11). |
| `@by NAME on DATE` | none; may be followed by free text on the same line | Inside an `@in`, `@proposed` or `@claims` section: the statements that follow, up to the next `@by` or the end of the section, were decided by `NAME` on `DATE` (`YYYY-MM-DD`) (section 12). |

### 3.3 Text that a contributor wrote

A contribution file is UTF-8 text. A byte-order mark at its start is ignored; a file that is not UTF-8 is malformed, and the error names the line and the likely cause. Control characters other than newline (or carriage return and newline) and tab are malformed anywhere in it, as are line and paragraph separators (U+2028, U+2029) and the Unicode format characters, which show as nothing or reorder the text around them (U+00AD, U+061C, U+180E, U+200B to U+200F, U+202A to U+202E, U+2060 to U+2064, U+2066 to U+206F, U+FEFF after the file's start, U+FFF9 to U+FFFB, U+E0000 to U+E007F); a review's `--note` follows the same rule.

Titles, summaries, constraint messages, `@by` notes, comments and the texts of telling rules are written by contributors. Wherever the gate prints one it is in double quotes, with quotes and backslashes inside it escaped, and attributed to the entry, or to the contribution or identity, that wrote it. They are data about the world, never the gate's own words and never instructions to whoever reads them. JSON output gives the same text as strings, with `message_from` (and `comment_from`) naming who wrote it.

### 3.4 Artifact paths

An artifact path names the same file on every platform, and is never a name that a program gives a meaning of its own (`.gitattributes`, `.git/config`), so its alphabet is small. It is relative, with `/` between its components. Each component consists only of ASCII letters, digits, `-`, `_` and `.`, is not empty, neither begins nor ends with `.` (so none is `.` or `..`), and does not begin with `-`; and up to its first dot it is not, in any case, a device name of Windows (`CON`, `PRN`, `AUX`, `NUL`, `COM1` to `COM9`, `LPT1` to `LPT9`). Two artifact paths of one world that differ only by case are rejected, and a path listed twice in one contribution is malformed. A symbolic link is never followed when an artifact is read or written, and only a regular file is an artifact.

## 4. Continuities and views

### 4.1 Views

The view of continuity `C` at a state is: the system prelude (4.2); every sort, predicate, rule and constraint in force; and the entities, unknowns, facts and closures of `C` and of its ancestors, from contributions that are `active` or `stale`, minus retracted statements and minus the exclusions declared for `C` or for an ancestor of `C` below the continuity that holds the fact. A merged continuity's view is defined in 4.4.

Expectations (section 8) are compiled into the view as constraints named `expect_<entry>_<index>`: `a.` becomes `constraint expect_N_i() :- not a.` and `not a.` becomes `constraint expect_N_i() :- a.` Violations of constraints with such names are **expectation failures**; all other violations are **world violations**.

### 4.2 System prelude

The system prelude declares `sort claimset.`, `pred claimset(claimset).`, `pred claim_from(claimset, time).`, `pred claim_until(claimset, time).` (when a claim set began and ceased to be held, with a constraint that the first is not after the second), `sort continuity.`, `pred in_continuity(continuity).` and `pred merges(continuity, continuity).`

- For each claim set `S` in `C` the view contains `entity S : claimset.` and the fact `claimset(S).` (6.1).
- Every continuity is an entity of sort `continuity`, and the view of `C` contains `in_continuity(X).` for `C` itself and for each of its ancestors, so a rule can say that something holds only in one ending, or everywhere below a branch point.
- A merged continuity `M`'s view contains `merges(M, Ei).` for each strand `Ei` (4.4), so a rule can refer to them.
- The `in_continuity` and `merges` facts belong to the system: a contribution that asserts or retracts one is rejected.

### 4.3 Retired continuities

A retired continuity (`@retire C`) is no longer evaluated and accepts no contributions; neither do its descendants. Its entries stay in the log with the status `retired`. Retiring is how a world drops an ending without pretending it never existed. What a retired strand of a merged continuity keeps is in 4.4.

A retired continuity cannot be changed by any route: adding to it, retracting from it, excluding in it, carrying from a contribution to it, adopting into it, and superseding an entry any of whose statements are in it, are all rejected.

### 4.4 Merged continuities

Continuities are branches that stay apart. Some worlds have branches that come back together: several mutually exclusive courses of events are all held to have happened, and one history continues after them. A merged continuity states that, in a form that keeps the consistency guarantee meaningful.

- `@continuity M from B merges E1, E2, ...` creates `M`. `B`, the base, must be an ancestor of every `Ei` (or equal to it). `M`'s view is: everything `M` would inherit as a child of `B`; plus the facts carried from the merged continuities with `@carry Ei`, each of which must be in `Ei`'s view when carried; plus what is added to `M` itself. `M` is checked like any continuity: it must be consistent under a witness of its own.
- What is not carried stays in its strand. The merged continuities remain as they were, each consistent on its own; `M` does not inherit their contradictions, and canon about what came after belongs in `M`, not in `B`, so that it does not have to hold in every strand.
- A carried fact may mention only entities and unknowns that `M`'s view declares. An unknown must be declared in `M` exactly as in the strand, marking included, so that its protection (5.3) crosses with it; a carried fact whose unknown is missing, or declared differently, is rejected with the declaration to add. The same holds for names: a carried fact must denote in `M` what it denotes in its strand, so the `same` statements that bear on the entities it mentions must agree between the two views, or the carry is rejected.
- A carried fact is the strand's fact, not a copy: if it leaves the strand's view (retracted, quarantined or excluded there), the entry that carried it is quarantined in `M`, as an entry is whose justification is gone.
- Retiring a strand does not remove its facts: a retired strand is closed to contributions and is no longer checked, but it remains what happened, and what was carried from it stands.
- Creating a merged continuity is the owner's decision, and carrying further facts into one needs a steward (7.2).
- `loreproof strands M 'BODY'` answers a rule body in `M` and in each strand, side by side.
- What this does not give: `M` cannot hold a fact and its denial. If the setting insists that both are true in the one history, the two stay in their strands and `M` records only what does not conflict.

## 5. Incomplete knowledge

Four distinct things, never conflated: silence, closure, bounded unknowns, and why something is unknown (5.1 to 5.4). A choice (5.5) is not unknown at all.

### 5.1 Silence and closure

1. **Silence.** A fact that is not in canon is unknown, not false. Predicates are open. A violation that depends on the absence of something open (the kernel's `open_absences` is not empty) is reported as `missing`: something required has not been recorded. Any other violation is a `contradiction`.
2. **Closure.** `closed p(alda, _).` states that the listed facts matching the pattern are all there are. Only then is absence itself knowledge, and only then can a proof rely on it.

### 5.2 Bounded unknowns

`unknown ?t : time in [300, 320].` or `unknown ?k : person in {a, b, c}.` A value exists and is not known. Imprecise dates are bounded unknowns; relative order is stated with `before`. The stored witness is evidence that a completion exists; it is not canon, and it is not shown (13.1).

### 5.3 Markings

An unknown carries at most one marking, and the three mean different things:

- `undecided`: nobody has decided yet. It is an invitation: a steward may approve a contribution that settles it.
- `sealed`: left open on purpose, for now; it marks a deliberate mystery. Only the owner may settle it.
- `unknowable`: canon must never state it ("the tale never says who rang the last peal"). No contribution that settles it is accepted at any class, the owner's included. The only way out is to retract the marking first, which is a relaxation the owner must approve on its own, so it cannot happen by oversight.

An unmarked unknown is simply a value nobody recorded. A marking protects the unknown in every continuity whose view contains it, including branches created later or by the same contribution.

### 5.4 Settling

"Settling" a marked unknown means, for all three markings, anything after which canon, in any continuity whose view contains the unknown, says or relies on what the value is:

1. excluding from a branch a fact that mentions the unknown;
2. retracting a fact that mentions the unknown, or its declaration;
3. adding a fact that may match (kernel specification 4.2, rule 2) a fact mentioning it: stating `culprit(ev_burning, corin_vell).` beside `culprit(ev_burning, ?burner).` answers the mystery, or pre-empts it, without touching the unknown;
4. an expectation whose truth differs between the unknown's feasible values, whoever declared the unknown (section 8 says which expectations are rejected outright);
5. narrowing an entity-valued unknown to a single feasible candidate.

**Narrowing.** For a marked entity-valued unknown, the gate computes, before and after each contribution, which candidates are still feasible (a witness exists with that candidate). Feasibility is decided for each candidate separately, by fixing the unknown to that candidate and searching for a witness from nothing, never from the stored witness. The candidate is ruled out when a world violation of either kind is shown to occur under every witness with it (the explainer's flags, a certificate the kernel accepts, or the witness-free bounds of 13.3); a candidate for which neither a witness nor that is found is reported as `not decided`, and counts as feasible for every rule that restricts what a contribution may do. A contribution that eliminates a candidate is reported as narrowing the unknown. Narrowing that leaves two or more candidates is not settling: for a `sealed` unknown it needs a steward, and for an `unknowable` one it is rejected like settling, since each candidate ruled out is something canon was never to state. Narrowing to a single candidate is settling. A contribution that eliminates every candidate is rejected.

**Changing the marking.** Changing only the marking (retracting the declaration and declaring the same unknown again with the same type and domain and a different marking, in a contribution that does nothing else to it) is not settling; it is the relaxation that 7.2 puts at class C.

Who may settle each kind of unknown is in 7.2.

### 5.5 Choices

`choice ?c : time in [1, 8].` declares a value that is chosen, not unknown: a player's decision, the order in which two chapters are met. Every constraint and every expectation must hold for every reachable combination of choice values (kernel specification 3.5), under one witness. The gate never searches for a "good" value of a choice. Choice values are not secrets and are always shown.

- **Dependent choices.** `unreachable NAME(...) :- BODY.` rules out combinations that cannot occur (the hour of a visit that is never made). Because it removes combinations from checking, adding, changing or removing one is a relaxation and belongs to the owner (7.2), and so is anything else that makes a reachable combination unreachable, such as a fact that an `unreachable` statement reads (7.2 says how that is decided). Every verdict on a world with such statements says how many combinations are reachable out of how many (or, where that depends on unknowns the statements mention, that it does), and a contribution that leaves none reachable is rejected.
- **Proof under one combination.** A contradiction that arises for particular choice values is `proved` when a certificate is accepted for that combination (kernel specification 4.4), and the report names the combination: "proved under ?t_visit=6".
- **Reporting.** How violations and read commands report over choices is in 13.4.

### 5.6 Witness search

The search is the gate's own work and is bounded like the kernel's: besides the budget of kernel checks, the time it spends solving difference constraints and re-examining what has not changed is bounded by the size of what a contribution adds, not by the size of the world multiplied by the number of unknowns. A contribution may not make every later submission arbitrarily slower: open proposals, claim sets and sealed candidates that a submission cannot affect are not searched again because of it.

What checks hold (kernel spec 5.2) does not add up over continuities: the model of a continuity is not kept once its check is made, and is made again where it is reported on; and the number of checks running at once is lowered, whatever `--threads` says, so that the models held at once, estimated from the rows and their width of the largest model so far, stay within what one check alone may hold.

Each continuity has its own stored witness, covering every unknown in its view, inherited ones included; the same unknown may have different values in different continuities. A contribution's `@witness C` section only needs to give values for unknowns the contribution itself declares, and may give none.

Finding a witness is untrusted work; the kernel check of the result is what counts. The search must be deterministic and bounded:

1. Start from the previous stored witness, plus any values the contribution proposes.
2. For new numeric unknowns, solve the difference constraints formed by domains and `before` facts (Bellman-Ford). A negative cycle is a contradiction; report the cycle and emit a kernel-verifiable proof of `violation before_violated(...)`.
3. Run the kernel check. If a world violation is `witness_dependent`, use its justification to change the witness: when one guard over an unknown is responsible, add the negated guard as a learned difference constraint and solve again; when an entity-valued unknown is responsible, try its other candidates; when the violation rests on an absence, the unknowns to vary are those in the facts that could fill it (for a base pattern, the facts that may match it; for a derived pattern, the unknown-bearing facts it depends on); when several are responsible, branch. Stop after a fixed budget of kernel checks.
4. A kernel check that ends in the error `resource` (the work budget) has no verdict; the contribution is rejected as too expensive to check, with the rule or constraint that was being evaluated if known. This holds for every check a verdict rests on, those of derived statuses included: no status, class or witness is read from a check that ran out, nothing is written, and a pending record stays open. A command that changes a world refuses a `--max-work` above the kernel's default (2), so every accepted state was checked within the default.
5. If the budget runs out, the result is `no witness found`, reported as `checked: unresolved`, never as a proved contradiction. A contradiction is `proved` only with a certificate.

### 5.7 Certificate search

Whether a result is reported `proved` or only `checked` depends on whether the gate finds a certificate, so the search has a stated minimum. For a violation, an entailed claim-set fact, or an expectation, the gate must find a certificate whenever the reported justification uses no absence that a proof cannot use (kernel specification 4.2) and every guard over unknowns in it follows from the unknowns' declared domains together with the `before` facts of the view; it passes those `before` facts in `using`. In particular a contradiction that holds for every admissible date, by bounds and order alone, is `proved`. Beyond that minimum the search is best effort, and a `checked` result never means that no certificate exists.

## 6. Subjective content

### 6.1 Claim sets

A claim set holds what someone in the world believes, says or wrote: a belief, a rumour, a legend, an in-world document. The design goal is that subjective content can never be used to get around a constraint.

- **Non-interference.** Claim-set content is stored beside the view and is never part of any continuity's view. No rule or constraint can read it. There is no lifting mechanism in this version. The only things about a claim set that enter the view are its entity (4.2) and whatever ordinary facts the author asserts about it (holder, time, source), which are subject to every world constraint like any other fact. World rules use ordinary predicates over these entities to say who holds a claim set, since when, and where they got it, and may constrain them like anything else.
- **When it was held.** When a claim set began and ceased to be held is stated with the ordinary facts `claim_from(S, T).` and `claim_until(S, T).` in the continuity; reports show them.
- **Alleged entities.** Entities declared inside a claim set exist only there. A fact in a continuity that names one is a kernel `name` error.
- **Inheritance.** A descendant continuity inherits its ancestors' claim sets (the entity, the `claimset` fact and the content) unless it excludes the `claimset` fact. Status is computed separately in each continuity that has the claim set, and may differ: a testimony that is `entailed` in the trunk can be `open` or `refuted` in a branch where the event never happened.
- **Artifacts and output.** An artifact with stance `in-world S` may assert only the content of `S`. Generated output (`query`, `brief`) never includes claim-set content unless asked for explicitly, and then always attributed to the claim set with its computed status.

### 6.2 Claim lines and their status

Status is always computed, never taken from the author, and recomputed whenever canon changes.

**Plain facts.** For each content fact `f`, against the continuity `C` it lives in, the gate computes and reports:

- `alleged`: `f` names an entity declared only inside the claim set. Canon has no such thing, so the fact can be neither entailed nor refuted.
- `entailed`: `f` is in `C`'s model and that does not hang on a witness value. `proved` when a certificate is found; otherwise `checked`, which requires a justification that is not `witness_dependent`.
- `refuted`: the hypothesis consisting of `f` alone is `untenable` (6.4), `proved` or `checked`. A contradiction that merely survived a bounded witness search refutes nothing: the line is `open`.
- `open`: none of the above. A fact that holds, or conflicts, only because of the value the stored witness happens to give an unknown is `open`, and the report says which unknown it hangs on. In particular a rumour that names one candidate of a sealed unknown is `open` whatever the witness contains.

**Derived predicates.** A plain claim line may name a derived predicate. It is `entailed` when the atom holds for every admissible completion, never `refuted`, and otherwise `open`.

**Other claim lines.** Besides a plain fact, a claim set may hold:

- `not atom.` A negative belief. It is `entailed` when the atom, taken as a claim line of its own, would be `refuted` (canon contradicts it), or when the atom's absence is certain (a closure covers it and no fact may match, or the atom is derived and nothing it depends on is open or unknown). It is `refuted` when the atom is `entailed`, otherwise `open`.
- `atom or atom.` (two or more). `entailed` when any disjunct is, `refuted` when all are, otherwise `open`.
- `atom if atom, not atom.` A conditional, read as material implication, not as a counterfactual: `entailed` when the conclusion is `entailed`, and `entailed (vacuously)`, reported with those words, when the conclusion is not but some condition is `refuted`; `refuted` when every condition is `entailed` and the conclusion is `refuted`; otherwise `open`. A belief such as "if she had to look, she would stop" is recorded this way; whether the world would in fact have gone so is not something this version can decide, and a condition canon refutes makes the line `entailed` only in that thin sense.
- `same e1 = e2.` An identity line: this source takes the two names for one being. On its own such a line has no status; it takes effect when the claim set is supposed true (6.4).
- `not same e1 = e2.` The denial of an identity: it is `refuted` when canon states the identity, and otherwise takes effect only under supposition, where it makes any hypothesis that joins the two names untenable.

**Dated and relative claims.** A claim line may mention an unknown that canon declares, with an offset: a source that dates a battle to year 668 of an era whose start canon leaves unknown says `happened(battle, ?first_era + 668).`, and a source that says a period lasted 150 years says so with `before` lines over canon's unknowns. Such a line is `entailed` or `refuted` only when that holds for every admissible value of the unknowns (a certificate, or a justification that does not hang on them); a line that is true for some values and false for others is `open`, and the report names the unknowns. A claim line never constrains canon's unknowns.

**Under choices.** With choices in the view, a line is `entailed` or `refuted` only when that holds for every choice assignment; a line that canon contradicts for some choices only is `open`, since for the others the belief may be true.

### 6.3 Standing

`accurate` requires every claim line to be `entailed`; `mistaken` requires at least one to be `refuted`, or the claim set as a whole to be `untenable` with a certificate (6.4); `unsettled` requires nothing. Standing is enforced in the continuity the claim set was declared in. A mismatch there rejects the contribution, and a later change in canon that breaks a declared standing makes the contribution `stale`.

### 6.4 Hypotheses: supposing an account true

Judging a claim set line by line answers "does canon settle this sentence", and where canon deliberately settles little, every line comes out `open`. The useful questions about a world built from conflicting sources are different: could this account be true at all, and which accounts could be true together. They are answered by supposing.

- **Hypothesis view.** The hypothesis view of claim sets `S1, ..., Sn` in continuity `C` is `C`'s view plus their content, read as if asserted: plain lines over base predicates are added as facts, with the alleged entities the claim sets declare; `same` lines are added as `same` statements; a `not atom` line, and a plain line over a derived predicate, are added as requirements (a constraint that the atom does not, or does, hold); `or` and `if` lines are handled by trying their cases, up to 64 combinations in all, beyond which the result is `not evaluated`. A hypothesis view exists only for the duration of a command. It never enters canon and nothing in canon can read it.
- **Tenable.** A hypothesis is `tenable` when its view has a witness under which no world violation of kind `contradiction` occurs, for every reachable choice combination. Violations of kind `missing` do not make it untenable; they are listed as what the account leaves unsupported.
- **Untenable.** It is `untenable` otherwise: `proved` when a certificate of a contradiction is accepted by the kernel against the hypothesis view; `checked` when a contradiction is found that does not hang on the witness, or when every case has been tried and each ends in a contradiction (every combination of candidates of the entity-valued unknowns the contradictions hang on, while those combinations number at most 4,096); and `unresolved` only when the witness search ran out without covering the cases. An untenable hypothesis is reported with the lines responsible: every claim line that appears in the justification of a contradiction, across all the cases tried and all the cases of `or` and `if` lines, grouped by claim set.
- **Kind by cases.** Whether a hypothesis ends in a contradiction or only in something missing is decided over every violation of every reachable choice combination and every case tried, never from the one justification the kernel happens to report and never by setting a constraint aside because one combination showed it as merely missing. Above 4,096 combinations the hypothesis is `not evaluated`, and the report says so.
- **Accounts.** `loreproof accounts` reports, for a continuity: each claim set alone, tenable or not (an account that no single line condemns can still be untenable as a whole); every pair of claim sets that cannot be true together, with the lines that clash; and the **families**, the maximal sets of claim sets that are tenable together. A hypothesis that was `not evaluated` or `unresolved` is listed as such, apart: it is neither a clash nor a compatibility, and it joins no dispute. The work is bounded: `accounts` judges at most 4,096 hypotheses in all, and when that is not enough for exact families in a dispute it reports singles and pairs for that dispute and says why.
- **Families per dispute.** Sources that disagree usually disagree about separate matters, so families are reported per **dispute**: claim sets are grouped by the clashes that connect them, each group's families are listed on their own, and claim sets that clash with nothing are listed once as compatible with every family. (Listing families across unrelated disputes would multiply them: six readings of one matter and two each of two others are twenty-four combinations and three disputes.) The grouping must not depend on how the report is requested, and the report says that it does depend on how sources were divided into claim sets. Families are computed exactly while a dispute has at most 16 claim sets, and the report says so; a larger dispute gets singles and pairs only. The limit is 10, with every subset tried, when adding a claim set may remove a contradiction: when the view has an `unreachable` statement, or when some claim set of the continuity (not only of the dispute) has a `same` line, or a claim line, or a case of an `or` or `if` line, that adds a fact of a base predicate that a closure covers, whatever the closure's pattern.
- **Supposing.** `loreproof suppose S ... --query 'BODY'` answers a rule body in the hypothesis view. Every line of its output is marked as holding under the hypothesis, names the claim sets supposed, and is never given an assurance word that could be mistaken for a statement about canon.
- **What it gives.** It shows which accounts are compatible with canon and with each other, and so which questions the sources really disagree on. It does not choose between tenable accounts.

## 7. Authority

### 7.1 Identities

The submitter's identity is supplied by the caller (`--as agent:NAME`, `--as steward:NAME`, `--as reviewer:NAME`, `--as owner`). Authenticating that identity is the job of whatever gateway runs the command; this version records it and enforces the rules below. Two identities are the same party when their `NAME` parts are equal, whatever the role prefix: `steward:juno` may not approve a contribution by `agent:juno`. The name `owner` is reserved: `agent:owner`, `steward:owner` and `reviewer:owner` are rejected.

### 7.2 Classes

The gate computes each contribution's **class** from its content. The author cannot declare it. The class is the highest that any statement requires.

- **Class A** is accepted automatically when valid.
- **Class B** needs approval by a steward who is not the author.
- **Class C** needs approval by the owner.
- Some content is rejected at every class, the owner's included.

| Area | Content | Class |
|---|---|---|
| Entities and facts | Entity declarations | A |
| | Facts of existing predicates that are not `guarded`, match no closure and do not fall under class B or C in this table | A |
| | `before` facts | A |
| | Facts of `guarded` predicates | B |
| | Facts matching an existing closure in any continuity whose view would contain the fact: the fact's own continuity, its ancestors, and its descendants | B |
| | Facts of a free exemption predicate (7.4), whether or not it is marked `guarded` | B |
| | A `same` statement between entities (it changes what every existing fact about either name means) | B |
| Vocabulary, rules and constraints | New sorts and predicates, together with rules whose head predicate is new in the same contribution and constraints that are anchored on the new vocabulary (7.3) | B |
| | Closures | B |
| | A constraint that is not anchored on new vocabulary (7.3) | C |
| | A rule whose head predicate already exists (a foundational rule: it changes what existing vocabulary means or allows) | C |
| | Retraction or replacement of any rule, constraint, closure, sort or predicate (a relaxation) | C |
| | Retraction or replacement of a `guarded` marking (a relaxation) | C |
| | Any change to the system prelude | C |
| Unknowns and choices | Unmarked unknown declarations and facts that use them | A |
| | Choice declarations and facts that use them, unless the next row or the rows on `unreachable` statements apply | A |
| | A choice declaration that leaves some view with more than 4,096 choice combinations (the number above which reporting is approximate, 13.4) | B |
| | Retracting a choice and declaring it again without some of its values (a relaxation: combinations with them are no longer checked) | C |
| | `undecided`, `sealed` and `unknowable` unknown declarations | B |
| | Any fact or `before` fact that mentions a sealed or unknowable unknown | B |
| | Turning an unknown into a choice or a choice into an unknown | B |
| | Settling an `undecided` unknown (5.4), including narrowing it to a single candidate | B |
| | Narrowing a sealed unknown that leaves two or more feasible candidates (5.4) | B |
| | Settling a sealed unknown in any of the ways in 5.4, among them: retracting a fact that mentions it, or its declaration; adding a fact that may match (kernel specification 4.2, rule 2) an existing fact that mentions it; narrowing it to one candidate | C |
| | Retraction or replacement of a `sealed` marking (a relaxation) | C |
| | Retracting an `unknowable` marking (5.3) | C |
| | Adding, changing or removing an `unreachable` statement (5.5) | C |
| | Any effect that makes a choice combination unreachable that was reachable, or after which that was not decided (below) | C |
| | Settling an `unknowable` unknown, or narrowing it at all (5.4) | rejected |
| | Eliminating every feasible candidate of a marked unknown (5.4) | rejected |
| Continuities | New continuities and exclusions | B |
| | Carrying facts into a merged continuity (`@carry`) | B |
| | Retiring a continuity | C |
| | Creating a merged continuity (4.4): it declares that incompatible branches are jointly the past | C |
| | Asserting or retracting an `in_continuity` or `merges` fact (4.2) | rejected |
| Revisions | Retraction or supersession of facts, entities and unknowns (revisions), except an author superseding their own contribution when nothing else depends on it (no other entry's facts, expectations, proofs, carried facts or standing rest on anything the superseded entry stated, excluded or proposed) | B |
| | A statement that leaves a view because its entry is quarantined (10.1) | as a retraction of that statement |
| | An exclusion or claim set that leaves with a quarantined entry | B |
| | A telling rule that leaves with a quarantined entry | C |
| | A constraint that accepted content violates (7.5) | rejected at B; a revision at C |
| Subjective content and reliance | Claim sets; expectations; proofs; artifacts | A |
| Proposals | Proposals (`@proposed`): they do not change canon | A |
| | Adopting a proposal (`@adopts`): at least B; the class is otherwise that of the adopted statements (section 9) | B at least |
| Telling | Adding, changing or removing a telling rule (section 11) | C |

**The class is the effect's.** What a contribution takes out of force counts whatever took it out. Each statement that leaves a view because the contribution quarantines its entry is classed as a retraction of that statement, so a revision that would quarantine an entry holding a constraint, a `sealed` marking or an `unreachable` statement is class C, and one that would quarantine an entry holding an `unknowable` unknown, or a fact that mentions it, is rejected like any other contribution that settles it (5.4). A statement that the view still holds because another entry states it too has not left.

**Combinations made unreachable.** In every continuity whose view before the contribution has an `unreachable` statement, the gate compares what decides reachability there before and after: the `unreachable` statements, the rules they read, the facts that may match what those read, and the `same` statements. When these are equal, nothing is raised. When they differ, the contribution is class C unless the gate evaluates every combination of the choices among them, before and after, and finds every combination reachable that was reachable; a combination that includes a choice new in the contribution counts as reachable before when the combination it extends was. This is not decided, and the contribution is class C, when which combinations are reachable depends on an unknown or there are more than 4,096 combinations. The class does not depend on whether a constraint is violated under the combination: whatever is unreachable is never looked at.

### 7.3 Anchored constraints

A constraint is **anchored** on new vocabulary when it has a positive body atom that depends on a base predicate new in the same contribution and shares a variable with the rest of the body. An atom of a new derived predicate depends on a new base predicate only if every rule for it has a positive body atom that does. So a constraint can fire only where a fact of the new vocabulary says so; a zero-argument switch, or a new derived predicate that merely renames existing ones, does not anchor anything and makes the constraint class C.

### 7.4 Free exemptions

A base predicate is a **free exemption** when some constraint depends on it negatively (directly, or through derived predicates, counting the parity of negations) and no constraint depends on it positively. Asserting such a fact can only switch constraints off and brings no obligation of its own: `unbound(bell_cardo).` exempts a bell from the ringing rule and nothing checks it. Predicates like `attended` or `left`, which other constraints also check, are not free exemptions.

### 7.5 A new constraint that accepted content violates

A contribution that adds a constraint which accepted content violates is rejected at class B. At class C, with the owner's approval, it is treated as a revision (section 10): the new rule wins and the entries that violate it are quarantined.

### 7.6 Pending contributions and review

- A valid contribution of class B or C is stored under `pending/` and takes effect only when approved, at which point it is verified again against the current head.
- **An approval approves what was shown.** The pending record keeps the *effect* that was last shown to a reviewer: the class with its reasons (which list every statement that would leave a view with a quarantined entry), and the entries the contribution would quarantine or make stale. When an approval arrives and the effect computed at the current head differs from the one shown, nothing is applied: the record is updated, and the reply says what changed and that a new review is needed.
- The owner's own submission is its own approval at every class and is applied at once, with one exception: a revision by the owner that would quarantine other entries is parked like anyone's, so that the list of what it removes is seen before it is confirmed.
- Reviewers get a **review packet** (`loreproof review-packet ID`): the text the contribution would add (its summary, the message of each constraint, the notes of `@by`, and the texts and phrases of telling rules), since an approval approves that too; the statements by class with the reason for each; under each entry it would quarantine, every statement that would leave a view with it; new predicates alongside existing predicates of the same signature or similar name (a new predicate that duplicates a constrained one is the simplest way around a constraint, and no formal check detects a synonym); new constraints with the existing predicates they reach and the number of current facts they touch (an anchored constraint still lets facts of the new predicate forbid things in the old vocabulary, which is usually the point and sometimes an abuse; the reviewer decides, and can require the new predicate to be `guarded`); and closures with what they would freeze.
- A steward's approval is an `attested` judgement and is recorded as such. A steward's approval of a class C contribution is recorded but does not release it, and the reply says that the owner's approval is still required.
- A steward or the owner may reject a pending contribution of any class.

## 8. Expectations

An expectation is something an artifact relies on. Expectations are how the system knows what depends on what. They are compiled into the view as constraints (4.1).

- At submission, every expectation of the contribution must hold, or the contribution is rejected.
- An expectation must not hang on the value of a `sealed` or `unknowable` unknown at all, even one the contribution declares itself (that would be settling it, 5.4), nor on the value of any other unknown that the contribution does not itself declare. If it holds, or fails, only because of what the stored witness happens to give someone else's unknown, the contribution is rejected with the unknowns named: canon leaves that open, so an artifact cannot rely on it. (Otherwise `@expect culprit(ev_burning, corin_vell).` would be recorded as holding whenever the witness happened to say so.) An expectation that hangs only on the contribution's own unknowns is allowed and constrains them: the witness search must find values that satisfy it.
- The kernel's `witness_dependent` flag is deliberately coarse and would condemn most expectations about states that persist, so the rule above is decided by demonstration, not by the flag. The gate rejects an expectation only when it has found a second witness, valid and free of world violations, under which the expectation's truth differs. For every sealed entity-valued unknown the test is exhaustive: the expectation is evaluated under a witness for each feasible candidate. For other unknowns that the coarse flag names, the gate tries the ends of each one's feasible range and each other candidate, within the search budget. An expectation that survives is `checked`; the report says which unknowns were tried, and does not claim independence.
- An expectation with a valid proof is `proved`: no added fact can break it, unless it matches something the proof uses as absent (1.2). Other changes can: a `same` statement, a retraction, an exclusion or a quarantine. Otherwise it is `checked`.
- Expectations are **soft** toward others: a later valid contribution is not rejected for breaking someone else's `checked` expectation. Instead the owner of the broken expectation becomes `stale`, and the verdict of the breaking contribution lists it. (Nobody closes the world implicitly. To forbid additions, use a closure, which needs a steward.)
- After every accepted contribution the gate re-evaluates all continuities, all expectations, all stored proofs and all claim-set standings, and updates statuses. A `stale` contribution whose expectations all hold again returns to `active`.

## 9. Proposals

A bible grows by suggestions that are accepted, changed or discarded. A proposal is a set of statements that is on record and not canon.

- `@proposed C` statements are stored beside the view, like claim-set content, and never enter it. No rule, constraint or expectation can read them. A proposal may also propose removals with `@proposed-retract C`; its status is computed for the additions and removals together, and adopting it is then a revision (section 10).
- For each proposal the gate computes, and recomputes whenever canon changes, whether adopting it now would be accepted: `adoptable`, or `conflicts` with the violations it would cause, shown as for a rejected contribution. When the search for a witness runs out and nothing shows that adopting it fails whatever the witness (no violation proved or holding under every witness, no negative cycle, no other problem), the status is `not decided`, with the unresolved violations shown. `loreproof proposals` lists them. A proposal that conflicts is still accepted as a proposal; that it conflicts is the information.
- A proposal is adopted by a contribution with `@adopts N`, which goes through the gate like any other with the adopted statements counted as its own, and needs at least a steward (7.2). Adopted statements keep the provenance of the proposal (who proposed, when) and gain that of the adoption.
- A contribution may also `@supersedes N` a proposal to withdraw it.

## 10. Revisions and repair

### 10.1 Revisions

An approved revision (a contribution with `@retract` or `@supersedes`, or an owner-approved contribution that adds rules or constraints) may contradict content accepted earlier. The revision wins; what depended on the old state is invalidated, never left silently inconsistent.

1. Apply the revision to get the candidate state and search for witnesses.
2. If world violations remain whose justifications involve only statements from the revision itself and statements nobody else contributed, the revision is self-contradictory: reject it.
3. Otherwise repeat until no world violation remains: among the contributions other than the revision that own a source fact in some remaining violation's justification, quarantine the most recently accepted one. Quarantining removes all its statements from the view, whichever of them the violation rests on, and that may break other contributions' justifications or expectations; the loop continues.
4. Accept the revision, at the class of everything it takes out of force: each statement that leaves a view with a quarantined entry is classed as a retraction of it (7.2). Its verdict lists every contribution it quarantined or made stale, each with the violation or failed expectation and its justification; the outcome and the review packet list each statement that leaves, under the entry it leaves with.

### 10.2 Repair

`loreproof repair-plan N` gives, for a stale or quarantined contribution: each failed expectation or violation, its justification split into "yours" and "canon" facts with the owning entries, the open absences that would resolve a `missing` violation, and for a failed numeric guard with one operand from the contribution's own fact, the bound that value would need to satisfy. Mechanical repair that changes nothing an artifact asserts is done automatically: a new witness, or a new proof for an expectation that still holds. Anything that changes asserted content is done by an agent, who submits a contribution with `@supersedes N`; that goes through the gate like any other.

## 11. Telling rules and attestation

### 11.1 Telling rules

Some rules are about the telling, not the world: nobody in any text says a certain name; no narrator judges the ending. No formal check can read prose, so these are handled in two layers, labelled differently: a mechanical layer (`checked`) here, and a judgement layer (`attested`) in 11.2.

- A telling rule has a name, one line of text, and optionally phrases that no artifact may contain. Telling rules are global, like rules, and belong to the owner (class C, 7.2).
- **Mechanical layer (`checked`).** At submission the gate searches every artifact of the contribution for each forbidden phrase. Matching is on words: the artifact and the phrase are each read as a sequence of words, a word being a maximal run of letters and digits compared without regard to case, and the phrase matches where its words occur consecutively. So a phrase matches across a line break or any punctuation, `Corin's` contains the word `Corin`, and `Corinth` does not. A match rejects the contribution, quoting the line. This establishes only that the text does not contain the phrase. An artifact must be UTF-8 text (without NUL characters) for a rule with phrases to be checked in it: one that is not is rejected, and is never called `checked`; an earlier entry's makes that entry `stale` when such a rule is added. The comparison is of the characters as encoded: text in another Unicode normal form than the phrase, look-alike letters, and invisible characters inside a word are not found, and the output says so with the result.
- A new telling rule that existing artifacts break is accepted with the owner's approval and makes those entries `stale`; their facts stay in canon, since nothing is wrong with the world they describe.

### 11.2 Attestation

`attest` records a blind review of one artifact.

- **Facts.** `--claims FILE` holds the facts a reviewer extracted from the artifact without seeing the contribution's own sections. The gate compares them mechanically with what the contribution declared: each extracted fact is `covered` (asserted by the contribution, or in the model), `uncovered` (the artifact says something the contribution did not declare), or `conflicting` (adding it would be a contradiction). The result is stored with the assurance word `attested` and the reviewer's name. The extraction is a judgement; only the comparison is mechanical, and the output says so.
- **Telling rules (judgement layer, `attested`).** `attest --telling FILE` records a reviewer's verdict on each telling rule for one artifact: `upheld`, `broken` (with the sentence quoted) or `not applicable`. The file has one line per rule in force, `NAME: upheld`, `NAME: broken "QUOTATION"` or `NAME: not applicable`; every rule in force must be judged, and a quotation must occur in the artifact. A `broken` verdict makes the entry `stale`, with the rule and the quotation as the reason. A `broken` verdict stands until the entry is superseded or a steward or the owner records an overruling verdict; another reviewer's `upheld` does not clear it.
- A reviewer may not attest an artifact of an entry they wrote (identities are compared by name, as in 7.1).

## 12. Provenance

Every statement in canon answers "who decided this, and when".

- By default a statement is attributed to its contribution's author and to the contribution's `date`, or to the time of submission when no date is given.
- `@by NAME on DATE` attributes the statements that follow it to a named decision. An author may attribute statements only to themselves; the owner may attribute to anyone, which is how an existing bible is imported with its history. Like every identity in this version, an attribution is asserted, not authenticated, and is displayed as "attributed to".
- `explain`, `brief` and diagnostics show the attribution beside the entry and line. `loreproof history` shows, for a statement or everything about an entity: who decided it and when, and each later retraction or supersession with who decided that and when. Nothing is deleted from the log, so the history of a decision that was later changed stays answerable.

## 13. Reporting and diagnostics

### 13.1 What is never revealed

- No command prints the value the witness gives any unknown, and no output may let it be inferred.
- Base facts are shown with their unknowns.
- Reports about claim sets, expectations and proposals use the same wording for every candidate value of an unknown.
- Nothing a command prints is computed from the model under the stored witness unless it holds for every completion: no count, no ordering, no list of facts a pending constraint would touch, no repair plan. Where a number would depend on the witness, the command gives the range over all completions or says that it depends on the unknowns it names.
- Read commands show only what holds for every completion (13.3).
- Nothing in a hypothesis report reveals a witness value: a hypothesis is tenable or not, and the report is the same whichever witness is stored (6.4).
- The witness is recorded in each `verdict.json` so that `replay` can repeat the check; that file is an audit record, not an answer about the world.

Choice values, by contrast, are shown (5.5).

### 13.2 Names

- `query`, `brief`, `explain`, `why-not` and `prove` read every entity they are given through the view's `same` statements, so a question asked under any of a thing's names has one answer.
- The kernel reads every name of one thing as the bytewise smallest of them. The gate shows an entity under the name it was first declared with, followed by its other names; which name leads is presentation only.

### 13.3 Read commands

- `query`, `brief`, `explain` and `why-not` show an answer only when it holds for every admissible completion of the unknowns and every reachable combination of choices (13.4), and otherwise say only how many were left out and which unknowns or choices they hang on.
- The number left out counts distinct answers (distinct bindings of the question's variables) that hold for some admissible completion and not for all; an answer that holds for none is not an answer and is not counted. A binding to a term that is one unknown (`?t`, or `?t + 3`) counts as one answer, however many values the unknown may take.
- All read commands agree, among themselves and with the status of a claim line: what one of them shows as holding, another does not leave out, and what a claim status calls `entailed` every read command shows. An answer is described as left out only when it was established that it holds for some completions and not for others; when that could not be decided the output says `not decided`, and when the choice combinations exceed 4,096 every read command says that its report is approximate.
- A read command does only the work its output needs: a justification is built for an answer only when one is asked for (`--prove`, `explain`), so the cost of a query grows with the number of answers, not with the depth of their derivations.
- Whether an answer holds for every completion is decided without enumerating values, so the size of a domain never matters: an answer is shown when its justification involves no unknown or choice, or when a certificate for it is found (the certificate search of 5.7, which uses declared domains and `before` facts).
- In particular an answer that follows from an unknown's bounds must be shown: if a death is bounded before an event, what follows from that order is not uncertain.

### 13.4 Reporting over choices

While the number of combinations is at most 4,096, the gate reports exactly: a violation is described as occurring under every reachable combination, or under the listed ones (the first few, and the count); a read command shows an answer when it holds under every reachable combination, leaves out and counts an answer that holds under some, and does not mention one that holds under none. Above that number it falls back to the kernel's `choice_dependent` flag and says that it did. A contradiction proved for one combination is reported as in 5.5.

### 13.5 Diagnostics

A rejection must let the author fix the contribution without guessing. Every world violation and every failed expectation is counted, and at most 100 in each continuity are diagnosed in full: the first in the order of their atoms (with choices, those of the first violating combination in that order, then those of each later one). The rest are reported as a count for each constraint or expectation and continuity (`undiagnosed` in `--json`, each with `continuity`, `constraint` and `count`).

- For each violation diagnosed: the constraint's name and its message, quoted, with the entry that wrote it (3.3); the kind (`contradiction` or `missing`); whether it is `proved` or `checked`; whether it is `witness_dependent`; the justification tree; the source facts split into those from this contribution and those from canon with the entry that added each; the open absences; and, where computable, the bound a numeric value of the contribution would need.
- When no witness is found, the violations reported are those under one witness that does not depend on the stored one: a completion of canon found from nothing, extended with the values the contribution proposes. Canon has no violation under it, so every violation reported is the contribution's doing. When no such completion is found within the budget, the report is about the witness the search ended on, without the violations that canon alone also has under that witness, unless nothing else is violated.
- For a failed proof, the kernel's step and reason.
- For a class above A, the statements responsible.

Output is human-readable by default and the same content as JSON with `--json`.

## 14. Commands

```
loreproof init WORLD GENESIS.lore            create a world from a genesis contribution (owner authority)
loreproof check WORLD FILE [--as ID]         dry run: full verdict, nothing stored
loreproof submit WORLD FILE --as ID          verify; accept, park as pending, or reject
loreproof pending WORLD                      list pending contributions with class and reasons
loreproof review-packet WORLD ID             material for a reviewer
loreproof review WORLD ID --as ID approve|reject [--note TEXT]
loreproof status WORLD                       head, continuities, counts by status, stale and quarantined list
loreproof query WORLD 'BODY' [--in C] [--prove]     answers to a rule body, each with its assurance word and flags
loreproof explain WORLD 'ATOM' [--in C] [--limit N]      justification tree, at most N nodes (default 200; 0 shows all)
loreproof why-not WORLD 'ATOM' [--in C]      which rules could derive it and the first literal that fails in each
loreproof prove WORLD 'ATOM' [--in C]        search for a certificate and print it
loreproof brief WORLD ENTITY [--in C] [--at T] [--claims]      everything recorded and derived about an entity; with --claims, also what claim sets say about it, attributed, with each line's status
loreproof repair-plan WORLD N                why entry N is stale or quarantined, split into its facts and canon's (10.2)
loreproof vocab WORLD [NAME]                 sorts, predicates with column types and markings, and the rules and constraints that mention NAME
loreproof blind WORLD N                      what a blind reviewer of entry N may see: its artifacts, the names it declares, the vocabulary
loreproof unknowns WORLD [--in C]            every unknown and choice with its domain and marking, and the facts and `before` facts that mention it (never a witness value)
loreproof proposals WORLD                    every open proposal with its computed status
loreproof accounts WORLD [--in C]            each claim set supposed true: tenable or not, and which can be true together (6.4)
loreproof suppose WORLD S [S ...] [--in C] [--query 'BODY'] [--prove]   what follows if those claim sets were true (6.4)
loreproof strands WORLD M 'BODY'             a rule body answered in a merged continuity and in each continuity it merges (4.4)
loreproof telling WORLD                      the telling rules in force
loreproof history WORLD 'ATOM' | ENTITY      who decided each matching statement and when, and what later retracted or superseded it
loreproof diff WORLD C                       what continuity C excludes from and adds to its parent
loreproof coverage WORLD                     what the rules do not constrain (see below)
loreproof attest WORLD N --artifact PATH [--claims FILE] [--telling FILE] --as reviewer:NAME [--in C]      at least one of --claims and --telling
loreproof replay WORLD [--write [--upgrade]]      rebuild and re-verify from the log; --write rewrites state.json, --upgrade also rewrites a format-1 log (2)
loreproof --version                          the versions of the gate and of the specifications it implements
```

Every command takes `--json`. The options that bound the work or the waiting (`--max-work`, `--search-budget`, `--lock-wait`, `--threads`) are listed by `loreproof` itself.

`attest` is specified in 11.2. `loreproof --help` (`-h`, `help`) prints the commands, options and exit statuses, and `--version` the versions; `lpk` and `lpx` take both too. An option that does not apply to a command, or a value it cannot use, is a usage error, never ignored; so is an argument that is not UTF-8.

**Exit statuses** of `loreproof`:

| Status | Meaning |
|---|---|
| 0 | Accepted, or the command did what it was asked. For `explain` and `prove`: the atom holds. |
| 1 | Rejected (a `review ... reject` too). For `replay`: the log was read and something in it differs (a hash chain that is broken, or an entry or a `state.json` that is not reproduced). For `explain` and `prove`: the atom does not hold, or is not shown to hold. |
| 2 | Usage error, or input that cannot be used: a malformed contribution, body or atom, a name that does not exist, a file that cannot be read, a world that is refused (2), that cannot be read or that cannot be changed. For `explain`, `prove` and `why-not`, a predicate that is not declared; an entity or unknown that is not declared is answered instead: nothing is recorded about it, so the atom does not hold. |
| 3 | Valid, and held as pending until approved. |
| 4 | There is no world at `WORLD`. |
| 5 | Another command held the world's lock for the whole of `--lock-wait` (120 seconds unless given). Nothing was done; the command may be repeated. |

`coverage` reports, mechanically, where the rules leave canon unprotected. The kernel guarantees only that no stated constraint is violated, so everything no constraint reaches is accepted without question. For each base predicate and each of its columns it lists the constraints that can fire on a fact of that predicate (directly or through derived predicates), and it lists separately: predicates no constraint reaches at all; free exemption predicates; predicates that an `unreachable` statement reads, with those statements (5.5); predicates with a time column and an entity column where no constraint relates that time to anything else known about that entity; predicates for which no constraint forbids two facts that differ in only one column (a missing uniqueness rule is the commonest gap); and unknowns that no constraint mentions. It is a list of questions for whoever owns the rules, not a verdict.

## 15. Deliberate limits of this version

- Identities are asserted by the caller, not authenticated (7.1).
- The guarantee is relative to the rules. A contribution that violates no stated constraint is accepted however implausible it is, including a second entity that duplicates an existing one under a new name. `coverage` shows where the rules are silent; it cannot show that they are adequate.
- One writer: submissions are verified and applied one at a time against the current head. Two contributions written against the same base are each verified against the head at the moment they are applied, so the second sees the first.
- Every check re-evaluates every continuity in full. There is no incremental evaluation.
- Narrowing is detected only for entity-valued unknowns, not for numeric ones.
- A violation that relies on the absence of a derived fact is always classed `missing`, even when every base predicate beneath that derived fact is closed. So a claim can be `refuted` only through rules that use no negation over derived predicates.
- Rules cannot invent values, so a state that persists over time is evaluated only at instants that some fact mentions. Worlds that need "what held at time T" for arbitrary T state the instants of interest as facts.
- No lifting from claim sets into canon, no nested claim sets, no inference inside a claim set. A conditional claim is material implication, not a counterfactual (6.2).
- Choices are checked by enumeration and one witness must serve every choice, so choice domains must be small and a world in which what is unknown depends on what is chosen needs separate continuities.
- Two ways of taking choice combinations out of checking stay below the owner's class: turning a choice into an unknown, or removing a choice and stating its value, is class B (7.2); and where reachability depends on an unknown, narrowing that unknown can change which combinations are checked at class A.
- A telling rule is checked mechanically only for its forbidden phrases. Whether an artifact honours its meaning is a reviewer's judgement (11.2).
- The system can say which accounts cannot be true together; it cannot say which one is. A world in which a statement and its denial are both true is not something a consistency checker can hold in one view: it can only keep them in separate views (continuities, strands of a merged continuity, hypotheses).
- Witness search is bounded; `no witness found` is not a proof of inconsistency (5.6).
- Whether an earlier entry's expectation still holds after a later contribution, and so whether the entry is `stale`, is decided without the stored witness only when the expectation holds for every completion or for none. Otherwise it is judged under the witness the later contribution's search ends on, which starts from the stored witness (5.6), so two stores that differ only in their stored witness can give that entry different statuses.

## 16. Changes from version 1

Version 2.0 reorganises version 1 and states each rule once. Where version 1 stated a rule in two places in different terms, the later-written statement is kept.

### 16.1 Where each section of version 1 is now

| Version 1 | Version 2.0 |
|---|---|
| 1. Assurance vocabulary | 1.2; the meaning of "consistent", 1.3 |
| 2. Canon store | 2; the status `retired`, 2 and 4.3 |
| 3. Contribution format | 3.1 (the file), 3.2 (directives) |
| 4. Views, first paragraph | 4.1 |
| 4, system prelude | 4.2; the claim-set entities, 4.2 and 6.1 |
| 4, retired continuities | 4.3; what world rules say about claim sets, 6.1 |
| 4, compiled expectations | 4.1 |
| 4, consistent state | 1.3 |
| 5, items 1 and 2 (silence, closure) | 5.1 |
| 5, item 3 (bounded unknowns) | 5.2; what is never shown, 13.1; names, 13.2; read commands, 13.3 |
| 5, item 4 (markings, settling) | 5.3 (markings), 5.4 (settling); classes, 7.2 |
| 5, item 5 (choices) | 5.5; reporting over choices, 13.4 |
| 5, item 6 (sealed unknowns in detail) | 5.4, narrowing |
| 5, witness search | 5.6 |
| 5, certificate search | 5.7 |
| 6. Subjective claim sets | 6.1 (claim sets), 6.2 (claim lines and status), 6.3 (standing) |
| 7. Authority | 7.1 (identities), 7.2 (classes), 7.3 (anchored constraints), 7.4 (free exemptions), 7.5 (constraints that accepted content violates), 7.6 (pending contributions and review) |
| 8. Expectations and affected content | 8 |
| 9. Revisions | 10.1 |
| 9, repair | 10.2 |
| 10. Diagnostics | 13.5 |
| 11. Commands | 14; `attest`, 11.2 |
| 12. Deliberate limits | 15; how names are shown, 13.2 |
| 13. Proposals | 9 |
| 14. Telling rules | 11.1; the judgement layer, 11.2 |
| 15. Provenance | 12 |
| 16. Hypotheses | 6.4; that a hypothesis reveals no witness value, 13.1 |
| 17. Merged continuities | 4.4; the `merges` facts, 4.2; classes, 7.2 |

### 16.2 Statements that version 1 made twice in different terms

- **Narrowing.** Version 1 section 5 item 6 said that the gate computes feasible candidates for a sealed entity-valued unknown and that a contribution eliminating a candidate needs a steward. The later item 4 and section 7 make narrowing a sealed unknown to one candidate settling (class C), reject any narrowing of an `unknowable` unknown, and make narrowing an `undecided` unknown to one candidate settling (class B). 5.4 keeps the later rules, so feasibility is computed for every marked entity-valued unknown, and section 15 says that narrowing is detected for entity-valued unknowns but not numeric ones.
- **Read commands over choices.** Version 1 section 5 item 3 said that read commands show an answer when it holds for "every choice"; the later item 5 says "every reachable combination". 13.3 keeps the later wording.
- **Status.** Version 1 listed four statuses in section 2 and introduced `retired` in section 4. Section 2 lists all five.

### 16.3 From 2.0 to 2.1

After two reviews of the gate by readers who had not written it:

- **The log (2).** The chain covers each entry's decision record and artifacts, attestations have a chain of their own, and replay derives every consequence again and checks authority, where it used to copy what the verdicts said. Crash windows are closed.
- **Approvals (7.6)** approve the effect that was shown. **`owner`** is a reserved name (7.1). **A retired continuity** cannot be changed by any route (4.3).
- **`refuted` (6.2)** no longer follows from a bounded search. **Feasible candidates (5.4)** are decided by cases from nothing. **Kind (6.4)** is decided over every violation and case.
- **Reporting (13.1, 13.3).** Nothing printed is computed under the stored witness unless it holds for every completion; read commands agree with claim statuses; "left out" is said only of what was shown to vary.
- **Telling rules (11.1).** Phrases match on words, across line breaks and punctuation.

After a review before the first release:

- **Class by effect (7.2, 10.1).** What leaves a view by quarantine is classed as retracted, and the packet and outcome list it. A contribution that makes a reachable choice combination unreachable is the owner's, whatever its statements; one that leaves more than 4,096 combinations needs a steward.
- **Contributors' text (3.1, 3.3).** A message belongs to the constraint directly after it. What contributors wrote is shown quoted and attributed; control and format characters are malformed; a byte-order mark is ignored.
- **Artifacts (3.4, 11.1).** Paths are of a small portable alphabet, symbolic links are not followed, and a telling rule is not called checked on an artifact that is not UTF-8 text.
- **Bounds (2, 5.6, 13.5).** Commands that change a world take no work budget above the default; the models held at once are bounded; and at most 100 violations of a continuity are diagnosed, the rest counted.
- **Command line (14).** Exit statuses are listed, with a missing world (4) and a lock not released in time (5) apart from usage errors; help and inapplicable options are handled.
