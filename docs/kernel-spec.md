# Loreproof kernel specification

Version 1.5 (see section 7 for what changed since 1.0). This document is the contract for the kernel (`kernel/`, Rust) and for the independent reference implementation (`oracle/`, Python). Each is written from this document alone, and the two are compared by differential testing. Where they disagree, one of them or this document is wrong.

## 1. What the kernel is

The kernel answers two questions about a *world view*, a flat set of declarations, facts, rules, constraints and closures:

1. **check**: under a given assignment of values to the view's unknowns (the *witness*), and for every possible value of the view's *choices*, which constraints are violated?
2. **verify-proof**: does a given proof certificate establish its goal for *every* admissible assignment and for every extension of the view by further facts?

Everything else (the contribution log, continuities, subjective claim sets, privilege tiers, searching for a witness, producing proofs, explaining and repairing) lives outside the kernel and is not trusted for these two answers.

The kernel is a pure function of its input files. It reads no clock, no environment and no network, and its output is deterministic.

## 2. The language

A view is the union of the statements of one or more `.lore` files. Each file must hold a whole number of statements: a statement may not span two files. Statement order never matters.

### 2.1 Lexical structure

- Input is ASCII outside comments. `%` starts a comment that runs up to the next line feed (or the end of the file) and may contain any byte except a bare carriage return. Whitespace is space, tab, line feed, and a carriage return that is immediately followed by a line feed; it separates tokens and is otherwise ignored. A carriage return not followed by a line feed is a `parse` error everywhere, comments included: tools disagree on whether it ends a line, so text after it could be shown to a reader as a statement while the kernel takes it as comment, or the reverse. Any other control character or non-ASCII byte outside a comment is a `parse` error.
- `ident`: `[a-z][a-z0-9_]*`. Names of sorts, predicates, entities and constraints.
- `var`: `[A-Z][A-Za-z0-9_]*`. The token `_` is the anonymous variable.
- `nat`: `[0-9]+`. An *integer literal* is a `nat` optionally preceded by `-`. Integers are 64-bit signed; a literal or an arithmetic result outside that range is an error (`overflow`), in view, witness and proof files alike. A negative literal is allowed wherever an integer literal is allowed, except inside a guard, where a `-` directly before a `nat` is a literal sign only on the first addend of a sum and is the subtraction operator elsewhere.
- `unknown`: `?` followed by an `ident`.
- Punctuation: `( ) [ ] { } , . : :- + - = != < <= > >=`.
- Reserved words (not usable as `ident`, nor after `?`; using one where a name is expected is a `parse` error): `sort pred entity unknown choice same closed constraint unreachable not in int time guarded sealed undecided unknowable proof fact absent derive with from using violation qed`.

### 2.2 Types

A *type* is a declared sort name, `int`, or `time`. `int` and `time` are both 64-bit integers and are called *numeric*. `time` marks instants on the world's clock; `int` marks quantities. They are distinct for typing columns and variables, and interchangeable inside guards.

### 2.3 Statements

Every statement ends with `.`.

| Statement | Form | Rules |
|---|---|---|
| Sort | `sort s.` | Sort names are unique. |
| Predicate | `pred p(T1, ..., Tn).` optionally followed by `guarded` before the `.` | `n >= 0`; zero arity is written `p()`. Predicate names are unique. `guarded` is recorded and has no effect in the kernel. |
| Entity | `entity e : s.` | Entity names are unique across all sorts. `s` is a declared sort. |
| Same | `same e1 = e2.` | `e1` and `e2` are declared entities of one sort. The two names denote one thing (section 2.6). |
| Unknown | `unknown ?u : time in [lo, hi].` or `unknown ?u : int in [lo, hi].` or `unknown ?u : s in {e1, ..., ek}.`, each optionally followed by one marking, `sealed`, `undecided` or `unknowable`, before the `.` | `lo <= hi`, both integer literals (a leading `-` is allowed). `k >= 1`, each `ei` an entity of sort `s`, no repeats. The marking is recorded and has no effect in the kernel. |
| Choice | `choice ?c : time in [lo, hi].` or `choice ?c : int in [lo, hi].` or `choice ?c : s in {e1, ..., ek}.` | The same domain rules as an unknown; no marking. Unknowns and choices share one namespace: a name is declared once, as one or the other. |
| Fact | `p(a1, ..., an).` | Each `ai` is an entity, an integer literal, an unknown, or an offset term (below), of the column's type. `p` must be a *base* predicate. Repeating a fact is allowed and has no effect. |
| Rule | `p(h1, ..., hn) :- L1, ..., Lk.` | `k >= 1`. Head arguments are variables, entities or integer literals, never `_` and never unknowns. A predicate that is the head of any rule is *derived*; all others are *base*. A derived predicate may not have facts. |
| Constraint | `constraint c(V1, ..., Vm) :- L1, ..., Lk.` | `m >= 0`, `k >= 1`. The `Vi` are distinct variables. Constraint names are unique and distinct from predicate names. |
| Unreachable | `unreachable u(V1, ..., Vm) :- L1, ..., Lk.` | The same form and static checks as a constraint, and the same namespace as predicates and constraints. It describes choice assignments that cannot occur (section 3.5). In a view without choices it is checked statically and never evaluated, so it can neither skip anything nor raise an evaluation error. |
| Closure | `closed p(a1, ..., an).` | `p` is a base predicate. Each `ai` is an entity, an integer literal or `_`. It states that the facts of `p` matching the pattern are completely listed in the view. Closures do not affect `check`. |

Identical duplicate declarations (the same `sort`, `pred`, `entity`, `unknown`, `choice` or `closed` statement twice, equal in canonical form, so `[01, 2]` and `[1, 2]` are the same domain) are allowed and have no effect. Any other redeclaration of a name is an error, including a second constraint with an existing name even if identical. Sorts, entities, unknowns together with choices, and predicates together with constraints, are four separate namespaces.

**Offset terms.** Wherever a numeric unknown or choice may be written as a term (in facts, in constraint and `unreachable` bodies as an atom's term, in `before` facts, in proofs), it may be followed by `+ n` or `- n` with `n` a `nat`: `happened(battle, ?first_era + 668).` The term stands for the symbol's value plus or minus `n`, computed in checked arithmetic. This is how a date is given relative to something whose own date is unknown, such as the start of an era of unknown length. An offset term is not allowed on an entity-valued symbol, in a domain, or as a guard addend (a guard already has sums).

**Choices are written like unknowns.** A choice is a value that canon does not fix because someone chooses it: a player's decision, the order in which a reader meets two chapters. Wherever this document allows an unknown as a term (in facts, in constraint bodies, in `before` facts, in proofs), a choice is allowed too, and sections 4.2 and 4.3 treat a choice exactly as they treat an unknown. The two differ only in a check (section 3): the witness gives each unknown one value, and the check must hold for every value of each choice.

### 2.4 Literals

A body literal is one of:

- **Positive atom** `p(t1, ..., tn)`: each `ti` is a variable, `_`, an entity or an integer literal.
- **Negated atom** `not p(t1, ..., tn)`: the same terms. `not p(X, _)` holds when no fact `p(X, v)` exists for any `v`.
- **Guard** `S1 op S2` with `op` one of `< <= > >= = !=`. A *sum* `S` is `A` or `S + A` or `S - A`, where an *addend* `A` is a variable, an integer literal, an entity, or, in constraints only, an unknown.
  - If both sides are single addends of the same sort type (each a variable, an entity, or in constraints an unknown of that sort), the guard compares entities: `=` and `!=` by identity, the ordering operators by bytewise comparison of the entity names.
  - Otherwise every addend must be numeric, and the guard compares the two integer values. An entity or a sort-typed variable in any other position is a `type` error.
  - Arithmetic is checked. Each side is summed left to right in 64-bit signed arithmetic, then the two results are compared. A guard is evaluated for every binding that satisfies all positive atoms of its body, whatever the other guards and negated atoms of that body would give; if any such evaluation overflows, the whole check ends with the error `overflow`.

In constraint bodies (not rule bodies), an unknown may also appear as a term of a positive or negated atom.

### 2.5 Built-in

Every view implicitly contains:

```
pred before(time, time, int).
constraint before_violated(A, B, G) :- before(A, B, G), A + G > B.
```

`before(a, b, g)` states that `a` is at least `g` before `b`. `before` is a base predicate and cannot be redeclared (not even identically) or used as a rule head. `before_violated` cannot be redeclared. Both are `name` errors.

### 2.6 One thing under several names

By default, distinct entity names denote distinct things. `same e1 = e2.` says that two names denote one. The statements of a view partition its entities into classes (the reflexive, symmetric and transitive closure); the *representative* of a class is its bytewise smallest name. Before anything else is done with a view, every occurrence of an entity, in facts, rules, constraints, `unreachable` statements, closures, the domains of unknowns and choices, witness and choices files, and proofs, is read as its representative; a domain that then lists a representative twice lists it once. From there on the view is treated as if it had been written with representatives only, and all output uses them.

`same` is static: it states an identity, it does not leave one open. Whether two names might denote one thing is explored outside the kernel, by checking the view with and without the statement.

### 2.7 Static checks

A view is *well-formed* when all of these hold. Otherwise the kernel reports an error and evaluates nothing. Error codes are in section 5.

1. It parses (`parse`). `parse` covers everything the grammar of sections 2.1 to 2.4 excludes: malformed tokens and statements, a reserved word used as a name, `_` or an unknown in a rule head, an unknown in a rule body, an empty entity domain.
2. Every name used is declared; no conflicting redeclaration; reserved and built-in names are not redefined (`name`).
3. Arity and types match everywhere. Also `type`: a numeric domain with `lo > hi`, a repeated entity in a domain, a repeated variable in a constraint head. Each variable has one type across all atom positions in which it occurs within a rule or constraint, where `int` and `time` count as different types. Guard operands follow 2.4 (`type`).
4. A derived predicate has no facts; closures name base predicates (`type`).
5. **Safety**: every variable that occurs in the head, in a negated atom or in a guard also occurs in a positive atom of the same body. A body with no variables at all is allowed (`unsafe`).
6. **No value invention**: follows from the grammar. Arithmetic exists only in guards, so every value in a derived fact already occurs in a base fact or in the rule text.
7. **Stratification**: build a graph with an edge `q -> p` for every rule with head `p` and body atom `q`, marked negative if the atom is negated. No cycle may contain a negative edge (`unstratified`).

## 3. Check

### 3.1 Witness

A witness file contains statements `?u = v.`, where `v` is an integer literal or an entity. It is *valid* for a view when it assigns every declared unknown exactly once, assigns nothing else (in particular no choice), and each value lies in the unknown's declared domain (inside `[lo, hi]`, or one of the listed entities). An invalid witness is an error (`witness`). A witness file that does not parse is a `parse` error; one that cannot be read is `io`. A view with no unknowns needs no witness file.

### 3.2 Semantics

For a view without choices: apply the witness to every unknown occurring in facts and in constraint bodies. The result is a ground program. (Views with choices are covered in 3.5, which reduces them to this case.) Its meaning is the standard perfect model of a stratified Datalog program: process the strata bottom-up; within a stratum take the least fixpoint of its rules; a negated atom is true when no matching fact exists in the (already complete) lower stratum or among base facts.

A **violation** of constraint `c(V1, ..., Vm)` is a tuple of values for `V1..Vm` for which the body is satisfied in that model. Violations are a set: several body matches with the same head tuple are one violation.

The view is **consistent under the witness** when it is well-formed, the witness is valid and there are no violations.

### 3.3 What a consistent check establishes, and what it does not

- It establishes that at least one completion of the unknowns exists in which no constraint is violated, whatever values the choices take. That is the acceptance guarantee.
- It does not establish that derived facts hold in every completion, nor that they survive later additions. Those need a proof (section 4).

### 3.4 Explanations

For each violation the kernel also reports one *justification*: the constraint and its variable binding, and for each body literal, recursively:

- for a positive atom of a base predicate, the source fact or facts (written as in the view, unknowns unsubstituted) that the witness maps to it;
- for a positive atom of a derived predicate, one rule instance that derives it, with its own body justified the same way;
- for a negated atom, the ground pattern found absent, and whether a closure in the view covers it (a closure covers a pattern when, in every column, the closure has `_` or the same constant as the pattern);
- for a guard, the instantiated comparison.

Which of several possible derivations is reported is unspecified. The reported one must be valid. Justifications are produced only for JSON output; computing the status and the list of violations must not build them.

A derived atom that was already expanded earlier in the same output, in this violation's tree or in the tree of a violation listed before it, is not expanded again; it appears as a `seen` node (5.3). The whole output therefore has at most one expanded node per distinct derived atom, its size is linear in the size of the model, and implementations must build it without recursion depth proportional to the derivation depth.

Each violation carries two derived flags: `witness_dependent` (the constraint body contains an unknown; or some fact node in its justification has no source free of unknowns, since a fact that is also stated literally holds whatever the witness; or some absent pattern in its justification could be present under another witness. For a pattern of a base predicate that is the case when a fact of the view that contains an unknown may match it, in the sense of 4.2 rule 2. For a pattern of a derived predicate `d` it is the case when any fact of the view that contains an unknown belongs to a base predicate that `d` depends on, directly or through other derived predicates, positively or negatively: a deliberately coarse test, since it ignores the pattern. The justification here means the full derivation, looking through `seen` nodes. The flag is sound in one direction: when it is false, the same violation occurs under every valid witness for which the check completes, for the same choice assignment. In a view with `unreachable` statements whose bodies depend on an unknown, another witness may make that assignment unreachable, in which case the violation is skipped with it; the flag says nothing about reachability) and `open_absences` (the list of absent patterns not covered by a closure).

### 3.5 Choices

A *choice assignment* gives every declared choice one value from its domain. For a view with choices, a check means: for the given witness, and **for every choice assignment**, apply both to the facts and constraint bodies and evaluate the resulting ground program as in 3.2. The view is consistent under the witness when no choice assignment yields a violation. One witness must serve every choice assignment: the unknowns are facts of the world that do not bend to what is chosen.

Choice assignments are processed in a fixed order so that two implementations report the same thing: choices are ordered bytewise by name; the values of a numeric choice ascend; the values of an entity-valued choice are ordered bytewise by entity name; assignments are enumerated in lexicographic order of the resulting value tuples, the first choice most significant. The check stops at the first assignment that yields a violation or an error, and reports the violations (or the error) of that assignment only.

**Reachable assignments.** Choices are not always independent: the hour of a visit means nothing if the visit is never made. An `unreachable` statement names the combinations that cannot occur. A choice assignment is *reachable* under the witness when, in the model for that assignment, no `unreachable` body is satisfied. An assignment that is not reachable is skipped: its violations are not reported and do not make the view inconsistent. An error while evaluating an assignment is reported whether or not the assignment would have been reachable, since reachability is not known until evaluation completes. If no assignment at all is reachable, the check ends with the error `unreachable`: a view that rules out every choice says nothing. Unknowns and choices may appear as terms in an `unreachable` body exactly as in a constraint body, and `unreachable` statements sit above every rule in the stratification, as constraints do.

The number of choice assignments is the product of the domain sizes. If it exceeds 1,000,000, a check of every assignment ends with the error `resource` before evaluating anything; the limit does not apply with `--choices`, which evaluates one. The work budget (5.2) is shared across all assignments, and each assignment evaluated counts as at least one unit of work whatever else an implementation counts, so the budget always bounds the enumeration.

`--choices FILE` restricts a check to one assignment. The file has the form of a witness file and must assign every choice exactly once, within its domain, and nothing else; anything else is the error `witness`. As for a witness file, one that does not parse is `parse`, one that cannot be read is `io`, and an out-of-range literal is `overflow`. Defects are reported in this order: the view, the witness, the choices file, the assignment limit. The status then refers to that assignment alone, and the output says so (5.2). If that assignment is not reachable, the status is `unreachable`, and the output lists each satisfied `unreachable` head in place of violations. It exists for exploring and explaining; only a check without `--choices` establishes consistency.

Each violation carries a third flag, `choice_dependent` (always present, `false` in a view without choices), defined exactly as `witness_dependent` is in 3.4 with "choice" in place of "unknown". When it is false, the same violation is reported under every choice assignment for which the check completes.

An implementation may evaluate once whatever cannot differ between assignments (a predicate none of whose facts, directly or through the rules that derive it, involves a choice), provided the result is the same as evaluating everything afresh for each assignment.

## 4. Proofs

A proof certificate establishes a *goal* for every admissible completion, not only for one witness. It never needs a witness file.

### 4.1 Format

```
proof NAME: GOAL.
  1: fact p(a, ?u).
  2: absent q(a, _).
  3: derive r(a, 12) with X = a, Y = 12, T = ?u from 1, 2 using before(?u, ?v, 3), before(?v, 400, 0).
qed.
```

- `GOAL` is a ground atom of a derived or base predicate (unknowns allowed as terms), or `violation c(v1, ..., vm)`.
- Steps are numbered `1, 2, 3, ...` in order. A step may refer only to earlier steps.
- `fact A`: the atom `A` appears literally as a fact of the view (comparison is on the canonical form of section 5.1, unknowns compared by name).
- `absent P`: `P` is an atom of a base predicate whose terms are entities, integer literals, unknowns or `_`.
- `derive A with BINDINGS from STEPS using FACTS`: `BINDINGS` is a non-empty comma-separated list of `Var = term` where the term is an entity, an integer literal or an unknown; `STEPS` is a non-empty comma-separated list of earlier step numbers; `FACTS` is a non-empty comma-separated list of `before` atoms. Each of the `with`, `from` and `using` parts may be omitted as a whole; a keyword followed by an empty list is a `parse` error. For a goal `violation c(...)`, the last step is `derive violation c(v1, ..., vm) with ...`.
- A file may hold several proofs. Names are unique within a file. A proof has at least one step. Wrong step numbering, a reference that is not a number, and a duplicate proof name are `parse` errors. Everything else that is wrong with a proof makes a step invalid, including a reference to a later or missing step, a variable bound twice, and an atom that is not well typed for the view.

### 4.2 Validity

A proof is valid for a view when the view is well-formed and every step is valid:

**`fact A`** is valid when `A` is a fact of the view.

**`absent P`** is valid when both hold:
1. Some closure in the view covers `P`: in every column the closure has `_`, or the closure and `P` have the same constant. (A column where `P` has an unknown or `_` is covered only by `_` in the closure.)
2. No fact of the view *may match* `P`. A fact may match unless some column separates them. A column separates when the fact's term and `P`'s term are two different constants, or one is a constant and the other is an unknown whose declared domain excludes that constant. A column where `P` has `_` never separates.

**`derive A with B from S using U`** is valid when there is a rule (or, for a `violation` conclusion, the named constraint) such that, applying the binding `B` to it:
1. `B` binds exactly the variables of the rule, each once, with values of the right types, and the instantiated head equals `A`.
2. Every positive body atom, once instantiated, equals the conclusion of some step listed in `S` that is a `fact` or `derive` step. A `_` in the body atom matches any term.
3. Every negated body atom, once instantiated, equals the pattern of some `absent` step listed in `S`. A `_` in the body atom must be `_` in the pattern.
4. Every guard, once instantiated, is *certain* (4.3) given the facts listed in `U`. Each fact in `U` must be a `before` fact of the view.

A proof is valid when all steps are valid, the last step is a `fact` or `derive` step, and its conclusion equals the goal.

Unknowns in proofs are opaque symbols. Two terms are equal only when they are the same constant, or the same unknown name with the same offset. In a guard, an offset term counts as its symbol plus or minus the constant. For the separation test of an `absent` step: an offset term and a constant separate when the constant minus the offset lies outside the symbol's domain; two offset terms on the same symbol with different offsets separate; otherwise terms involving symbols do not separate.

### 4.3 Certain guards

An instantiated guard contains integer literals, entities and unknowns.

- A guard over entities is certain when both sides are constants and the comparison holds. If either side is an unknown, it is certain only for `=` with the same unknown on both sides, or for `!=` when one side is an unknown and the other is a constant outside its domain, or both are unknowns with disjoint domains.
- A numeric guard is rewritten as a set of *difference requirements* of the form `x - y <= c`, where each of `x` and `y` is an unknown or the constant zero point `z`:
  - Move everything to one side and collect: the guard becomes `E op 0`, where `E` is an integer constant plus unknowns with integer coefficients. If any coefficient is outside `{-1, 0, 1}`, or more than one unknown has coefficient `+1`, or more than one has `-1`, the guard is not certain.
  - With `E = x - y + k` (`x` or `y` replaced by `z` when absent): `E <= 0` requires `x - y <= -k`; `E < 0` requires `x - y <= -k - 1`; `E >= 0` requires `y - x <= k`; `E > 0` requires `y - x <= k - 1`; `E = 0` requires both the `<=` and the `>=` requirement; `E != 0` is certain when the `<` requirement or the `>` requirement is certain.
  - If the instantiated guard has no unknowns it is evaluated exactly as in a check (2.4), in 64-bit arithmetic; if that overflows the guard is not certain. Guards with unknowns are rewritten using exact, unbounded integers.
- A difference requirement `x - y <= c` is certain when the shortest-path distance from `y` to `x` is at most `c` in this graph: nodes are `z` and every numeric unknown mentioned in the guard or in `U`; for each such unknown `u` with domain `[lo, hi]`, an edge `z -> u` of weight `hi` and an edge `u -> z` of weight `-lo`; for each fact `before(a, b, g)` in `U`, an edge from `b` to `a` of weight `-g`, where an integer argument `n` stands for the node `z` with the weight adjusted (for `a = n`: edge `b -> z` weight `-g - n`; for `b = n`: edge `z -> a` weight `n - g`; both integers: no edge). A `before` fact whose third argument is an unknown contributes no edge. If the graph has a negative cycle, every requirement is certain (the facts are contradictory).

### 4.4 Proofs under one choice assignment

`verify-proof --choices FILE` checks proofs for one choice assignment. The file is validated as in 3.5. Every occurrence of a choice, in the view and in the proof file, is replaced by its value before anything else is done; the proofs are then checked as usual against the resulting view, which has no choices. A proof that is valid this way establishes its goal for every valid witness under that one assignment. This is how a contradiction that arises for one value of a choice can be proved: no proof with the choice left opaque could establish it, since it does not hold for the other values.

### 4.5 What a valid proof establishes

For every witness that is valid for the view and every choice assignment, under which the check completes without error and `before_violated` has no violation, the goal (with the witness applied) is in the model, or is a violation, of the view. The same holds for every view obtained by adding facts, provided no added fact may match a pattern used in an `absent` step and the check of the extended view completes without error. (A proof reasons over exact integers; a check that overflows is an error, never a verdict, so the guarantee is stated only for checks that complete.)

## 5. Command line and output

Binary name `lpk`.

```
lpk check [--witness FILE] [--choices FILE] [--dump] [--json] [--max-work N] FILE...
lpk verify-proof --proof FILE [--choices FILE] FILE...
```

Exit status: `0` success (consistent; all proofs valid), `1` violations found or some proof invalid, `2` error.

### 5.1 Canonical atom form

`p(a1,a2,...,an)` with no spaces; zero arity is `p()`. An offset term is written `?u+5` or `?u-5`. Entities are written as their representatives (2.6). Integers in decimal without leading zeros or `+`; negative integers with a leading `-`. Unknowns keep their `?`.

### 5.2 `check` text output

Lines, in this order:

```
status consistent | status violations | status unreachable | status error
error CODE MESSAGE            (only when status is error; exactly one line, for the first defect found)
choices all | choices ?a=1,?b=x   (only when the view declares a choice and the status is not error; see below)
reachable N of M              (only after `choices all`, when the view has an `unreachable` statement: N reachable assignments out of M)
unreachable u(v1,...,vm)      (only with status unreachable: the satisfied unreachable heads, sorted, no duplicates)
violation c(v1,...,vm)        (zero or more, sorted bytewise, no duplicates)
fact p(a1,...,an)             (only with --dump: every fact of the model, base and derived, witness applied, sorted bytewise, no duplicates)
```

Error codes: `parse`, `name`, `type`, `unsafe`, `unstratified`, `witness`, `overflow`, `resource`, `unreachable`, `io`. `MESSAGE` is free text on one line and should name the file, the line and the offending item; any control character in it (for instance from a file name) is replaced by `?`.

**Work budget.** Rules are written by contributors, and a rule with many body atoms can demand work exponential in its width. `check` therefore counts candidate bindings examined during evaluation and stops with the error `resource` when the count exceeds the budget: `--max-work N`, default 2,000,000,000. What exactly is counted is implementation-defined, so the budget is a safety limit, not part of the semantics: a view that ends in `resource` has no verdict. Memory use must stay proportional to the size of the model plus the input, not to the number of bindings examined. Static checks and proof checking must take time polynomial of low degree in the input size, and near-linear for stratification. With `status error`, nothing else is printed.

The `choices` line is `choices all` when every choice assignment was checked and none yielded a violation. Otherwise it names the one assignment that the status, the violations and the facts are for: the first violating assignment in the order of 3.5, or the assignment given with `--choices`. Its form is the choices in bytewise order of name, each as `?name=value`, joined by commas without spaces. On a view that declares a choice, `--dump` requires `--choices`; without it the command is a usage error.

Two implementations agree on an input when their `status` and `choices` lines are equal and, unless the status is `error`, their `violation` and `fact` lines are equal. For a view with exactly one defect, the `error` code must also be equal. An input on which either implementation reports `resource` is not compared. Usage errors (bad command line) go to standard error with exit status `2` and no output.

### 5.3 `check --json` output

One JSON object in place of the text output:

```
{"status": "...",
 "choices": "all" | {"?a": "1", "?b": "x"},      (only when the view declares a choice and the status is not error)
 "reachable": "N", "assignments": "M",            (only with "choices": "all" when the view has an unreachable statement)
 "unreachable": ["u(v1,...)"],                    (only with status unreachable)
 "errors": [{"code": "...", "message": "..."}],
 "violations": [{"constraint": "c", "args": ["v1", ...], "atom": "c(v1,...)",
                 "witness_dependent": false, "choice_dependent": false, "open_absences": ["p(a,_)"],
                 "why": NODE}],
 "facts": ["p(a,b)", ...]}            (only with --dump)
```

A `NODE` is one of:

```
{"kind": "constraint" | "rule", "atom": "...", "binding": {"X": "a", ...}, "body": [NODE, ...]}
{"kind": "fact", "atom": "p(a,3)", "sources": ["p(a,?u)"]}      (atoms are shown with the witness and the choice assignment applied; sources as written)
{"kind": "absent", "pattern": "p(a,_)", "closed": true}
{"kind": "guard", "text": "3 + 16 <= 20"}
{"kind": "seen", "atom": "..."}
```

Every JSON value is a string, an array or an object, except the two booleans shown. `errors` and `violations` are always present, empty when there are none. `facts` is present exactly when `--dump` was given, and is empty when the status is `error`.

### 5.4 `verify-proof` output

With `--choices`, the first line is `choices ?a=1,?b=x`. Then one line per proof, in file order: `proof NAME ok` or `proof NAME invalid step N: MESSAGE`. Implementations agree when these lines are equal up to and including the step number; `MESSAGE` is free text. If the view is not well-formed or the proof file does not parse: `status error` and `error CODE MESSAGE` lines, exit `2`. The code for a malformed proof file is `parse`.

## 6. Limits that are deliberate

- No aggregates, no function symbols, no arithmetic in rule heads. Evaluation always terminates and is polynomial in the number of facts for a fixed rule set.
- Sorts are flat; there are no subsorts.
- Distinct entity names denote distinct things. Uncertain identity is expressed with an entity-valued unknown over a candidate set.
- Proofs cannot use absence of a derived predicate, and cannot certify guards that are not difference constraints.
- The kernel says nothing about whether a witness exists when the given one fails. Finding witnesses is the caller's job.
- Choices are checked by enumeration, so their domains must be small. One witness must serve every choice assignment; a world in which what is unknown depends on what is chosen needs separate continuities.
- `verify-proof` depends only on parsing, the static checks and the proof checker, never on the evaluator. That is the whole trusted base for anything called proved.
- Evaluation is polynomial in the number of facts only for a fixed rule set. Rule width is bounded by the work budget, not by the language.

## 7. Changes from version 1.0

Version 1.0 was implemented twice, independently, and the two implementations were compared. Each point below is a place where they disagreed or where a test showed the text to be wrong.

- **Soundness statement (4.4).** The guarantee is now conditional on the check completing without error. A proof reasons over exact integers, so it could be valid for a view whose check overflows. Found by the reference implementation's soundness test.
- **Entities in guards (2.4).** Entity constants are addends, so `X != alda` is legal.
- **Overflow (2.4).** Fixed which guard evaluations count, so the error does not depend on evaluation order.
- **Error codes (2.3, 2.6, 3.1).** Assigned for domain defects, repeated head variables, reserved words and malformed witness files.
- **Files (2).** A statement may not span files.
- **Negative literals (2.1).** Allowed wherever an integer literal is.
- **`witness_dependent` (3.4).** A fact that is also stated without unknowns does not make a violation witness-dependent.
- **Justification size (3.4, 5.3).** Repeated sub-derivations appear once, as `seen` nodes afterwards.
- **Proof format (4.1, 4.2).** `with`, `from` and `using` are omitted when empty; bindings must be exact; proof atoms must be well typed; the last step is `fact` or `derive`; ground guards use checked arithmetic; a `before` fact with an unknown gap gives no edge.
- **Output (5.2, 5.4).** Exactly one error line; proof messages are free text after the step number.
- **After cross-fuzzing the two 1.1 implementations (2.1, 2.3, 5.3).** Duplicate declarations are compared in canonical form; an out-of-range literal is `overflow` in every kind of file; the JSON `facts` key follows `--dump` even on error.

### From 1.1 to 1.2

After an independent audit of the kernel, which found no unsound acceptance and no unsound proof:

- **`witness_dependent` (3.4).** Now also set when an absence relied on could fail under another witness. Without this, a violation that vanishes under a different witness was reported as independent of the witness. The first 1.2 text covered only absences of base predicates; the reference implementation's witness-enumeration test then found the same gap for absences of derived predicates (`t(?n). picked() :- t(-2). constraint missing() :- not picked().`), and the rule was extended to them.
- **Explanations (3.4, 5.3).** Built only for JSON output, and `seen` sharing spans the whole output. Previously one tree per violation, built eagerly, was quadratic on long derivation chains: a 73 KB view needed more than 3.6 GB.
- **Work budget (5.2).** New error `resource` and `--max-work`, with stated bounds on memory and on the cost of static checks.
- **Lexical (2.1, 5.2).** Whitespace is defined; error messages are one line. A bare carriage return is an error, after the two implementations were found to disagree on whether it ends a comment.

### From 1.2 to 1.3

- **Choices (2.3, 3.5, 4.4, 5).** A second kind of variable that a check must hold for every value of. Before this, the only variable was the unknown, which needs just one value that breaks nothing, so a player's decision could only be modelled as something canon happened not to know, and a rule that most of the allowed decisions would break was reported as satisfied.
- **Markings on unknowns (2.3).** `undecided` and `unknowable` join `sealed`. They are recorded for the layer above and have no effect in the kernel.

### From 1.3 to 1.4

After the choices of 1.3 were used on a real story bible:

- **Reachable assignments (2.3, 3.5, 5).** `unreachable` statements name combinations of choices that cannot occur, so a check no longer has to hold for combinations no player can reach. Without it, dependent choices had to be merged by hand into one choice over every valid combination.
- **Proofs under one assignment (4.4, 5.4).** `verify-proof --choices`, so that a contradiction arising for one value of a choice can be proved and not only checked.
- **Evaluation (3.5).** Permission, with its condition, to evaluate once what no choice can affect. With 240 assignments on a world of a thousand statements, re-evaluating everything took about 22 ms per assignment for every command.

### From 1.4 to 1.5

After the system was used on a large body of existing lore built from conflicting in-world sources:

- **`same` (2.3, 2.6).** Two names for one thing. Before this, a being known under several names had to be entered as several entities, and nothing that was true of one transferred to the others.
- **Offset terms (2.3, 4.2, 5.1).** A date relative to an unknown, so that "year 668 of an era" does not have to assume how long the earlier eras lasted.
