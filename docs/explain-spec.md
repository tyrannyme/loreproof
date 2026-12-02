# Loreproof explanations

Version 1.0. This document specifies how a violation is explained: the justification tree, the flags derived from it, and the JSON form. It was sections 3.4 and 5.3 of the kernel specification until kernel specification 2.0 moved explanations out of the kernel.

## 1. Why this is not in the kernel

The kernel (`docs/kernel-spec.md`) answers two questions: which constraints a view violates under a witness, for every reachable choice assignment, and whether a proof certificate is valid. Those answers are what acceptance rests on, and the code that gives them is kept as small as it can be. Saying *why* a violation occurs is a different job. An explanation can be wrong without any contribution being wrongly accepted, it needs machinery the two questions do not (recording or re-deriving derivations, rendering them), and it is where the largest resource hazards were found. Explanations are therefore produced outside the kernel, by the crate `explain/` (binary `lpx`), from the kernel's model. They are not trusted: nothing may be called proved on the strength of an explanation, only on a certificate the kernel accepts.

`lpx check` takes the same files and options as `lpk check`, plus `--json`, and with `--json` prints the object of section 3. Its `status`, `violations` (as atoms), `choices` and `facts` must equal what `lpk check` prints for the same input.

## 2. Justifications and flags


For each violation the explainer reports one *justification*: the constraint and its variable binding, and for each body literal, recursively:

- for a positive atom of a base predicate, the source fact or facts (written as in the view, unknowns unsubstituted) that the witness maps to it;
- for a positive atom of a derived predicate, one rule instance that derives it, with its own body justified the same way;
- for a negated atom, the ground pattern found absent, and whether a closure in the view covers it (a closure covers a pattern when, in every column, the closure has `_` or the same constant as the pattern);
- for a guard, the instantiated comparison.

Which of several possible derivations is reported is unspecified. The reported one must be valid. Justifications are produced only for JSON output; computing the status and the list of violations must not build them.

A derived atom that was already expanded earlier in the same output, in this violation's tree or in the tree of a violation listed before it, is not expanded again; it appears as a `seen` node (section 3). The whole output therefore has at most one expanded node per distinct derived atom, its size is linear in the size of the model, and implementations must build it without recursion depth proportional to the derivation depth.

Each violation carries two derived flags: `witness_dependent` (the constraint body contains an unknown; or some fact node in its justification has no source free of unknowns, since a fact that is also stated literally holds whatever the witness; or some absent pattern in its justification could be present under another witness. For a pattern of a base predicate that is the case when a fact of the view that contains an unknown may match it, in the sense of rule 2 of section 4.2 of the kernel specification. For a pattern of a derived predicate `d` it is the case when any fact of the view that contains an unknown belongs to a base predicate that `d` depends on, directly or through other derived predicates, positively or negatively: a deliberately coarse test, since it ignores the pattern. The justification here means the full derivation, looking through `seen` nodes. The flag is sound in one direction: when it is false, the same violation occurs under every valid witness for which the check completes, for the same choice assignment. In a view with `unreachable` statements whose bodies depend on an unknown, another witness may make that assignment unreachable, in which case the violation is skipped with it; the flag says nothing about reachability) and `open_absences` (the list of absent patterns not covered by a closure).


Each violation carries a third flag, `choice_dependent` (always present, `false` in a view without choices), defined exactly as `witness_dependent` is above with "choice" in place of "unknown". When it is false, the same violation is reported under every choice assignment for which the check completes. (Choices and reachability are defined in section 3.5 of the kernel specification.)

## 3. JSON output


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

## 4. How explanations are checked

The reference implementation (`oracle/`) contains a validator that takes a JSON explanation and the view it is about and verifies it independently: every fact node is a model fact with correct sources; every rule or constraint node is a correct instance of a statement of the view under its binding, with each body literal matched by a child; every absent pattern has no match in the model and its `closed` flag is right; every guard holds; every `seen` atom was expanded earlier; and the three flags are what the tree implies. The differential fuzzer runs it on every well-formed case. The flags' one-directional guarantees are tested by enumerating witnesses and choice assignments.
