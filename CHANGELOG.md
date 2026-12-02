# Changelog

All notable changes to Loreproof are recorded in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.9.0] - Unreleased

The first release.

### Added

- **Kernel (`lpk`).** The trusted checker, in Rust with no dependencies, implementing kernel specification 2.0 (`docs/kernel-spec.md`). It answers two questions only: which constraints a flat world view violates under a witness, for every reachable combination of choices, and whether a proof certificate is valid. It supports open predicates and closures, bounded unknowns, choices with `unreachable` statements, `same` statements between names, dates relative to an unknown, and a work budget that reports `resource` instead of a verdict.
- **Explainer (`lpx`).** A separate, untrusted program (`explain/`, explain specification 1.0, `docs/explain-spec.md`) that says why a violation occurs: its justification tree, the `witness_dependent`, `choice_dependent` and `open_absences` flags, and the JSON form. Nothing is called proved on the strength of an explanation; the reference implementation validates explanations independently.
- **Gate (`loreproof`).** The command line that agents use, specified by system specification 2.1 (`docs/system-spec.md`). Every verdict it records rests on a kernel check.
  - *Canon:* an append-only log whose hash chain covers each entry's contribution, artifacts and decision record (author, approvals, class, versions, stored witnesses), with attestations in a chain of their own; `replay` rebuilds the state from the log, re-runs every kernel check with the recorded witness, and derives every consequence again to compare with what was recorded.
  - *Contributions:* one text file of directives and kernel statements; `check` for a dry run and `submit` to accept, hold for review or reject, with a diagnostic that names the constraint, the facts on both sides and, where one is found, a certificate.
  - *Continuities:* branches that inherit their parent's view and may exclude from it; retired continuities; merged continuities that bring several branches back together through explicitly carried facts.
  - *Incomplete knowledge:* open predicates and closures; bounded unknowns marked `undecided`, `sealed` or `unknowable`, with settling and narrowing rules; choices that must work for every reachable value; deterministic, bounded witness search; certificate search with a stated minimum.
  - *Subjective content:* claim sets whose content never enters canon, with computed status (`alleged`, `entailed`, `refuted`, `open`) for plain, `not`, `or`, `if`, `same` and `not same` lines, declared standing, and hypotheses (`accounts`, `suppose`) that report which accounts could be true, alone and together.
  - *Authority:* classes A, B and C computed from content, steward and owner approval, review packets, and rules for anchored constraints and free exemptions.
  - *Expectations, proposals and revisions:* expectations that mark dependent entries stale; proposals with a computed `adoptable` or `conflicts`; revisions that quarantine what they invalidate; `repair-plan`.
  - *Telling and provenance:* telling rules with forbidden phrases checked mechanically and their meaning judged by a reviewer (`attest`); `@by NAME on DATE` attribution and `history`.
  - *Reading:* `query`, `brief`, `explain`, `why-not`, `prove`, `vocab`, `unknowns`, `diff`, `strands`, `coverage`, `blind` and others, which show only what holds for every completion of the unknowns, decided in one place for read commands and claim statuses alike, and never reveal a witness value: what was shown to vary is left out and counted, and what could not be decided is said to be `not decided`.
- **Reference implementation (`oracle/`).** An independent Python implementation of the kernel specification, written without seeing the kernel, with a differential fuzzer, a clingo translation, hand-worked cases, and soundness tests for proofs, the witness-dependence flag and choices.
- **Test suites.** Rust unit and integration tests, including a brute-force comparison of the gate's own verdicts with the kernel; the reference implementation's hand-worked cases; and a scenario suite of three sequences (`eval/scenarios/`) whose expected verdicts were derived from the specifications alone.
- **Guides for people and agents.** A setup guide that an agent follows to install Loreproof for a project (`SETUP.md`), recipes for common workflows such as importing a story bible, branching stories and running writer, steward and reviewer agents (`recipes/`), a contributor skill for agents (`skills/loreproof-contributor/`), and a contributor guide (`docs/authoring.md`).
- **Platforms.** Linux, macOS and Windows: CI builds on all three and runs the Rust tests, the hand-worked cases and the scenario suite (on Windows without the recipes test and one case), and release archives are built natively for Linux (x86_64, aarch64), macOS (Apple silicon, Intel) and Windows (x86_64).
- **Demonstration and evaluation material.** The demonstration world `worlds/ondermere/`, the record of a live trial with nine agents (`eval/trial/`), and the gate's scaling benchmark (`eval/bench/`).

### Compatibility

- The world format has a number. A gate refuses to write to a world of a format it does not know.
- A world written by a released gate can always be replayed and brought forward by a later release (`replay --write --upgrade`), never silently.
- Before 1.0, the contribution language, command output and `--json` shapes may change between minor versions. Such changes are listed in this file.

### Known limits

- The guarantee is relative to the rules: an entry that breaks no stated constraint is accepted however implausible it is.
- One writer at a time, every command re-evaluates every continuity in full, and choices are enumerated, so their domains must be small.
- Identities are asserted by the caller, not authenticated, and blind review is not enforced. The log's hash chain has no key: it does not stop an editor who recomputes it.

[`docs/evaluation.md`](docs/evaluation.md) has the evidence and the full list of defects and limits.
