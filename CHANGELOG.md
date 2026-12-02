# Changelog

All notable changes to Loreproof are recorded in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.9.0] - Unreleased

The first release.

### Added

- **Kernel (`lpk`).** The trusted checker, in Rust with no dependencies, implementing kernel specification 1.5 (`docs/kernel-spec.md`). It checks a flat world view for violations under a witness and under every reachable combination of choices, and verifies proof certificates. It supports open predicates and closures, bounded unknowns, choices with `unreachable` statements, `same` statements between names, dates relative to an unknown, and a work budget that reports `resource` instead of a verdict.
- **Gate (`loreproof`).** The command line that agents use, specified by system specification 2.0 (`docs/system-spec.md`). Every verdict it records rests on a kernel check.
  - *Canon:* a hash-chained, append-only log of contributions, with `replay` to rebuild and re-verify the state from the log.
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
- **Demonstration and evaluation material.** The demonstration world `worlds/ondermere/`, the record of a live trial with nine agents (`eval/trial/`), the gate's scaling benchmark (`eval/bench/`), and a contributor guide (`docs/authoring.md`).

### Known limits

- The guarantee is relative to the rules: an entry that breaks no stated constraint is accepted however implausible it is.
- One writer at a time, every command re-evaluates every continuity in full, and choices are enumerated, so their domains must be small.
- Identities are asserted by the caller, not authenticated, and blind review is not enforced.

[`docs/evaluation.md`](docs/evaluation.md) has the evidence and the full list of defects and limits.
