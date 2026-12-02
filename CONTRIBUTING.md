# Contributing to Loreproof

Thank you for helping. Loreproof rests on a small trusted kernel, so it helps to know what fits before you write code. Read [docs/evaluation.md](docs/evaluation.md) first: it says what exists, what is guaranteed, and what is known to be weak.

## What fits

Loreproof keeps one shared fictional world consistent while many contributors, usually LLM agents, write into it. The kernel decides whether a world view violates its constraints and whether a proof certificate is valid; the gate does everything else and is not trusted for verdicts.

Good contributions:

- Bug fixes, especially anything where an output disagrees with [docs/system-spec.md](docs/system-spec.md) or [docs/kernel-spec.md](docs/kernel-spec.md).
- Scenarios for [`eval/scenarios/`](eval/scenarios/), with expectations derived from the specifications, not from the program.
- Gate performance: the [benchmark](eval/bench/RESULTS.md) ends with the three changes that would move its limits most.
- Clearer diagnostics, documentation and the contributor guide, [docs/authoring.md](docs/authoring.md).
- New demonstration worlds, or fixes to the rules of Ondermere.

Out of scope:

- Making the kernel bigger for convenience. Anything that can live in the gate belongs there.
- Judging prose, plausibility or style automatically. Loreproof checks declared statements; judgement stays `attested`.
- Accounts, authentication or a hosted service.

If you are unsure, open an issue and ask before you build.

## Setup

You need a Rust toolchain ([rustup](https://rustup.rs) installs the version pinned in `rust-toolchain.toml`) and Python 3.11 or later, on Linux, macOS or Windows. Nothing else is needed for the checks CI runs.

```sh
git clone https://github.com/tyrannyme/loreproof.git
cd loreproof
cargo build --release    # target/release/loreproof, lpk and lpx (.exe on Windows)
```

The repository's `.gitattributes` checks every file out byte for byte, whatever `core.autocrlf` says: the trial world's hash chain and the test cases about carriage returns depend on it. Keep it that way.

Worlds, scratch files and benchmark data go under `runs/`, which is git-ignored.

## The checks

CI runs these on every pull request, formatting and lints on Linux and the rest on Linux, macOS and Windows. For 0.9.0, the four after the lints were also run by hand on commit `b6078be` from a fresh clone on Linux (x86_64), macOS (Apple silicon) and Windows 11 (x86_64), and all passed, with the skips described below. Run them from the repository root before you push; all must pass. On Windows, type `python` for `python3`; the same paths work there.

```sh
cargo fmt --all --check
cargo clippy --all-targets --locked -- -D warnings
cargo test --locked
cargo build --release --locked
python3 oracle/run_cases.py target/release/lpk oracle/tests/cases --explainer target/release/lpx
python3 eval/run_scenarios.py --bin target/release/loreproof
```

`cargo test` covers the whole workspace: the kernel, the explainer and the gate. Its recipes test runs SETUP.md, the recipes and the contributor skill as written, with `bash`; on Windows it is ignored, with that reason in the output, because the documents' commands are for a Unix shell. `run_cases.py` runs the reference implementation's 301 hand-worked cases against the kernel, and validates the explainer's JSON output on the 37 that have a JSON fixture; on Windows it skips, and names, the one case whose file name Windows does not allow. `run_scenarios.py` runs the scenario suite's three sequences (218 rows), each on its own fresh world, checks every verdict against its expectation, replays each world's log, and runs a concurrency test; it writes its results under `runs/` and takes five to ten minutes with a release build (in the 0.9.0 check, about five on macOS, six on Linux and ten on Windows). Every command it runs has a 120-second time limit (600 seconds for `replay`, which re-checks every entry) and a 4 GB address-space limit where the platform allows one (Linux; not macOS or Windows), and its output says which limits are in force. To run one sequence alone, without the concurrency test, pass `--sequence 1`, `2` or `3` and `--concurrency no`; `--help` lists the rest. Both scripts use the Python standard library only, and both exit non-zero on any mismatch. `cargo fmt --all` fixes formatting. Three gate tests that need a Unix system are not built on Windows: the ones on symbolic links, on an argument that is not UTF-8, and on a write that fails after the entry is in the log.

## Slow and optional suites

These are not in CI. Run each under a memory cap, as shown, so that a runaway case cannot take the machine with it. The commands are for Linux (`ulimit -v`, `timeout`); the benchmark is Linux-only (see [eval/bench/README.md](eval/bench/README.md)).

```sh
# Kernel against the reference implementation on generated inputs, checks and proofs.
( ulimit -v 4000000; timeout 300 python3 oracle/fuzz.py target/release/lpk "python3 oracle/ref_lpk.py" --cases 1000 --explainer 1 target/release/lpx --explainer 2 "python3 oracle/ref_lpk.py" )

# Every accepted certificate, tested under every witness and under random extensions of the view.
( ulimit -v 4000000; timeout 300 python3 oracle/proof_soundness.py --cases 1000 --save-to runs/soundness )

# The witness-dependence flag, by enumerating all witnesses.
( ulimit -v 4000000; timeout 300 python3 oracle/witness_flag_test.py --cases 1000 )

# Choices, in the reference implementation: the universal check against a loop over every assignment,
# and the choice-dependence flag against every complete assignment.
( ulimit -v 4000000; timeout 300 python3 oracle/universal_choices_test.py --cases 1000 )
( ulimit -v 4000000; timeout 300 python3 oracle/choice_flag_test.py --cases 1000 )

# The gate benchmark, smallest size (see eval/bench/RESULTS.md for the rest).
( ulimit -v 4000000; timeout 300 env PERSONS=100 python3 eval/bench/bench.py ops --reps 1 )
```

The fuzzer and the soundness, witness and choice tests need only the standard library. Comparing the reference implementation with clingo, as a third independent answer, needs the `clingo` package in a virtual environment:

```sh
python3 -m venv oracle/.venv
oracle/.venv/bin/pip install 'clingo>=5.8.3'
( ulimit -v 4000000; timeout 300 oracle/.venv/bin/python oracle/fuzz.py "oracle/.venv/bin/python oracle/ref_lpk.py" "oracle/.venv/bin/python oracle/to_clingo.py" --cases 1000 )
```

Each prints a summary line with the number of disagreements, mismatches or counterexamples, which must be zero.

## Releases

A tag `vX.Y.Z` starts `.github/workflows/release.yml`. Before tagging, set the version in `gate/Cargo.toml`, and give its section in `CHANGELOG.md` a dated heading, `## [X.Y.Z] - YYYY-MM-DD`: the workflow fails if the heading still says "Unreleased", and that section becomes the release notes. It runs the tests and builds on each platform, fails if a Linux program needs a newer glibc than the README states, and runs `.github/smoke-test.sh`, the README's quick start, against each unpacked archive. `bash .github/smoke-test.sh target/release` does the same for a local build.

## Changes to the kernel

`kernel/` is the trusted base: every verdict Loreproof gives is only as sound as it is. A change there needs, in the same pull request:

- a matching change to [docs/kernel-spec.md](docs/kernel-spec.md), including an entry in its change list (section 7);
- the matching change to the reference implementation in [`oracle/`](oracle/), with hand-worked cases for the new behaviour in `oracle/tests/cases/`;
- a run of the differential fuzzer and the soundness test above, with their summary lines in the description.

The two implementations must not be written by looking at each other. Write each from the specification alone, ideally by different people; if one person does both, write the specification change first and treat it as the only source. The differential test means something only because the implementations are independent. Where they disagree, one of them or the specification is wrong, and the fix often belongs in the specification.

The kernel has no dependencies, and that is part of the design: keep it that way.

## Pull requests

A pull request should include:

- What it changes and why, in a few sentences, with the specification sections it touches.
- Tests for the change: a Rust test, a hand-worked case, or a scenario, whichever fits.
- Updated specifications and docs if it changes a command, an output, a rule or a verdict.
- Passing checks.

Keep it to one change. A small pull request is reviewed sooner.

## Security

Do not open a public issue for a vulnerability. See [SECURITY.md](SECURITY.md).

## Licence

By contributing, you agree that your contributions are licensed under the [MIT licence](LICENSE).
