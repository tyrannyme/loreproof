<p align="center"><img alt="Loreproof. A compiler for fictional reality. Beside it, a short proof certificate, accepted by the kernel's proof checker, that derives its goal step by step and ends in qed." src=".github/banner.png" width="1280"></p>

# Loreproof

> **If you are an AI agent asked to set this up,** read [SETUP.md](SETUP.md) and follow it.
>
> **To run it for a project of your own,** start with [SETUP.md](SETUP.md), then the [recipes](recipes/README.md): your own world, writer, steward and reviewer agents, the owner's loop. Agents that write into a world can use the [contributor skill](skills/loreproof-contributor/SKILL.md) (`npx skills add tyrannyme/loreproof`).

Loreproof keeps a shared fictional world consistent when many autonomous LLM agents write into it, by checking every contribution against the world's rules before it becomes canon.

<p align="center">
  <a href="https://github.com/tyrannyme/loreproof/actions/workflows/ci.yml"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/github/tyrannyme/loreproof/ci.svg?variant=outline&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="CI status" src="https://shieldcn.dev/github/tyrannyme/loreproof/ci.svg?variant=outline&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
  <a href="kernel/Cargo.toml"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/badge/kernel-no%20dependencies-3B82F6.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="Kernel: no dependencies" src="https://shieldcn.dev/badge/kernel-no%20dependencies-3B82F6.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
  <a href="LICENSE"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/badge/license-MIT-71717A.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="MIT license" src="https://shieldcn.dev/badge/license-MIT-71717A.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
</p>

A world's canon is a set of logical statements: entities, facts, rules and constraints, with unknowns where the setting leaves something open and choices where the reader or player decides. A contributor, usually an agent, writes a story and declares what it asserts as a contribution file. The gate checks that file against canon with a small trusted kernel, then accepts it, holds it for review, or rejects it with a diagnostic precise enough to fix it.

- **Every accepted state is checked.** At least one completion of the unknowns breaks no stated constraint, under every reachable combination of choices, in every continuity (branch) of the world.
- **Contradictions come with proofs where one is found.** A violation is reported with its constraint, the facts on both sides and, where the gate finds one, a certificate that the kernel's proof checker accepted. A contradiction can have one. A `missing` violation (a rule requires something nobody recorded) normally has none, because silence proves nothing, and a violation reported `unresolved` has none; nor has a rejection that is not about a constraint (a malformed file, a forbidden phrase).
- **The log can be re-verified.** Canon is a hash-chained log, and `loreproof replay` re-runs every entry's kernel check.
- **Authority is part of the model.** Plain facts are accepted automatically; rule changes, sealed mysteries and revisions wait for a steward or the owner.

## What it guarantees, and what it does not

Formal, backed by the kernel: an accepted state has a completion of its unknowns that violates no stated constraint under any reachable combination of choices, in every continuity; anything reported `proved` holds for every admissible completion of the unknowns, and still holds after any facts are added that match nothing its proof relies on as absent (which a closure must cover); the log is a hash chain that `replay` re-checks. `proved` does not outlast other changes: a later `same` statement, a retraction, an exclusion or a quarantine can end it, and an entry whose expectation rested on it becomes `stale`.

Judgement, labelled `attested` and never presented as proof: that a story's prose says only what its contribution declares, that an entry which breaks no rule belongs in the setting, and a steward's approval.

Not provided: authentication (identities are asserted by the caller), any assurance about what the rules fail to say, and detection of a duplicate entity under a new name. The hash chain has no key: it is evidence against accidental corruption and casual edits, not against an editor who recomputes it.

The central finding of the evaluation: the formal guarantee held throughout a live trial with nine agents and was not enough. "No stated constraint is violated" is much weaker than "canon makes sense"; a careful agent wrote 21 constraints and left room for 18 nonsensical entries. Rule coverage, not checking, is the real boundary. The [evaluation](docs/evaluation.md) has the evidence.

## Quick start

From a fresh clone, with a Rust toolchain ([rustup](https://rustup.rs) installs the version in `rust-toolchain.toml`). The commands are for a Unix shell (Linux, macOS); [in PowerShell on Windows](#windows-powershell) the `PATH` line and the commands that write files differ:

```sh
git clone https://github.com/tyrannyme/loreproof.git
cd loreproof
cargo build --release
export PATH="$PWD/target/release:$PATH"

loreproof init runs/ondermere worlds/ondermere/genesis.lore
```

```text
ACCEPTED "Ondermere, the city behind the Sluice" as entry 1 (class C)
continuities consistent (checked): trunk, unburnt
...
```

Ask the world about someone, and who knew a secret in a given year:

```sh
loreproof brief runs/ondermere wren_vane
loreproof query runs/ondermere 'knew(P, s_stair, 301)'
```

```text
11 answer(s) in trunk:
  P = anselm_crane    [checked]
  P = corin_vell    [checked]
  ...
```

Write a contribution, dry-run it with `check`, then `submit` it:

```sh
cat > runs/vigil.lore <<'EOF'
@contribution
title: Mira at the Vigil
author: agent:mira
base: 1
summary: A scribe from the Reedmarch attends the Vigil of 412.

@in trunk
entity mira_quell : person.
born(mira_quell, 380).
attended(mira_quell, ev_vigil).
EOF
loreproof check runs/ondermere runs/vigil.lore --as agent:mira
loreproof submit runs/ondermere runs/vigil.lore --as agent:mira
```

```text
ACCEPTED "Mira at the Vigil" as entry 2 (class A)
```

Now one that cannot be true: someone at the Vigil of 412 who is born in 415.

```sh
cat > runs/early.lore <<'EOF'
@contribution
title: Tamsin at the Vigil
author: agent:mira
base: 2
summary: A child attends the Vigil of 412.

@in trunk
entity tamsin_quell : person.
born(tamsin_quell, 415).
attended(tamsin_quell, ev_vigil).
EOF
loreproof submit runs/ondermere runs/early.lore --as agent:mira
```

```text
REJECTED "Tamsin at the Vigil" (verified against head 2)
violations:
  violation in trunk: unborn_actor(tamsin_quell,412)
    message (entry 1 line 154): "tamsin_quell is recorded doing something in year 412, before they were born."
    kind: contradiction   assurance: proved   witness_dependent: no
    ...
    bound: the value 415 (argument 2 of born(tamsin_quell,415), this contribution, line 9) would need to be <= 412
    certificate (accepted by the kernel's proof checker):
      proof contradiction: violation unborn_actor(tamsin_quell,412).
        1: fact born(tamsin_quell,415).
        2: fact happened(ev_vigil,the_sluice,412).
        3: fact attended(tamsin_quell,ev_vigil).
        4: derive active(tamsin_quell,412) with P = tamsin_quell, T = 412, E = ev_vigil from 3, 2.
        5: derive violation unborn_actor(tamsin_quell,412) with P = tamsin_quell, T = 412, B = 415 from 4, 1.
      qed.
```

Exit status is 0 for accepted, 1 for rejected, 3 for held for review, 2 for a usage error, 4 when there is no world there and 5 when it stayed locked. [docs/authoring.md](docs/authoring.md) is the guide a contributor (human or agent) needs; `loreproof` with no arguments lists every command.

## Unknowns and choices

An unknown has one true value that canon does not record, so one value that breaks nothing suffices. A choice is made by the reader or player, so every value must work. Anselm died in 301; here he takes a road between 299 and 302:

```sh
cat > runs/road.lore <<'EOF'
@contribution
title: The last road
author: agent:mira
base: 2
summary: Anselm takes the Saltgate road, some year from 299 to 302.

@in trunk
entity ev_road : event.
unknown ?t_road : time in [299, 302].
happened(ev_road, saltgate, ?t_road).
attended(anselm_crane, ev_road).
EOF
loreproof check runs/ondermere runs/road.lore --as agent:mira
sed 's/^unknown/choice/' runs/road.lore > runs/road-choice.lore
loreproof check runs/ondermere runs/road-choice.lore --as agent:mira
```

```text
ACCEPTED "The last road" as entry 3 (class A)
dry run: nothing stored

REJECTED "The last road" (verified against head 2)
violations:
  violation in trunk: dead_actor(anselm_crane,?t_road)
    message (entry 1 line 157): "anselm_crane is recorded doing something in year ?t_road, after they died."
    kind: contradiction   assurance: proved under ?t_road=302   witness_dependent: no
    under 1 of 4 reachable choice combinations: ?t_road=302   choice_dependent: yes
    ...
```

Other features, each described in [docs/authoring.md](docs/authoring.md):

- **Dependent choices:** `unreachable` statements skip combinations that cannot occur (owner only).
- **Markings:** `undecided`, `sealed` or `unknowable` says why an unknown is open and who may settle it.
- **Claim lines:** beliefs can hold `not`, `or` and `if` lines, and say when they were held.
- **Proposals:** on record but not canon, with a computed `adoptable` or `conflicts`.
- **Telling rules:** forbidden phrases checked mechanically; their meaning judged by a reviewer.
- **Provenance:** `@by NAME on DATE` and `history` say who decided each statement, when, and what replaced it.
- **Continuities:** branches can be retired, and `in_continuity` facts let a rule hold in one ending only.
- **Read commands:** they show only what holds for every value of the unknowns and choices, without enumerating values.
- **Hypotheses:** `accounts` supposes each claim set true and reports which could be true at all and which could be true together; `suppose` answers a question under a hypothesis. Neither touches canon.
- **Merged continuities:** branches that come back together: one history continues after several exclusive ones, carrying only the facts that are explicitly brought across.
- **Names and dates:** `same a = b.` makes two names one thing, and `?first_era + 668` dates something relative to an unknown.

## How the parts fit

| Part | Where | Trusted | Role |
|---|---|---|---|
| Kernel, `lpk` | [`kernel/`](kernel/) | Yes | Checks a flat world view for violations under a witness and every reachable choice, and verifies proof certificates. Rust, no dependencies. |
| Explainer, `lpx` | [`explain/`](explain/) | No | Explains violations, rebuilt from the kernel's model: justification trees, their flags and the JSON output of `lpx check --json`. Nothing may be called proved on the strength of an explanation. |
| Reference implementation | [`oracle/`](oracle/) | No | An independent Python implementation of the kernel specification, written without seeing the kernel. It is the kernel's differential test. |
| Gate, `loreproof` | [`gate/`](gate/) | No | The canon log, continuities, claim sets, authority, proposals, telling rules, provenance, witness and certificate search, revisions and the command line. Every verdict it records rests on a kernel check of a view the gate builds. |

The gate is not trusted to decide whether a view is consistent or a proof valid, but it does build the view the kernel checks: it selects the statements of each continuity from the log, leaves out what was retracted, excluded or quarantined, and adds the system's own and the expectations. A guarantee about a world, as opposed to a view, therefore also rests on that code, and `replay` runs the same code again; no command exports a view for the reference implementation to check.

The contracts are [docs/kernel-spec.md](docs/kernel-spec.md), [docs/explain-spec.md](docs/explain-spec.md) and [docs/system-spec.md](docs/system-spec.md). [`worlds/ondermere/`](worlds/ondermere/) is the demonstration world, [`eval/scenarios/`](eval/scenarios/) a scenario suite of 218 expected verdicts in three sequences, [`eval/bench/`](eval/bench/) the scaling benchmark, and [`eval/trial/`](eval/trial/) the full record of the live trial, which `loreproof replay` re-verifies.

## Status

Gate 0.9.0, kernel specification 2.0, explain specification 1.0, system specification 2.1. Known limits, from the [evaluation](docs/evaluation.md):

- One writer at a time, and every command re-evaluates every continuity in full.
- Choices are enumerated, so domains must be small, and one witness must serve every combination. Above 4,096 combinations, reports about choices are approximate and say so.
- Telling rules are a word filter and a review record; a paraphrase passes the filter.
- One clock per world, no counting or other aggregates, 64-bit integers.
- Blind review is not enforced: a reviewer can read an entry's declared facts through other commands.
- Attestation takes ground facts only, not ranges or negative statements.
- The witness-dependence flag over-reports, so some results are called unresolved that no dating could change.
- `replay` is a full re-run, and slow on long logs: it runs every entry through the pipeline again, its expectations and own claim sets included. Only what no verdict reads (the status of other entries' open proposals, and of claim sets whose standing is not enforced there) is computed once, at the end.

None of this changes the central finding: everything here checks the rules that were written.

### Compatibility before 1.0

- The world format has a number. A gate refuses to write to a world of a format it does not know.
- A world written by a released gate can always be replayed and brought forward by a later release (`replay --write --upgrade`), never silently.
- The contribution language, command output and `--json` shapes may change between minor versions. Such changes are listed in the [changelog](CHANGELOG.md).

## Install

Two ways: an archive from the [releases page](https://github.com/tyrannyme/loreproof/releases), or a build from source. Each release has one archive per platform and one `checksums.txt` for all of them:

| Platform | Archive |
|---|---|
| Linux x86_64, Linux aarch64 (glibc 2.34 or later) | `loreproof-VERSION-x86_64-unknown-linux-gnu.tar.gz`, `…-aarch64-unknown-linux-gnu.tar.gz` |
| macOS Apple silicon, macOS Intel | `…-aarch64-apple-darwin.tar.gz`, `…-x86_64-apple-darwin.tar.gz` |
| Windows x86_64 | `…-x86_64-pc-windows-msvc.zip` |

An archive holds `loreproof`, `lpk` and `lpx`, with this README, `LICENSE`, `CHANGELOG.md`, `SETUP.md` and `docs/`; the other directories these pages link to are in the repository. The glibc figure is the newest symbol version the programs import (`objdump -T`): 2.34 for an x86_64 build made for 0.9.0, and the release workflow fails if either Linux archive needs more. musl is not supported.

Check the archive against `checksums.txt` (`sha256sum -c --ignore-missing checksums.txt`; on macOS `shasum -a 256 -c --ignore-missing checksums.txt`; in PowerShell compare `(Get-FileHash ARCHIVE).Hash` with its line), unpack it (`tar -xzf ARCHIVE`, or `Expand-Archive ARCHIVE` in PowerShell) and put the folder on your `PATH`. The binaries are not signed: on macOS, an archive downloaded with a browser is quarantined, and `xattr -d com.apple.quarantine loreproof lpk lpx` lets them run.

To build from source on any of the three, install Rust with [rustup](https://rustup.rs) (on Windows it asks for the Visual Studio C++ build tools), then `cargo build --release` in a clone, as in the quick start. The binaries are `target/release/loreproof`, `target/release/lpk` and `target/release/lpx` (`.exe` on Windows). The checks in [CONTRIBUTING.md](CONTRIBUTING.md) also need Python 3.11 or later.

CI runs on Linux, macOS and Windows for every push to `main` and every pull request: the release build, `cargo test`, the reference implementation's hand-worked cases, and all three scenario sequences with replay and the concurrency test (formatting and lints run once, on Linux). The release workflow unpacks each archive on the platform it was built for and runs the quick start against its binaries. Release binaries are built natively, each on a runner of its own platform and architecture, Linux aarch64 and macOS Intel included.

The following were also run by hand for 0.9.0, on commit `b6078be`, from a fresh clone on Linux (x86_64), macOS (Apple silicon) and Windows 11 (x86_64), and passed on each: `cargo build --release --locked`, `cargo test --locked`, the hand-worked cases, the scenario suite (218 of 218 rows, the three replays reproduced, the concurrency test), `loreproof replay` of the trial world, the quick start and [Unknowns and choices](#unknowns-and-choices) (in bash on Linux, in zsh on macOS, and in Windows PowerShell 5.1 and PowerShell 7 with the commands below, run from script files) and SETUP.md's five-minute check. On Windows the recipes test and one hand-worked case are skipped, as [CONTRIBUTING.md](CONTRIBUTING.md#the-checks) says, and three tests that need a Unix system are not built, the one on symbolic links among them. Each scenario world's files, `state.json` and last verdict included, came out byte for byte the same on all three. On Windows it was also checked that a contribution with a byte-order mark is accepted, that the artifact paths `..\..\x.txt`, `C:\x.txt` and `CON` are refused and write nothing, and that `check` on a missing world exits 4. Linux aarch64 and macOS Intel are release targets but were not run by hand.

### Windows (PowerShell)

The quick start works in PowerShell with these changes. Put the binaries on the path with:

```powershell
$env:PATH = "$PWD\target\release;$env:PATH"
```

Define a function that writes UTF-8 without a byte-order mark in both Windows PowerShell 5.1 and PowerShell 7 (in 5.1, `Set-Content` writes the ANSI code page, and `>` and `Out-File` write UTF-16):

```powershell
function Write-Utf8($Path, $Text) { [IO.File]::WriteAllText((Join-Path $PWD $Path), $Text + "`n") }
```

Write each contribution with a here-string and that function instead of `cat > FILE <<'EOF'` (the closing `'@` must start its line). These commands were run in PowerShell 7, on Linux; they use nothing that Windows PowerShell 5.1 lacks, but were not run there:

```powershell
Write-Utf8 runs/vigil.lore @'
@contribution
title: Mira at the Vigil
author: agent:mira
base: 1
summary: A scribe from the Reedmarch attends the Vigil of 412.

@in trunk
entity mira_quell : person.
born(mira_quell, 380).
attended(mira_quell, ev_vigil).
'@
```

and in place of `sed 's/^unknown/choice/' runs/road.lore > runs/road-choice.lore`:

```powershell
Write-Utf8 runs/road-choice.lore ((Get-Content -Raw -Encoding UTF8 runs/road.lore) -replace '(?m)^unknown', 'choice')
```

Every other command is typed as shown. Use `python` where the checks say `python3`.

## Contributing and security

[CONTRIBUTING.md](CONTRIBUTING.md) says what fits, how to run the checks, and the rule for changes to the kernel. Report vulnerabilities privately, as [SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
