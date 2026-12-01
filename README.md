<p align="center"><img alt="Loreproof. A compiler for fictional reality. Beside it, a short proof certificate, accepted by the kernel's proof checker, that derives its goal step by step and ends in qed." src=".github/banner.png" width="1280"></p>

# Loreproof

Loreproof keeps a shared fictional world consistent when many autonomous LLM agents write into it, by checking every contribution against the world's rules before it becomes canon.

<p align="center">
  <a href="https://github.com/tyrannyme/loreproof/actions/workflows/ci.yml"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/github/tyrannyme/loreproof/ci.svg?variant=outline&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="CI status" src="https://shieldcn.dev/github/tyrannyme/loreproof/ci.svg?variant=outline&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
  <a href="kernel/Cargo.toml"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/badge/kernel-no%20dependencies-3B82F6.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="Kernel: no dependencies" src="https://shieldcn.dev/badge/kernel-no%20dependencies-3B82F6.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
  <a href="LICENSE"><picture><source media="(prefers-color-scheme: dark)" srcset="https://shieldcn.dev/badge/license-MIT-71717A.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=dark"><img alt="MIT license" src="https://shieldcn.dev/badge/license-MIT-71717A.svg?variant=secondary&amp;size=sm&amp;font=geist&amp;mode=light"></picture></a>
</p>

A world's canon is a set of logical statements: entities, facts, rules and constraints, with unknowns where the setting leaves something open. A contributor, usually an agent, writes a story and declares what it asserts as a contribution file. The gate checks that file against canon with a small trusted kernel, then accepts it, holds it for review, or rejects it with a diagnostic precise enough to fix it.

- **Every accepted state is checked.** At least one completion of the unknowns breaks no stated constraint, in every continuity (branch) of the world.
- **Contradictions come with proofs.** A rejection names the constraint, the facts on both sides, and a certificate that the kernel's proof checker accepted.
- **The log can be re-verified.** Canon is a hash-chained log, and `loreproof replay` re-runs every entry's kernel check.
- **Authority is part of the model.** Plain facts are accepted automatically; rule changes, sealed mysteries and revisions wait for a steward or the owner.

## What it guarantees, and what it does not

Formal, backed by the kernel: an accepted state has a completion of its unknowns that violates no stated constraint, in every continuity; anything reported `proved` holds for every admissible completion and survives later additions; the log is a hash chain that `replay` re-checks.

Judgement, labelled `attested` and never presented as proof: that a story's prose says only what its contribution declares, that an entry which breaks no rule belongs in the setting, and a steward's approval.

Not provided: authentication (identities are asserted by the caller), any assurance about what the rules fail to say, and detection of a duplicate entity under a new name.

The first milestone's central finding: the formal guarantee held throughout a live trial with nine agents and was not enough. "No stated constraint is violated" is much weaker than "canon makes sense"; a careful agent wrote 21 constraints and left room for 18 nonsensical entries. Rule coverage, not checking, is the real boundary. The [evaluation](docs/evaluation.md) has the evidence.

## Quick start

From a fresh clone, with a Rust toolchain ([rustup](https://rustup.rs) installs the version in `rust-toolchain.toml`):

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
    tamsin_quell is recorded doing something in year 412, before they were born.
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

Exit status is 0 for accepted, 1 for rejected, 3 for held for review and 2 for a usage error. [docs/authoring.md](docs/authoring.md) is the guide a contributor (human or agent) needs; `loreproof` with no arguments lists every command.

## How the parts fit

| Part | Where | Trusted | Role |
|---|---|---|---|
| Kernel, `lpk` | [`kernel/`](kernel/) | Yes | Checks a flat world view for violations under a witness, and verifies proof certificates. Rust, no dependencies. |
| Reference implementation | [`oracle/`](oracle/) | No | An independent Python implementation of the kernel specification, written without seeing the kernel. It is the kernel's differential test. |
| Gate, `loreproof` | [`gate/`](gate/) | No | The canon log, continuities, claim sets, authority, witness and certificate search, revisions and the command line. Every verdict it records rests on a kernel check. |

The contracts are [docs/kernel-spec.md](docs/kernel-spec.md) and [docs/system-spec.md](docs/system-spec.md). [`worlds/ondermere/`](worlds/ondermere/) is the demonstration world, [`eval/scenarios/`](eval/scenarios/) a scenario suite of 85 expected verdicts, [`eval/bench/`](eval/bench/) the scaling benchmark, and [`eval/trial/`](eval/trial/) the full record of the live trial, which `loreproof replay` re-verifies.

## Status

First milestone. Known limits, from the [evaluation](docs/evaluation.md):

- One writer at a time, and every command re-evaluates every continuity in full; `submit` takes about 3 s at 150 thousand facts.
- Blind review is not enforced: a reviewer can read an entry's declared facts through other commands.
- Attestation cannot express ranges or negative statements.
- The witness-dependence flag over-reports, so some results are called unresolved that no dating could change.
- `replay` recomputes expectations and claim statuses once at the end, not per entry.

## Install

Each tagged release has `loreproof` and `lpk` for x86_64 Linux attached, with a `checksums.txt`, on the [releases page](https://github.com/tyrannyme/loreproof/releases). There is no tagged release yet; until there is, build from source:

```sh
git clone https://github.com/tyrannyme/loreproof.git
cd loreproof
cargo build --release    # target/release/loreproof and target/release/lpk
```

## Contributing and security

[CONTRIBUTING.md](CONTRIBUTING.md) says what fits, how to run the checks, and the rule for changes to the kernel. Report vulnerabilities privately, as [SECURITY.md](SECURITY.md) describes.

## License

[MIT](LICENSE)
