# Set up Loreproof

You are an AI agent, and the person asked you to set up Loreproof for a project. Follow the steps in order, run every command yourself, change nothing outside what a step names, and end with the report in the last step.

Loreproof keeps a shared fictional world consistent while many contributors, usually agents, write into it. One program, `loreproof`, does everything: it keeps a world in a directory, checks each contribution against the world's rules, and accepts it, holds it for review, or rejects it with a diagnostic. A second, `lpk`, is the trusted kernel on its own, and a third, `lpx`, explains the kernel's findings; nothing here needs either directly. Set up means: the program is built and on hand, a world exists for the project, it is in version control, everyone who will write to it has an identity, and a check has shown it working.

## Before you start

Tell the person, in one or two lines: "I will download a Loreproof release or build it from source (which needs a Rust toolchain), create one world directory in this project, and add one line to its .gitignore. Nothing else changes." If they have not said what the world is about, ask before step 4; steps 1 to 3 do not need it.

## 1. Get the binaries

**From a release.** If the [releases page](https://github.com/tyrannyme/loreproof/releases) has an archive for this platform (Linux x86_64 or aarch64 with glibc 2.34 or later, macOS Apple silicon or Intel, Windows x86_64), it holds `loreproof`, `lpk` and `lpx`, and `checksums.txt` beside it covers it. `ldd --version` prints the glibc version. The README's [Install](README.md#install) section lists the archives and how to check and unpack them, and says where the glibc figure comes from. Otherwise build from source.

**From source.** On Linux, macOS or Windows, you need git and a Rust toolchain ([rustup](https://rustup.rs) installs the version the repository pins; rustup is the person's to install, so ask first if `cargo` is missing). Clone outside the project, for instance next to it:

<!-- not run -->
```sh
git clone https://github.com/tyrannyme/loreproof.git
cd loreproof
cargo build --release
```

These commands are the same in a Unix shell and in PowerShell. The build takes a few minutes and ends with `Finished`. The programs are `target/release/loreproof`, `target/release/lpk` and `target/release/lpx` (`.exe` on Windows).

Make `loreproof` reachable in one of two ways, and say which in your report:

- for this shell only: `export PATH="$PWD/target/release:$PATH"`, run in the clone, or `export PATH="$PWD:$PATH"` in the unpacked archive (in PowerShell on Windows, the line in the README's [PowerShell section](README.md#windows-powershell), or `$env:PATH = "$PWD;$env:PATH"` in the unpacked archive);
- or copy the programs into a directory already on `PATH`, such as `~/.local/bin`.

Do not edit shell startup files; if the person wants it permanent, give them the line. If neither is possible, use the full path to `loreproof` in every command below.

## 2. Check that it runs

```sh
loreproof # exit 2
```

It prints every command, starting with `usage:`, and exits with status 2, which is normal with no arguments. `loreproof --version` prints the version of the gate and of the kernel, explain and system specifications it implements; the gate version is also recorded in each world's `state.json` as `"gate"`.

## 3. A five-minute check

In an empty scratch directory (not the project), save this genesis as `try-genesis.lore`:

<!-- file try-genesis.lore -->
```lore
@contribution
title: A world to try
author: owner
base: 0
summary: Two people, one event, and the rule that nobody acts before they are born.

@in trunk
sort person.
sort event.
pred born(person, time).
pred held(event, time).
pred attended(person, event).
%! {P} attended {E} in year {T}, before they were born in {B}.
constraint unborn(P, E, T, B) :- attended(P, E), held(E, T), born(P, B), T < B.
entity rhea : person.
entity ostin : person.
entity ev_launch : event.
born(rhea, 10).
born(ostin, 30).
held(ev_launch, 25).
attended(rhea, ev_launch).
```

and two contributions, `try-ok.lore`:

<!-- file try-ok.lore -->
```lore
@contribution
title: A guest at the launch
author: agent:test
base: 1
summary: Someone else at the launch.

@in trunk
entity mael : person.
born(mael, 5).
attended(mael, ev_launch).
```

and `try-bad.lore`, which breaks the rule:

<!-- file try-bad.lore -->
```lore
@contribution
title: Ostin at the launch
author: agent:test
base: 2
summary: Ostin at a launch held five years before Ostin was born.

@in trunk
attended(ostin, ev_launch).
```

Then:

```sh
loreproof init try try-genesis.lore
loreproof submit try try-ok.lore --as agent:test
loreproof submit try try-bad.lore --as agent:test # exit 1
loreproof replay try
```

```text
ACCEPTED "A world to try" as entry 1 (class B)
continuities consistent (checked): trunk
...
ACCEPTED "A guest at the launch" as entry 2 (class A)
REJECTED "Ostin at the launch" (verified against head 2)
violations:
  violation in trunk: unborn(ostin,ev_launch,25,30)
    message (entry 1 line 14): "ostin attended ev_launch in year 25, before they were born in 30."
    kind: contradiction   assurance: proved   witness_dependent: no
...
entry 1: hash chain ok, kernel checks ok, authority ok, verdict reproduced
entry 2: hash chain ok, kernel checks ok, authority ok, verdict reproduced
state.json reproduced byte for byte
```

Exit statuses: 0 accepted, 1 rejected, 3 held for review, 2 usage error, 4 no world there, 5 the world stayed locked. If you saw these four results, it works. Delete the scratch directory.

## 4. Create the project's world

A world is one directory, created from a genesis: the first contribution, holding the vocabulary, the rules, and what is true at the start. Writing a genesis is the person's decision (they become its owner); [recipes/start-your-own-world.md](recipes/start-your-own-world.md) walks through one, and [recipes/importing-a-story-bible.md](recipes/importing-a-story-bible.md) covers turning existing notes into one. Once there is a genesis file, in the project:

<!-- not run -->
```sh
mkdir -p lore
loreproof init lore/world lore/genesis.lore
```

**Where it lives.** One directory, on one machine, that every contributor reaches by the same path. The gate takes a lock on it, so commands that change it run one at a time, and each waits up to 120 seconds for the lock (`--lock-wait SECONDS`). Never let two copies of a world be written to: a log cannot be merged, and two copies that each accepted an entry 5 are two different worlds.

**What goes in version control.** All of the world directory except its lock file. It holds only regular files and directories: the gate refuses a world that has a symbolic link. Add this line to the project's `.gitignore`:

```text
lore/world/.lock
```

`loreproof init` writes a `.gitattributes` with `* -text` into the world directory: the log's hashes cover exact bytes, so git must not convert line endings there. Commit it. A world that lacks the file needs it before the project is cloned on a machine with `core.autocrlf` set (the default of Git for Windows), where `replay` would otherwise fail with `the contribution's SHA-256 does not match its verdict`.

`log/` is the canon (append-only: commit it after every change), `attest.log` is the chain of reviewers' attestations (append-only too), `pending/` holds what waits for review, and `state.json` is a cache that `loreproof replay WORLD --write` can rebuild. Contributors' working files (their drafts and stories) belong in their own directories; the accepted ones are copied into `log/`.

## Identities and roles

Every command that changes a world takes `--as ID`, and the gate enforces what each identity may do:

| Identity | May |
|---|---|
| `owner` | everything; class C (new rules, sealed mysteries, telling rules, retiring branches) needs it |
| `steward:NAME` | approve or reject held contributions of class B, and reject any; record overruling telling verdicts |
| `agent:NAME` | submit contributions; class A is accepted at once, the rest is held |
| `reviewer:NAME` | record a blind review with `attest` |

A contribution's `author:` line must equal the `--as` that submits it. Two identities with the same `NAME` are one party: `steward:mira` cannot approve `agent:mira`'s work, and `reviewer:mira` cannot review it. The name `owner` is reserved: `agent:owner`, `steward:owner` and `reviewer:owner` are rejected. Give every agent its own name, and tell it its identity in its instructions (the [recipes](recipes/README.md) have text to paste).

## What the gate does not do

**It does not authenticate anyone.** `--as` is whatever the caller types. Anyone who can run `loreproof` on the world can submit as `owner`, approve as any steward, or review their own work under another name; anyone who can write the directory can change its files. The gate records identities and enforces the rules between them; it cannot know who is typing. The surrounding setup must provide:

- **Who may use which identity.** For one person running their own agents, that can be the honour system plus each agent's instructions. For anything more, agents must not run `loreproof` directly: run it for them through a wrapper or service that fixes `--as` for each caller, and keep `owner` for the person.
- **Who may write the world directory.** Writers only need to run `submit` through that wrapper; reviewers need no access to it at all ([recipes/reviewer-agent.md](recipes/reviewer-agent.md)).
- **A history nobody can rewrite.** The log is hash-chained, which shows whether it changed since its verdicts were written, not who wrote it. Version control with a remote you control does that ([recipes/auditing-a-world.md](recipes/auditing-a-world.md)).

**It checks only the rules that were written.** An entry that breaks no stated rule is accepted however wrong it is for the setting, including a second name for an existing person. `loreproof coverage WORLD` lists where the rules are silent; a steward catches the rest.

**It does not keep a review blind.** A reviewer who can read the world can read the entry's facts.

## 5. Install the contributor skill (optional)

The repository has a skill for agents that write into a world, `skills/loreproof-contributor/`. With the `skills` tool, which offers the skill and asks which coding agents to install it for:

<!-- not run -->
```sh
npx skills add tyrannyme/loreproof
```

That command downloads and runs a package: ask the person before running it. Without it, copy `skills/loreproof-contributor/` from a clone of the repository (release archives do not hold it) into the agent's skills directory (`.claude/skills/` in the project for Claude Code, `~/.codex/skills/` for Codex), or anywhere and name the path in the agent's instructions ([recipes/writer-agent.md](recipes/writer-agent.md)).

## 6. Report

Tell the person, briefly:

- that Loreproof is installed, from a release or from source, where the programs are, and how `loreproof` is reached (PATH for this shell, a copied binary, or the full path);
- that the five-minute check passed (accepted, accepted, rejected, replayed), or what failed, with the output;
- the world directory, if you created one, and the `.gitignore` line you added;
- that identities are not authenticated, in one sentence, and that the [recipes](recipes/README.md) show how to run writers, a steward, a reviewer and the owner's loop.

## If something goes wrong

- **`cargo: command not found`**: no Rust toolchain. Ask the person to install it from [rustup.rs](https://rustup.rs); do not install it yourself unasked.
- **The build fails** with a toolchain error: the repository pins a Rust version in `rust-toolchain.toml`, which rustup fetches on first build. Offline, that fetch fails.
- **`loreproof: command not found`**: it is not on `PATH`. Use the full path, or redo the PATH step in this shell.
- **`error: try already exists and is not empty`** (exit 2): `init` makes new worlds only. Use another directory.
- **`the world is locked by another command`**: another command is changing the world. Wait, or pass a longer `--lock-wait`.
- **`Permission denied` on `WORLD/.lock`**: the world directory is not writable by this user or sandbox. Reads and `check` work without writing; `submit`, `review` and `attest` need it.
