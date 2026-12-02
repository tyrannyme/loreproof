# Auditing a world

<!-- requires recipes/start-your-own-world.md -->

**For:** anyone who receives a world (a copy, a clone, a backup) and wants to know what in it can be trusted.
**You need:** `loreproof` on your `PATH`, and the world directory. Work on a copy if you will use `--write`.
**You get:** a check that the log is intact and every verdict in it holds, and a clear list of what that check does not cover.

## 1. Replay

```sh
loreproof replay thornwick
```

```text
entry 1: hash chain ok, kernel checks ok, verdict reproduced
entry 2: hash chain ok, kernel checks ok, verdict reproduced
state.json reproduced byte for byte
```

Exit status 0. `replay` trusts nothing in `state.json`. For each entry, in order, it:

- verifies the hash chain: the SHA-256 of the contribution's bytes, chained with the previous entry's;
- re-runs every kernel check with the witness the verdict recorded, so every accepted state is again shown to break no stated constraint, in every branch, under every reachable choice;
- reproduces the verdict, and finally rebuilds `state.json` and compares it byte for byte.

An entry accepted by another gate version is still re-verified; if the current rules would have classed or decided it differently, replay lists it and changes nothing. (The live trial's world in [`eval/trial/`](../eval/trial/README.md) shows such a list.) `replay --write` rewrites `state.json` from the log, which is also how to recover a missing one.

## 2. What a broken log looks like

Edit a contribution in a copy of the world, as someone with write access could:

```sh
cp -R thornwick audit-copy
sed 's/born(tam_rook, 106)/born(tam_rook, 104)/' thornwick/log/000002/contribution.lore > edited.lore
cp edited.lore audit-copy/log/000002/contribution.lore
loreproof replay audit-copy # exit 1
```

```text
error: replay failed: entry 2: the contribution's SHA-256 does not match its verdict
```

## 3. What replay does not establish

The hash chain is not a signature. It proves that the log has not changed since the verdicts were written, not who wrote them. Anyone who can write the directory can rewrite the log and its verdicts consistently, and replay will pass. Replay also does not cover records that are not part of the chain. A steward's approval, for example: approve something, then, in the copy, make the approver the author themselves.

<!-- file guest.lore -->
```lore
@contribution
title: Tam in the Combe
author: agent:wren
base: 2
summary: Bryn brings Tam into the Combe as a guest for the spring count of 121.

@in trunk
entity ev_spring_count : event.
happened(ev_spring_count, the_combe, 121).
attended(bryn_holloway, ev_spring_count).
attended(tam_rook, ev_spring_count).
hive_guest(tam_rook).
```

```sh
loreproof submit thornwick guest.lore --as agent:wren # exit 3
loreproof review thornwick p1 --as steward:sorrel approve --note "Bryn speaks for Tam"
rm -R audit-copy
cp -R thornwick audit-copy
sed 's/steward:sorrel/steward:wren/' thornwick/log/000003/verdict.json > edited.json
cp edited.json audit-copy/log/000003/verdict.json
loreproof replay audit-copy
```

```text
...
entry 3: hash chain ok, kernel checks ok, verdict reproduced
state.json reproduced byte for byte
```

Replay passes, although `steward:wren` could never have approved `agent:wren`'s entry: replay does not re-check who approved. The same holds for attestations (`log/NNNNNN/attestations/`), review notes, and `pending/`.

So, after a replay that passes, you know:

- **Re-established**: the log is internally consistent; every accepted state breaks no rule that was written at the time; every `proved` result has a certificate the kernel accepts.
- **Not established**: who submitted, approved or attested anything (identities are asserted, never authenticated; `@by` attributions too); that the copy you hold is the one the world's owner holds; that the rules are adequate; that anything `attested` is right.

## 4. Make the history itself trustworthy

What the tool cannot give, version control and a record kept elsewhere can:

- Keep the world directory in git and commit after each change. A rewrite then shows as a change to old files in `git log`, and a remote you control holds the history.
- Record the head and chain prefix from `loreproof status` (`head 3  chain ...`) somewhere the world's writers cannot change: in a commit message, a release note, a message to the owner. Compare a copy's `status` with it before trusting the copy.

## When it goes wrong

- **`the contribution's SHA-256 does not match its verdict`**: the contribution file changed after it was accepted. Restore it from version control; do not run `--write`.
- **`state.json differs from the rebuilt state`** (exit 1): the cache is stale or was edited, or the world was written by another gate version. If the log replays cleanly, `replay --write` rebuilds it; every command that changes a world also rebuilds it when the gate version differs.
- **`the log has a gap in its entry numbers`**: an entry directory was deleted. Restore it from version control; a log is append-only.
- **Entries listed as decided differently by the current rules**: not an error. The world was built by an older gate whose rules about classes were different; replay says what would change and changes nothing.
