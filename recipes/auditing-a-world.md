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
entry 1: hash chain ok, kernel checks ok, authority ok, verdict reproduced
entry 2: hash chain ok, kernel checks ok, authority ok, verdict reproduced
state.json reproduced byte for byte
```

Exit status 0. `replay` reads every entry in `log/`, whatever head `state.json` records, and trusts nothing in `state.json`. For each entry, in order, it:

- verifies the hash chain: each entry's hash covers the previous entry's, the contribution's bytes, every artifact, and the entry's *decision record* (author, approvals, class, the witness of every continuity, the gate version, and the head of the attestation chain, which has a chain of its own in `attest.log`);
- runs the entry through the same pipeline as a submission, with the witnesses and approvals it recorded: every kernel check again, so every accepted state is again shown to break no stated constraint, in every branch, under every reachable choice; its class again, checking that the recorded approvals suffice for it; the revision loop again, comparing what it quarantined, made stale and restored; and the status of every expectation and of the entry's own claim sets again (what no verdict reads, such as other entries' open proposals, is computed once at the end, for `state.json`);
- requires the result to be the recorded verdict, field for field, and finally rebuilds `state.json` and compares it byte for byte.

An entry accepted by another gate version is still re-verified; if the current rules would have classed or decided it differently, replay lists it and changes nothing. A world written before the chain covered decision records (before gate 0.9.0, "format 1") is replayed read-only, with a notice; `replay --write --upgrade` rewrites its log in the current format. (The live trial's world in [`eval/trial/`](../eval/trial/README.md) is one, and shows such a list.) `replay --write` rewrites `state.json` from the log, which is also how to recover a missing one.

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

The hash chain is not a signature. It proves that the log has not changed since the verdicts were written, not who wrote them. Change who approved an entry, in a copy:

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
loreproof replay audit-copy # exit 1
```

```text
error: replay failed: entry 3: the hash chain is broken (the contribution, its artifacts or its decision record changed)
```

The approvals are part of the decision record, so the edit breaks the chain. Someone who also recomputes every hash gets past the chain but not past replay, which computes the entry's class again and checks the recorded approvals against it: `steward:wren` is the same party as `agent:wren`, so replay fails with `the current rules would leave it pending`. What no replay can catch is a log rewritten consistently, with approvals that the rules accept, by someone who can write the directory.

So, after a replay that passes, you know:

- **Re-established**: the log is internally consistent; every accepted state breaks no rule that was written at the time; every recorded approval suffices for the class the rules give its entry; what each entry quarantined, made stale and restored follows from the log; every `proved` result has a certificate the kernel accepts.
- **Not established**: who submitted, approved or attested anything (identities are asserted, never authenticated; `@by` attributions too); that the copy you hold is the one the world's owner holds; that the rules are adequate; that anything `attested` is right.

## 4. Make the history itself trustworthy

What the tool cannot give, version control and a record kept elsewhere can:

- Keep the world directory in git and commit after each change. A rewrite then shows as a change to old files in `git log`, and a remote you control holds the history.
- Record the head and chain prefix from `loreproof status` (`head 3  chain ...`) somewhere the world's writers cannot change: in a commit message, a release note, a message to the owner. Compare a copy's `status` with it before trusting the copy.

## When it goes wrong

- **`the contribution's SHA-256 does not match its verdict`**: the contribution file changed after it was accepted. Restore it from version control; do not run `--write`.
- **`the hash chain is broken`**: a contribution, an artifact or a decision record (who approved, at what class, under which witnesses) changed after it was accepted. Restore it from version control; do not run `--write`.
- **`replay does not reproduce it`**: the entry's verdict says something its log does not give: an edited list of what it quarantined or made stale, or an approval that does not suffice for its class. Restore the verdict from version control.
- **`state.json differs from the state rebuilt from the whole log`** (exit 1): the cache is stale or was edited, or the world was written by another gate version. If the log replays cleanly, `replay --write` rebuilds it; every command that changes a world also rebuilds it when the gate version differs or the log is ahead of it.
- **`the log has a gap in its entry numbers`**: an entry directory was deleted. Restore it from version control; a log is append-only.
- **Entries listed as decided differently by the current rules**: not an error. The world was built by an older gate whose rules about classes were different; replay says what would change and changes nothing.
