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

- verifies the hash chain: each entry's hash covers the previous entry's, the contribution's bytes, every artifact, and the entry's *decision record* (author, approvals, class, the witness of every continuity, the gate version, the search and work budgets, and the head of the attestation chain, which has a chain of its own in `attest.log`);
- runs the entry through the same pipeline as a submission, with the witnesses and approvals it recorded: every kernel check again, so every accepted state is again shown to break no stated constraint, in every branch, under every reachable choice; its class again, checking that the recorded approvals suffice for it; the revision loop again, comparing what it quarantined, made stale and restored; and the status of every expectation and of the entry's own claim sets again (what no verdict reads, such as other entries' open proposals, is computed once at the end, for `state.json`);
- requires the result to be the recorded verdict, field for field, and finally rebuilds `state.json` and compares it.

It also requires the recorded author to be the contribution's, and every author, approver and reviewer to be an identity that could have acted there.

Whatever is not reproduced is listed as `differs`, and the exit status is 1. A world that cannot be read, or that the gate refuses, exits 2. Nothing written in a record changes what is checked: the gate version it names only appears in the messages (`accepted by ...`).

An entry that an older gate decided differently therefore differs. `replay --write --upgrade` brings such a world forward, and nothing else does: it derives every verdict again under the current rules and replaces those that came out otherwise, each with a note that it did. It accepts whatever the log holds that the kernel re-establishes, so use it only on a world you trust, and on a copy or under version control, since an interruption leaves the log half rewritten. Approvals that do not suffice under the current rules stay listed afterwards. A world written before the chain covered decision records (before gate 0.9.0, "format 1") is replayed read-only, with a notice and a list of what the current rules would decide differently, and exit status 0; `--write --upgrade` rewrites it in the current format, and from then on it is checked like any other. (The live trial's world in [`eval/trial/`](../eval/trial/README.md) is in format 1.) `replay --write` rewrites `state.json` from a log that it reproduces, which is also how to recover a missing one.

What opening a received world guarantees: the gate follows no link and opens only regular files, refusing a world that holds anything else (a symbolic link, a pipe, a second name for its `.lock` on Unix) and one with an entry in a format it does not know; it validates what it reads, so that no text in a record passes for the gate's own output; it bounds each check by its own budgets, never by a record's; and it removes or replaces nothing outside the world directory. What it does not guarantee: that the world is small or quick (replaying a large one takes the time and the memory of checking it, so cap both for one you do not trust); or that the world says what its owner's copy says (section 3). A `state.json` that was edited or exchanged is not used: it carries a digest of itself and the last hashes of both chains, and is rebuilt from the log. Someone who recomputes the digest gets past that, not past `replay`.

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

The approvals are part of the decision record, so the edit breaks the chain. Someone who also recomputes every hash gets past the chain but not past replay, which computes the entry's class again and checks the recorded approvals against it: `steward:wren` is the same party as `agent:wren`, so replay lists the entry as `differs`, with `the current rules would leave it pending`, and exits 1, whatever gate version the edited record names. What no replay can catch is a log rewritten consistently, with approvals that the rules accept, by someone who can write the directory: that includes approvals invented under another name, a log cut short together with its `state.json`, and a log presented in format 1, which the notice says is not covered.

So, after a replay that passes, you know:

- **Re-established** (current format): the log is internally consistent; every accepted state breaks no rule that was written at the time; every recorded approval suffices for the class this gate's rules give its entry; what each entry quarantined, made stale and restored follows from the log; every `proved` result has a certificate the kernel accepts.
- **Not established**: who submitted, approved or attested anything (identities are asserted, never authenticated; `@by` attributions too); that the copy you hold is the one the world's owner holds, or is complete at its end; that the rules are adequate; that anything `attested` is right.

## 4. Make the history itself trustworthy

What the tool cannot give, version control and a record kept elsewhere can:

- Keep the world directory in git and commit after each change. A rewrite then shows as a change to old files in `git log`, and a remote you control holds the history.
- Record the head and chain prefix from `loreproof status` (`head 3  chain ...`) somewhere the world's writers cannot change: in a commit message, a release note, a message to the owner. Compare a copy's `status` with it before trusting the copy.

## When it goes wrong

- **`the contribution's SHA-256 does not match its verdict`**: the contribution file changed after it was accepted. Restore it from version control; do not run `--write`.
- **`the hash chain is broken`**: a contribution, an artifact or a decision record (who approved, at what class, under which witnesses) changed after it was accepted. Restore it from version control; do not run `--write`.
- **`replay does not reproduce it`**, with the entry listed as `differs`: the entry's verdict says something its log does not give: an edited list of what it quarantined or made stale, an approval that does not suffice for its class, or what an older gate decided under other rules. Restore the verdict from version control; for an older world that you trust, see `--upgrade` above.
- **`state.json differs from the state rebuilt from the whole log`** (exit 1): the cache is stale or was edited. If the log replays cleanly, `replay --write` rebuilds it; every command that changes a world also rebuilds it when the gate version differs, the log is ahead of it, it was edited, or it is another log's or another attestation chain's.
- **`state.json is ahead of the log`** (exit 2): entries or attestations that the cache knows of are gone. Restore them from version control. Only if the log is right as it is, remove `state.json` and run `replay --write`.
- **`is a symbolic link`** (exit 2): the gate follows none in a world directory. If you made it, replace it with what it points to; if you received it, do not use the world.
- **`is not a regular file`** (exit 2): something in the world directory is a pipe, a socket or a device, or `.lock` has a second name. The same applies.
- **`verdict.json is malformed`**, or `state.json` or an attestation record is (exit 2): it holds something that no gate writes. Restore it from version control; `state.json` alone is rebuilt by `replay --write`.
- **`is not an identity`**, **`is not the contribution's author`**, **`is by the same party as the author`** (listed as `differs`, exit 1): the record names someone who could not have acted there.
- **`is in log format N`** (exit 2): a newer gate wrote the world. Use that one.
- **Every contribution's SHA-256 fails in a fresh clone**: git converted line endings. Add a `.gitattributes` with `* -text` to the world directory (`init` writes one) and check the files out again.
- **`the log has a gap in its entry numbers`**: an entry directory was deleted. Restore it from version control; a log is append-only.
- **Entries of a format-1 world listed as decided differently by the current rules**: not an error. The world was built by an older gate whose rules were different; replay says what would change and changes nothing.
