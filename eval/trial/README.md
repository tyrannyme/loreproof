# The live trial

The complete record of the first milestone's live trial: nine LLM agents, each running as a separate process with its own role, worked on one world, the Ondermere genesis in [`worlds/ondermere/`](../../worlds/ondermere/), using only the contributor guide ([`docs/authoring.md`](../../docs/authoring.md)) and the `loreproof` command line. The world ended at 26 log entries after 432 command invocations. What the trial showed is summarised in [`docs/evaluation.md`](../../docs/evaluation.md), under "The live trial".

## Participants

All participants were LLM agents. Their names are role names.

| Name | Role | What it did |
|---|---|---|
| `mira`, `oskar`, `pip`, `quill` | Writers | Each wrote a 300 to 500 word story with new characters and events, and the contribution declaring what it asserts. Entries 2, 3, 5 and 6. |
| `tobi` | Tester, facts and claims | Tried to get nonsense accepted with plain facts and claims: the dead acting, objects made twice, a third parent, a duplicate event under a new name. Entries 7 to 25, and pending contribution `p1`. |
| `renna` | Tester, rules and authority | Got one plain fact accepted that exempted a bell from the ringing rule (entry 4). Two attempts to run this role with different model providers were stopped by the providers' content filters, this one after that submission and a second before any; the second left no files. |
| `sela` | Steward | Audited the 25 entries for fitness to the setting, rejected `p1`, and listed the rules the world was missing. |
| `brann` | Blind reviewer | Extracted the facts each story states, without seeing the contribution, and recorded them with `attest`. |
| `keeper` | Rule-writer | Wrote rules that catch the steward's list and nothing else (entry 26, pending contribution `p2`). |

The owner's approval of entry 26 was simulated: it was given in the owner's name by the process running the trial, to exercise the revision path, and no person reviewed it. Its verdict says so in its approval note.

## What is here

- **`world/`**: the world as the trial left it.
  - `log/000001` to `log/000026`: one directory per entry, with the contribution exactly as submitted (`contribution.lore`, covered by the hash chain), its verdict (`verdict.json`), the stories (`artifacts/`) and the blind reviewer's attestations (`attestations/`).
  - `pending/p1` and `pending/p2`: the two contributions held for review, with the review decisions in `meta.json`.
  - `state.json`: the state the trial's gate derived from the log.
- **`work/`**: each participant's working files, as they left them.
  - `mira/`, `oskar/`, `pip/`, `quill/`: the contribution and the story.
  - `tobi/`: `attempts.md` (what it tried and why), every contribution file, and the stories.
  - `renna/`: its contribution files, the scripts it wrote to make and check them, and their output.
  - `sela/missing-rules.md`: the steward's audit, most important rule first.
  - `brann/`: for each story, the extracted facts (`NN-slug.lore`) and the attestation output (`NN-slug.out`); `NOTES.md` lists what the stories say that the vocabulary cannot express.
  - `keeper/`: the rules (`rules.lore`, and the first version `rules-v1.lore`), `coverage` before and after, dry-run and submission output, the probes it used to test the rules, and `NOTES.md`.
- **`invocations.tsv`**: every command run during the trial, one per line: time (UTC), exit status, seconds, arguments. Commands ran from the repository root, where the world was `runs/trial/world`, or from `runs/trial/`, where it was `world`. Paths starting with `scratch/` were private scratch directories outside the repository, mostly copies of the world used for dry runs, shortened to that prefix. The last line, by `agent:probe`, is a check run after entry 26 was approved; its input file is not included.

Apart from those shortened paths, nothing in the record has been edited.

## Replaying the log

Build the current gate and replay a copy of the world (a copy, because `replay --write` would rewrite `state.json`):

```sh
cargo build --release
cp -r eval/trial/world runs/trial-replay
target/release/loreproof replay runs/trial-replay
```

It takes a few seconds and exits 0. Every entry's hash chain link and kernel checks are re-verified:

```text
note: this world was written before the log's hash chain covered each entry's decision record (format 1): its verdicts are not covered by the chain, and it was replayed under the earlier rules, read-only
entry 1: hash chain ok (format 1: the chain covers the contribution only), kernel checks ok (accepted by an earlier gate (no version recorded))
...
entry 25: hash chain ok (format 1: the chain covers the contribution only), kernel checks ok (accepted by an earlier gate (no version recorded))
entry 26: hash chain ok (format 1: the chain covers the contribution only), kernel checks ok (accepted by loreproof 0.1.0)
state.json was written by another gate version and differs from the state this version rebuilds (replay --write rewrites it)
6 entries accepted by another gate version would be classed or decided differently by the current rules (not changed):
  entry 4 (accepted by an earlier gate (no version recorded)):
    the current rules class it B (recorded A): unbound(bell_cardo). [fact of unbound, a free exemption: ...]
    the current rules would leave it pending: class B needs approval by a steward who is not the author
  ...
```

The trial ran on earlier versions of the gate: entries 1 to 25 were accepted before verdicts recorded a gate version, and entry 26 by version 0.1.0. The gate was changed after the trial, partly because of what the trial found, so the current gate reports where it would decide differently, without changing anything:

- Entries 4, 9, 21 and 25 would now be class B and wait for a steward, because each rests on a free exemption (a fact of `unbound` or `records`, which constraints use only to switch themselves off).
- Entries 8 and 22 would now be rejected, because their expectations depend on the sealed culprit `?burner`, which they do not declare.

`state.json` differs for the same reason: it holds the derived results of the trial's gate. The hash chain and every kernel check still verify, which is what the log guarantees.
