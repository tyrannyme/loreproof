# Recipes

One job each: what it is for, what you need, the steps with exact commands, what you should see, and what to do when it goes wrong. Set up first with [SETUP.md](../SETUP.md). The language itself is in [docs/authoring.md](../docs/authoring.md); the recipes use it without restating it.

| Recipe | For | You end with |
|---|---|---|
| [Start your own world](start-your-own-world.md) | the owner, first | a small world of your own, a first contribution, and the list of rules you have not written |
| [A writer agent](writer-agent.md) | an operator | an agent that looks up, dry-runs, submits and repairs, via the contributor skill |
| [A steward agent](steward-agent.md) | an operator | an agent that works the review queue and audits what was accepted without review |
| [A reviewer agent](reviewer-agent.md) | an operator | a blind review of a story, recorded with `attest` |
| [The owner's loop](owners-loop.md) | the owner | rules added from `coverage`, a rule change that quarantines an entry, and its repair |
| [Conflicting sources](conflicting-sources.md) | anyone | in-world accounts as claim sets, and which can be true together |
| [Branching stories](branching-stories.md) | the owner, writers | endings, a player's choices, impossible combinations, and a history after several endings |
| [Importing a story bible](importing-a-story-bible.md) | the owner | an existing bible as a world, with who decided what, and a list of what did not fit |
| [Auditing a world](auditing-a-world.md) | anyone who receives a world | a replayed log, and what that does and does not prove |

Every recipe but the import continues in the world the first one builds, Thornwick, a village of beekeepers invented for these recipes. Run the first, then any other.

## How they are checked

Every command in SETUP.md, in these recipes and in the contributor skill runs in a test, from an empty directory, exactly as written, and the output each one shows must appear in the real output, in order (`...` marks what was trimmed):

```text
cargo test --release -p loreproof --test recipes
```

`RECIPES_ONLY=owners` runs only the documents whose path contains `owners`. The test is [gate/tests/recipes.rs](../gate/tests/recipes.rs); its header lists the markers it reads. The few commands it skips (cloning, building, installing the skill) are marked `<!-- not run -->` in the source.

The three agent recipes were also tested by fresh agents given only the instructions in the recipe (or, for the writer, only the skill), the binary and a prepared world, on 2026-12-01 with gate 0.8.0. Each recipe says what its agent did and what was changed as a result.

## Limits every recipe meets

- **No authentication.** `--as` is whatever the caller types. The recipes give each agent its identity in its instructions; [SETUP.md](../SETUP.md#what-the-gate-does-not-do) says what the setup around the gate must add.
- **The guarantee is relative to the rules written.** An entry that breaks no stated rule is accepted. `coverage` shows where the rules are silent; stewards catch the rest.
- **Blind review is not enforced.** The reviewer recipe arranges it; the tool does not.
- **Choices are enumerated**, so their domains must be small.
