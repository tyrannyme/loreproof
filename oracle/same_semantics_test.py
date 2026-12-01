"""Compare checks with `same` against textual replacement of an alias."""

import argparse
from pathlib import Path
from random import Random
import re
from tempfile import TemporaryDirectory

from ref_lpk import cli


def sample(rng):
    names = rng.sample(("a", "aa", "a0", "a_", "b", "b0", "z"), 4)
    representative, alias = sorted(names[:2])
    third = names[2]
    witness = rng.choice((representative, alias, third))
    domain_name = alias if witness == representative else witness
    choice = rng.choice((representative, alias, third))
    choice_name = representative if choice == alias else choice
    lore = [
        "sort s.", *(f"entity {name}:s." for name in names),
        "pred edge(s,s).", "pred mark(s).", "pred found(s).",
        f"unknown ?u:s in {{{domain_name}}}.", f"choice ?c:s in {{{choice_name},{names[3]}}}.",
        "edge(?u,?c).", f"closed mark({rng.choice(names)}).",
        f"found(X) :- edge(X,Y), Y {rng.choice(('=', '!=', '<', '>='))} {rng.choice(names)}, not mark(X).",
        f"constraint alert(X) :- found(X), X {rng.choice(('=', '!=', '<=', '>'))} {rng.choice(names)}.",
    ]
    lore.extend(f"edge({rng.choice(names)},{rng.choice(names)})." for _ in range(rng.randrange(6)))
    lore.extend(f"mark({rng.choice(names)})." for _ in range(rng.randrange(4)))
    if rng.random() < 0.5:
        lore.append(f"unreachable skipped(X) :- edge(X,?c), X = {rng.choice(names)}.")
    rng.shuffle(lore)
    left, right = rng.sample((representative, alias), 2)
    return "\n".join(lore) + "\n", f"same {left} = {right}.\n", f"?u={witness}.\n", f"?c={choice}.\n", representative, alias


def verdict(arguments, options):
    lines = []
    code = cli(argv=[*arguments, *options], output=lines.append)
    return code, lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=3000)
    args = parser.parse_args()
    rng = Random(args.seed)
    with TemporaryDirectory() as directory:
        view, witness, choices = (Path(directory) / name for name in ("view.lore", "witness", "choices"))
        command = ["check", "--witness", str(witness), str(view)]
        variants = ((), ("--json",), ("--choices", str(choices), "--dump"),
                    ("--choices", str(choices), "--dump", "--json"))
        for number in range(args.cases):
            lore, identity, given, selected, representative, alias = sample(rng)
            view.write_text(lore + identity)
            witness.write_text(given)
            choices.write_text(selected)
            with_identity = [verdict(command, options) for options in variants]
            token = re.compile(rf"\b{alias}\b")
            view.write_text(token.sub(representative, lore))
            witness.write_text(token.sub(representative, given))
            choices.write_text(token.sub(representative, selected))
            for options, expected in zip(variants, with_identity):
                actual = verdict(command, options)
                if expected != actual:
                    print(f"Seed {args.seed}, case {number + 1}\n{lore}{identity}{given}{selected}")
                    print(f"Options {options}\nWith same: {expected}\nRewritten: {actual}")
                    return 1
    print(f"{args.cases} views, {len(variants) * args.cases} paired checks, 0 differences")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
