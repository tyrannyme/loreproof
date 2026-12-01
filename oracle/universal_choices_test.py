"""Compare universal checks with an independently ordered loop of --choices checks."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from ref_lpk import cli


def sample(rng):
    entities = rng.sample(("a", "aa", "z"), 3)
    start = rng.randint(-2, 2)
    numbers = tuple(range(start, start + rng.randint(1, 3)))
    times = tuple(range(-1, rng.randint(0, 2)))
    # Randomize which domain is most significant, independently of statement order.
    person, number, clock = rng.sample(("?a", "?z", "?aa"), 3)
    domains = {person: entities, number: numbers, clock: times}
    witness = rng.randint(-2, 2)
    lore = [
        "sort s.", *(f"entity {entity}:s." for entity in entities),
        f"choice {person}:s in {{{','.join(entities)}}}.",
        f"choice {number}:int in [{numbers[0]},{numbers[-1]}].",
        f"choice {clock}:time in [{times[0]},{times[-1]}].",
        "unknown ?u:int in [-2,2].",
        "pred selected(s,int).", f"selected({person},{number}).",
        "pred witnessed(int).", "witnessed(?u).",
        "pred picked(s,int).", "picked(X,N) :- selected(X,N), witnessed(U), N >= U.",
    ]
    for index in range(rng.randrange(4)):
        entity, value = rng.choice(entities), rng.choice(numbers)
        lore.append(rng.choice([
            f"constraint hit{index}() :- picked({entity},{value}), {clock} = {rng.choice(times)}.",
            f"constraint hit{index}(X) :- picked(X,{value}), X = {entity}.",
            f"constraint hit{index}() :- selected({entity},{value}), not picked({entity},{value}).",
        ]))
    if rng.random() < 0.5:
        lore.append(f"before({clock},{rng.choice(times)},{number}).")
    if rng.random() < 0.25:
        entity, value = rng.choice(entities), rng.choice(numbers)
        lore.append(f"constraint over() :- selected({entity},{value}), {clock} + 9223372036854775807 < 0.")
    reachability = rng.randrange(5)
    if reachability == 0:
        lore.append("unreachable skipped(X) :- selected(X,_).")
    elif reachability < 4:
        lore.extend([
            f"unreachable wrong_time() :- {clock} = {rng.choice(times)}.",
            f"unreachable skipped(X,N) :- selected(X,N), not picked(X,N), {person} = {rng.choice(entities)}.",
        ])
    rng.shuffle(lore)
    return lore, witness, domains, reachability < 4


def verdict(arguments):
    lines = []
    code = cli(argv=arguments, output=lines.append)
    # The error code carries semantics and its location and message are free text.
    relevant = tuple(" ".join(line.split(maxsplit=2)[:2]) if line.startswith("error ") else line
                     for line in lines)
    return code, relevant


def check_work_boundary(view, choices):
    fixture = Path(__file__).resolve().parent / "tests/cases/choice_shared_work_budget/view.lore"
    view.write_text(fixture.read_text())
    choices.write_text("?a=0.\n")
    # The built-in before_violated scan costs one unit per assignment in this view.
    restriction = ["--choices", str(choices)]
    cases = [
        (2, [], (0, ("status consistent", "choices all"))),
        (0, restriction, (2, ("status error", "error resource"))),
        (1, restriction, (0, ("status consistent", "choices ?a=0"))),
    ]
    for budget, arguments, expected in cases:
        actual = verdict(["check", "--max-work", str(budget), *arguments, str(view)])
        if actual != expected:
            raise AssertionError(f"Work budget {budget}, restricted={bool(arguments)}: expected {expected}, got {actual}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=5000)
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("cases must be nonnegative")
    rng = Random(args.seed)
    statuses = Counter()
    restricted_checks = 0
    with TemporaryDirectory() as directory:
        view, witness, choices = (Path(directory) / name for name in ("view.lore", "witness", "choices"))
        check_work_boundary(view, choices)
        command = ["check", "--witness", str(witness), str(view)]
        for case in range(args.cases):
            lore, value, domains, has_unreachable = sample(rng)
            view.write_text("\n".join(lore) + "\n")
            witness.write_text(f"?u = {value}.\n")
            names = sorted(domains, key=str.encode)
            columns = [sorted(domains[name], key=str.encode if isinstance(domains[name][0], str) else None)
                       for name in names]
            expected = None
            total = reachable = 0
            for values in product(*columns):
                choices.write_text("".join(f"{name} = {value}.\n" for name, value in zip(names, values)))
                observed = verdict([*command, "--choices", str(choices)])
                restricted_checks += 1
                total += 1
                if observed[1][0] == "status unreachable":
                    if observed[0] != 0 or not observed[1][2:] or any(
                        not line.startswith("unreachable ") for line in observed[1][2:]
                    ):
                        raise AssertionError(f"Invalid unreachable result: {observed}\n{view.read_text()}")
                    continue
                reachable += observed[0] != 2
                if expected is None and observed[0] != 0:
                    expected = observed
            if expected is None:
                if not reachable:
                    expected = (2, ("status error", "error unreachable"))
                else:
                    count = (f"reachable {reachable} of {total}",) if has_unreachable else ()
                    expected = (0, ("status consistent", "choices all", *count))
            actual = verdict(command)
            if actual != expected:
                print(f"Seed {args.seed}, case {case + 1}\n{view.read_text()}Witness: {witness.read_text()}"
                      f"Expected {expected}, got {actual}")
                return 1
            statuses[actual[1][0]] += 1
            statuses["all unreachable"] += "error unreachable" in actual[1]
    print(f"{args.cases} views, {restricted_checks} restricted checks, "
          f"{statuses['status consistent']} consistent, {statuses['status violations']} violations, "
          f"{statuses['status error']} errors ({statuses['all unreachable']} all unreachable), 0 mismatches")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
