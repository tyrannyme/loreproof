"""Check that a choice-independent violation survives every complete assignment."""

import argparse
from random import Random

from fuzz import source
from witness_flag_test import assignments, failures, inspect, minimize, sample_view


def sample(rng, number):
    lines = [
        line.replace("unknown ", "choice ", 1) if line.startswith(("unknown ?u:", "unknown ?n:")) else line
        for line in sample_view(rng, number)
    ]
    lines.extend(["unknown ?person:s in {a,b,c}.", "q(?person,?n).", "p(?person)."])
    witness = {"?person": rng.choice(("a", "b", "c"))}
    if number % 3 == 0:
        witness["?clock"] = rng.randint(0, 1)
    return tuple(lines), witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=3000)
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("cases must be nonnegative")
    rng = Random(args.seed)
    tested = errors = independent = failed_views = failed_reports = 0
    examples = {}
    for number in range(args.cases):
        lines, witness = sample(rng, number)
        completed, skipped = inspect(lines, witness, flag="choice_dependent")
        tested += len(completed) + skipped
        errors += skipped
        independent += sum(len(atoms) for _, _, atoms in completed)
        counterexamples = list(failures(completed))
        failed_views += bool(counterexamples)
        failed_reports += len(counterexamples)
        for atom, _, _ in counterexamples:
            if atom not in examples:
                reduced = minimize(lines, atom, lambda candidate: inspect(candidate, witness, flag="choice_dependent"))
                examples[atom] = reduced, witness
    print(
        f"{args.cases} views, {tested} choice assignments ({errors} check errors excluded), "
        f"{independent} choice-independent violation reports, "
        f"{failed_reports} counterexamples in {failed_views} views"
    )
    for atom, (lines, witness) in sorted(examples.items()):
        completed, _ = inspect(lines, witness, flag="choice_dependent")
        _, present, missing = next(result for result in failures(completed) if result[0] == atom)
        print(f"\n{atom} counterexample (minimal under statement and body-literal deletion):")
        print(source(lines), end="")
        print(f"Witness: {assignments(witness)}")
        print(f"Reported as independent with {assignments(present)}")
        print(f"Missing with {assignments(missing)}")
    return int(bool(failed_reports))


if __name__ == "__main__":
    raise SystemExit(main())
