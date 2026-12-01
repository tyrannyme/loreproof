"""Check that a witness-independent violation survives every complete witness.

Only the existence of the same violation is compared across witnesses. Its
reported derivation, and therefore its flag, can differ.
"""

import argparse
from random import Random

from fuzz import source
from proof_soundness import assignment_product
from ref_lpk import KernelError, check_json_output, evaluate, parse_view


def derived_absence_lines(rng, number, lo):
    lines = ["pred t(int).", "t(?n).", f"constraint numeric() :- not t({lo})."]
    premise = f"t({lo})"
    for level in range(1 + number % 4):
        atom = f"picked{level}()"
        negation = rng.choice(("", "not "))
        lines.extend([f"pred {atom}.", f"{atom} :- {negation}{premise}."])
        premise = atom
    if number % 3 == 1:
        lines.extend(["pred cycle().", "cycle() :- picked0().", "picked0() :- cycle()."])
    lines.extend([
        f"constraint missing() :- not {premise}.",
        "pred unpicked().",
        f"unpicked() :- not {premise}.",
        "constraint missing_indirect() :- unpicked().",
        "constraint missing_shared() :- unpicked(), unpicked().",
    ])
    return lines


def sample_view(rng, number):
    a, b, c = rng.sample(("a", "b", "c"), 3)
    test_overflow = number % 10 == 0
    lo = 0 if test_overflow else rng.randint(-3, 1)
    lines = [
        "sort s.",
        *(f"entity {value}:s." for value in (a, b, c)),
        f"unknown ?u:s in {{{a},{b}}}.",
        f"unknown ?n:int in [{lo},{lo + 1}].",
        "pred p(s).",
        "pred q(s,int).",
        "pred r(s).",
        "p(?u).",
        f"p({a}).",
        f"q({rng.choice((a, b, c, '?u'))},{rng.choice((lo, lo + 1, '?n'))}).",
        *(f"p({value})." for value in rng.sample((b, c), rng.randrange(3))),
    ]
    for _ in range(rng.randrange(4)):
        lines.append(f"q({rng.choice((a, b, c))},{rng.choice((lo, lo + 1, lo + 2))}).")
    if rng.random() < 0.7:
        lines.append(rng.choice(("closed q(_,_).", f"closed q({a},_).")))
    absent = f"q(X,{rng.choice((lo, lo + 1, lo + 2, '_'))})"
    lines.extend([
        f"r(X) :- p(X), not {absent}.",
        f"constraint direct(X) :- p(X), not {absent}.",
        "constraint derived(X) :- r(X).",
        "constraint shared(X) :- r(X), r(X).",
        "constraint no_r(X) :- p(X), not r(X).",
        "constraint no_r_at_all() :- not r(_).",
        "pred fixed(s).",
        f"fixed({a}).",
        "pred stable(s).",
        f"stable(X) :- fixed(X), X > {a}.",
        "constraint stable_absence() :- not stable(_).",
        "constraint written_atom() :- fixed(?u).",
        "constraint written_absence() :- not fixed(?u).",
        f"constraint written_number() :- ?n - 1 < {lo}.",
        f"constraint written_entity() :- ?u < {b}.",
        "pred earlier(s).",
        f"earlier(X) :- p(X), X < {b}.",
        "constraint ordered(X) :- earlier(X).",
    ])
    lines.extend(derived_absence_lines(rng, number, lo))
    if number % 3 == 0:
        lines.extend([
            "unknown ?clock:time in [0,1].",
            "before(?clock,1,?n).",
            "before(1,1,0).",
            "pred late().",
            "late() :- before(A,B,G), A + G > B.",
            "constraint no_before() :- not before(0,1,_).",
            "constraint on_time() :- not late().",
        ])
    if test_overflow:
        lines.append("constraint may_overflow() :- ?n + 9223372036854775807 >= 0.")
    rng.shuffle(lines)
    return tuple(lines)


def inspect(lines, fixed=None, *, flag="witness_dependent"):
    view = parse_view([("view.lore", source(lines))])
    fixed = {} if fixed is None else fixed
    domains, fixed_domains = ((view.unknowns, view.choices) if flag == "witness_dependent"
                              else (view.choices, view.unknowns))
    if fixed_domains.keys() != fixed.keys() or any(
        not fixed_domains[name].contains(value) for name, value in fixed.items()
    ):
        raise ValueError("incomplete or invalid fixed assignment")
    completed = []
    errors = 0
    for assignment in assignment_product(domains):
        values = fixed | assignment
        trace = {}
        try:
            facts, violations, _ = evaluate(view, values, trace=trace)
        except KernelError:
            errors += 1
            continue
        reports = check_json_output(view, values, facts, violations, trace, False)["violations"]
        all_atoms = {report["atom"] for report in reports}
        independent = {report["atom"] for report in reports if not report[flag]}
        completed.append((assignment, all_atoms, independent))
    return completed, errors


def failures(completed):
    common = set.intersection(*(all_atoms for _, all_atoms, _ in completed)) if completed else set()
    for witness, _, independent in completed:
        for atom in sorted(independent - common):
            missing = next(other for other, all_atoms, _ in completed if atom not in all_atoms)
            yield atom, witness, missing


def reductions(lines):
    for index, line in enumerate(lines):
        yield lines[:index] + lines[index + 1:]
        head, sep, body = line.partition(" :- ")
        if sep:
            # The generator uses comma-space only between body literals.
            literals = body.removesuffix(".").split(", ")
            for removed in range(len(literals)):
                remaining = literals[:removed] + literals[removed + 1:]
                if remaining:
                    yield lines[:index] + (head + sep + ", ".join(remaining) + ".",) + lines[index + 1:]


def minimize(lines, atom, inspect_view=inspect):
    while True:
        for candidate in reductions(lines):
            try:
                completed, _ = inspect_view(candidate)
            except (KernelError, ValueError):
                continue
            if any(other == atom for other, _, _ in failures(completed)):
                lines = candidate
                break
        else:
            return lines


def assignments(witness):
    return " ".join(f"{name} = {value}." for name, value in witness.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=3000)
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("cases must be nonnegative")
    rng = Random(args.seed)
    witnesses = errors = independent = failed_views = failed_reports = 0
    examples = {}
    for number in range(args.cases):
        lines = sample_view(rng, number)
        completed, skipped = inspect(lines)
        witnesses += len(completed) + skipped
        errors += skipped
        independent += sum(len(atoms) for _, _, atoms in completed)
        counterexamples = list(failures(completed))
        failed_views += bool(counterexamples)
        failed_reports += len(counterexamples)
        for atom, _, _ in counterexamples:
            if atom not in examples:
                examples[atom] = minimize(lines, atom)
    print(
        f"{args.cases} views, {witnesses} valid witnesses ({errors} check errors excluded), "
        f"{independent} witness-independent violation reports, "
        f"{failed_reports} counterexamples in {failed_views} views"
    )
    for atom, lines in sorted(examples.items()):
        completed, _ = inspect(lines)
        _, present, missing = next(result for result in failures(completed) if result[0] == atom)
        print(f"\n{atom} counterexample (minimal under statement and body-literal deletion):")
        print(source(lines), end="")
        print(f"Reported as independent with {assignments(present)}")
        print(f"Missing with {assignments(missing)}")
    return int(bool(failed_reports))


if __name__ == "__main__":
    raise SystemExit(main())
