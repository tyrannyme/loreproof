"""Compare Loreproof implementations on seeded, generated check and proof inputs."""

import argparse
from dataclasses import replace
from pathlib import Path
from random import Random
import re
import tempfile
import time
import traceback

from check_json import ValidationError, validate_output
from fuzz_inputs import Input, sample_view
from proof_candidates import mutations, proof_text, trace_proof
from ref_lpk import (
    KernelError, choice_assignments, cli, map_proof, parse_proofs, parse_view, read_assignment, read_witness,
    specialize_view, substitute_proof, verify_output,
)
from run_cases import command_prefix, expected_exit, invoke, normalize

HERE = Path(__file__).resolve().parent
WORK = HERE / ".fuzz-work"
FAILURES = HERE / "fuzz-failures"


def source(lines, line_ending="\n"):
    return "".join(line + line_ending for line in lines)


def write_input(case, directory):
    (directory / "view.lore").write_bytes(source(case.lore, case.line_ending).encode("ascii"))
    arguments = ["check", "--dump"] if case.dump else ["check"]
    if case.proof is not None:
        (directory / "proof").write_bytes(source(case.proof, case.line_ending).encode("ascii"))
        arguments = ["verify-proof", "--proof", "proof"]
    for option, lines in (("witness", case.witness), ("choices", case.choices)):
        if lines is not None:
            (directory / option).write_bytes(source(lines, case.line_ending).encode("ascii"))
            arguments.extend([f"--{option}", option])
    arguments.append("view.lore")
    if case.missing_view:
        arguments.append("missing.lore")
    return arguments


def in_process_evaluator(prefix, enabled):
    if not enabled or prefix is None:
        return None
    script = Path(prefix[-1]).resolve()
    if script == HERE / "ref_lpk.py":
        return cli
    if script == HERE / "to_clingo.py":
        from to_clingo import evaluate

        def evaluate_cli(**kwargs):
            return cli(evaluate, allow_proofs=False, **kwargs)

        return evaluate_cli
    return None


class Implementation:
    def __init__(self, command, in_process, check_only=False, explainer=None):
        self.command = command
        self.prefix = command_prefix(command)
        self.check_only = check_only or Path(self.prefix[-1]).resolve() == HERE / "to_clingo.py"
        self.evaluator = in_process_evaluator(self.prefix, in_process)
        self.explainer = explainer
        self.explain_prefix = command_prefix(explainer) if explainer is not None else None
        self.explain_evaluator = in_process_evaluator(self.explain_prefix, in_process)

    def run(self, arguments, cwd, *, explain=False):
        prefix, evaluator = ((self.explain_prefix, self.explain_evaluator) if explain
                             else (self.prefix, self.evaluator))
        if evaluator is None:
            return invoke(prefix, arguments, cwd)
        argv = [str(cwd / arg) if arg in {"view.lore", "missing.lore", "witness", "choices", "proof"} else arg
                for arg in arguments]
        lines = []
        try:
            return evaluator(argv=argv, output=lines.append), lines, ""
        except Exception:
            return -1, lines, traceback.format_exc()


def compare(case, implementations, directory, *, validate_json=False):
    arguments = write_input(case, directory)
    outputs = [implementation.run(arguments, directory) for implementation in implementations]
    resource_skip = case.proof is None and any(
        code == 2 and normalize(lines) == ["status error", "error resource"] for code, lines, _ in outputs
    )
    signature = tuple(
        (code, tuple(normalize(lines)))
        for code, lines, _ in outputs
    )
    bad = not resource_skip and len(set(signature)) > 1
    for code, lines, _ in outputs:
        if not lines or code not in (0, 1, 2) or code != expected_exit(lines):
            bad = True
        elif resource_skip:
            continue
        elif case.proof is None and case.defect is not None:
            bad |= normalize(lines) != ["status error", f"error {case.defect}"]
        elif case.proof is None and code == 2:
            allowed = {"error unreachable", "error overflow"} if case.offset_boundary else {"error unreachable"}
            bad |= len(lines) != 2 or normalize(lines)[1] not in allowed
    if validate_json and not bad and case.proof is None:
        files = [directory / name for name in arguments if name.endswith(".lore")]
        witness = directory / "witness" if case.witness is not None else None
        choices = directory / "choices" if case.choices is not None else None
        for index, (implementation, (code, lines, stderr)) in enumerate(zip(implementations, outputs)):
            if implementation.explain_prefix is None:
                continue
            json_code, json_lines, json_stderr = implementation.run([*arguments, "--json"], directory, explain=True)
            try:
                validate_output(
                    json_code, json_lines, files, witness, choices_file=choices, dump=case.dump,
                    expected=normalize(lines),
                )
            except Exception as error:
                bad = True
                reason = str(error) if isinstance(error, ValidationError) else traceback.format_exc()
                output = f"JSON validation failed: {reason}\nJSON exit {json_code}\n" + source(json_lines)
                outputs[index] = code, lines, stderr + output + json_stderr
    return None if resource_skip and not bad else bad, signature, outputs


def drop_proof_steps(lines):
    # Preserve backward references while deleting a step, when it has no users.
    for removed in range(1, len(lines) - 1):
        result = [lines[0]]
        for index, line in enumerate(lines[1:-1], 1):
            if index == removed:
                continue
            match = re.search(r" from ([0-9, ]+)", line)
            if match:
                premises = [int(value) for value in match[1].split(",")]
                if removed in premises:
                    break
                renumbered = ", ".join(str(value - (value > removed)) for value in premises)
                line = line[:match.start(1)] + renumbered + line[match.end(1):]
            result.append(re.sub(r"^\d+", str(index - (index > removed)), line))
        else:
            yield tuple([*result, lines[-1]])


def deletions(case):
    for field in ("lore", "witness", "choices"):
        lines = getattr(case, field)
        if lines is not None:
            for index in range(len(lines)):
                yield replace(case, **{field: lines[:index] + lines[index + 1:]})
    if case.proof is not None:
        for proof in drop_proof_steps(case.proof):
            yield replace(case, proof=proof)


def shrink(case, predicate, deadline):
    # These inputs contain one statement per line. Stop at a single-deletion
    # minimum, or at the caller's deadline if an implementation is slow.
    changed = True
    while changed and time.monotonic() < deadline:
        changed = False
        for candidate in deletions(case):
            if time.monotonic() >= deadline:
                return case
            if predicate(candidate):
                case = candidate
                changed = True
                break
    return case


def save_failure(case, implementations, number, seed, work, deadline, *, validate_json=False):
    _, signature, _ = compare(case, implementations, work, validate_json=validate_json)

    def reproduces(candidate):
        bad, candidate_signature, _ = compare(candidate, implementations, work, validate_json=validate_json)
        # Preserve the kind of disagreement even when output tuples shrink.
        def shape(result):
            return tuple((code, tuple(line for line in lines if line.startswith(("status ", "error "))))
                         for code, lines in result)
        return bad and shape(candidate_signature) == shape(signature)

    reduced = shrink(case, reproduces, min(deadline, time.monotonic() + 60))
    FAILURES.mkdir(exist_ok=True)
    destination = Path(tempfile.mkdtemp(prefix=f"seed-{seed}-case-{number}-", dir=FAILURES))
    if reduced.missing_view:
        (destination / "missing-view").touch()
    _, _, outputs = compare(reduced, implementations, destination, validate_json=validate_json)
    for index, (implementation, (code, lines, stderr)) in enumerate(zip(implementations, outputs), 1):
        (destination / f"implementation-{index}.txt").write_text(
            f"command {implementation.command}\n"
            + (f"explainer {implementation.explainer}\n" if implementation.explainer is not None else "")
            + f"exit {code}\n" + source(lines)
            + (f"stderr\n{stderr}" if stderr else ""), encoding="utf-8",
        )
    print(f"disagreement in case {number}, saved {destination}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("implementations", nargs="+", help="quoted command prefixes")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=1000)
    parser.add_argument("--size", type=int, default=6, help="maximum people per view")
    parser.add_argument("--time-limit", type=float, default=300, help="seconds")
    parser.add_argument("--proof-rate", type=float, default=0.2)
    parser.add_argument("--check-only", type=int, action="append", default=[],
                        help="one-based index of a command with no verify-proof support")
    parser.add_argument("--in-process", action="store_true",
                        help="use the Python CLI entry points directly for the two bundled scripts")
    parser.add_argument("--explainer", metavar=("INDEX", "COMMAND"), nargs=2, action="append", default=[],
                        help="one-based checker index and quoted command prefix for check --json")
    parser.add_argument("--validate-json", action="store_true",
                        help="validate configured explainer commands (also enabled by --explainer)")
    args = parser.parse_args()
    if (len(args.implementations) < 2 or args.size < 2 or args.cases < 0 or args.time_limit <= 0
            or not 0 <= args.proof_rate <= 1 or any(
                not 1 <= index <= len(args.implementations) for index in args.check_only
            )):
        parser.error("need at least two commands, size >= 2, cases >= 0, and valid time/rate/indices")

    explainers = {}
    try:
        for index_text, command in args.explainer:
            index = int(index_text)
            if not 1 <= index <= len(args.implementations) or index in explainers:
                parser.error("--explainer needs a unique checker index in range")
            explainers[index] = command
        implementations = [
            Implementation(command, args.in_process, index in args.check_only, explainers.get(index))
            for index, command in enumerate(args.implementations, 1)
        ]
    except ValueError as error:
        parser.error(str(error))
    validate_json = args.validate_json or bool(explainers)
    proof_implementations = [implementation for implementation in implementations if not implementation.check_only]
    if args.proof_rate and not proof_implementations:
        parser.error("need a proof-capable implementation or --proof-rate 0")

    rng = Random(args.seed)
    deadline = time.monotonic() + args.time_limit
    totals = dict(cases=0, well_formed=0, ill_formed=0, resource=0, all_unreachable=0,
                  restricted_unreachable=0, partial_reach=0, proofs=0, restricted_proofs=0,
                  invalid_mutations=0, disagreements=0)
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as name:
        work = Path(name)
        for number in range(1, args.cases + 1):
            if time.monotonic() >= deadline:
                break
            case = sample_view(rng, args.size)
            totals["cases"] += 1
            totals["well_formed" if case.defect is None else "ill_formed"] += 1
            bad, signature, _ = compare(case, implementations, work, validate_json=validate_json)
            if bad is None:
                totals["resource"] += 1
                continue
            if bad:
                totals["disagreements"] += 1
                save_failure(case, implementations, number, args.seed, work, deadline,
                             validate_json=validate_json)
                continue
            _, verdict = signature[0]
            totals["all_unreachable"] += "error unreachable" in verdict
            totals["restricted_unreachable"] += "status unreachable" in verdict
            for line in verdict:
                if line.startswith("reachable "):
                    _, reached, _, total = line.split()
                    totals["partial_reach"] += reached != total
            if case.defect or rng.random() >= args.proof_rate:
                continue
            view = parse_view([("view.lore", source(case.lore, case.line_ending))])
            witness = read_witness(view, source(case.witness, case.line_ending))
            choices = (read_assignment(view.choices, source(case.choices, case.line_ending), "choices",
                                       aliases=view.aliases)
                       if case.choices is not None else rng.choice(list(choice_assignments(view.choices))))
            restricted = bool(choices) and rng.random() < 0.75
            try:
                lift_view = specialize_view(view, choices) if restricted else view
                proof = trace_proof(lift_view, witness | choices, rng, preferred="shifted_safe")
            except KernelError as error:
                if error.code != "overflow":
                    raise
                continue
            if proof is None:
                continue
            choice_lines = None
            if restricted:
                choice_lines = case.choices if case.choices is not None else tuple(
                    f"{name}={value}." for name, value in choices.items()
                )
                if rng.random() < 0.75:
                    proof = substitute_proof(proof, {value: name for name, value in choices.items()})
            trials = [(case.lore, proof), *mutations(proof, view, case.lore, rng)]
            aliases = {}
            for alias, representative in sorted(view.aliases.items()):
                aliases.setdefault(representative, []).append(alias)
            for index, (lore, candidate) in enumerate(trials):
                candidate = map_proof(candidate, lambda term: rng.choice(aliases[term])
                                      if term in aliases and rng.random() < 0.7 else term)
                lines = proof_text(candidate)
                candidate_case = Input(lore, None, lines, line_ending=case.line_ending, choices=choice_lines)
                proof_view = view if lore == case.lore else parse_view([("view.lore", source(lore, case.line_ending))])
                reference = verify_output(proof_view, parse_proofs(source(lines, case.line_ending), "proof"),
                                          choices if restricted else None)
                totals["proofs"] += 1
                totals["restricted_proofs"] += restricted
                if index:
                    totals["invalid_mutations"] += reference[0] == 1
                elif reference[0] != 0:
                    totals["disagreements"] += 1
                    failure = FAILURES / f"generator-{args.seed}-{number}"
                    failure.mkdir(parents=True, exist_ok=True)
                    write_input(candidate_case, failure)
                    (failure / "reference.txt").write_text(source(reference[1]))
                    print(f"unmutated proof rejected, saved {failure}", flush=True)
                    break
                bad, signature, _ = compare(candidate_case, proof_implementations, work)
                if bad or any(result != (reference[0], tuple(normalize(reference[1]))) for result in signature):
                    totals["disagreements"] += 1
                    comparators = proof_implementations
                    if not any(impl.prefix[-1] == str(HERE / "ref_lpk.py") for impl in comparators):
                        import sys
                        comparators = [Implementation(f"{sys.executable} {HERE / 'ref_lpk.py'}", True), *comparators]
                    save_failure(candidate_case, comparators, number, args.seed, work, deadline)

    print(
        f"{totals['cases']} cases run, {totals['well_formed']} well-formed, "
        f"{totals['ill_formed']} ill-formed, {totals['resource']} resource skips, "
        f"{totals['all_unreachable']} all unreachable, {totals['restricted_unreachable']} restricted unreachable, "
        f"{totals['partial_reach']} partially reachable and consistent, {totals['proofs']} proofs checked "
        f"({totals['restricted_proofs']} restricted, {totals['invalid_mutations']} invalid mutations), "
        f"{totals['disagreements']} disagreements"
    )
    for index, implementation in enumerate(implementations, 1):
        if implementation.explain_prefix is None:
            print(f"JSON validation skipped for implementation {index} (no explainer command)")
    return int(bool(totals["disagreements"]))


if __name__ == "__main__":
    raise SystemExit(main())
