"""Run each hand-written case using a command prefix."""

import argparse
import codecs
from difflib import unified_diff
import re
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path

DEFAULT_CASES = Path(__file__).resolve().parent / "tests" / "cases"
INVALID = re.compile(r"(proof \S+ invalid step [0-9]+):.*")


def normalize(lines, *, error_code=True):
    if lines and lines[0] == "status error":
        if len(lines) != 2 or not lines[1].startswith("error "):
            return lines
        first_code = lines[1].split(maxsplit=2)[:2]
        return lines[:1] + ([" ".join(first_code)] if error_code else [])
    return [INVALID.sub(r"\1", line) for line in lines]


def matches_fixture(expected, actual, exact_messages):
    # Some fixtures specify only the error code, even for the reference.
    if exact_messages and (expected[0] != "status error" or len(expected[1].split(maxsplit=2)) == 3):
        return expected == actual
    return normalize(expected) == normalize(actual)


def expected_exit(lines):
    if lines[0] == "status error":
        return 2
    return int(lines[0] == "status violations" or any(INVALID.fullmatch(line) for line in lines))


def command_prefix(command):
    parts = shlex.split(command)
    if not parts:
        raise ValueError("expected a non-empty implementation command")
    # Make paths usable after changing to the case directory.
    return [str(Path(part).absolute()) if Path(part).is_file() else part for part in parts]


def invoke(prefix, arguments, cwd, timeout=10):
    try:
        result = subprocess.run(
            [*prefix, *arguments], cwd=cwd, text=True, capture_output=True, timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        return -1, [], str(error)
    return result.returncode, result.stdout.splitlines(), result.stderr


def run_case(prefix, explainer, case, exact_messages, exact_json):
    # A case may hold `rename.txt` with lines `OLD -> NEW`: the case then runs from a temporary copy in
    # which file OLD is renamed to NEW. NEW is written with Python string escapes (`\n`, `\t`, `\x7f`), so
    # that file names which cannot be checked out everywhere (control characters) are created at run time.
    declaration = case / "rename.txt"
    if not declaration.is_file():
        return run_case_in(prefix, explainer, case, exact_messages, exact_json)
    with tempfile.TemporaryDirectory() as temporary:
        copy = Path(temporary) / case.name
        shutil.copytree(case, copy)
        (copy / "rename.txt").unlink()
        for line in declaration.read_text().splitlines():
            old, new = line.split(" -> ")
            (copy / old).rename(copy / codecs.decode(new, "unicode_escape"))
        return run_case_in(prefix, explainer, copy, exact_messages, exact_json)


def run_case_in(prefix, explainer, case, exact_messages, exact_json):
    files = sorted(path.name for path in case.glob("*.lore"))
    if (case / "missing-view").is_file():
        files.append("missing.lore")
    if (case / "proof").is_file():
        arguments = ["verify-proof", "--proof", "proof"]
    else:
        arguments = ["check"]
        if not (case / "no-dump").is_file():
            arguments.append("--dump")
        budget = case / "max-work"
        if budget.is_file():
            arguments.extend(["--max-work", budget.read_text().strip()])
        if (case / "witness").is_file():
            arguments.extend(["--witness", "witness"])
        if (case / "missing-witness").is_file():
            arguments.extend(["--witness", "missing.witness"])
    if (case / "choices").is_file():
        arguments.extend(["--choices", "choices"])
    if (case / "missing-choices").is_file():
        arguments.extend(["--choices", "missing.choices"])
    expected = (case / "expected.txt").read_text().splitlines()
    if (case / "usage-error").is_file():
        commands = [(prefix, [])]
        if explainer is not None:
            commands.append((explainer, ["--json"]))
        for command, options in commands:
            code, actual, stderr = invoke(command, [*arguments, *options, *files], case)
            if code != 2 or actual or not stderr:
                print(f"{case.name}: expected usage error, got exit {code}, stdout {actual}, stderr {stderr}")
                return False
        return True
    code, actual, stderr = invoke(prefix, [*arguments, *files], case)
    if matches_fixture(expected, actual, exact_messages) and code == expected_exit(expected):
        fixture = case / "expected.json"
        if explainer is None or not fixture.is_file():
            return True
        from check_json import ValidationError, decode_json, validate_output
        from ref_lpk import KernelError, json_line

        witness = None
        if "--witness" in arguments:
            witness = case / arguments[arguments.index("--witness") + 1]
        choices = case / arguments[arguments.index("--choices") + 1] if "--choices" in arguments else None
        try:
            document = decode_json(fixture.read_text().splitlines())
            for dump in ((True, False) if "--dump" in arguments else (False,)):
                check_args = list(arguments)
                fixture_data = dict(document)
                fixture_verdict = normalize(expected)
                text_code, verdict = code, normalize(actual)
                if dump:
                    fixture_data.setdefault("facts", [line[5:] for line in fixture_verdict if line.startswith("fact ")])
                else:
                    fixture_data.pop("facts", None)
                    if "--dump" in check_args:
                        check_args.remove("--dump")
                        text_code, text_lines, stderr = invoke(prefix, [*check_args, *files], case)
                        verdict = normalize(text_lines)
                    fixture_verdict = [line for line in fixture_verdict if not line.startswith("fact ")]
                if text_code != code or verdict != fixture_verdict:
                    raise ValidationError("checker differs from the projected fixture without --dump")
                json_code, actual_json, stderr = invoke(explainer, [*check_args, "--json", *files], case)
                for json_result, status in (([json_line(fixture_data)], text_code), (actual_json, json_code)):
                    validate_output(status, json_result, [case / file for file in files],
                                    witness, choices_file=choices, dump=dump, expected=verdict)
                if exact_json and fixture_data != decode_json(actual_json):
                    raise ValidationError("JSON output differs from fixture")
        except (KernelError, ValidationError) as error:
            print(f"{case.name}: {error}")
            if stderr:
                print(stderr.rstrip())
            return False
        return True
    print(f"{case.name}: expected exit {expected_exit(expected)}, got {code}")
    print("\n".join(unified_diff(expected, actual, fromfile="expected", tofile="actual", lineterm="")))
    if stderr:
        print(stderr.rstrip())
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("implementation", help="quoted command prefix")
    parser.add_argument("cases", nargs="?", type=Path, default=DEFAULT_CASES)
    parser.add_argument("--explainer", help="quoted command prefix for check --json")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--exact-messages", action="store_true")
    parser.add_argument("--exact-json", action="store_true", help="also compare JSON trees to the fixture")
    args = parser.parse_args()
    try:
        prefix = command_prefix(args.implementation)
        explainer = command_prefix(args.explainer) if args.explainer is not None else None
    except ValueError as error:
        parser.error(str(error))
    cases = sorted(path.parent for path in args.cases.glob("*/expected.txt"))
    if args.check_only:
        cases = [case for case in cases if not (case / "proof").is_file()]
    if not cases:
        parser.error(f"no cases in {args.cases}")
    failures = sum(not run_case(prefix, explainer, case, args.exact_messages, args.exact_json) for case in cases)
    fixtures = sum((case / "expected.json").is_file() for case in cases)
    print(f"{len(cases)} cases, {failures} mismatches")
    if explainer is None:
        print(f"JSON validation skipped for {fixtures} fixtures (no explainer command)")
    else:
        print(f"{fixtures} JSON fixtures with an explainer command")
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main())
