"""Validate an explainer's check --json output against explain-spec.md §§2–4."""

import argparse
from collections import defaultdict, deque
import json
from math import prod
import operator
from pathlib import Path
import re

from ref_lpk import (
    Atom, Guard, KernelError, MAX_INT, MIN_INT, NUMERIC, Offset, canonical, control_character,
    evaluate, parse_view, read_check_assignments, read_text, symbol_name,
)

ERROR_CODES = {"parse", "name", "type", "unsafe", "unstratified", "witness", "overflow", "resource", "unreachable", "io"}
COMPARISONS = {
    "=": operator.eq, "!=": operator.ne, "<": operator.lt,
    "<=": operator.le, ">": operator.gt, ">=": operator.ge,
}
NAME = r"[a-z][a-z0-9_]*"
VARIABLE = re.compile(r"[A-Z][A-Za-z0-9_]*$")
ATOM = re.compile(rf"({NAME})\(([^()]*)\)")
VALUE = re.compile(rf"0|-?[1-9][0-9]{{0,18}}|{NAME}")
ADDEND = rf"(?:-?[0-9]+|{NAME})"
GUARD = re.compile(rf"\s*({ADDEND}(?:\s*[+-]\s*{ADDEND})*)\s*(<=|>=|!=|[=<>])"
                   rf"\s*({ADDEND}(?:\s*[+-]\s*{ADDEND})*)\s*")
TAIL_ADDEND = re.compile(rf"\s*([+-])\s*({ADDEND})")
JSON_STRUCTURE = re.compile(r'"(?:[^"\\]|\\.)*"|[{}\[\]]|\bnull\b')


class ValidationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ValidationError(message)


def fields(obj, *names):
    require(isinstance(obj, dict) and obj.keys() == set(names), f"expected object with {', '.join(names)}")


def strings(items):
    require(isinstance(items, list) and all(isinstance(item, str) for item in items), "expected string array")
    return items


def ground_value(text, *, wildcard=False):
    require(isinstance(text, str), "expected a string term")
    if wildcard and text == "_":
        return text
    require(VALUE.fullmatch(text) is not None, f"invalid ground term {text!r}")
    if text[0] == "-" or text[0].isdigit():
        value = int(text)
        require(MIN_INT <= value <= MAX_INT, f"out-of-range term {text}")
        return value
    return text


def ground_atom(text, *, wildcard=False):
    require(isinstance(text, str), "expected an atom string")
    match = ATOM.fullmatch(text)
    require(match is not None, f"invalid canonical atom {text!r}")
    args = tuple(ground_value(arg, wildcard=wildcard) for arg in match[2].split(",")) if match[2] else ()
    return Atom(match[1], args)


def substitute(atom, values):
    def value(term):
        if isinstance(term, Offset):
            adjusted = values[term.symbol] + term.amount
            require(MIN_INT <= adjusted <= MAX_INT, f"offset {term} overflows")
            return adjusted
        return values.get(term, term)

    return Atom(atom.name, tuple(map(value, atom.args)))


def matches(pattern, atom):
    return pattern.name == atom.name and len(pattern.args) == len(atom.args) and all(
        expected == "_" or expected == actual for expected, actual in zip(pattern.args, atom.args)
    )


def signed_addends(terms, values):
    result = []
    for sign, term in terms:
        value = values.get(term, term)
        result.append(sign * value if isinstance(value, int) else value)
    return tuple(result)


def guard_signature(guard, values):
    return signed_addends(guard.left, values), guard.op, signed_addends(guard.right, values)


def guard_value(addends):
    total = addends[0]
    require(len(addends) == 1 or all(isinstance(term, int) for term in addends), "entity arithmetic in guard")
    for delta in addends[1:]:
        total += delta
        require(MIN_INT <= total <= MAX_INT, "guard overflows")
    return total


def parse_guard(text):
    require(isinstance(text, str), "expected guard text")
    match = GUARD.fullmatch(text)
    require(match is not None, f"invalid guard text {text!r}")

    def side(source):
        first = re.match(ADDEND, source)
        terms = [(1, ground_value(first[0]))]
        for addend in TAIL_ADDEND.finditer(source, first.end()):
            terms.append((1 if addend[1] == "+" else -1, ground_value(addend[2])))
        require(all(sign == 1 or isinstance(value, int) for sign, value in terms), "entity subtraction in guard")
        return signed_addends(terms, {})

    signature = left, comparison, right = side(match[1]), match[2], side(match[3])
    a, b = guard_value(left), guard_value(right)
    require(type(a) is type(b) and COMPARISONS[comparison](a, b), f"false guard {text!r}")
    return signature


def body_matches(literals, children):
    if len(literals) != len(children):
        return False

    def match(literal, child):
        kind, term = literal
        return child[0] == kind and (matches(term, child[1]) if kind == "positive" else term == child[1])

    if all(match(literal, child) for literal, child in zip(literals, children)):
        return True

    # Accept a different child order, including overlapping wildcard matches.
    # Find a one-to-one matching by augmenting paths.
    owners = {}
    for start in range(len(literals)):
        previous = {start: None}
        pending = [start]
        while pending:
            index = pending.pop()
            for slot, child in enumerate(children):
                if not match(literals[index], child):
                    continue
                if slot not in owners:
                    while True:
                        owners[slot] = index
                        edge = previous[index]
                        if edge is None:
                            break
                        index, slot = edge
                    pending.clear()
                    break
                owner = owners[slot]
                if owner not in previous:
                    previous[owner] = index, slot
                    pending.append(owner)
            else:
                if not pending:
                    return False
    return True


class Validator:
    def __init__(self, view, values, facts):
        self.view = view
        self.values = values
        self.symbols = {"witness_dependent": view.unknowns, "choice_dependent": view.choices}
        self.model = defaultdict(set)
        self.sources = defaultdict(set)
        self.source_flags = defaultdict(lambda: set(self.symbols))
        symbol_facts = {flag: defaultdict(list) for flag in self.symbols}
        self.expanded = {}
        for fact in facts:
            atom = ground_atom(fact)
            types = view.predicates.get(atom.name)
            require(types is not None and len(types) == len(atom.args), f"invalid model atom {fact}")
            self.check_types(zip(atom.args, types), f"model atom {fact}")
            self.model[atom.name].add(atom)
        for fact in view.facts:
            grounded = substitute(fact, values)
            self.sources[grounded].add(canonical(fact))
            for flag, domains in self.symbols.items():
                if any(symbol_name(term) in domains for term in fact.args):
                    symbol_facts[flag][fact.name].append(fact.args)
                else:
                    self.source_flags[grounded].discard(flag)
        base = {atom for name, atoms in self.model.items() if name not in view.rules for atom in atoms}
        require(base == self.sources.keys(), "dumped base facts differ from the witnessed view")
        self.symbol_facts = symbol_facts
        self.dependencies = {flag: self.find_dependencies(facts) for flag, facts in symbol_facts.items()}

    def find_dependencies(self, facts):
        # Mark every rule head reachable from a base predicate bearing the relevant symbols.
        consumers = defaultdict(list)
        for rules in self.view.rules.values():
            for rule in rules:
                for literal in rule.body:
                    if not isinstance(literal, Guard):
                        consumers[literal.atom.name].append(rule.head.name)
        reachable = set(facts)
        queue = deque(reachable)
        while queue:
            for head in consumers.pop(queue.popleft(), ()):
                if head not in reachable:
                    reachable.add(head)
                    queue.append(head)
        return reachable

    def absence_may_change(self, pattern, flag):
        if pattern.name in self.view.rules:
            return pattern.name in self.dependencies[flag]
        def column_matches(term, target):
            if target == "_" or target == term:
                return True
            domain = self.view.domains.get(symbol_name(term))
            if isinstance(term, Offset):
                target -= term.amount
            return domain is not None and domain.contains(target)

        return any(
            all(column_matches(term, target) for term, target in zip(fact, pattern.args))
            for fact in self.symbol_facts[flag].get(pattern.name, ())
        )

    def summarize(self, children):
        dependent = set()
        refs = set()
        for kind, value in children:
            if kind == "positive":
                if value in self.expanded:
                    cached, absences = self.expanded[value]
                    dependent |= cached
                    if len(absences) == 1:
                        refs.update(absences)
                    elif absences:
                        refs.add(value)
                else:
                    dependent.update(self.source_flags[value])
            elif kind == "absent":
                dependent.update(flag for flag in self.symbols if self.absence_may_change(value, flag))
                if not any(matches(Atom(value.name, closure), value)
                           for closure in self.view.closures.get(value.name, ())):
                    refs.add(canonical(value))
        return dependent, refs

    def open_patterns(self, refs):
        patterns = set()
        visited = set()
        pending = list(refs)
        while pending:
            ref = pending.pop()
            if isinstance(ref, str):
                patterns.add(ref)
            elif ref not in visited:
                visited.add(ref)
                pending.extend(self.expanded[ref][1])
        return patterns

    def check_types(self, pairs, context):
        for value, kind in pairs:
            correct = kind in NUMERIC if isinstance(value, int) else self.view.entities.get(value) == kind
            require(correct, f"{value!r} has the wrong type in {context}")

    def instance(self, rule, atom, binding, children):
        values = self.values | binding
        if substitute(rule.head, values) != atom:
            return False
        types = {}
        literals = []
        for literal in rule.body:
            if isinstance(literal, Guard):
                literals.append(("guard", guard_signature(literal, values)))
            else:
                types.update((term, kind) for term, kind in zip(literal.atom.args, self.view.predicates[literal.atom.name])
                             if isinstance(term, str) and VARIABLE.fullmatch(term))
                literals.append(("absent" if literal.negative else "positive", substitute(literal.atom, values)))
        if binding.keys() != types.keys():
            return False
        try:
            self.check_types(((binding[var], kind) for var, kind in types.items()), canonical(atom))
        except ValidationError:
            return False
        return body_matches(literals, children)

    def violation(self, report):
        fields(report, "constraint", "args", "atom", "open_absences", "why", *self.symbols)
        root = ground_atom(report["atom"])
        rule = self.view.constraints.get(root.name)
        require(rule is not None, f"unknown constraint {root.name}")
        expected_args = tuple(map(ground_value, strings(report["args"])))
        require(report["constraint"] == root.name and expected_args == root.args, "violation fields disagree")
        terms = {
            symbol_name(term) for literal in rule.body
            for term in (literal.atom.args if not isinstance(literal, Guard)
                         else (term for _, term in literal.left + literal.right))
        }
        dependent = {flag for flag, domains in self.symbols.items() if domains.keys() & terms}
        active = set()
        root_children = []
        pending = [(root_children, report["why"], None)]
        while pending:
            siblings, node, frame = pending.pop()
            if frame is not None:
                candidates, atom, binding, children = frame
                require(any(self.instance(rule, atom, binding, children) for rule in candidates),
                        f"no matching instance for {canonical(atom)}")
                child_dependent, absences = self.summarize(children)
                if siblings is not root_children:
                    active.remove(atom)
                    self.expanded[atom] = child_dependent, absences
                else:
                    dependent |= child_dependent
                    require(set(strings(report["open_absences"])) == self.open_patterns(absences),
                            "wrong open_absences")
                siblings.append(("positive", atom))
                continue
            require(isinstance(node, dict), "expected justification node")
            kind = node.get("kind")
            require((siblings is root_children) == (kind == "constraint"), "constraint node must be the root")
            if kind in ("constraint", "rule"):
                fields(node, "kind", "atom", "binding", "body")
                atom = ground_atom(node["atom"])
                if kind == "constraint":
                    require(atom == root, "constraint node differs from violation atom")
                    candidates = (rule,)
                else:
                    require(atom in self.model[atom.name], f"rule atom outside model: {canonical(atom)}")
                    require(atom not in self.expanded and atom not in active,
                            f"repeated rule expansion: {canonical(atom)}")
                    candidates = self.view.rules.get(atom.name, ())
                    active.add(atom)
                binding = node["binding"]
                require(isinstance(binding, dict) and isinstance(node["body"], list), "invalid binding or body")
                binding = {name: ground_value(value) for name, value in binding.items()}
                children = []
                pending.append((siblings, None, (candidates, atom, binding, children)))
                pending.extend((children, child, None) for child in reversed(node["body"]))
            elif kind in ("fact", "seen"):
                fields(node, "kind", "atom", *("sources",) if kind == "fact" else ())
                atom = ground_atom(node["atom"])
                if kind == "fact":
                    sources = strings(node["sources"])
                    require(atom in self.model[atom.name] and sources, f"fact outside witnessed model: {node['atom']}")
                    require(len(sources) == len(set(sources)) and set(sources) == self.sources.get(atom),
                            f"incorrect sources for {node['atom']}")
                else:
                    require(atom in self.expanded, f"seen atom was never fully expanded: {node['atom']}")
                siblings.append(("positive", atom))
            elif kind == "absent":
                fields(node, "kind", "pattern", "closed")
                pattern = ground_atom(node["pattern"], wildcard=True)
                require(not any(matches(pattern, fact) for fact in self.model[pattern.name]),
                        f"false absence {node['pattern']}")
                closed = any(matches(Atom(pattern.name, closure), pattern)
                             for closure in self.view.closures.get(pattern.name, ()))
                require(node["closed"] is closed, f"wrong closed flag for {node['pattern']}")
                siblings.append(("absent", pattern))
            else:
                fields(node, "kind", "text")
                require(kind == "guard", f"unknown node kind {kind!r}")
                siblings.append(("guard", parse_guard(node["text"])))
        for flag in self.symbols:
            require(report[flag] is (flag in dependent), f"wrong {flag} flag")


def unique_keys(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def decode_deep_json(source):
    # Decode each container shallowly. Replace nested containers temporarily
    # with null, which the wire format never uses for a reported value.
    stack = []
    result = None
    end = 0
    for token in JSON_STRUCTURE.finditer(source):
        text = token[0]
        if text in ("{", "["):
            if stack:
                start, parts, children = stack[-1]
                parts.extend((source[start:token.start()], "null"))
            else:
                require(result is None and not source[:token.start()].strip(), "expected one JSON object")
            stack.append((token.start(), [], deque()))
        elif text in ("}", "]"):
            require(bool(stack), "unmatched JSON delimiter")
            start, parts, children = stack.pop()
            end = token.end()
            parts.append(source[start:end])
            value = json.loads("".join(parts), object_pairs_hook=unique_keys)
            for slot in range(len(value)) if isinstance(value, list) else value:
                if value[slot] is None:
                    require(bool(children), "invalid nested JSON values")
                    value[slot] = children.popleft()
            require(not children, "invalid nested JSON values")
            if stack:
                _, parts, children = stack[-1]
                children.append(value)
                stack[-1] = end, parts, children
            else:
                result = value
        elif text == "null":
            raise ValidationError("null is outside the check JSON format")
    require(result is not None and not stack and not source[end:].strip(), "expected one JSON object")
    return result


def decode_json(lines):
    source = "\n".join(lines)

    try:
        try:
            return json.loads(source, object_pairs_hook=unique_keys)
        except RecursionError:
            return decode_deep_json(source)
    except json.JSONDecodeError as error:
        raise ValidationError(str(error)) from error


def validate_output(code, lines, files, witness_file=None, *, choices_file=None, dump, expected=None):
    """Check the JSON shape and derivations, optionally matching an independent text verdict."""
    data = decode_json(lines)
    require(isinstance(data, dict), "expected one JSON object")
    status = data.get("status")
    require(status in ("consistent", "violations", "unreachable", "error"), f"unknown status {status!r}")
    view = None if status == "error" else parse_view((str(path), read_text(path)) for path in files)
    keys = ["status", "errors", "violations"]
    if dump:
        keys.append("facts")
    if view is not None and view.choices:
        keys.append("choices")
        if view.unreachable and choices_file is None and status == "consistent":
            keys.extend(("reachable", "assignments"))
    if status == "unreachable":
        keys.append("unreachable")
    fields(data, *keys)
    require(isinstance(data["errors"], list) and isinstance(data["violations"], list), "invalid errors or violations")
    facts = strings(data["facts"]) if dump else []
    violations = data["violations"]
    require(len(facts) == len(set(facts)), "duplicate model fact")
    require(code == {"consistent": 0, "violations": 1, "unreachable": 0, "error": 2}[status],
            "exit code disagrees with status")
    text = [f"status {status}"]
    if status == "error":
        require(len(data["errors"]) == 1 and not facts and not violations, "invalid error document")
        [error] = data["errors"]
        fields(error, "code", "message")
        require(isinstance(error["code"], str) and error["code"] in ERROR_CODES
                and isinstance(error["message"], str)
                and not any(map(control_character, error["message"])), "invalid error")
        text.append(f"error {error['code']}")
    else:
        require(not data["errors"] and bool(violations) == (status == "violations"), "status disagrees with result")
        witness, restricted = read_check_assignments(view, witness_file, choices_file)
        if status == "unreachable":
            require(view.choices and restricted is not None, "unreachable status needs a restricted choice assignment")
        choices = {}
        if view.choices:
            reported = data["choices"]
            if restricted is None and status == "consistent":
                require(reported == "all" and not dump, "expected choices all")
                text.append("choices all")
                if view.unreachable:
                    total = prod(domain.size() for domain in view.choices.values())
                    reachable = data["reachable"]
                    require(data["assignments"] == str(total), "wrong choice assignment count")
                    require(isinstance(reachable, str) and re.fullmatch(r"[1-9][0-9]{0,6}", reachable)
                            and int(reachable) <= total, "invalid reachable assignment count")
                    text.append(f"reachable {reachable} of {total}")
            else:
                require(isinstance(reported, dict) and reported.keys() == view.choices.keys(),
                        "expected a complete choice assignment")
                choices = {name: ground_value(value) for name, value in reported.items()}
                require(all(view.choices[name].contains(value) for name, value in choices.items()),
                        "reported choice is outside its domain")
                require(restricted is None or restricted == choices, "reported choices differ from --choices")
                require(not dump or restricted is not None, "dump with choices requires --choices")
                text.append("choices " + ",".join(f"{name}={choices[name]}" for name in sorted(choices)))
        values = witness | choices
        evaluation = None
        if view.unreachable and choices:
            evaluation = evaluate(view, values)
            unreachable = sorted(map(canonical, evaluation[2]))
            require(bool(unreachable) == (status == "unreachable"), "status disagrees with assignment reachability")
            if unreachable:
                require(strings(data["unreachable"]) == unreachable, "incorrect unreachable heads")
                text.extend(f"unreachable {atom}" for atom in unreachable)
        atoms = set()
        if dump or violations:
            model = facts if dump else list(map(canonical, (evaluation or evaluate(view, values))[0]))
            validator = Validator(view, values, model)
            for violation in violations:
                validator.violation(violation)
                atom = violation["atom"]
                require(atom not in atoms, f"duplicate violation {atom}")
                atoms.add(atom)
        text.extend(f"violation {atom}" for atom in sorted(atoms))
        text.extend(f"fact {atom}" for atom in sorted(facts))
    if expected is not None:
        require(text == expected, "JSON result differs from text output")


def main():
    from run_cases import command_prefix, invoke

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("explainer", help="quoted command prefix for check --json")
    parser.add_argument("--witness", type=Path)
    parser.add_argument("--choices", type=Path)
    parser.add_argument("--dump", action="store_true")
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_intermixed_args()
    prefix = command_prefix(args.explainer)
    arguments = ["check", "--json"]
    if args.dump:
        arguments.append("--dump")
    if args.witness:
        arguments.extend(["--witness", str(args.witness)])
    if args.choices:
        arguments.extend(["--choices", str(args.choices)])
    code, lines, stderr = invoke(prefix, [*arguments, *map(str, args.files)], Path.cwd())
    try:
        validate_output(code, lines, args.files, args.witness, choices_file=args.choices, dump=args.dump)
    except (KernelError, ValidationError) as error:
        print(f"Invalid JSON output: {error}")
        if stderr:
            print(stderr.rstrip())
        return 1
    print("Valid JSON output")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
