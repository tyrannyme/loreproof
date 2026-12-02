"""Translate Loreproof to ASP and obtain the model from clingo."""

import clingo

from ref_lpk import (
    Atom, BUILTIN_LOCATION, DEFAULT_MAX_WORK, Guard, KernelError, MAX_INT, MIN_INT, Offset, WorkBudget, canonical, cli,
    is_var,
)


class Program:
    def __init__(self, view, witness, budget):
        self.view = view
        self.witness = witness
        self.budget = budget
        self.values = []
        self.value_ids = {}
        self.guards = []
        self.locations = []
        names = len(view.predicates) + len(view.constraints) - 2 + (len(view.unreachable) if view.choices else 0)
        self.budget.spend(BUILTIN_LOCATION, names * names.bit_length())
        self.head_checks = view.constraints | (view.unreachable if view.choices else {})
        self.names = {
            **{name: f"p{i}" for i, name in enumerate(sorted(view.predicates))},
            **{name: f"v{i}" for i, name in enumerate(sorted(view.constraints))},
            **{name: f"u{i}" for i, name in enumerate(sorted(view.unreachable if view.choices else ()))},
        }
        self.projections = {}
        self.lines = []

    def term(self, term, location):
        if term == "_" or is_var(term):
            return term
        if isinstance(term, Offset):
            value = self.witness[term.symbol] + term.amount
            if value < MIN_INT or value > MAX_INT:
                raise KernelError("overflow", location, f"offset {term} outside signed 64-bit range")
        else:
            value = self.witness.get(term, term)
        if value not in self.value_ids:
            self.value_ids[value] = len(self.values)
            self.values.append(value)
        return f"k({self.value_ids[value]})"

    def atom(self, atom, name=None, *, location=BUILTIN_LOCATION):
        name = name if name is not None else self.names[atom.name]
        args = ",".join(self.term(term, location) for term in atom.args)
        return f"{name}({args})" if args else name

    def negative(self, atom, location):
        if "_" not in atom.args:
            return "not " + self.atom(atom, location=location)
        # Project away each anonymous column before using default negation.
        key = atom.name, tuple(term != "_" for term in atom.args)
        if key not in self.projections:
            name = f"projection{len(self.projections)}"
            self.projections[key] = name
            pattern = tuple(f"P{i}" if keep else "_" for i, keep in enumerate(key[1]))
            head = Atom(atom.name, tuple(term for term in pattern if term != "_"))
            self.lines.append(f"{self.atom(head, name)} :- {self.atom(Atom(atom.name, pattern))}.")
        projected = Atom(atom.name, tuple(term for term in atom.args if term != "_"))
        return "not " + self.atom(projected, self.projections[key], location=location)

    def guard(self, guard, location):
        variables = sorted({term for _, term in guard.left + guard.right if is_var(term)})
        guard_id = len(self.guards)
        self.guards.append((guard, variables, location))
        return guard_id, f"@guard({','.join([str(guard_id), *variables])})"

    def rule(self, rule):
        self.budget.spend(rule.location, (len(rule.body) + 1) // 2)
        index = len(self.locations)
        self.locations.append(rule.location)
        positives = []
        negatives = []
        guards = []
        for literal in rule.body:
            if isinstance(literal, Guard):
                guards.append(self.guard(literal, rule.location))
            elif literal.negative:
                negatives.append(self.negative(literal.atom, rule.location))
            else:
                positives.append(self.atom(literal.atom, location=rule.location))
        # Meter positive bindings during grounding, including those rejected
        # by a guard or negation. Clingo may simplify duplicate bindings.
        self.budget.spend(rule.location, len(guards) * len(positives))
        variables = sorted({
            term for literal in rule.body if not isinstance(literal, Guard) and not literal.negative
            for term in literal.atom.args if is_var(term)
        })
        spend = f"@spend({','.join([str(index), *variables])})"
        self.emit(f"work({index})", [*positives, f"{spend}=1"])
        for index, guard in guards:
            self.emit(f"overflow({index})", [*positives, f"{guard}=2"])
        self.emit(self.atom(rule.head), [*positives, *negatives, *(f"{guard}=1" for _, guard in guards)])

    def emit(self, head, body):
        self.lines.append(f"{head} :- {', '.join(body)}." if body else f"{head}.")

    def translate(self):
        count = len(self.view.facts)
        self.budget.spend(BUILTIN_LOCATION, count * count.bit_length())

        def source_key(fact):
            self.budget.spend(BUILTIN_LOCATION, len(fact.args))
            return canonical(fact)

        for fact in sorted(self.view.facts, key=source_key):
            self.emit(self.atom(fact, location=self.view.fact_locations.get(fact, BUILTIN_LOCATION)), [])
        for rules in self.view.rules.values():
            for rule in rules:
                self.rule(rule)
        for constraint in self.head_checks.values():
            # Translating before_violated charges work even without before facts.
            self.rule(constraint)
        for name, symbol in self.names.items():
            arity = len(self.view.predicates[name]) if symbol.startswith("p") else len(self.head_checks[name].head.args)
            self.lines.append(f"#show {symbol}/{arity}.")
        self.lines.append("#show overflow/1.")
        return "\n".join(self.lines)

    def decode(self, symbol):
        return self.values[symbol.arguments[0].number]


class GuardValues:
    """Grounding callback for scalar comparisons and checked 64-bit arithmetic."""

    def __init__(self, program):
        self.program = program

    def spend(self, index, *binding):
        self.program.budget.spend(self.program.locations[index.number])
        return clingo.Number(1)

    def guard(self, index, *arguments):
        guard, variables, _ = self.program.guards[index.number]
        bindings = self.program.witness | dict(zip(variables, map(self.program.decode, arguments)))

        def value(side):
            sign, term = side[0]
            total = bindings.get(term, term)
            for sign, term in side[1:]:
                total += sign * bindings.get(term, term)
                if total < MIN_INT or total > MAX_INT:
                    raise OverflowError
            return total

        try:
            left, right = value(guard.left), value(guard.right)
        except OverflowError:
            return clingo.Number(2)
        # Entity names are ASCII, so string order is bytewise.
        holds = {
            "<": left < right, "<=": left <= right, ">": left > right,
            ">=": left >= right, "=": left == right, "!=": left != right,
        }
        return clingo.Number(int(holds[guard.op]))


def evaluate(view, witness, *, max_work=DEFAULT_MAX_WORK, budget=None):
    if budget is None:
        budget = WorkBudget(max_work)
    program = Program(view, witness, budget)
    control = clingo.Control(["--warn=none"])
    control.add("base", [], program.translate())
    control.ground([("base", [])], context=GuardValues(program))
    with control.solve(yield_=True) as solutions:
        model = next(iter(solutions))
        symbols = model.symbols(shown=True)
    overflow = sorted(symbol.arguments[0].number for symbol in symbols if symbol.name == "overflow")
    if overflow:
        location = program.guards[overflow[0]][2]
        raise KernelError("overflow", location, "guard sum outside signed 64-bit range")
    names = {symbol: name for name, symbol in program.names.items()}
    categories = {"p": set(), "v": set(), "u": set()}
    for symbol in symbols:
        atom = Atom(names[symbol.name], tuple(map(program.decode, symbol.arguments)))
        categories[symbol.name[0]].add(atom)
    return categories["p"], categories["v"], categories["u"]


if __name__ == "__main__":
    raise SystemExit(cli(evaluate, allow_proofs=False))
