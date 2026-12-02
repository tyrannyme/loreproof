"""Reference for kernel specification 2.0 and, with check --json, explain-spec.md."""

import argparse
from collections import defaultdict
from dataclasses import dataclass, field, replace
import json
from pathlib import Path
import operator
import re
from types import MappingProxyType
from typing import NamedTuple
import unicodedata

MIN_INT, MAX_INT = -(2**63), 2**63 - 1
DEFAULT_MAX_WORK = 2_000_000_000
MAX_CHOICE_ASSIGNMENTS = 1_000_000
NUMERIC = {"int", "time"}
MARKINGS = {"sealed", "undecided", "unknowable"}
RESERVED = set(
    "sort pred entity unknown choice same closed constraint unreachable not in int time guarded "
    "proof fact absent derive with from using violation qed".split()
) | MARKINGS
BUILTINS = {"before", "before_violated"}
CONSTRAINT_KINDS = {"constraint", "unreachable"}
COMPARE = {
    "=": operator.eq, "!=": operator.ne, ">": operator.gt,
    ">=": operator.ge, "<": operator.lt, "<=": operator.le,
}
IDENT = re.compile(r"[a-z][a-z0-9_]*\Z")
VAR = re.compile(r"[A-Z][A-Za-z0-9_]*\Z")
NAT = re.compile(r"[0-9]+\Z")
UNKNOWN = re.compile(r"\?[a-z][a-z0-9_]*\Z")
# Stop the comment match before CR so only the CRLF alternative can consume it.
TOKEN = re.compile(
    r"%[^\r\n]*|[ \t\n]+|\r\n|\?[a-z][a-z0-9_]*|[a-zA-Z_][a-zA-Z0-9_]*|"
    r"[0-9]+|:-|!=|<=|>=|[()\[\]{},.:+\-=<>]"
)
WHITESPACE = " \t\r\n"


@dataclass(frozen=True)
class Offset:
    symbol: str
    amount: int

    def __str__(self):
        return f"{self.symbol}{self.amount:+d}"


Term = str | int | Offset
Binding = dict[str, Term]


class Location(NamedTuple):
    file: str
    line: int


def control_character(char):
    return unicodedata.category(char) in {"Cc", "Zl", "Zp"}


class KernelError(Exception):
    def __init__(self, code, location, message):
        self.code = code
        self.location = location
        self.message = message
        super().__init__(message)

    def lines(self):
        return ["status error", f"error {self.code} {self.description()}"]

    def description(self):
        raw = f"{self.location.file}:{self.location.line}: {self.message}"
        return "".join("?" if control_character(char) else char for char in raw)


@dataclass(frozen=True)
class Atom:
    name: str
    args: tuple[Term, ...]


@dataclass(frozen=True)
class Literal:
    atom: Atom
    negative: bool = False


@dataclass(frozen=True)
class Guard:
    left: tuple[tuple[int, Term], ...]
    op: str
    right: tuple[tuple[int, Term], ...]


@dataclass(frozen=True)
class Rule:
    head: Atom
    body: tuple[Literal | Guard, ...]
    location: Location


@dataclass(frozen=True)
class Declaration:
    kind: str
    name: str
    value: object
    location: Location


@dataclass(frozen=True)
class Domain:
    kind: str
    values: tuple[int, int] | frozenset[str]

    def contains(self, value):
        if self.kind in NUMERIC:
            lo, hi = self.values
            return isinstance(value, int) and lo <= value <= hi
        return value in self.values

    def ordered_values(self):
        if self.kind in NUMERIC:
            lo, hi = self.values
            return range(lo, hi + 1)
        return sorted(self.values)

    def size(self):
        if self.kind in NUMERIC:
            lo, hi = self.values
            return hi - lo + 1
        return len(self.values)


@dataclass(frozen=True)
class Claim:
    atom: Atom
    violation: bool = False


@dataclass(frozen=True)
class Step:
    kind: str
    claim: Claim
    bindings: tuple[tuple[str, Term], ...] = ()
    premises: tuple[int, ...] = ()
    using: tuple[Atom, ...] = ()


@dataclass(frozen=True)
class Proof:
    name: str
    goal: Claim
    steps: tuple[Step, ...]
    location: Location = Location("<proof>", 1)


def is_var(term):
    return isinstance(term, str) and VAR.fullmatch(term) is not None


def is_unknown(term):
    return isinstance(term, Offset) or isinstance(term, str) and term.startswith("?")


def symbol_name(term):
    return term.symbol if isinstance(term, Offset) else term


# §5.1
def canonical(atom):
    return f"{atom.name}({','.join(map(str, atom.args))})"


# §2.1
def tokenize(source, file):
    offset, line = 0, 1
    while offset < len(source):
        location = Location(file, line)
        match = TOKEN.match(source, offset)
        if match is None:
            char = source[offset]
            message = f"unexpected character {char!r}" if char.isascii() else "non-ASCII input"
            raise KernelError("parse", location, message)
        token = match[0]
        if token[0] in WHITESPACE:
            line += token.count("\n")
        elif token[0] != "%":
            yield token, location
        offset = match.end()
    yield "", Location(file, line)


def read_text(path):
    try:
        return Path(path).read_bytes().decode("latin-1")
    except OSError as error:
        raise KernelError("io", Location(str(path), 1), str(error)) from error


class Parser:
    def __init__(self, tokens):
        self.tokens = iter(tokens)
        self.token = ""
        self.advance()

    def advance(self):
        previous = self.token
        self.token, self.location = next(self.tokens)
        return previous

    def fail(self, message):
        raise KernelError("parse", self.location, message)

    def accept(self, token):
        if self.token == token:
            self.advance()
            return True
        return False

    def expect(self, token):
        if not self.accept(token):
            self.fail(f"expected {token!r}, found {self.token or 'end of file'!r}")

    def matching(self, pattern, label):
        if not pattern.fullmatch(self.token):
            self.fail(f"expected {label}, found {self.token or 'end of file'!r}")
        return self.advance()

    def name(self, pattern=IDENT):
        if self.token.removeprefix("?") in RESERVED:
            self.fail(f"reserved name {self.token}")
        return self.matching(pattern, "unknown" if pattern is UNKNOWN else "identifier")

    def type_name(self):
        return self.advance() if self.token in NUMERIC else self.name()

    def variable(self):
        return self.matching(VAR, "variable")

    def number(self):
        location = self.location
        negative = self.accept("-")
        digits = self.matching(NAT, "integer").lstrip("0") or "0"
        if len(digits) <= 19:
            value = int(digits) * (-1 if negative else 1)
            if MIN_INT <= value <= MAX_INT:
                return value
        raise KernelError("overflow", location, "integer literal outside signed 64-bit range")

    def step_number(self):
        negative = self.accept("-")
        digits = self.matching(NAT, "step number").lstrip("0") or "0"
        # A reference beyond any possible file's step count is a missing step.
        number = int(digits) if len(digits) <= 19 else MAX_INT + 1
        return -number if negative else number

    def term(self, *, variables=False, anonymous=False, unknowns=False, offsets=False):
        if self.token == "-" or NAT.fullmatch(self.token):
            return self.number()
        if variables and VAR.fullmatch(self.token):
            return self.variable()
        if anonymous and self.accept("_"):
            return "_"
        if UNKNOWN.fullmatch(self.token):
            if unknowns:
                symbol = self.name(UNKNOWN)
                if offsets and self.token in {"+", "-"}:
                    sign = 1 if self.advance() == "+" else -1
                    if not NAT.fullmatch(self.token):
                        self.fail("expected natural number after offset operator")
                    amount = sign * self.number()
                    return Offset(symbol, amount)
                return symbol
            if variables:
                self.fail("unknown terms are not allowed in rule bodies")
        return self.name()

    def separated(self, item):
        items = [item()]
        while self.accept(","):
            items.append(item())
        return tuple(items)

    def parens(self, item):
        self.expect("(")
        items = () if self.token == ")" else self.separated(item)
        self.expect(")")
        return items

    def atom(self, name=None, **terms):
        if name is None:
            name = self.name()
        return Atom(name, self.parens(lambda: self.term(**terms)))

    # §2.4
    def literal(self, unknowns):
        if self.accept("not"):
            return Literal(self.atom(variables=True, anonymous=True, unknowns=unknowns, offsets=unknowns), True)
        first = self.term(variables=True, unknowns=unknowns)
        if isinstance(first, str) and IDENT.fullmatch(first) and self.token == "(":
            return Literal(self.atom(first, variables=True, anonymous=True, unknowns=unknowns, offsets=unknowns))
        left = self.sum(first, unknowns)
        if self.token not in COMPARE:
            self.fail("expected guard comparison")
        op = self.advance()
        right = self.sum(self.term(variables=True, unknowns=unknowns), unknowns)
        return Guard(left, op, right)

    def sum(self, first, unknowns):
        terms = [(1, first)]
        while self.token in {"+", "-"}:
            sign = 1 if self.advance() == "+" else -1
            if self.token == "-":
                self.fail("negative literal is allowed only as the first addend")
            terms.append((sign, self.term(variables=True, unknowns=unknowns)))
        return tuple(terms)

    # §2.3
    def statement(self):
        location = self.location
        name = self.advance() if self.token in {
            "sort", "pred", "entity", "same", "unknown", "choice", "closed", *CONSTRAINT_KINDS
        } else self.name()
        match name:
            case "sort":
                statement = Declaration(name, self.name(), None, location)
            case "pred":
                predicate = self.name()
                types = self.parens(self.type_name)
                statement = Declaration(name, predicate, (types, self.accept("guarded")), location)
            case "entity":
                entity = self.name()
                self.expect(":")
                statement = Declaration(name, entity, self.name(), location)
            case "same":
                entity = self.name()
                self.expect("=")
                statement = Declaration(name, entity, self.name(), location)
            case "unknown" | "choice":
                symbol = self.name(UNKNOWN)
                self.expect(":")
                kind = self.type_name()
                self.expect("in")
                if kind in NUMERIC:
                    self.expect("[")
                    lo = self.number()
                    self.expect(",")
                    values = (lo, self.number())
                    self.expect("]")
                else:
                    self.expect("{")
                    values = self.separated(self.name)
                    self.expect("}")
                marking = self.advance() if name == "unknown" and self.token in MARKINGS else None
                statement = Declaration(name, symbol, (kind, values, marking), location)
            case "closed":
                statement = Declaration(name, "", self.atom(anonymous=True), location)
            case "constraint" | "unreachable":
                head = Atom(self.name(), self.parens(self.variable))
                self.expect(":-")
                statement = Declaration(name, head.name, Rule(
                    head, self.separated(lambda: self.literal(True)), location
                ), location)
            case _:
                head = self.atom(name, variables=True, anonymous=True, unknowns=True, offsets=True)
                if self.accept(":-"):
                    if any(term == "_" or is_unknown(term) for term in head.args):
                        raise KernelError("parse", location, f"invalid rule head {canonical(head)}")
                    statement = Declaration("rule", name, Rule(
                        head, self.separated(lambda: self.literal(False)), location
                    ), location)
                else:
                    if any(term == "_" or is_var(term) for term in head.args):
                        raise KernelError("parse", location, f"invalid fact {canonical(head)}")
                    statement = Declaration("fact", name, head, location)
        self.expect(".")
        return statement

    # §3.1
    def assignment(self):
        location = self.location
        name = self.name(UNKNOWN)
        self.expect("=")
        value = self.term()
        self.expect(".")
        return name, value, location

    # §4.1
    def claim(self):
        violation = self.accept("violation")
        return Claim(self.atom(unknowns=True, offsets=True), violation)

    def proof_step(self, number):
        location = self.location
        if self.step_number() != number:
            raise KernelError("parse", location, f"expected step {number}")
        self.expect(":")
        kind = self.advance() if self.token in {"fact", "absent", "derive"} else ""
        if kind in {"fact", "absent"}:
            step = Step(kind, Claim(self.atom(unknowns=True, offsets=True, anonymous=kind == "absent")))
        elif kind == "derive":
            claim = self.claim()
            bindings = self.separated(self.proof_binding) if self.accept("with") else ()
            premises = self.separated(self.step_number) if self.accept("from") else ()
            using = self.separated(lambda: self.atom(unknowns=True, offsets=True)) if self.accept("using") else ()
            step = Step(kind, claim, bindings, premises, using)
        else:
            self.fail("expected a proof step (fact, absent, or derive)")
        self.expect(".")
        return step

    def proof_binding(self):
        variable = self.variable()
        self.expect("=")
        return variable, self.term(unknowns=True, offsets=True)

    def proof(self):
        location = self.location
        self.expect("proof")
        name = self.name()
        self.expect(":")
        goal = self.claim()
        self.expect(".")
        steps = []
        while self.token not in {"qed", ""}:
            steps.append(self.proof_step(len(steps) + 1))
        if not steps:
            self.fail("a proof must have at least one step")
        self.expect("qed")
        self.expect(".")
        return Proof(name, goal, tuple(steps), location)


def parse_view(sources):
    declarations = []
    for file, source in sources:
        parser = Parser(tokenize(source, file))
        while parser.token:
            declarations.append(parser.statement())
    return build_view(declarations)


@dataclass(frozen=True)
class _View:
    sorts: set | frozenset = field(default_factory=set)
    predicates: dict = field(default_factory=dict)
    guarded: frozenset = frozenset()
    entities: dict = field(default_factory=dict)
    aliases: dict = field(default_factory=dict)
    domains: dict = field(default_factory=dict)
    unknowns: dict = field(default_factory=dict)
    choices: dict = field(default_factory=dict)
    markings: dict = field(default_factory=dict)
    facts: set | frozenset = field(default_factory=set)
    fact_locations: dict = field(default_factory=dict)
    closures: dict = field(default_factory=lambda: defaultdict(set))
    rules: dict = field(default_factory=dict)
    constraints: dict = field(default_factory=dict)
    unreachable: dict = field(default_factory=dict)
    strata: dict = field(default_factory=dict)

    def term_has_type(self, term, kind):
        if isinstance(term, int):
            return kind in NUMERIC
        if is_unknown(term):
            domain = self.domains.get(symbol_name(term))
            return (domain is not None and domain.kind == kind
                    and (not isinstance(term, Offset) or kind in NUMERIC))
        return self.entities.get(term) == kind

    def canonical_term(self, term):
        if isinstance(term, Offset) and term.amount == 0:
            domain = self.domains.get(term.symbol)
            if domain is not None and domain.kind in NUMERIC:
                return term.symbol
        return self.aliases.get(term, term)


BUILTIN_LOCATION = Location("<builtin>", 1)
BEFORE_VIOLATED = Rule(
    Atom("before_violated", ("A", "B", "G")),
    (Literal(Atom("before", ("A", "B", "G"))),
     Guard(((1, "A"), (1, "G")), ">", ((1, "B"),))),
    BUILTIN_LOCATION,
)


# §2.6: declaration and sort checks use the original entity names. All later
# lookups use the representative of each connected component.
def resolve_entities(view, declarations):
    for item in declarations:
        if item.kind == "entity":
            if view.entities.setdefault(item.name, item.value) != item.value:
                raise KernelError("name", item.location, f"conflicting declaration of {item.name}")

    neighbors = defaultdict(set)
    for item in declarations:
        if item.kind != "same":
            continue
        left, right = item.name, item.value
        for name in (left, right):
            if name not in view.entities:
                raise KernelError("name", item.location, f"undeclared entity {name}")
        if view.entities[left] != view.entities[right]:
            raise KernelError("type", item.location, f"different sorts for {left} and {right}")
        neighbors[left].add(right)
        neighbors[right].add(left)

    seen = set()
    for start in neighbors:
        if start in seen:
            continue
        pending = [start]
        seen.add(start)
        component = []
        while pending:
            name = pending.pop()
            component.append(name)
            for neighbor in neighbors[name] - seen:
                seen.add(neighbor)
                pending.append(neighbor)
        representative = min(component)
        for name in component:
            if name != representative:
                view.aliases[name] = representative
                del view.entities[name]


def map_atom(atom, term):
    return Atom(atom.name, tuple(map(term, atom.args)))


def map_guard(guard, term):
    def side(terms):
        return tuple((sign, term(value)) for sign, value in terms)
    return Guard(side(guard.left), guard.op, side(guard.right))


def map_rule(rule, term):
    return replace(rule, head=map_atom(rule.head, term), body=tuple(
        map_guard(literal, term) if isinstance(literal, Guard)
        else replace(literal, atom=map_atom(literal.atom, term))
        for literal in rule.body
    ))


# §2.1–2.4 and §2.7: declarations can come from Python as well as the parser.
def valid_name(name, pattern=IDENT):
    return isinstance(name, str) and pattern.fullmatch(name) and name.removeprefix("?") not in RESERVED


def check_term_shape(term, location, *, variables=False, anonymous=False, symbols=False, offsets=False):
    if type(term) is int:
        if not MIN_INT <= term <= MAX_INT:
            raise KernelError("overflow", location, "integer literal outside signed 64-bit range")
    elif offsets and isinstance(term, Offset) and valid_name(term.symbol, UNKNOWN) and type(term.amount) is int:
        if abs(term.amount) > MAX_INT:
            raise KernelError("overflow", location, "integer literal outside signed 64-bit range")
    elif not (valid_name(term) or (variables and is_var(term)) or (anonymous and term == "_")
              or (symbols and valid_name(term, UNKNOWN))):
        raise KernelError("parse", location, f"invalid term {term!r}")


def check_atom_shape(atom, location, **terms):
    if not isinstance(atom, Atom) or not valid_name(atom.name) or not isinstance(atom.args, tuple):
        raise KernelError("parse", location, "invalid atom")
    for term in atom.args:
        check_term_shape(term, location, **terms)


def check_declaration_shape(item):
    kind, name, value, location = item.kind, item.name, item.value, item.location

    def require(condition):
        if not condition:
            raise KernelError("parse", location, f"invalid {kind} declaration {name}")

    def type_name(kind):
        return isinstance(kind, str) and (kind in NUMERIC or valid_name(kind))

    symbols = kind in {"unknown", "choice"}
    if kind != "closed":
        require(valid_name(name, UNKNOWN if symbols else IDENT))
    if kind == "sort":
        require(value is None)
    elif kind == "entity" or kind == "same":
        require(valid_name(value))
    elif kind == "pred":
        require(isinstance(value, tuple) and len(value) == 2)
        types, guarded = value
        require(isinstance(types, tuple) and all(map(type_name, types)) and type(guarded) is bool)
    elif symbols:
        require(isinstance(value, tuple) and len(value) == 3)
        domain_type, values, marking = value
        require(type_name(domain_type) and isinstance(values, tuple) and bool(values))
        require(marking is None or (kind == "unknown" and isinstance(marking, str) and marking in MARKINGS))
        if domain_type in NUMERIC:
            require(len(values) == 2 and all(type(term) is int for term in values))
            for term in values:
                check_term_shape(term, location)
        else:
            require(all(map(valid_name, values)))
    elif kind == "fact" or kind == "closed":
        check_atom_shape(value, location, anonymous=kind == "closed", symbols=kind == "fact", offsets=kind == "fact")
        require(name == (value.name if kind == "fact" else ""))
    elif kind == "rule" or kind in CONSTRAINT_KINDS:
        constraint = kind in CONSTRAINT_KINDS
        require(isinstance(value, Rule) and isinstance(value.body, tuple) and bool(value.body))
        check_atom_shape(value.head, location, variables=True)
        require(name == value.head.name and (not constraint or all(map(is_var, value.head.args))))
        for literal in value.body:
            if isinstance(literal, Literal):
                require(type(literal.negative) is bool)
                check_atom_shape(literal.atom, location, variables=True, anonymous=True,
                                 symbols=constraint, offsets=constraint)
            else:
                require(isinstance(literal, Guard) and isinstance(literal.op, str) and literal.op in COMPARE)
                for side in (literal.left, literal.right):
                    require(isinstance(side, tuple) and bool(side))
                    for index, addend in enumerate(side):
                        require(isinstance(addend, tuple) and len(addend) == 2)
                        sign, term = addend
                        require(type(sign) is int and (sign == 1 or (index > 0 and sign == -1)))
                        require(index == 0 or type(term) is not int or term >= 0)
                        check_term_shape(term, location, variables=True, symbols=constraint)
    else:
        require(False)


# §2.7.2–7
def build_view(declarations):
    """Build a checked, read-only view from an iterable of declarations."""
    declarations = tuple(declarations)
    for declaration in declarations:
        check_declaration_shape(declaration)
    view = _View()
    resolve_entities(view, declarations)
    predicates = {"before": (("time", "time", "int"), False)}
    declared = {}
    for declaration in declarations:
        kind, name, value, location = (
            declaration.kind, declaration.name, declaration.value, declaration.location
        )
        if (kind == "pred" or kind in CONSTRAINT_KINDS) and name in BUILTINS:
            raise KernelError("name", location, f"reserved name {name}")
        if kind in {"unknown", "choice"} and value[0] not in NUMERIC:
            domain_type, values, marking = value
            if len(set(values)) != len(values):
                raise KernelError("type", location, f"invalid domain of {name}")
            values = tuple(dict.fromkeys(view.canonical_term(entity) for entity in values))
            value = domain_type, values, marking
        if kind in {"sort", "pred", "unknown", "choice"}:
            key = ("symbol" if kind in {"unknown", "choice"} else kind), name
            if declared.setdefault(key, (kind, value)) != (kind, value):
                raise KernelError("name", location, f"conflicting declaration of {name}")
        if kind == "sort":
            view.sorts.add(name)
        elif kind == "pred":
            predicates[name] = value
        elif kind in {"unknown", "choice"}:
            domain_type, values, marking = value
            if domain_type not in NUMERIC:
                values = frozenset(values)
            domain = view.domains[name] = Domain(domain_type, values)
            (view.unknowns if kind == "unknown" else view.choices)[name] = domain
            if marking is not None:
                view.markings[name] = marking
        elif kind in CONSTRAINT_KINDS:
            if name in view.constraints or name in view.unreachable:
                raise KernelError("name", location, f"duplicate constraint name {name}")
            (view.constraints if kind == "constraint" else view.unreachable)[name] = value
        elif kind == "rule":
            if name == "before":
                raise KernelError("name", location, "before cannot be derived")
            view.rules.setdefault(name, [])

    view.predicates.update((name, types) for name, (types, _) in predicates.items())
    for declaration in declarations:
        kind, name, location = declaration.kind, declaration.name, declaration.location
        if kind in CONSTRAINT_KINDS and name in view.predicates:
            raise KernelError("name", location, f"{kind} shares predicate name {name}")
        if kind == "pred":
            for column in view.predicates[name]:
                check_type_name(view, column, location)
        if kind == "entity":
            if declaration.value not in view.sorts:
                raise KernelError("name", location, f"undeclared sort {declaration.value}")
        if kind in {"unknown", "choice"}:
            domain = view.domains[name]
            check_type_name(view, domain.kind, location)
            if domain.kind in NUMERIC:
                lo, hi = domain.values
                if lo > hi:
                    raise KernelError("type", location, f"empty interval for {name}")
            else:
                for entity in sorted(domain.values):
                    check_term(view, entity, domain.kind, {}, location)

    view.constraints["before_violated"] = BEFORE_VIOLATED
    for item in declarations:
        if item.kind in {"fact", "closed"}:
            atom = map_atom(item.value, view.canonical_term)
            check_atom(view, atom, {}, item.location)
            if atom.name in view.rules:
                raise KernelError("type", item.location, f"{item.kind} on derived predicate {atom.name}")
            if item.kind == "fact":
                view.facts.add(atom)
                view.fact_locations.setdefault(atom, item.location)
            else:
                view.closures[atom.name].add(atom.args)
        elif item.kind == "rule" or item.kind in CONSTRAINT_KINDS:
            rule = map_rule(item.value, view.canonical_term)
            check_rule(view, rule, item.kind in CONSTRAINT_KINDS)
            if item.kind == "rule":
                view.rules[item.name].append(rule)
            else:
                (view.constraints if item.kind == "constraint" else view.unreachable)[item.name] = rule

    return replace(
        view, sorts=frozenset(view.sorts), guarded=frozenset(name for name, (_, guarded) in predicates.items() if guarded),
        facts=frozenset(view.facts), strata=MappingProxyType(stratify(view)),
        closures=MappingProxyType({name: frozenset(rows) for name, rows in view.closures.items()}),
        rules=MappingProxyType({name: tuple(rules) for name, rules in view.rules.items()}),
        **{name: MappingProxyType(getattr(view, name)) for name in (
            "predicates", "entities", "aliases", "domains", "unknowns", "choices", "markings",
            "fact_locations", "constraints", "unreachable",
        )},
    )


def check_type_name(view, kind, location):
    if kind not in NUMERIC and kind not in view.sorts:
        raise KernelError("name", location, f"undeclared type {kind}")


def check_term(view, term, kind, variables, location):
    if term == "_":
        return
    if is_var(term):
        if variables.setdefault(term, kind) != kind:
            raise KernelError("type", location, f"incompatible types for {term}")
        return
    if not isinstance(term, int):
        names = view.domains if is_unknown(term) else view.entities
        if symbol_name(term) not in names:
            raise KernelError("name", location, f"undeclared term {term}")
    if not view.term_has_type(term, kind):
        raise KernelError("type", location, f"{term} is not of type {kind}")


def check_atom(view, atom, variables, location):
    if atom.name not in view.predicates:
        raise KernelError("name", location, f"undeclared predicate {atom.name}")
    types = view.predicates[atom.name]
    if len(types) != len(atom.args):
        raise KernelError("type", location, f"wrong arity for {canonical(atom)}")
    for term, kind in zip(atom.args, types):
        check_term(view, term, kind, variables, location)


# §2.4, §2.7.3 and §2.7.5
def check_rule(view, rule, constraint):
    location = rule.location
    variables = {}
    if constraint:
        if len(set(rule.head.args)) != len(rule.head.args):
            raise KernelError("type", location, f"repeated head variable in {rule.head.name}")
    else:
        check_atom(view, rule.head, variables, location)
    needed = {term for term in rule.head.args if is_var(term)}
    positive = set()
    for literal in rule.body:
        if isinstance(literal, Literal):
            check_atom(view, literal.atom, variables, location)
            destination = needed if literal.negative else positive
            destination.update(term for term in literal.atom.args if is_var(term))
        else:
            needed.update(term for _, term in literal.left + literal.right if is_var(term))
    for guard in rule.body:
        if not isinstance(guard, Guard):
            continue
        types = []
        for _, term in guard.left + guard.right:
            if isinstance(term, int):
                types.append("int")
            elif is_var(term):
                types.append(variables.get(term))
            else:
                table = view.domains if is_unknown(term) else view.entities
                if term not in table:
                    raise KernelError("name", location, f"undeclared guard term {term}")
                value = table[term]
                types.append(value.kind if is_unknown(term) else value)
        known = [kind for kind in types if kind is not None]
        entities = len(guard.left) == len(guard.right) == 1 and len(set(known)) == 1
        if not entities and any(kind not in NUMERIC for kind in known):
            raise KernelError("type", location, f"invalid operand types in guard of {rule.head.name}")
    if needed - positive:
        raise KernelError("unsafe", location, f"variables without positive atoms: {', '.join(sorted(needed - positive))}")
    return variables


# §2.7.7: each negative edge requires a strictly higher stratum.
def stratify(view):
    outgoing = defaultdict(list)
    incoming = defaultdict(list)
    for head, rules in view.rules.items():
        for rule in rules:
            for literal in rule.body:
                if isinstance(literal, Literal):
                    body = literal.atom.name
                    outgoing[body].append((head, literal.negative, rule.location))
                    incoming[head].append(body)

    # First collect DFS finish order, then find strongly connected
    # components in the reversed graph, in dependency order.
    visited = set()
    finished = []
    for name in view.predicates:
        if name in visited:
            continue
        visited.add(name)
        pending = [(name, iter(outgoing[name]))]
        while pending:
            source, edges = pending[-1]
            edge = next(edges, None)
            if edge is None:
                finished.append(source)
                pending.pop()
            elif edge[0] not in visited:
                target = edge[0]
                visited.add(target)
                pending.append((target, iter(outgoing[target])))

    component = {}
    groups = []
    for name in reversed(finished):
        if name in component:
            continue
        group = [name]
        index = component[name] = len(groups)
        for target in group:
            for source in incoming[target]:
                if source not in component:
                    component[source] = index
                    group.append(source)
        groups.append(group)

    levels = [0] * len(groups)
    for index, group in enumerate(groups):
        for source in group:
            for target, negative, location in outgoing[source]:
                other = component[target]
                if index != other:
                    levels[other] = max(levels[other], levels[index] + negative)
                elif negative:
                    raise KernelError("unstratified", location, f"negative dependency cycle involving {target}")
    return {name: levels[index] for name, index in component.items()}


# §3.1 and §3.5
def read_assignment(domains, source, file, *, aliases=None):
    assignment = {}
    if source is not None:
        parser = Parser(tokenize(source, file))
        assignments = []
        while parser.token:
            assignments.append(parser.assignment())
        for name, value, location in assignments:
            if aliases:
                value = aliases.get(value, value)
            if name in assignment or name not in domains or not domains[name].contains(value):
                raise KernelError("witness", location, f"invalid assignment {name} = {value}")
            assignment[name] = value
    missing = domains.keys() - assignment.keys()
    if missing:
        raise KernelError("witness", Location(file, 1), f"missing {', '.join(sorted(missing))}")
    return assignment


def read_witness(view, source=None, file="<witness>"):
    return read_assignment(view.unknowns, source, file, aliases=view.aliases)


def read_choices(view, path):
    return read_assignment(view.choices, read_text(path), str(path), aliases=view.aliases)


def read_check_assignments(view, witness_file, choices_file):
    witness = read_witness(view, read_text(witness_file), str(witness_file)) if witness_file else read_witness(view)
    if choices_file is not None:
        return witness, read_choices(view, choices_file)
    count = 1
    for domain in view.choices.values():
        count *= domain.size()
        if count > MAX_CHOICE_ASSIGNMENTS:
            raise KernelError("resource", Location("<choices>", 1), "choice assignment limit exceeded")
    return witness, None


def choice_assignments(choices):
    # Advance the least significant choice first without materializing ranges.
    names = sorted(choices)
    values = [choices[name].ordered_values() for name in names]
    sizes = [choices[name].size() for name in names]
    positions = [0] * len(names)
    while True:
        yield {name: domain[index] for name, domain, index in zip(names, values, positions)}
        for index in reversed(range(len(names))):
            positions[index] += 1
            if positions[index] < sizes[index]:
                break
            positions[index] = 0
        else:
            return


def resolve_term(term, binding, location):
    if isinstance(term, Offset):
        value = binding.get(term.symbol)
        if isinstance(value, int):
            adjusted = value + term.amount
            if not MIN_INT <= adjusted <= MAX_INT:
                raise KernelError("overflow", location, f"offset {term} outside signed 64-bit range")
            return adjusted
    return binding.get(term, term)


def instantiate(atom, binding, location=BUILTIN_LOCATION):
    return map_atom(atom, lambda term: resolve_term(term, binding, location))


def instantiate_guard(guard, binding):
    return map_guard(guard, lambda term: binding.get(term, term))


def body_terms(rule):
    for literal in rule.body:
        if isinstance(literal, Guard):
            yield from (term for _, term in literal.left + literal.right)
        else:
            yield from literal.atom.args


def checked_sum(terms, location):
    total = terms[0][1]
    for sign, value in terms[1:]:
        total += sign * value
        if not MIN_INT <= total <= MAX_INT:
            raise KernelError("overflow", location, "guard sum outside signed 64-bit range")
    return total


# §2.4; at this point all terms have been instantiated by the witness/binding.
def evaluate_guard(guard, location):
    left, right = guard.left[0][1], guard.right[0][1]
    if isinstance(left, int):
        left = checked_sum(guard.left, location)
        right = checked_sum(guard.right, location)
    return COMPARE[guard.op](left, right)


def match_atom(pattern, args, binding):
    added = []
    for term, value in zip(pattern.args, args):
        if term == "_":
            continue
        if is_var(term) and term not in binding:
            binding[term] = value
            added.append(term)
        elif binding.get(term, term) != value:
            for name in added:
                del binding[name]
            return None
    return added


class WorkBudget:
    def __init__(self, limit):
        self.remaining = limit

    def spend(self, location, units=1):
        if self.remaining is not None:
            if self.remaining < units:
                raise KernelError("resource", location, "work budget exceeded")
            self.remaining -= units


class Model:
    def __init__(self):
        self.rows = defaultdict(dict)
        self.columns = defaultdict(lambda: defaultdict(dict))

    def add(self, atom):
        if atom.args in self.rows[atom.name]:
            return False
        self.rows[atom.name][atom.args] = None
        for column, value in enumerate(atom.args):
            self.columns[atom.name][column, value][atom.args] = None
        return True

    def matches(self, atom, binding, budget, location):
        candidates = self.rows[atom.name]
        if not candidates:
            return
        budget.spend(location, max(1, len(atom.args)))
        for column, term in enumerate(atom.args):
            if term == "_" or (is_var(term) and term not in binding):
                continue
            rows = self.columns[atom.name].get((column, binding.get(term, term)), ())
            if len(rows) < len(candidates):
                candidates = rows
        for row in candidates:
            budget.spend(location, max(1, len(atom.args)))
            added = match_atom(atom, row, binding)
            if added is not None:
                yield row
                for name in added:
                    del binding[name]

    def atoms(self):
        return {Atom(name, row) for name, rows in self.rows.items() for row in rows}


# §2.4: all guards run on the positive join, before the anti-joins.
def applications(rule, model, witness, budget, *, trace):
    # Charge the body scan before allocating the lists, with two literals per
    # unit. The empty-model scan of before_violated still costs one unit.
    budget.spend(rule.location, (len(rule.body) + 1) // 2)
    positives = [literal.atom for literal in rule.body if isinstance(literal, Literal) and not literal.negative]
    negatives = [literal.atom for literal in rule.body if isinstance(literal, Literal) and literal.negative]
    guards = [literal for literal in rule.body if isinstance(literal, Guard)]

    # Each join iterator owns the variables it adds until it advances. The
    # model stays unchanged until the entire scan of this rule is complete.
    binding = {term: resolve_term(term, witness, rule.location)
               for term in body_terms(rule) if is_unknown(term)} if witness else {}
    guard_work = sum(len(guard.left) + len(guard.right) for guard in guards)
    rows = [None] * len(positives) if trace is not None else None
    pending = [iter(((),))]
    while pending:
        row = next(pending[-1], None)
        if row is None:
            pending.pop()
            continue
        index = len(pending) - 1
        if index and rows is not None:
            rows[index - 1] = row
        if index < len(positives):
            pending.append(model.matches(positives[index], binding, budget, rule.location))
            continue
        budget.spend(rule.location, guard_work)
        outcomes = [evaluate_guard(instantiate_guard(guard, binding), rule.location) for guard in guards]
        # A safe negated atom has no unbound variables to add.
        if not all(outcomes):
            continue
        budget.spend(rule.location, len(negatives))
        if not any(
            next(model.matches(atom, binding, budget, rule.location), None) is not None for atom in negatives
        ):
            yield instantiate(rule.head, binding), binding, rows


def provenance(rule, binding, rows):
    premises = tuple(
        Atom(literal.atom.name, row)
        for literal, row in zip(
            (literal for literal in rule.body if isinstance(literal, Literal) and not literal.negative), rows
        )
    )
    return rule, dict(binding), premises


# §3.2
def evaluate(view, witness, *, trace=None, max_work=DEFAULT_MAX_WORK, budget=None):
    model = Model()
    if budget is None:
        budget = WorkBudget(max_work)
    first_rules = next(iter(view.rules.values()), None)
    first_rule = first_rules[0] if first_rules else next(iter(view.constraints.values()))
    # Sorting source facts keeps evaluation order deterministic. Both that
    # sort and building the model and stratum groups recur for each assignment.
    fact_count = len(view.facts)
    budget.spend(first_rule.location, fact_count * fact_count.bit_length())
    def source_key(fact):
        budget.spend(first_rule.location, len(fact.args))
        return canonical(fact)

    for fact in sorted(view.facts, key=source_key):
        grounded = instantiate(fact, witness, view.fact_locations.get(fact, BUILTIN_LOCATION))
        model.add(grounded)
        if trace is not None:
            trace.setdefault(Claim(grounded), fact)
    groups = defaultdict(list)
    for name, rules in view.rules.items():
        budget.spend(rules[0].location, len(rules))
        groups[view.strata[name]].extend(rules)
    budget.spend(first_rule.location, len(groups) * len(groups).bit_length())
    for stratum in sorted(groups):
        changed = True
        while changed:
            changed = False
            for rule in groups[stratum]:
                additions = {}
                for fact, binding, rows in applications(rule, model, {}, budget, trace=trace):
                    if fact.args not in model.rows[fact.name] and fact not in additions:
                        additions[fact] = provenance(rule, binding, rows) if trace is not None else None
                for fact, reason in additions.items():
                    model.add(fact)
                    if trace is not None:
                        trace[Claim(fact)] = reason
                changed |= bool(additions)
    violations = set()
    for constraint in view.constraints.values():
        for fact, binding, rows in applications(constraint, model, witness, budget, trace=trace):
            if fact not in violations:
                violations.add(fact)
                if trace is not None:
                    trace[Claim(fact, True)] = provenance(constraint, binding, rows)
    unreachable = {
        head for rule in view.unreachable.values()
        for head, _, _ in applications(rule, model, witness, budget, trace=None)
    } if view.choices else set()
    return model.atoms(), violations, unreachable


# §5.2
def choice_line(choices):
    if choices == "all":
        return "choices all"
    return "choices " + ",".join(f"{name}={value}" for name, value in sorted(choices.items()))


def check_status(violations, unreachable):
    if unreachable:
        return "unreachable"
    return "violations" if violations else "consistent"


def check_output(facts, violations, dump, choices=None, *, unreachable=(), counts=None):
    lines = [f"status {check_status(violations, unreachable)}"]
    if choices is not None:
        lines.append(choice_line(choices))
    if counts is not None:
        reachable, assignments = counts
        lines.append(f"reachable {reachable} of {assignments}")
    lines.extend(f"unreachable {atom}" for atom in sorted(map(canonical, unreachable)))
    lines.extend(f"violation {atom}" for atom in sorted(map(canonical, violations)))
    if dump:
        lines.extend(f"fact {atom}" for atom in sorted(map(canonical, facts)))
    return int(bool(violations)), lines


# Explain specification §2–3
def guard_text(guard):
    def side(terms):
        return str(terms[0][1]) + "".join(
            f" {'+' if sign == 1 else '-'} {term}" for sign, term in terms[1:]
        )
    return f"{side(guard.left)} {guard.op} {side(guard.right)}"


def open_patterns(branch):
    patterns = set()
    visited = set()
    pending = [branch]
    while pending:
        child = pending.pop()
        if isinstance(child, str):
            patterns.add(child)
        elif child is not None and id(child) not in visited:
            visited.add(id(child))
            pending.extend(child)
    return sorted(patterns)


def derived_with_symbol_dependencies(view, symbol_facts):
    dependents = defaultdict(set)
    for head, rules in view.rules.items():
        for rule in rules:
            for literal in rule.body:
                if isinstance(literal, Literal):
                    dependents[literal.atom.name].add(head)

    derived = set()
    pending = list(symbol_facts)
    while pending:
        for head in dependents[pending.pop()]:
            if head not in derived:
                derived.add(head)
                pending.append(head)
    return derived


def justification(view, trace, sources, dependencies, violation, expanded):
    root = []
    root_summary = []
    pending = [(root, root_summary, Claim(violation, True), None)]
    while pending:
        siblings, summaries, item, children = pending.pop()
        if children is not None:
            # Keep the union as shared branches until the root needs the
            # patterns. Copying a set into every ancestor can be quadratic.
            branches = tuple(branch for _, _, branch in children if branch is not None)
            branch = branches[0] if len(branches) == 1 else branches or None
            summary = any(unknown for unknown, _, _ in children), any(choice for _, choice, _ in children), branch
            if not item.violation:
                expanded[item.atom] = summary
            summaries.append(summary)
            continue
        if isinstance(item, Guard):
            siblings.append({"kind": "guard", "text": guard_text(item)})
            continue
        if isinstance(item, Literal):
            pattern = canonical(item.atom)
            closed = any(covers(closure, item.atom.args) for closure in view.closures.get(item.atom.name, ()))
            siblings.append({"kind": "absent", "pattern": pattern, "closed": closed})
            flags = (
                item.atom.name in derived or any(
                    may_match(view, fact, item.atom) for fact in facts.get(item.atom.name, ())
                )
                for _, facts, derived in dependencies
            )
            summaries.append((*flags, None if closed else pattern))
            continue
        atom = canonical(item.atom)
        if item.atom in sources and not item.violation:
            raw = sources[item.atom]
            siblings.append({"kind": "fact", "atom": atom, "sources": list(map(canonical, raw))})
            flags = (all(any(symbol_name(term) in symbols for term in fact.args) for fact in raw)
                     for symbols, _, _ in dependencies)
            summaries.append((*flags, None))
            continue
        if not item.violation and item.atom in expanded:
            siblings.append({"kind": "seen", "atom": atom})
            summaries.append(expanded[item.atom])
            continue
        rule, binding, premises = trace[item]
        children = []
        if item.violation:
            children.append((*(any(symbol_name(term) in symbols for term in binding)
                               for symbols, _, _ in dependencies), None))
        body = []
        siblings.append({
            "kind": "constraint" if item.violation else "rule",
            "atom": atom,
            "binding": {var: str(binding[var]) for var in sorted(filter(is_var, binding))},
            "body": body,
        })
        grounded = []
        positive = iter(premises)
        for literal in rule.body:
            if isinstance(literal, Guard):
                grounded.append(instantiate_guard(literal, binding))
            elif literal.negative:
                grounded.append(Literal(instantiate(literal.atom, binding), True))
            else:
                grounded.append(Claim(next(positive)))
        pending.append((siblings, summaries, item, children))
        pending.extend((body, children, child, None) for child in reversed(grounded))
    [(witness_dependent, choice_dependent, absences)] = root_summary
    return root[0], witness_dependent, choice_dependent, open_patterns(absences)


def check_json_output(view, witness, facts, violations, trace, dump, choices=None, *, unreachable=(), counts=None):
    result = {
        "status": check_status(violations, unreachable),
        "errors": [],
        "violations": [],
    }
    if choices is not None:
        result["choices"] = choices if choices == "all" else {name: str(value) for name, value in choices.items()}
    if counts is not None:
        result["reachable"], result["assignments"] = map(str, counts)
    if unreachable:
        result["unreachable"] = sorted(map(canonical, unreachable))
    if violations:
        sources = defaultdict(list)
        symbol_facts = [(symbols, defaultdict(list)) for symbols in (view.unknowns, view.choices)]
        expanded = {}
        for fact in sorted(view.facts, key=canonical):
            sources[instantiate(fact, witness)].append(fact)
            for symbols, by_predicate in symbol_facts:
                if any(symbol_name(term) in symbols for term in fact.args):
                    by_predicate[fact.name].append(fact)
        dependencies = [(symbols, facts, derived_with_symbol_dependencies(view, facts))
                        for symbols, facts in symbol_facts]
        for violation in sorted(violations, key=canonical):
            why, witness_dependent, choice_dependent, absences = justification(
                view, trace, sources, dependencies, violation, expanded,
            )
            result["violations"].append({
                "constraint": violation.name, "args": list(map(str, violation.args)),
                "atom": canonical(violation), "witness_dependent": witness_dependent,
                "choice_dependent": choice_dependent,
                "open_absences": absences, "why": why,
            })
    if dump:
        result["facts"] = sorted(map(canonical, facts))
    return result


def json_line(document):
    # The standard encoder recurses through nested bodies, even if the tree was
    # assembled iteratively. Encode containers with an explicit work stack.
    chunks = []
    pending = [(False, document)]
    while pending:
        literal, value = pending.pop()
        if literal:
            chunks.append(value)
        elif isinstance(value, dict):
            chunks.append("{")
            pending.append((True, "}"))
            for index, (key, member) in enumerate(reversed(value.items())):
                if index:
                    pending.append((True, ","))
                pending.extend(((False, member), (True, ":"), (False, key)))
        elif isinstance(value, list):
            chunks.append("[")
            pending.append((True, "]"))
            for index, member in enumerate(reversed(value)):
                if index:
                    pending.append((True, ","))
                pending.append((False, member))
        else:
            chunks.append(json.dumps(value))
    return "".join(chunks)


# §4.1
def parse_proofs(source, file):
    seen = set()
    proofs = []
    parser = Parser(tokenize(source, file))
    while parser.token:
        location = parser.location
        proof = parser.proof()
        if proof.name in seen:
            raise KernelError("parse", location, f"duplicate proof name {proof.name}")
        seen.add(proof.name)
        proofs.append(proof)
    return proofs


# §4.2: closure coverage and conservative column-wise separation.
def covers(closure, pattern):
    return all(
        closed == "_" or (closed == term and not is_unknown(term))
        for closed, term in zip(closure, pattern)
    )


def may_match(view, fact, pattern):
    for term, target in zip(fact.args, pattern.args):
        if target == "_":
            continue
        if is_unknown(term) and is_unknown(target):
            if symbol_name(term) == symbol_name(target) and term != target:
                return False
        elif is_unknown(term) or is_unknown(target):
            symbol, constant = (term, target) if is_unknown(term) else (target, term)
            if isinstance(symbol, Offset):
                constant -= symbol.amount
            if not view.domains[symbol_name(symbol)].contains(constant):
                return False
        elif term != target:
            return False
    return True


def absent_valid(view, atom):
    types = view.predicates.get(atom.name)
    if types is None or atom.name in view.rules:
        return "absence must name a base predicate"
    if len(atom.args) != len(types) or not all(
        term == "_" or view.term_has_type(term, kind) for term, kind in zip(atom.args, types)
    ):
        return "invalid absence pattern"
    if not any(covers(closure, atom.args) for closure in view.closures.get(atom.name, ())):
        return "no closure covers the pattern"
    if any(fact.name == atom.name and may_match(view, fact, atom) for fact in view.facts):
        return "a view fact may match the pattern"
    return None


# §4.3: shortest paths over exact integer edge weights.
def numeric_parts(term):
    if isinstance(term, int):
        return None, term
    if isinstance(term, Offset):
        return term.symbol, term.amount
    return term, 0


def difference_graph(view, unknowns, using):
    nodes = {None, *unknowns}
    edges = []
    for fact in using:
        a, b, gap = fact.args
        nodes.update(symbol_name(term) for term in fact.args if is_unknown(term))
        if not isinstance(gap, int):
            # A symbolic gap does not have a specified difference-edge translation.
            continue
        # before(a, b, gap) means a + gap <= b. Move any constant
        # arguments and offsets to the edge weight.
        end, left = numeric_parts(a)
        start, right = numeric_parts(b)
        if start is not None or end is not None:
            edges.append((start, end, right - left - gap))
    for term in sorted(nodes - {None}):
        lo, hi = view.domains[term].values
        edges.extend(((None, term, hi), (term, None, -lo)))
    return nodes, edges


def shortest_paths(nodes, edges, source):
    distances = {source: 0}
    for _ in nodes:
        changed = False
        for start, end, weight in edges:
            if start in distances:
                candidate = distances[start] + weight
                if end not in distances or candidate < distances[end]:
                    distances[end] = candidate
                    changed = True
        if not changed:
            return distances
    return None  # Domains connect all nodes, so a negative cycle is always reachable.


def certain_entity(view, left, op, right):
    if not is_unknown(left) and not is_unknown(right):
        return COMPARE[op](left, right)
    if op == "=":
        return left == right
    if op != "!=":
        return False
    if is_unknown(left) and is_unknown(right):
        return view.domains[left].values.isdisjoint(view.domains[right].values)
    unknown, constant = (left, right) if is_unknown(left) else (right, left)
    return not view.domains[unknown].contains(constant)


def certain_guard(view, guard, using, location):
    left, right = guard.left[0][1], guard.right[0][1]
    if any(
        isinstance(term, str) and (not is_unknown(term) or view.domains[term].kind not in NUMERIC)
        for term in (left, right)
    ):
        return certain_entity(view, left, guard.op, right)

    constant = 0
    coefficients = defaultdict(int)
    for outer_sign, side in ((1, guard.left), (-1, guard.right)):
        for sign, term in side:
            symbol, amount = numeric_parts(term)
            coefficient = outer_sign * sign
            constant += coefficient * amount
            if symbol is not None:
                coefficients[symbol] += coefficient
    if any(coefficient not in {-1, 0, 1} for coefficient in coefficients.values()):
        return False
    positive = [term for term, coefficient in coefficients.items() if coefficient == 1]
    negative = [term for term, coefficient in coefficients.items() if coefficient == -1]
    if len(positive) > 1 or len(negative) > 1:
        return False
    if not coefficients:
        try:
            return evaluate_guard(guard, location)
        except KernelError:
            return False

    upper = (negative or [None])[0]
    lower = (positive or [None])[0]
    nodes, edges = difference_graph(view, coefficients.keys(), using)
    forward = shortest_paths(nodes, edges, upper)
    if forward is None:
        return True
    backward = shortest_paths(nodes, edges, lower)
    at_most = forward[lower] <= -constant
    below = forward[lower] <= -constant - 1
    at_least = backward[upper] <= constant
    above = backward[upper] <= constant - 1
    return {
        "<=": at_most, "<": below, ">=": at_least, ">": above,
        "=": at_most and at_least, "!=": below or above,
    }[guard.op]


# §4.2: a derive step can use any rule for its head.
def derive_error(view, step, previous):
    if any(index < 1 or index > len(previous) for index in step.premises):
        return "premise must reference an earlier step"
    if any(fact.name != "before" or fact not in view.facts for fact in step.using):
        return "using entry is not a view before fact"
    binding = dict(step.bindings)
    if len(binding) != len(step.bindings):
        return "duplicate variable binding"
    head = step.claim.atom
    if step.claim.violation:
        constraint = view.constraints.get(head.name)
        candidates = [constraint] if constraint is not None else []
    else:
        candidates = view.rules.get(head.name, ())
    if not candidates:
        return "no rule or constraint for conclusion"

    premises = [previous[index - 1] for index in step.premises]
    problems = []
    for rule in candidates:
        problem = rule_instance_error(view, rule, step, binding, premises)
        if problem is None:
            return None
        problems.append(problem)
    return problems[0] if len(set(problems)) == 1 else "no rule supports this derivation"


def rule_instance_error(view, rule, step, binding, premises):
    types = check_rule(view, rule, step.claim.violation)
    if binding.keys() != types.keys():
        return "binding must assign exactly the rule variables"
    if any(not view.term_has_type(term, types[var]) for var, term in binding.items()):
        return "binding has the wrong type"
    if instantiate(rule.head, binding) != step.claim.atom:
        return "instantiated head differs from conclusion"
    for literal in rule.body:
        if isinstance(literal, Guard):
            if not certain_guard(view, instantiate_guard(literal, binding), step.using, rule.location):
                return "guard is not certain"
        else:
            atom = instantiate(literal.atom, binding)
            if literal.negative:
                if not any(premise.kind == "absent" and premise.claim.atom == atom for premise in premises):
                    return f"missing absent premise {canonical(atom)}"
            elif not any(
                premise.kind != "absent" and not premise.claim.violation
                and premise.claim.atom.name == atom.name
                and all(a == "_" or a == b for a, b in zip(atom.args, premise.claim.atom.args))
                for premise in premises
            ):
                return f"missing positive premise {canonical(atom)}"
    return None


def proof_error(view, proof):
    for number, step in enumerate(proof.steps, 1):
        if step.kind == "fact":
            problem = None if step.claim.atom in view.facts else "fact is not in the view"
        elif step.kind == "absent":
            problem = absent_valid(view, step.claim.atom)
        else:
            problem = derive_error(view, step, proof.steps[:number - 1])
        if problem is not None:
            return number, problem
    if proof.steps[-1].kind == "absent" or proof.steps[-1].claim != proof.goal:
        return len(proof.steps), "last conclusion differs from goal"
    return None


# §4.4: specialize a statically checked view without mutating it or evaluating it.
def specialize_view(view, choices):
    if choices.keys() != view.choices.keys() or any(
        type(value) not in {int, str} or not view.choices[name].contains(value) for name, value in choices.items()
    ):
        raise KernelError("witness", Location("<choices>", 1), "invalid choice assignment")

    def specialize(rule):
        return map_rule(rule, lambda term: resolve_term(term, choices, rule.location))

    fact_locations = {}
    for fact in sorted(view.facts, key=canonical):
        location = view.fact_locations.get(fact, BUILTIN_LOCATION)
        fact_locations[instantiate(fact, choices, location)] = location
    # The grammar excludes choices from rules and closures.
    return replace(
        view, facts=frozenset(fact_locations), fact_locations=MappingProxyType(fact_locations),
        constraints=MappingProxyType({name: specialize(rule) for name, rule in view.constraints.items()}),
        unreachable=MappingProxyType({name: specialize(rule) for name, rule in view.unreachable.items()}),
        domains=view.unknowns, choices=MappingProxyType({}),
    )


def map_proof(proof, term):
    def substitute_claim(claim):
        return replace(claim, atom=map_atom(claim.atom, term))

    return replace(proof, goal=substitute_claim(proof.goal), steps=tuple(
        replace(step, claim=substitute_claim(step.claim),
                bindings=tuple((var, term(value)) for var, value in step.bindings),
                using=tuple(map_atom(atom, term) for atom in step.using))
        for step in proof.steps
    ))


def substitute_proof(proof, values):
    return map_proof(proof, lambda term: resolve_term(term, values, proof.location))


# §5.4
def verify_output(view, proofs, choices=None):
    lines = []
    canonical_term = view.canonical_term
    if choices is not None:
        lines.append(choice_line(choices))
        view = specialize_view(view, choices)
    for proof in proofs:
        proof = map_proof(proof, canonical_term)
        if choices is not None:
            proof = substitute_proof(proof, choices)
        failure = proof_error(view, proof)
        if failure is None:
            lines.append(f"proof {proof.name} ok")
        else:
            number, reason = failure
            lines.append(f"proof {proof.name} invalid step {number}: {reason}")
    return int(any(" invalid step " in line for line in lines)), lines


# §5
def work_limit(text):
    try:
        if NAT.fullmatch(text):
            return int(text)
    except ValueError:
        pass
    raise argparse.ArgumentTypeError("expected a nonnegative integer")


def check_view(view, witness, restricted, evaluator, *, dump, as_json, max_work):
    budget = WorkBudget(max_work)
    assignments = (restricted,) if restricted is not None else choice_assignments(view.choices)
    reachable = total = 0
    counts = None
    for assignment in assignments:
        # The rule scan accounts for the first value; larger assignment
        # dictionaries take additional work to construct and combine.
        budget.spend(BUILTIN_LOCATION, max(0, len(witness) + len(assignment) - 1))
        values = witness | assignment
        facts, violations, unreachable = evaluator(view, values, budget=budget)
        total += 1
        if unreachable:
            if restricted is None:
                continue
            violations = set()
        else:
            reachable += 1
        if violations or restricted is not None:
            choices = assignment if view.choices else None
            break
    else:
        if not reachable:
            raise KernelError("unreachable", next(iter(view.unreachable.values())).location,
                              "no reachable choice assignment")
        choices = "all" if view.choices else None
        if view.choices and view.unreachable:
            counts = reachable, total
        # The final assignment itself may have been skipped.
        violations = unreachable = set()
    if as_json:
        # Replay only the assignment whose violations are reported. The
        # explanation replay cannot consume the verdict's work budget.
        trace = {}
        if violations:
            evaluate(view, values, trace=trace, max_work=None)
        result = check_json_output(view, values, facts, violations, trace, dump, choices,
                                   unreachable=unreachable, counts=counts)
        return int(bool(violations)), [json_line(result)]
    return check_output(facts, violations, dump, choices, unreachable=unreachable, counts=counts)


def cli(evaluator=evaluate, *, allow_proofs=True, argv=None, output=print):
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("check")
    check.add_argument("--witness")
    check.add_argument("--choices")
    check.add_argument("--dump", action="store_true")
    check.add_argument("--json", action="store_true", help="emit the explanation format in explain-spec.md")
    check.add_argument("--max-work", type=work_limit, default=DEFAULT_MAX_WORK)
    check.add_argument("files", nargs="+")
    if allow_proofs:
        verify = commands.add_parser("verify-proof")
        verify.add_argument("--proof", required=True)
        verify.add_argument("--choices")
        verify.add_argument("files", nargs="+")
    args = parser.parse_args(argv)
    try:
        view = parse_view((file, read_text(file)) for file in args.files)
        if args.command == "check":
            if view.choices and args.dump and args.choices is None:
                check.error("--dump requires --choices for a view with choices")
            witness, restricted = read_check_assignments(view, args.witness, args.choices)
            status, lines = check_view(
                view, witness, restricted, evaluator, dump=args.dump, as_json=args.json, max_work=args.max_work,
            )
        else:
            choices = read_choices(view, args.choices) if args.choices is not None else None
            status, lines = verify_output(view, parse_proofs(read_text(args.proof), args.proof), choices)
    except KernelError as error:
        status = 2
        if args.command == "check" and args.json:
            result = {"status": "error", "errors": [
                {"code": error.code, "message": error.description()}
            ], "violations": []}
            if args.dump:
                result["facts"] = []
            lines = [json_line(result)]
        else:
            lines = error.lines()
    for line in lines:
        output(line)
    return status


if __name__ == "__main__":
    raise SystemExit(cli())
