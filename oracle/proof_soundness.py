"""Check accepted certificates over every witness, choice assignment and sampled extension."""

import argparse
from dataclasses import dataclass, replace
from itertools import chain, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import time

from fuzz import shrink, source
from fuzz_inputs import Input
from proof_candidates import claim_text, proof_text, trace_proof
from ref_lpk import (
    Atom, Claim, KernelError, MAX_INT, MIN_INT, NUMERIC, Offset, canonical, check_output, cli,
    evaluate, instantiate, is_unknown, map_proof, parse_proofs, parse_view, read_assignment, read_witness,
    specialize_view, substitute_proof, symbol_name,
)

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Trial:
    lore: tuple[str, ...]
    target: Claim
    proof: tuple[str, ...] | None = None
    additions: tuple[str, ...] = ()
    randomize_extension: bool = True
    restricted: dict | None = None
    features_15: bool = False


def atom(name, *args):
    return Claim(Atom(name, args))


def assignment_product(domains):
    names = sorted(domains)
    columns = []
    for name in names:
        domain = domains[name]
        if domain.kind in NUMERIC:
            lo, hi = domain.values
            if hi - lo > 3:
                raise ValueError("soundness tests require tiny domains")
            columns.append(range(lo, hi + 1))
        else:
            columns.append(sorted(domain.values))
    for values in product(*columns):
        yield dict(zip(names, values))


def before_holds(view, witness):
    # Select a witness from which the generator can lift a candidate proof.
    for fact in view.facts:
        if fact.name == "before":
            a, b, gap = instantiate(fact, witness).args
            if not MIN_INT <= a + gap <= b:
                return False
    return True


def check_lines(view, witness):
    try:
        facts, violations, _ = evaluate(view, witness)
        # §4.4 reasons about the specialized model, even for assignments that
        # the original view would omit from its check output.
        return check_output(facts, violations, True)[1]
    except KernelError as error:
        return error.lines()


def missing_goal(witness, proof, lines):
    try:
        goal = Claim(instantiate(proof.goal.atom, witness), proof.goal.violation)
    except KernelError as error:
        if error.code != "overflow":
            raise
        return True
    target = ("violation " if goal.violation else "fact ") + canonical(goal.atom)
    return target not in lines


def eligible_check(lines):
    return lines[0] != "status error" and not any(
        line.startswith("violation before_violated(") for line in lines
    )


def extension_allowed(view, fact, absent_patterns):
    def amount(term):
        return term.amount if isinstance(term, Offset) else 0

    def compatible(left, right):
        if right == "_":
            return True
        if is_unknown(left) and is_unknown(right):
            return symbol_name(left) != symbol_name(right) or amount(left) == amount(right)
        if is_unknown(left):
            left, right = right, left
        if is_unknown(right):
            return view.domains[symbol_name(right)].contains(left - amount(right) if isinstance(left, int) else left)
        return left == right

    return not any(
        fact.name == pattern.name and all(compatible(a, b) for a, b in zip(fact.args, pattern.args))
        for pattern in absent_patterns
    )


def random_additions(view, patterns, choices, rng):
    additions = set()
    numeric = [-3, -1, 0, 1, 3]
    names = sorted(view.predicates.keys() - view.rules.keys())
    for _ in range(rng.randint(3, 12)):
        name = rng.choice(names)
        args = []
        for kind in view.predicates[name]:
            options = list(numeric) if kind in NUMERIC else [
                entity for entity, entity_type in view.entities.items() if entity_type == kind
            ]
            options.extend(term for term, domain in view.domains.items() if domain.kind == kind
                           and (kind not in NUMERIC or all(MIN_INT + 10 < value < MAX_INT - 10
                                                           for value in domain.values)))
            if kind in NUMERIC:
                options.extend(Offset(term, rng.choice((-2, -1, 1, 2))) for term in tuple(options) if is_unknown(term))
            if not options:
                break
            args.append(rng.choice(options))
        else:
            fact = Atom(name, tuple(args))
            if fact not in view.facts and extension_allowed(view, instantiate(fact, choices), patterns):
                additions.add(fact)
    return tuple(sorted(canonical(fact) + "." for fact in additions))


def random_trial(rng, number):
    a, b, c, d = rng.sample(["a", "b", "c", "d"], 4)
    entities = (
        "sort s.", *(f"entity {name}:s." for name in (a, b, c, d)),
        f"choice ?x:s in {{{a},{b}}}.", f"unknown ?y:s in {{{c},{d}}}.",
    )
    lo = rng.randint(-5, 5)
    numbers = (f"choice ?i:int in [{lo},{lo + 2}].", f"unknown ?j:int in [{lo - 4},{lo - 2}].")
    family = number % 8
    if family == 0:
        lore = (
            *entities, *numbers, "pred seen(s,int).", "pred deny(s,int).", "pred allowed(s).",
            "seen(?x,?i).", f"deny({c},?j).", f"deny({a},{lo + 3}).",
            "closed deny(_,_).", "allowed(X) :- seen(X,I), not deny(X,I).",
            "constraint review(X) :- allowed(X), not deny(X,0).",
        )
        # The extension has a fact that matches the closure, in a separated column.
        additions = (f"deny({b},{lo + 4}).",)
        return Trial(lore, atom("allowed", "?x"), additions=additions)
    if family == 1:
        lore = (
            *entities, *numbers, "pred edge(s,s).", "pred path(s,s).",
            f"edge(?x,{c}).", f"edge({c},{d}).",
            "path(X,Y) :- edge(X,Y).", "path(X,Z) :- path(X,Y), edge(Y,Z).",
            "constraint cycle() :- path(X,X).",
        )
        return Trial(lore, atom("path", "?x", d))
    if family == 2:
        gap = rng.randint(1, 3)
        guards = (f"A + {gap} <= B", f"B > A + {gap - 1}", "A < B", "A - B != 0")
        lore = (
            f"choice ?a:time in [{lo},{lo + 2}].", f"unknown ?b:time in [{lo + gap - 1},{lo + gap + 1}].",
            "pred pair(time,time).", "pred good().", "pair(?a,?b).",
            f"before(?a,?b,{gap}).", f"before({lo - 1},?a,1).", f"before(?b,{lo + gap + 1},0).",
            "good() :- pair(A,B), " + rng.choice(guards) + ".",
        )
        return Trial(lore, atom("good"))
    if family == 3:
        t = lo + 2
        lore = (
            f"choice ?t:time in [{lo},{lo + 3}].", "pred seen(time).", "seen(?t).",
            f"before({lo},?t,2).", f"before(?t,{lo + 3},1).",
            f"constraint fixed() :- seen(T), T = {t}.",
        )
        return Trial(lore, Claim(Atom("fixed", ()), True))
    if family == 4:
        lore = (
            *entities, *numbers, "pred pair(s,s).", "pred flag().", "pair(?x,?y).",
            f"flag() :- pair(X,Y), X = X, X != Y, Y != {a}.",
        )
        return Trial(lore, atom("flag"))
    if family == 5:
        lore = (
            f"choice ?a:time in [{lo},{lo + 2}].", f"unknown ?b:time in [{lo},{lo + 2}].",
            "pred pair(time,time).", "pred good().", "pair(?a,?b).",
            "before(?a,?b,1).", "before(?b,?a,1).",
            "good() :- pair(A,B), A - B > 100.",
        )
        proof = (
            "proof generated: good().", "1: fact pair(?a,?b).",
            "2: derive good() with A=?a, B=?b from 1 using before(?a,?b,1), before(?b,?a,1).",
            "qed.",
        )
        return Trial(lore, atom("good"), proof)
    if family == 6:
        first = rng.randint(-2, 2)
        second = rng.randint(-2, 2)
        total = first + second
        lore = (
            f"choice ?a:time in [{lo},{lo + 2}].",
            f"unknown ?b:time in [{lo + first - 1},{lo + first + 1}].",
            f"choice ?c:time in [{lo + total - 1},{lo + total + 1}].",
            "pred times(time,time,time).", "pred good().", "times(?a,?b,?c).",
            f"before(?a,?b,{first}).", f"before(?b,?c,{second}).",
            f"good() :- times(A,_,C), A - C <= {-total}.",
        )
        return Trial(lore, atom("good"))
    lore = (
        *entities, *numbers, "pred seen(s).", "pred deny(s,int).", "pred ok(s).",
        "seen(?x).", f"deny({c},{lo}).", "closed deny(_,_).",
        "ok(X) :- seen(X), not deny(X,_).",
        "constraint flagged(X) :- ok(X), ?i >= ?j.",
    )
    return Trial(lore, Claim(Atom("flagged", ("?x",)), True), additions=(f"deny({d},0).",))


def overflow_trials():
    return (
        Trial(
            (f"choice ?u:int in [{MAX_INT - 1},{MAX_INT}].", "pred p(int).", "pred q().",
             "p(?u).", "q() :- p(X), X + 1 - 1 = X."),
            atom("q"),
        ),
        Trial(
            ("choice ?c:int in [0,1].", "pred p(int).", "p(0).",
             f"constraint c() :- p(X), X + {MAX_INT} > 0."),
            atom("p", 0), ("proof generated: p(0).", "1: fact p(0).", "qed."),
            ("p(?c).",), False,
        ),
    )


def restricted_trial(rng, number):
    low = rng.randint(-8, 8)
    chosen = rng.randint(low, low + 2)
    person = rng.choice(("a", "b"))
    family = number % 4
    if family == 0:
        lore = (
            "sort s.", "entity a:s.", "entity b:s.", "entity c:s.",
            "choice ?who:s in {a,b}.", f"choice ?n:int in [{low},{low + 2}].",
            "unknown ?u:int in [0,2].", "pred seen(s,int).", "pred deny(s,int).",
            "seen(?who,?n).", "deny(c,?u).", f"closed deny({person},{chosen}).",
            f"constraint hit(X) :- seen(X,?n), not deny(X,?n), ?n = {chosen}.",
            "unreachable skipped() :- ?u = 0.",
        )
        return Trial(lore, Claim(Atom("hit", ("?who",)), True), restricted={"?who": person, "?n": chosen})
    if family == 1:
        gap = rng.randint(1, 2)
        lore = (
            f"choice ?a:time in [{low},{low + 2}].", "choice ?g:int in [0,2].",
            f"unknown ?b:time in [{chosen},{chosen + 2}].", "pred event().",
            "before(?a,?b,?g).", "event() :- before(A,B,_), A < B.",
        )
        return Trial(lore, atom("event"), restricted={"?a": chosen, "?g": gap})
    if family == 2:
        lore = (
            "sort s.", *(f"entity {name}:s." for name in ("a", "b", "c", "d")),
            "choice ?who:s in {a,b}.", "unknown ?u:s in {b,c,d}.",
            "pred link(s,s).", "pred start(s,s).", "pred path(s,s).", "pred deny(s).",
            "start(?who,c).", "link(c,d).", "link(d,c).", "deny(?u).", "closed deny(_).",
            "path(X,Y) :- start(X,Y).", "path(X,Z) :- path(X,Y), link(Y,Z), not deny(X).",
            "unreachable skipped() :- path(c,a), ?u = c.",
        )
        return Trial(lore, atom("path", "?who", "d"), restricted={"?who": "a"})
    lore = (
        f"choice ?n:int in [{low},{low + 2}].", f"unknown ?u:int in [{chosen},{chosen + 2}].",
        "pred sample(int,int).", "pred hit().", "sample(?n,?u).",
        f"hit() :- sample({chosen},U), U >= {chosen}.",
        f"unreachable skipped() :- ?n = {chosen}.",
    )
    return Trial(lore, atom("hit"), restricted={"?n": chosen})


def offset_trial(rng, number):
    family = number % 8
    low = rng.randint(-10, 10)
    delta = rng.randint(1, 6)
    wide = family == 0 and rng.random() < 0.25
    if wide:
        low = rng.choice((MIN_INT, MAX_INT - 1))
        delta = -delta if low > 0 else delta
    shifted = f"?u{delta:+d}"
    common = (
        "sort s.", "entity a:s.", "entity b:s.", "entity z:s.", "entity zz:s.",
        "same zz = z.", "same a = z.", "unknown ?who:s in {zz,a}.",
        "choice ?other:s in {z,b,zz}.", "pred keep(s).", "keep(?who).", "keep(?other).",
        "pred result(s).",
    )

    def trial(lore, proof, *, additions=(), restricted=None):
        return Trial((*common, *lore), atom("result", "zz"), (
            "proof generated: result(zz).", *proof, "qed.",
        ), additions=additions, restricted=restricted, features_15=True)

    if family in (0, 1, 2, 3):
        lore = (f"unknown ?u:int in [{low},{low + 1}].", "pred sample(s,int).", "closed sample(z,_).")
        if family == 0:
            # Equal symbol, distinct offsets. One boundary witness can overflow
            # while applying the bare check to an extension with another offset.
            source_term, absent_term = shifted, f"?u{2 * delta:+d}"
            added_term = "?u+1" if delta < 0 else "?u-1"
        elif family == 1:
            source_term, absent_term = shifted, str(low + delta - 1)
            added_term = f"?u{delta + 2:+d}"
        elif family == 2:
            source_term, absent_term = str(low + delta + 2), shifted
            added_term = f"?u{delta + 3:+d}"
        else:
            source_term, absent_term = str(low + delta), str(low + delta + 1)
            added_term = str(low + delta + 2)
        if absent_term.startswith("?"):
            # To place a symbolic offset in a rule's negation, lift its
            # variable from a separate positive atom.
            lore += ("pred query(int).", f"query({absent_term}).",
                     "result(a) :- keep(_), query(V), not sample(zz,V).")
            proof = ("1: fact keep(?who).", f"2: fact query({absent_term}).", f"3: absent sample(a,{absent_term}).",
                     f"4: derive result(z) with V={absent_term} from 1,2,3.")
        else:
            lore += (f"result(z) :- keep(_), not sample(a,{absent_term}).",)
            proof = ("1: fact keep(?who).", f"2: absent sample(zz,{absent_term}).", "3: derive result(a) from 1,2.")
        if family == 3:
            lore += ("pred extra(int).", f"extra({shifted}).")
        return trial((*lore, f"sample(zz,{source_term})."), proof, additions=(f"sample(z,{added_term}).",))

    if family == 4:
        lore = (f"unknown ?u:int in [{low},{low + 2}].", "pred pair(int,int).", f"pair(?u,{shifted}).",
                f"result(zz) :- pair(X,Y), Y - X = {delta}.")
        proof = (f"1: fact pair(?u,{shifted}).", f"2: derive result(a) with X=?u,Y={shifted} from 1.")
        return trial(lore, proof)

    if family == 5:
        gap = rng.randint(0, 2)
        diff = delta + gap + 1
        before = f"before({shifted},?v-1,{gap})"
        lore = (f"unknown ?u:time in [{low},{low + 2}].", f"choice ?v:time in [{low + diff - 1},{low + diff + 1}].",
                "pred pair(time,time).", "pair(?u,?v).", before + ".",
                f"result(zz) :- pair(X,Y), Y - X >= {diff}.")
        proof = ("1: fact pair(?u,?v).", f"2: derive result(z) with X=?u,Y=?v from 1 using {before}.")
        return trial(lore, proof)

    if family == 6:
        bound = low + delta + 1
        before = f"before({shifted},{bound},0)"
        lore = (f"unknown ?u:time in [{low},{low + 2}].", "pred point(time).", "point(?u).", before + ".",
                f"result(a) :- point(X), X <= {low + 1}.")
        proof = ("1: fact point(?u).", f"2: derive result(zz) with X=?u from 1 using {before}.")
        return trial(lore, proof)

    before = f"before({low},?u+1,?gap+{delta})"
    lore = (f"unknown ?u:time in [{low},{low + 3}].", "choice ?gap:int in [0,1].", "pred point(time).",
            "point(?u+1).", before + ".", f"result(z) :- point(X), X >= {low + 1 + delta}.")
    proof = ("1: fact point(?u+1).", f"2: derive result(zz) with X=?u+1 from 1 using {before}.")
    return trial(lore, proof, restricted={"?other": "zz", "?gap": 1})


def verify_files(directory, lore, proof, choices):
    files = {"view.lore": lore, "proof": proof}
    args = ["verify-proof", "--proof", str(directory / "proof")]
    if choices is not None:
        files["choices"] = choices
        args.extend(["--choices", str(directory / "choices")])
    for name, lines in files.items():
        (directory / name).write_text(source(lines))
    output = []
    code = cli(argv=[*args, str(directory / "view.lore")], output=output.append)
    return code, output


def evaluate_trial(trial, rng, totals, directory):
    view = parse_view([("view.lore", source(trial.lore))])
    restricted = trial.restricted is not None
    choice_lines = assignment_lines(trial.restricted) if restricted else None
    proof_choices = read_assignment(view.choices, source(choice_lines), "choices", aliases=view.aliases) if restricted else {}
    assignments = (proof_choices,) if restricted else assignment_product(view.choices)
    completions = list(product(assignment_product(view.unknowns), assignments))
    lift_view = specialize_view(view, proof_choices) if restricted else view
    proof_lines = trial.proof
    if proof_lines is None:
        for witness, choices in completions:
            values = witness | choices
            if before_holds(view, values):
                target = Claim(instantiate(trial.target.atom, values), trial.target.violation)
                proof = trace_proof(lift_view, values, rng, goal=target)
                if proof is not None:
                    if restricted and rng.random() < 0.75:
                        proof = substitute_proof(proof, {value: name for name, value in proof_choices.items()})
                    proof_lines = proof_text(proof)
                    break
    if proof_lines is None:
        raise RuntimeError(f"no certificate for {claim_text(trial.target)} in {trial.lore}")
    [proof] = parse_proofs(source(proof_lines), "proof")
    proof = map_proof(proof, view.canonical_term)
    verdict, lines = verify_files(directory, trial.lore, proof_lines, choice_lines)
    if verdict:
        raise RuntimeError(f"soundness generator produced an invalid certificate: {lines}")
    totals["certificates"] += 1
    totals["features_15"] += trial.features_15
    totals["restricted"] += restricted
    patterns = [instantiate(step.claim.atom, proof_choices) for step in proof.steps if step.kind == "absent"]
    generated = random_additions(view, patterns, proof_choices, rng) if trial.randomize_extension else ()
    extensions = tuple(dict.fromkeys((trial.additions, trial.additions + generated)))
    augmented_views = []
    for additions in extensions:
        if additions:
            augmented = parse_view([("view.lore", source(trial.lore)), ("added.lore", source(additions))])
            if any(not extension_allowed(view, instantiate(fact, proof_choices), patterns)
                   for fact in augmented.facts - view.facts):
                raise RuntimeError("generated an extension that may match an absent pattern")
            augmented_views.append((additions, augmented))
    eligible = 0
    for witness, choices in completions:
        totals["completions"] += 1
        values = witness | choices
        for additions, tested_view in [((), view), *augmented_views]:
            lines = check_lines(tested_view, values)
            if lines[0] == "status error":
                totals["extension_errors" if additions else "original_errors"] += 1
            if not eligible_check(lines):
                continue
            totals["extension_checks" if additions else "original_checks"] += 1
            totals["restricted_checks"] += restricted and not additions
            eligible += 1
            if missing_goal(values, proof, lines):
                yield Input(
                    trial.lore, assignment_lines(witness), proof_lines, choices=assignment_lines(choices),
                ), additions, lines
    totals["vacuous"] += eligible == 0


def assignment_lines(assignment):
    return tuple(f"{name}={value}." for name, value in assignment.items())


def reduce_failure(case, additions, deadline, *, restricted, directory):
    def reproduce(candidate, extra):
        try:
            view = parse_view([("view.lore", source(candidate.lore))])
            witness = read_witness(view, source(candidate.witness))
            choices = read_assignment(view.choices, source(candidate.choices), "choices", aliases=view.aliases)
            [proof] = parse_proofs(source(candidate.proof), "proof")
            proof = map_proof(proof, view.canonical_term)
            if verify_files(directory, candidate.lore, candidate.proof, candidate.choices if restricted else None)[0]:
                return None
            if extra:
                augmented = parse_view([("view.lore", source(candidate.lore)), ("added.lore", source(extra))])
                proof_choices = choices if restricted else {}
                patterns = [instantiate(step.claim.atom, proof_choices) for step in proof.steps if step.kind == "absent"]
                if any(not extension_allowed(view, instantiate(fact, proof_choices), patterns)
                       for fact in augmented.facts - view.facts):
                    return None
                view = augmented
            lines = check_lines(view, witness | choices)
            if eligible_check(lines) and missing_goal(witness | choices, proof, lines):
                return lines
        except (KernelError, ValueError):
            return None
        return None

    while time.monotonic() < deadline:
        reduced = shrink(case, lambda candidate: reproduce(candidate, additions) is not None, deadline)
        minimized = False
        for index in range(len(additions)):
            remaining = additions[:index] + additions[index + 1:]
            if remaining and reproduce(reduced, remaining) is not None:
                additions = remaining
                minimized = True
                break
        if not minimized and reduced == case:
            break
        case = reduced
    return case, additions, reproduce(case, additions)


def save_failure(directory, kind, case, additions, lines):
    destination = directory / kind
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "view.lore").write_text(source(case.lore))
    (destination / "witness").write_text(source(case.witness))
    (destination / "choices").write_text(source(case.choices))
    (destination / "proof").write_text(source(case.proof))
    (destination / "check.txt").write_text(source(lines))
    if additions:
        (destination / "added.lore").write_text(source(additions))
    print(f"{kind} counterexample saved to {destination}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=6000, help="random views")
    parser.add_argument("--restricted-cases", type=int, default=3000, help="views checked with verify-proof --choices")
    parser.add_argument("--offset-cases", type=int, default=6000, help="views with both aliases and offsets")
    parser.add_argument("--time-limit", type=float, default=120, help="seconds")
    parser.add_argument("--include-overflow-probes", action="store_true")
    parser.add_argument("--save-to", type=Path, default=HERE / "soundness-counterexamples")
    args = parser.parse_args()
    if min(args.cases, args.restricted_cases, args.offset_cases) < 0 or args.time_limit <= 0:
        parser.error("cases must be nonnegative and time limit must be positive")
    deadline = time.monotonic() + args.time_limit
    rng = Random(args.seed)
    totals = dict(certificates=0, features_15=0, restricted=0, restricted_checks=0, completions=0, original_checks=0,
                  extension_checks=0, original_errors=0, extension_errors=0, vacuous=0, failures=0)
    trials = chain((offset_trial(rng, index) for index in range(args.offset_cases)),
                   (restricted_trial(rng, index) for index in range(args.restricted_cases)),
                   (random_trial(rng, index) for index in range(args.cases)))
    if args.include_overflow_probes:
        trials = chain(overflow_trials(), trials)
    seen = set()
    with TemporaryDirectory() as directory:
        directory = Path(directory)
        for trial in trials:
            if time.monotonic() >= deadline:
                break
            for case, additions, _ in evaluate_trial(trial, rng, totals, directory):
                totals["failures"] += 1
                restricted = trial.restricted is not None
                kind = ("restricted-" if restricted else "") + ("extension" if additions else "original") + "-missing-goal"
                if kind not in seen:
                    seen.add(kind)
                    reduced = reduce_failure(case, additions, min(deadline, time.monotonic() + 10),
                                             restricted=restricted, directory=directory)
                    save_failure(args.save_to, kind, *reduced)
    print(
        f"{totals['certificates']} certificates ({totals['features_15']} with aliases and offsets, "
        f"{totals['restricted']} verified with --choices, "
        f"{totals['restricted_checks']} eligible restricted witness checks), "
        f"{totals['completions']} witness/choice pairs enumerated, "
        f"{totals['original_checks']} original and {totals['extension_checks']} extended checks met §4.5, "
        f"{totals['original_errors']} original and {totals['extension_errors']} extended check errors excluded, "
        f"{totals['vacuous']} certificates with no eligible check, {totals['failures']} counterexamples"
    )
    requested = args.cases + args.restricted_cases + args.offset_cases + 2 * args.include_overflow_probes
    return int(bool(totals["failures"]) or totals["certificates"] != requested)


if __name__ == "__main__":
    raise SystemExit(main())
