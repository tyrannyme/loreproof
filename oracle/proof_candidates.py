"""Lift selected reference model derivations into witness-independent certificates."""

import random
from dataclasses import replace

from ref_lpk import (
    Atom, Claim, Guard, Proof, Step, absent_valid, canonical, certain_guard,
    evaluate, instantiate, instantiate_guard, is_unknown, is_var, symbol_name,
)


class CannotCertify(Exception):
    pass


def trace_proof(view, witness, rng: random.Random, *, trace=None, goal=None, preferred=None):
    if trace is None:
        trace = {}
        evaluate(view, witness, trace=trace)
    if goal is None:
        goals = sorted(trace, key=lambda claim: (claim.violation, canonical(claim.atom)))
        rng.shuffle(goals)
        # Prefer derived facts and violations over one-step base proofs.
        goals.sort(key=lambda claim: (claim.atom.name != preferred, isinstance(trace[claim], Atom)))
    else:
        goals = [goal] if goal in trace else []

    using = tuple(sorted(
        (fact for fact in view.facts if fact.name == "before" and isinstance(fact.args[2], int)),
        key=canonical,
    ))
    for target in goals:
        steps = []
        finished = {}

        def append(step):
            steps.append(step)
            return step.claim.atom, len(steps)

        def lift(claim):
            if claim in finished:
                return finished[claim]
            derivation = trace[claim]
            if isinstance(derivation, Atom):
                result = append(Step("fact", Claim(derivation)))
            else:
                rule, _, concrete_premises = derivation
                binding = {}
                premises = []
                ground = iter(concrete_premises)
                for literal in rule.body:
                    if isinstance(literal, Guard) or literal.negative:
                        continue
                    source, number = lift(Claim(next(ground)))
                    for original, symbolic in zip(literal.atom.args, source.args):
                        if original == "_":
                            continue
                        if is_var(original):
                            if binding.setdefault(original, symbolic) != symbolic:
                                raise CannotCertify
                        elif original != symbolic:
                            raise CannotCertify
                    premises.append(number)

                support = ()
                for literal in rule.body:
                    if isinstance(literal, Guard):
                        guard = instantiate_guard(literal, binding)
                        if not certain_guard(view, guard, (), rule.location):
                            if not certain_guard(view, guard, using, rule.location):
                                raise CannotCertify
                            support = using
                    elif literal.negative:
                        pattern = instantiate(literal.atom, binding)
                        if absent_valid(view, pattern):
                            raise CannotCertify
                        _, number = append(Step("absent", Claim(pattern)))
                        premises.append(number)

                conclusion = Claim(instantiate(rule.head, binding), claim.violation)
                result = append(Step("derive", conclusion, tuple(sorted(binding.items())), tuple(premises), support))
            finished[claim] = result
            return result

        try:
            atom, _ = lift(target)
        except CannotCertify:
            continue
        return Proof("generated", Claim(atom, target.violation), tuple(steps))
    return None


def claim_text(claim):
    return ("violation " if claim.violation else "") + canonical(claim.atom)


def proof_text(proof):
    lines = [f"proof {proof.name}: {claim_text(proof.goal)}."]
    for number, step in enumerate(proof.steps, 1):
        line = f"{number}: {step.kind} {claim_text(step.claim)}"
        if step.kind == "derive":
            if step.bindings:
                line += " with " + ", ".join(f"{var}={term}" for var, term in step.bindings)
            if step.premises:
                line += " from " + ", ".join(map(str, step.premises))
            if step.using:
                line += " using " + ", ".join(map(canonical, step.using))
        lines.append(line + ".")
    return tuple([*lines, "qed."])


def mutations(proof, view, lore, rng):
    """Yield edits independently, leaving the original certificate untouched."""
    variants = []

    def change(index, step):
        steps = list(proof.steps)
        steps[index] = step
        return lore, replace(proof, steps=tuple(steps))

    for index, step in enumerate(proof.steps):
        if step.premises:
            variants.append(change(index, replace(step, premises=step.premises[:-1])))
        if step.bindings:
            var, term = rng.choice(step.bindings)
            new_term = term + 1 if isinstance(term, int) and term < 2**63 - 1 else "fuzz_wrong_binding"
            variants.append(change(index, replace(step, bindings=tuple(
                (key, new_term if key == var else value) for key, value in step.bindings
            ))))
        if step.using:
            variants.append(change(index, replace(step, using=step.using[:-1])))
        args = step.claim.atom.args
        for column, term in enumerate(args):
            if is_unknown(term):
                symbol = symbol_name(term)
                alternatives = [
                    name for name, domain in view.domains.items()
                    if name != symbol and domain.kind == view.domains[symbol].kind
                ]
                if alternatives:
                    other = rng.choice(alternatives)
                    atom = Atom(step.claim.atom.name, args[:column] + (other,) + args[column + 1:])
                    variants.append(change(index, replace(step, claim=Claim(atom, step.claim.violation))))
        if step.kind == "absent":
            variants.append((tuple(line for line in lore if not line.startswith(
                f"closed {step.claim.atom.name}("
            )), proof))

    if not variants:
        wrong_goal = Claim(Atom("fuzz_wrong_goal", ()))
        variants.append((lore, replace(proof, goal=wrong_goal)))
    rng.shuffle(variants)
    return variants[:3]
