#!/usr/bin/env python3
"""Gate-format benchmark worlds for loreproof (see RESULTS.md, method). Standard library only.

    gen_world.py OUT_DIR [--persons P] [--seed S] [--unknowns U] [--befores B] [--learn L]
                 [--ent-unknowns E] [--sealed-cands K] [--closures Z] [--claim-sets N] [--claim-facts C]
                 [--conts N] [--expects X] [--proofs Y] [--seq K]
                 [--choices N --choice-mode one|wide [--unreachable-half 1]] [--dispute N]
                 [--strands K [--merged 1]]
    gen_world.py OUT_DIR --chain N          the ancestry-chain worst case
    gen_world.py OUT_DIR --rulers N         the many-rulers-of-one-place worst case

The base world is the synthetic benchmark world (synthetic/gen.py, about 15 base facts per person) with the ten
constraints of kernel/bench/tsv_to_lore.py, extended so that the gate's own machinery is exercised: numeric unknowns
with `before` facts (some of which the witness search must repair), entity-valued unknowns (one sealed), closures,
claim sets, extra continuities (one with an exclusion), expectations and stored proofs; optionally choices (N
combinations, touching one predicate or the one most rules depend on, with or without an `unreachable` statement
that rules out half), a dispute of N claim sets each clashing with the next, and K strands with a merged continuity.

Writes OUT_DIR/genesis.lore, OUT_DIR/seq/ok_K.lore (K small valid contributions of 16 statements, all class A,
independent of each other), OUT_DIR/bad.lore (class A, with one contradiction and two missing), OUT_DIR/wide.lore (a
constraint with a five-way cross product), OUT_DIR/view.lore and OUT_DIR/witness.txt (the trunk view and a valid
witness for `lpk check`, without the gate's prelude, claim sets and expectation constraints), OUT_DIR/view-bad.lore
(the same view with the invalid contribution's statements), and OUT_DIR/meta.json (query targets and counts).
"""
import argparse
import bisect
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(HERE, "synthetic"))
sys.path.insert(0, os.path.join(ROOT, "kernel", "bench"))
import gen  # noqa: E402
from tsv_to_lore import PREDS, RULES  # noqa: E402

EXTRA_DECLS = "pred holds_belief(person, claimset, time).\n"


def header(title, author="owner", base=0, summary="Benchmark world."):
    return f"@contribution\ntitle: {title}\nauthor: {author}\nbase: {base}\nsummary: {summary}\n\n"


def vocab():
    sorts = sorted({ty for cols in PREDS.values() for ty in cols if ty not in ("int", "time")})
    out = "".join(f"sort {s}.\n" for s in sorts)
    out += "".join(f"pred {p}({', '.join(c)}).\n" for p, c in PREDS.items())
    return out + EXTRA_DECLS + RULES


def entities_of(facts):
    ents = {}
    for pred, rows in facts.items():
        for row in rows:
            for v, ty in zip(row, PREDS[pred]):
                if ty not in ("int", "time") and isinstance(v, str) and not v.startswith("?"):
                    ents.setdefault(v, ty)
    return ents


def fact(pred, *args):
    return f"{pred}({', '.join(map(str, args))})."


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)


def synthetic(a):
    F, ctx = gen.build(a.persons, a.seed)
    rng = random.Random(a.seed * 7 + 3)
    births, name, died = ctx["births"], ctx["name"], ctx["died"]
    birth_of = {name[i]: births[i] for i in range(len(name))}
    died_of = {name[i]: died[i] for i in range(len(name))}
    ev_year, ev_att = ctx["ev_year"], ctx["ev_att"]
    facts = F.d
    trunk = []          # extra trunk statements beyond the base data
    witness = {}

    # Numeric unknowns: births of new persons u0..; each has a recorded parent from the base world.
    # `learn` of them have a wide domain [0, 300] so the starting witness (the lower bound) violates
    # parent_too_young and the search must learn the guard; the others have a domain that already fits.
    order = sorted(range(len(name)), key=lambda i: births[i])
    pool = [i for i in order if births[i] <= 220]
    parents = sorted(rng.sample(pool, min(a.unknowns, len(pool))), key=lambda i: births[i]) if a.unknowns else []
    if a.unknowns > len(pool):      # more unknowns than eligible parents: parents are reused
        parents = sorted(parents + [rng.choice(pool) for _ in range(a.unknowns - len(pool))], key=lambda i: births[i])
    unk = []
    for k, pi in enumerate(parents):
        u, x = f"?bx{k}", f"ux{k}"
        yp = births[pi]
        learn = k < a.learn
        lo, hi = (0, 300) if learn else (yp + 12, yp + 45)
        trunk += [f"entity {x} : person.", fact("person", x), f"unknown {u} : time in [{lo}, {hi}].", fact("born", x, u), fact("parent", name[pi], x)]
        witness[u] = yp + 12
        if not learn:
            unk.append((u, yp + 12))
    # before facts among the narrow-domain unknowns, only between pairs ordered by lower bound, so all lower bounds
    # satisfy them (gap 0); if more are asked for than pairs exist, bounds against constants are added.
    nb = 0
    if len(unk) >= 2:
        pairs = set()
        tries = 0
        while len(pairs) < a.befores and tries < a.befores * 20:
            tries += 1
            i, j = sorted(rng.sample(range(len(unk)), 2))
            pairs.add((i, j))
        for i, j in sorted(pairs):
            trunk.append(fact("before", unk[i][0], unk[j][0], 0))
            nb += 1
    for k in range(a.befores - nb):
        if not unk:
            break
        u, lo = unk[k % len(unk)]
        trunk.append(fact("before", u, 400 + k, 1))

    # Entity-valued unknowns: who attended an event; candidates alive and born by its year. The first is sealed.
    sealed = None
    alive_cands = lambda y: [name[i] for i in range(len(name)) if births[i] <= y and died[i] is None]
    for k in range(a.ent_unknowns):
        n = a.sealed_cands if k == 0 else 3
        for _ in range(100):
            e = rng.randrange(len(ev_year))
            c = alive_cands(ev_year[e])
            if len(c) >= n:
                break
        cands = sorted(rng.sample(c, n))
        u = f"?who{k}"
        trunk += [f"unknown {u} : person in {{{', '.join(cands)}}}{' sealed' if k == 0 else ''}.", fact("attended", u, f"e{e}")]
        witness[u] = cands[0]
        if k == 0:
            sealed = (u, f"e{e}", cands)

    # Closures: the memberships of some base persons are completely listed.
    closed = set(rng.sample(range(len(name)), min(a.closures, len(name))))
    for i in sorted(closed):
        trunk.append(f"closed member({name[i]}, _, _, _).")
    # Living persons born early enough to reign from year 200, whose memberships are not closed.
    rulers_pool = [i for i in range(len(name)) if died[i] is None and births[i] <= 150 and i not in closed]

    # Claim sets: set 0 is accurate (entailed facts only), set 1 mistaken (one refuted fact), the rest unsettled.
    # Content is half entailed (copies of base `born` facts, found in the model) and half hypothetical (`told` facts
    # not in canon, which the gate checks on a throwaway copy of the view).
    claims = []
    ncs = max(1, a.claim_sets) if a.claim_facts else 0
    per = [a.claim_facts // ncs + (1 if i < a.claim_facts % ncs else 0) for i in range(ncs)]
    holders = rng.sample(range(len(name)), ncs) if ncs else []
    for s in range(ncs):
        body = []
        for j in range(per[s]):
            if s == 0 or j % 2 == 0:
                p = name[rng.randrange(len(name))]
                body.append(fact("born", p, birth_of[p]))
            else:
                p1, p2 = rng.sample(name, 2)
                body.append(fact("told", p1, p2, f"s{rng.randrange(ctx['NS'])}", 300 + j))
        standing = "accurate" if s == 0 else "unsettled"
        if s == 1:
            standing = "mistaken"
            dead = [p for p in name if died_of[p] is not None]
            p = rng.choice(dead)
            body[-1:] = [fact("attended", p, next(f"e{e}" for e in range(len(ev_year)) if ev_year[e] > died_of[p]))] if body else []
            if not body:
                body = [fact("attended", p, next(f"e{e}" for e in range(len(ev_year)) if ev_year[e] > died_of[p]))]
        claims.append((f"cs{s}", standing, body))
        trunk.append(fact("holds_belief", name[holders[s]], f"cs{s}", 300))

    # A dispute: claim sets that each give a different ruler of a new place plq, for overlapping spans, so that each
    # set clashes with the next (two_rulers) and the sets form one dispute.
    if a.dispute:
        trunk += ["entity plq : place.", fact("place", "plq")]
        for i, pi in enumerate(rng.sample(rulers_pool, a.dispute)):
            f_, t_ = 200 + 10 * i, 215 + 10 * i
            claims.append((f"cd{i}", "unsettled", [fact("reign", name[pi], "plq", f_, t_), fact("member", name[pi], ctx["facs"][0], f_, t_)]))

    # Choices: `choices` combinations (1, 10, 100, 1000...), as choices of 10 values each (one of one value for 1).
    # Mode `one`: each choice is the year of a fact of a new predicate `visit`, which one new constraint reads.
    # Mode `wide`: each choice is the year of a new event that a living person attended; `event` is read by `learns`
    # (and so `knew`) and by three constraints. `unreachable_half` rules out the upper half of the first choice.
    xvocab = ""
    if a.choices:
        nc, size = (1, 1) if a.choices == 1 else (len(str(a.choices)) - 1, 10)
        assert size ** nc == a.choices, "choices must be 1 or a power of 10"
        xs = rng.sample(rulers_pool, nc)
        if a.choice_mode == "one":
            xvocab = "pred visit(person, time).\nconstraint visit_before_birth(P, Y, B) :- visit(P, Y), born(P, B), Y < B.\n"
        for j in range(nc):
            c = f"?c{j}"
            trunk.append(f"choice {c} : time in [300, {300 + size - 1}].")
            if a.choice_mode == "one":
                trunk.append(fact("visit", name[xs[j]], c))
            else:
                trunk += [f"entity ech{j} : event.", fact("event", f"ech{j}", "feast", "pl0", c), fact("attended", name[xs[j]], f"ech{j}")]
        if a.unreachable_half and size > 1:
            pat = fact("visit", name[xs[0]], "Y")[:-1] if a.choice_mode == "one" else "event(ech0, feast, pl0, Y)"
            trunk.append(f"unreachable late_first(Y) :- {pat}, Y > 304.")

    # Expectations: base facts, derived ancestor facts, and absences. Stored proofs: ancestor via one parent link.
    par = facts["parent"]
    expects = []
    for k in range(a.expects):
        r = k % 5
        if r in (0, 1):
            p = name[rng.randrange(len(name))]
            expects.append(fact("born", p, birth_of[p]))
        elif r in (2, 3):
            x, y = par[rng.randrange(len(par))]
            expects.append(fact("ancestor", x, y))
        else:
            expects.append(f"not attended({name[rng.randrange(len(name))]}, e{rng.randrange(len(ev_year))}).")
            # an absent attendance; it might coincidentally hold, so check
            p, e = expects[-1][len("not attended("):-2].split(", ")
            if p in ev_att_names(ctx, int(e[1:])):
                expects[-1] = fact("born", p, birth_of[p])
    proofs = []
    for k in range(a.proofs):
        x, y = par[k % len(par)]
        proofs.append(f"proof pf{k}: ancestor({x}, {y}).\n  1: fact parent({x}, {y}).\n  2: derive ancestor({x}, {y}) with A = {x}, D = {y} from 1.\nqed.")

    # Assemble the genesis.
    ents = entities_of(facts)
    g = header("Synthetic benchmark world")
    g += "@in trunk\n" + vocab() + xvocab
    g += "".join(f"entity {e} : {s}.\n" for e, s in sorted(ents.items()))
    base_lines = [fact(p, *r) for p, rows in facts.items() for r in rows]
    g += "\n".join(base_lines) + "\n" + "\n".join(trunk) + "\n"
    # Branches: each inherits the trunk and adds an event; the first excludes one claims_knows fact.
    for b in range(1, a.conts):
        cn = f"b{b}"
        y = 200
        p = next(n for n in alive_cands(y))
        g += f"\n@continuity {cn} from trunk\n\n@in {cn}\nentity eb{b} : event.\n{fact('event', f'eb{b}', 'feast', 'pl0', y)}\n{fact('attended', p, f'eb{b}')}\n"
        if b == 1 and facts.get("claims_knows"):
            g += "@exclude\n" + fact("claims_knows", *facts["claims_knows"][0]) + "\n"
    # Strands: continuities that each give a different ruler of a new place plm over the same span, so no two can
    # share a view; with `merged`, a merged continuity `after` over all of them carries the first strand's two facts.
    if a.strands:
        sr = rng.sample(rulers_pool, a.strands)
        sfacts = [[fact("reign", name[i], "plm", 200, 220), fact("member", name[i], ctx["facs"][0], 200, 220)] for i in sr]
        g += "\n@in trunk\nentity plm : place.\nplace(plm).\n"
        for j in range(a.strands):
            g += f"\n@continuity m{j} from trunk\n\n@in m{j}\n" + "\n".join(sfacts[j]) + "\n"
        if a.merged:
            g += f"\n@continuity after from trunk merges {', '.join(f'm{j}' for j in range(a.strands))}\n\n@in after\n@carry m0\n" + "\n".join(sfacts[0]) + "\n"
    for cs, standing, body in claims:
        g += f"\n@claims {cs} in trunk standing {standing}\n" + "\n".join(body) + "\n"
    if expects:
        g += "\n@expect trunk\n" + "\n".join(expects) + "\n"
    if proofs:
        g += "\n@proof trunk\n" + "\n".join(proofs) + "\n"
    write(os.path.join(a.out, "genesis.lore"), g)

    # The view for lpk: vocabulary, prelude declarations, claim-set entities, base data, trunk extras.
    v = "sort claimset.\npred claimset(claimset).\n" + vocab() + xvocab
    v += "".join(f"entity {cs} : claimset.\nclaimset({cs}).\n" for cs, _, _ in claims)
    v += "".join(f"entity {e} : {s}.\n" for e, s in sorted(ents.items()))
    v += "\n".join(base_lines) + "\n" + "\n".join(trunk) + "\n"
    write(os.path.join(a.out, "view.lore"), v)
    write(os.path.join(a.out, "witness.txt"), "".join(f"{u} = {w}.\n" for u, w in witness.items()))

    # Small contributions.
    sealed_e = sealed[1] if sealed else None
    for k in range(a.seq):
        write(os.path.join(a.out, "seq", f"ok_{k}.lore"), small(ctx, k, a.seed, sealed_e, bad=False))
    bad = small(ctx, 0, a.seed, sealed_e, bad=True)
    write(os.path.join(a.out, "bad.lore"), bad)
    # The same view with the invalid contribution's statements added, for `lpx check` on a view with violations.
    write(os.path.join(a.out, "view-bad.lore"), v + bad.split("@in trunk\n", 1)[1])
    write(os.path.join(a.out, "wide.lore"), header("A wide constraint", "agent:bench", 1, "A five-way cross product.")
          + "@in trunk\nconstraint wide_c(A, B, C, D, E) :- person(A), person(B), person(C), person(D), person(E), A < B, B < C, C < D, D < E.\n")

    # Query targets.
    ck = facts["claims_knows"][0] if facts.get("claims_knows") else None
    ch = {}
    for x, y in par:
        ch.setdefault(x, []).append(y)
    grand = next(((x, z) for x, y in par if y in ch for z in ch[y]), None)
    busiest = max(name, key=lambda p: sum(1 for x, y in par if x == p))
    meta = {
        "persons": a.persons, "base_facts": len(base_lines), "trunk_extra": len(trunk), "genesis_bytes": len(g),
        "unknowns_numeric": len(parents), "befores": a.befores, "learn": min(a.learn, len(parents)),
        "ent_unknowns": a.ent_unknowns, "sealed_cands": a.sealed_cands, "closures": a.closures,
        "claim_sets": ncs, "claim_facts": a.claim_facts, "conts": a.conts, "expects": len(expects), "proofs": len(proofs),
        "query": f"ancestor({busiest}, D)",
        "explain": f"knew({ck[0]}, {ck[1]}, {ck[2]})" if ck else None,
        "brief": busiest,
        "prove": f"ancestor({grand[0]}, {grand[1]})" if grand else None,
        "choices": a.choices, "choice_mode": a.choice_mode, "unreachable_half": a.unreachable_half,
        "query_choice": ("visit(P, Y)" if a.choice_mode == "one" else "attended(P, E), event(E, K, pl0, Y), Y > 299") if a.choices else None,
        "dispute": a.dispute, "strands": a.strands, "merged": a.merged,
        "strands_query": "reign(P, plm, F, T)" if a.merged else None,
    }
    write(os.path.join(a.out, "meta.json"), json.dumps(meta, indent=1) + "\n")
    print(json.dumps(meta))


def ev_att_names(ctx, e):
    return {ctx["name"][i] for i in ctx["ev_att"][e]}


def small(ctx, k, seed, sealed_e, bad):
    """16 statements, all class A: three new persons and their lineage, three attendances (one at the event where a
    secret originates) and a claim of knowledge that the attendance justifies. `bad` moves the claim a year early (a
    `missing`) and adds an overlapping reign with no membership (a `contradiction` and a second `missing`); it stays
    class A, so it is rejected for its violations alone.

    No `member` or `told` fact: both are free exemptions in this rule set (only `not affiliated` and `not knew` reach
    them), which the gate classes B, so a contribution with one would be parked for review instead of applied."""
    rng = random.Random(seed * 1000003 + k)
    births, name, ev_year = ctx["births"], ctx["name"], ctx["ev_year"]
    while True:
        s = rng.randrange(ctx["NS"])
        e0 = ctx["origin"][s]
        Y = ev_year[e0]
        hi = bisect.bisect_right(births, min(200, Y - 25))
        if hi == 0 or f"e{e0}" == sealed_e:
            continue
        pi = rng.randrange(hi)
        bq = births[pi] + 25
        cands = [e for e in range(len(ev_year)) if bq <= ev_year[e] and e != e0 and f"e{e}" != sealed_e]
        if len(cands) >= 2:
            break
    e1, e2 = rng.sample(cands, 2)
    qa, qb, qc = f"q{k}a", f"q{k}b", f"q{k}c"
    lines = [f"entity {q} : person." for q in (qa, qb, qc)]
    lines += [fact("person", qa), fact("born", qa, bq), fact("parent", name[pi], qa),
              fact("person", qb), fact("born", qb, bq + 25), fact("parent", qa, qb),
              fact("person", qc), fact("born", qc, bq + 30), fact("parent", qa, qc),
              fact("attended", qa, f"e{e0}"), fact("attended", qa, f"e{e1}"), fact("attended", qa, f"e{e2}"),
              fact("claims_knows", qa, f"s{s}", Y - 1 if bad else Y + 1)]
    if bad:
        big = [r for r in ctx["reigns"] if r[3] - r[2] >= 4]
        p1, pl, F1, T1 = rng.choice(big)
        lines += [f"entity q{k}r : person.", fact("person", f"q{k}r"), fact("born", f"q{k}r", F1 + 1 - 20),
                  fact("reign", f"q{k}r", pl, F1 + 1, T1 - 1)]
    title = f"Small contribution {k}" + (" (invalid)" if bad else "")
    return header(title, "agent:bench", 1, "Three new persons, their attendances and a claim of knowledge.") + "@in trunk\n" + "\n".join(lines) + "\n"


def chain(a):
    n = a.chain
    lines = [f"entity c{i} : person." for i in range(n)] + [fact("person", f"c{i}") for i in range(n)]
    lines += [fact("parent", f"c{i}", f"c{i + 1}") for i in range(n - 1)]
    g = header("Ancestry chain") + "@in trunk\n" + vocab() + "\n".join(lines) + "\n"
    write(os.path.join(a.out, "genesis.lore"), g)
    write(os.path.join(a.out, "view.lore"), "sort claimset.\npred claimset(claimset).\n" + vocab() + "\n".join(lines) + "\n")
    write(os.path.join(a.out, "witness.txt"), "")
    small = header("One more generation", "agent:bench", 1, "A child of the last.") + f"@in trunk\nentity q0 : person.\nperson(q0).\nparent(c{n - 1}, q0).\n"
    write(os.path.join(a.out, "seq", "ok_0.lore"), small)
    meta = {"chain": n, "statements": len(lines), "query": f"ancestor(c{n // 2}, D)", "explain": f"ancestor(c0, c{n - 1})",
            "brief": f"c{n // 2}", "prove": f"ancestor(c0, c{min(n - 1, 50)})", "prove_long": f"ancestor(c0, c{n - 1})"}
    write(os.path.join(a.out, "meta.json"), json.dumps(meta, indent=1) + "\n")
    print(json.dumps(meta))


def rulers(a):
    n = a.rulers
    lines = ["entity pl0 : place.", "entity f0 : faction.", fact("place", "pl0"), fact("faction", "f0")]
    lines += [f"entity r{i} : person." for i in range(n)] + [fact("person", f"r{i}") for i in range(n)]
    lines += [fact("reign", f"r{i}", "pl0", 10 * i, 10 * i + 5) for i in range(n)]
    lines += [fact("member", f"r{i}", "f0", 10 * i, 10 * i + 5) for i in range(n)]
    g = header("Many rulers") + "@in trunk\n" + vocab() + "\n".join(lines) + "\n"
    write(os.path.join(a.out, "genesis.lore"), g)
    write(os.path.join(a.out, "view.lore"), "sort claimset.\npred claimset(claimset).\n" + vocab() + "\n".join(lines) + "\n")
    write(os.path.join(a.out, "witness.txt"), "")
    t = 10 * n + 10
    small = header("One more ruler", "owner", 1, "The next ruler.") + f"@in trunk\nentity q0 : person.\nperson(q0).\nreign(q0, pl0, {t}, {t + 5}).\nmember(q0, f0, {t}, {t + 5}).\n"
    write(os.path.join(a.out, "seq", "ok_0.lore"), small)
    # The new ruler needs a membership, and `member` is a free exemption here (class B), so the contribution is the
    # owner's: the owner's own submission is its own approval and is applied at once.
    meta = {"rulers": n, "statements": len(lines), "query": "reign(P, pl0, 100, T)", "explain": "affiliated(r0, 0)",
            "brief": "r0", "prove": "affiliated(r0, 0)", "submit_as": "owner"}
    write(os.path.join(a.out, "meta.json"), json.dumps(meta, indent=1) + "\n")
    print(json.dumps(meta))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--persons", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--unknowns", type=int, default=10)
    ap.add_argument("--befores", type=int, default=10)
    ap.add_argument("--learn", type=int, default=3)
    ap.add_argument("--ent-unknowns", type=int, default=3)
    ap.add_argument("--sealed-cands", type=int, default=4)
    ap.add_argument("--closures", type=int, default=10)
    ap.add_argument("--claim-sets", type=int, default=5)
    ap.add_argument("--claim-facts", type=int, default=10)
    ap.add_argument("--conts", type=int, default=2)
    ap.add_argument("--expects", type=int, default=10)
    ap.add_argument("--proofs", type=int, default=10)
    ap.add_argument("--seq", type=int, default=3)
    ap.add_argument("--choices", type=int, default=0)
    ap.add_argument("--choice-mode", choices=("one", "wide"), default="one")
    ap.add_argument("--unreachable-half", type=int, default=0)
    ap.add_argument("--dispute", type=int, default=0)
    ap.add_argument("--strands", type=int, default=0)
    ap.add_argument("--merged", type=int, default=0)
    ap.add_argument("--chain", type=int)
    ap.add_argument("--rulers", type=int)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    if a.chain:
        chain(a)
    elif a.rulers:
        rulers(a)
    else:
        synthetic(a)


if __name__ == "__main__":
    main()
