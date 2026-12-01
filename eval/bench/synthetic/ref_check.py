#!/usr/bin/env python3
"""Reference checker for the synthetic benchmark world (README.md beside this file): naive, obviously correct.

    ref_check.py DATA_DIR [DELTA_DIR ...]

Prints matches as `CODE<TAB>vars...`, sorted. Variable order = order of first appearance in the rule body."""
import os, sys
from collections import defaultdict


def conv(x):
    try:
        return int(x)
    except ValueError:
        return x


def load(dirs):
    facts = defaultdict(set)
    for d in dirs:
        for fn in os.listdir(d):
            if fn.endswith(".tsv") and fn != "expected_violations.tsv":
                with open(os.path.join(d, fn)) as f:
                    for line in f:
                        facts[fn[:-4]].add(tuple(conv(c) for c in line.rstrip("\n").split("\t")))
    return facts


def check(facts):
    g = lambda p: facts.get(p, set())
    # ancestor: naive fixpoint
    desc = defaultdict(set)
    for a, d in g("parent"):
        desc[a].add(d)
    changed = True
    while changed:
        changed = False
        for a, x in g("parent"):
            for d in list(desc[x]):
                if d not in desc[a]:
                    desc[a].add(d); changed = True
    ancestor = {(a, d) for a, ds in desc.items() for d in ds}
    # learns: naive fixpoint
    evyear = {e: y for e, _, _, y in g("event")}
    learns = set()
    for s, e in g("origin"):
        for p, e2 in g("attended"):
            if e2 == e:
                learns.add((p, s, evyear[e]))
    changed = True
    while changed:
        changed = False
        for a, b, s, y in g("told"):
            for (p, s2, y0) in list(learns):
                if p == a and s2 == s and y0 <= y and (b, s, y) not in learns:
                    learns.add((b, s, y)); changed = True
    knew = {(p, s, y) for p, s, y in g("claims_knows") for (p2, s2, y0) in learns if p2 == p and s2 == s and y0 <= y}
    affil = {(p, y) for p, _, y, _ in g("reign") for p2, _, a, b in g("member") if p2 == p and a <= y <= b}
    born, died = dict(g("born")), dict(g("died"))
    M = set()
    for p, b in born.items():
        if p in died and died[p] < b:
            M.add(("V1", p, b, died[p]))
    for a, c in g("parent"):
        if born[c] < born[a] + 12:
            M.add(("V2", a, c, born[a], born[c]))
    for p, e in g("attended"):
        y = evyear[e]
        if y < born[p]:
            M.add(("V3a", p, e, y, born[p]))
        if p in died and y > died[p]:
            M.add(("V3b", p, e, y, died[p]))
    for p1, pl, f1, t1 in g("reign"):
        for p2, pl2, f2, t2 in g("reign"):
            if pl == pl2 and p1 < p2 and f1 < t2 and f2 < t1:   # p1 < p2: report each unordered pair once
                M.add(("V4", p1, pl, f1, t1, p2, f2, t2))
    for p, _, f, t in g("reign"):
        if f < born[p] + 16:
            M.add(("V5a", p, f, born[p]))
        if p in died and t > died[p]:
            M.add(("V5b", p, t, died[p]))
    for x, d in ancestor:
        if x == d:
            M.add(("V6", x))
    for p, s, y in g("claims_knows"):
        if (p, s, y) not in knew:
            M.add(("V7", p, s, y))
    for p, _, y, _ in g("reign"):
        if (p, y) not in affil:
            M.add(("V8", p, y))
    return M, ancestor


if __name__ == "__main__":
    M, anc = check(load(sys.argv[1:]))
    for l in sorted("\t".join(map(str, m)) for m in M):
        print(l)
    print("ancestor size %d" % len(anc), file=sys.stderr)
