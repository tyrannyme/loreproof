#!/usr/bin/env python3
"""Synthetic benchmark world generator. See README.md beside this file. Standard library only."""
import argparse, os, random, sys
from bisect import bisect_left, bisect_right

SCALES = {"s": 100, "m": 1000, "l": 10000, "xl": 100000}
KINDS = ["feast", "battle", "coronation", "wedding", "council", "funeral", "voyage"]
BORN_MAX = 250      # births are in [0, BORN_MAX)
LIFE = (20, 80)
EV_MIN, EV_MAX = 20, 330


class Facts:
    def __init__(self):
        self.d = {}

    def add(self, pred, *args):
        self.d.setdefault(pred, []).append(args)

    def write(self, outdir):
        os.makedirs(outdir, exist_ok=True)
        for pred, rows in self.d.items():
            with open(os.path.join(outdir, pred + ".tsv"), "w") as f:
                f.write("".join("\t".join(map(str, r)) + "\n" for r in rows))


def write_expected(outdir, rows):
    os.makedirs(outdir, exist_ok=True)
    lines = sorted("\t".join(map(str, r)) for r in rows)
    with open(os.path.join(outdir, "expected_violations.tsv"), "w") as f:
        f.write("".join(l + "\n" for l in lines))


def build(P, seed):
    rng = random.Random(seed)
    births = sorted(rng.randrange(0, BORN_MAX) for _ in range(P))
    perm = list(range(P))
    rng.shuffle(perm)
    name = ["p%d" % perm[i] for i in range(P)]      # ids unrelated to birth order
    died = [(births[i] + rng.randint(*LIFE)) if rng.random() < 0.7 else None for i in range(P)]
    F = Facts()
    for i in range(P):
        F.add("person", name[i])
        F.add("born", name[i], births[i])
        if died[i] is not None:
            F.add("died", name[i], died[i])

    # parents: 18..45 years older; empty window => founder
    for i in range(P):
        b = births[i]
        lo, hi = bisect_left(births, b - 45), bisect_right(births, b - 18)
        if lo >= hi:
            continue
        n = 2 if (rng.random() < 0.2 and hi - lo >= 2) else 1
        for j in rng.sample(range(lo, hi), n):
            F.add("parent", name[j], name[i])

    NPL, NF, NS = max(1, P // 20), max(1, P // 50), max(1, P // 10)
    places = ["pl%d" % i for i in range(NPL)]
    facs = ["f%d" % i for i in range(NF)]
    for x in places:
        F.add("place", x)
    for x in facs:
        F.add("faction", x)

    def alive(y, tries=8):
        lo, hi = bisect_left(births, y - 80), bisect_right(births, y)
        if lo >= hi:
            return None
        for _ in range(tries):
            i = rng.randrange(lo, hi)
            if died[i] is None or died[i] >= y:
                return i
        return None

    # memberships
    for i in range(P):
        if rng.random() < 0.8:
            fr = births[i] + rng.randint(16, 40)
            F.add("member", name[i], rng.choice(facs), fr, fr + rng.randint(5, 40))

    # reigns: per place disjoint (touching allowed), ruler born <= from-16, alive through "to", affiliated at "from"
    reigns = []
    for pl in places:
        t = rng.randint(20, 60)
        while t < 320:
            fr, to = t, t + rng.randint(5, 25)
            lo, hi = bisect_left(births, fr - 76), bisect_right(births, fr - 16)
            r = None
            for _ in range(20):
                if lo >= hi:
                    break
                i = rng.randrange(lo, hi)
                if died[i] is None or died[i] >= to:
                    r = i
                    break
            if r is not None:
                F.add("reign", name[r], pl, fr, to)
                F.add("member", name[r], rng.choice(facs), fr - rng.randint(0, 3), to + rng.randint(0, 3))
                reigns.append((name[r], pl, fr, to))
                t = to + rng.randint(0, 5)
            else:
                t += 5

    # events
    NE = 2 * P
    ev_year, ev_att = [], []
    for e in range(NE):
        while True:
            y = rng.randint(EV_MIN, EV_MAX)
            att = {alive(y) for _ in range(rng.randint(2, 4))}
            att.discard(None)
            if att:
                break
        ev_year.append(y)
        ev_att.append(sorted(att))
        F.add("event", "e%d" % e, rng.choice(KINDS), rng.choice(places), y)
        for i in ev_att[-1]:
            F.add("attended", name[i], "e%d" % e)

    # secrets, tellings, claims
    learn = []      # per secret: dict person idx -> earliest learn year
    origin = []
    for s in range(NS):
        e = rng.randrange(NE)
        origin.append(e)
        F.add("secret", "s%d" % s)
        F.add("origin", "s%d" % s, "e%d" % e)
        L = {i: ev_year[e] for i in ev_att[e]}
        for _ in range(rng.randint(1, 6)):
            a = rng.choice(list(L))
            y = L[a] + rng.randint(0, 15)
            if died[a] is not None and died[a] < y:
                continue
            b = alive(y)
            if b is None or b == a:
                continue
            F.add("told", name[a], name[b], "s%d" % s, y)
            if b not in L or L[b] > y:
                L[b] = y
        learn.append(L)
    for _ in range(P // 5):
        s = rng.randrange(NS)
        p = rng.choice(list(learn[s]))
        F.add("claims_knows", name[p], "s%d" % s, learn[s][p] + rng.randint(0, 30))

    ctx = dict(births=births, name=name, died=died, reigns=reigns, ev_year=ev_year, ev_att=ev_att,
               learn=learn, origin=origin, NS=NS, NE=NE, NPL=NPL, facs=facs, places=places)
    return F, ctx


def make_deltas(ctx, seed):
    rng = random.Random(seed + 1000003)
    births, name, ev_year, ev_att = ctx["births"], ctx["name"], ctx["ev_year"], ctx["ev_att"]
    P = len(births)
    ok = Facts()
    # chain on a secret: a (origin attendee) -> b1 -> b2 -> q0 over three consecutive years
    s = rng.randrange(ctx["NS"])
    e0 = ctx["origin"][s]
    a = ev_att[e0][0]
    Y = ev_year[e0]
    b1, b2 = rng.randrange(P), rng.randrange(P)
    while b1 == a or b2 == b1:
        b1, b2 = rng.randrange(P), rng.randrange(P)
    # new person q0, child of an existing p, attending two existing non-origin events in its life
    while True:
        pi = rng.randrange(P)
        bq = births[pi] + 25
        cands = [e for e in range(ctx["NE"]) if bq <= ev_year[e] <= bq + 40 and e != e0]
        if len(cands) >= 2:
            break
    e1, e2 = rng.sample(cands, 2)
    sn = "s%d" % s
    ok.add("person", "q0"); ok.add("born", "q0", bq)
    ok.add("parent", name[pi], "q0")
    ok.add("person", "q1"); ok.add("born", "q1", bq + 25); ok.add("parent", "q0", "q1")
    ok.add("member", "q0", ctx["facs"][0], bq + 16, bq + 40)
    ok.add("attended", "q0", "e%d" % e1); ok.add("attended", "q0", "e%d" % e2)
    ok.add("told", name[a], name[b1], sn, Y + 1)
    ok.add("told", name[b1], name[b2], sn, Y + 2)
    ok.add("told", name[b2], "q0", sn, Y + 3)
    ok.add("claims_knows", "q0", sn, Y + 3)
    # bad: same, but claim one year early, plus an overlapping reign by a new person q2
    bad = Facts()
    bad.d = {k: list(v) for k, v in ok.d.items()}
    bad.d["claims_knows"] = [("q0", sn, Y + 2)]
    big = [r for r in ctx["reigns"] if r[3] - r[2] >= 4]
    p1, pl, F1, T1 = rng.choice(big)
    F2, T2 = F1 + 1, T1 - 1
    bad.add("person", "q2"); bad.add("born", "q2", F2 - 20)
    bad.add("member", "q2", ctx["facs"][0], F1, T1)
    bad.add("reign", "q2", pl, F2, T2)
    exp = [("V7", "q0", sn, Y + 2), ("V4", p1, pl, F1, T1, "q2", F2, T2)]
    assert p1 < "q2"
    return ok, bad, exp


def inject(F, ctx, K, seed):
    rng = random.Random(seed + 7919)
    P, NE, NS, NPL = len(ctx["births"]), ctx["NE"], ctx["NS"], ctx["NPL"]
    ids = {"p": P, "e": NE, "pl": NPL, "s": NS}
    exp = []

    def nid(k):
        v = "%s%d" % (k, ids[k]); ids[k] += 1; return v

    def person(b, d=None):
        x = nid("p"); F.add("person", x); F.add("born", x, b)
        if d is not None:
            F.add("died", x, d)
        return x

    def member(x, fr, to):
        F.add("member", x, ctx["facs"][0], fr, to)

    def event(y, pl=None):
        e = nid("e"); F.add("event", e, "feast", pl or ctx["places"][0], y); return e

    for _ in range(K):
        b = rng.randint(60, 120)
        x = person(b, b - 5); exp.append(("V1", x, b, b - 5))
        a = person(b); c = person(b + 5); F.add("parent", a, c); exp.append(("V2", a, c, b, b + 5))
        x = person(b); e = event(b - 20); F.add("attended", x, e); exp.append(("V3a", x, e, b - 20, b))
        x = person(b, b + 10); e = event(b + 20); F.add("attended", x, e); exp.append(("V3b", x, e, b + 20, b + 10))
        # V4: two valid rulers, overlapping reigns at a fresh place
        pl = nid("pl"); F.add("place", pl)
        r1, r2 = person(b), person(b)
        F.add("reign", r1, pl, b + 40, b + 60); F.add("reign", r2, pl, b + 50, b + 70)
        member(r1, b + 40, b + 60); member(r2, b + 50, b + 70)
        lo, hi = sorted((r1, r2))
        f1, t1 = ((b + 40, b + 60) if lo == r1 else (b + 50, b + 70))
        f2, t2 = ((b + 50, b + 70) if lo == r1 else (b + 40, b + 60))
        exp.append(("V4", lo, pl, f1, t1, hi, f2, t2))
        # V5a
        pl = nid("pl"); F.add("place", pl); x = person(b)
        F.add("reign", x, pl, b + 5, b + 20); member(x, b + 5, b + 20); exp.append(("V5a", x, b + 5, b))
        # V5b
        pl = nid("pl"); F.add("place", pl); x = person(b, b + 30)
        F.add("reign", x, pl, b + 20, b + 40); member(x, b + 20, b + 40); exp.append(("V5b", x, b + 40, b + 30))
        # V6: 2-cycle (necessarily also a V2, since births cannot increase around a cycle)
        x, y = person(b), person(b + 30)
        F.add("parent", x, y); F.add("parent", y, x)
        exp += [("V6", x), ("V6", y), ("V2", y, x, b + 30, b)]
        # V7: fresh secret whose only attendee is someone else; x claims it
        y2 = person(b); e = event(b + 25); F.add("attended", y2, e)
        s = nid("s"); F.add("secret", s); F.add("origin", s, e)
        x = person(b); F.add("claims_knows", x, s, b + 30); exp.append(("V7", x, s, b + 30))
        # V8: ruler without membership
        pl = nid("pl"); F.add("place", pl); x = person(b)
        F.add("reign", x, pl, b + 30, b + 40); exp.append(("V8", x, b + 30))
    return exp


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scale", required=True, choices=SCALES)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--inject", type=int, default=0)
    ap.add_argument("--out")
    a = ap.parse_args()
    out = a.out or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "runs", "synthetic", a.scale)
    F, ctx = build(SCALES[a.scale], a.seed)
    ok, bad, bad_exp = make_deltas(ctx, a.seed)
    exp = inject(F, ctx, a.inject, a.seed) if a.inject else []
    F.write(out)
    write_expected(out, exp)
    ok.write(os.path.join(out, "delta_ok")); write_expected(os.path.join(out, "delta_ok"), [])
    bad.write(os.path.join(out, "delta_bad")); write_expected(os.path.join(out, "delta_bad"), bad_exp)
    print("wrote %s: %d base facts, %d expected matches" % (out, sum(map(len, F.d.values())), len(exp)))


if __name__ == "__main__":
    main()
