#!/usr/bin/env python3
"""Prints the Markdown tables of RESULTS.md from eval/bench/results.json (run aggregate.py first)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, "results.json")))
S = R["summary"]


def cell(row):
    if row is None:
        return "–"
    if row["n"] == 1:
        t = f"{row['wall_median']:.3g} s"
    else:
        t = f"{row['wall_median']:.3g} s ({row['wall_min']:.3g}–{row['wall_max']:.3g})"
    if 124 in row["rc"]:
        return f"timeout ({row['wall_median']:.0f} s)"
    return t


def mem(row):
    return "–" if row is None or row["rss_mb_median"] is None or 124 in row["rc"] else f"{row['rss_mb_median']:.0f}"


def find(exp, op, **params):
    for r in S:
        if r["exp"] == exp and r["op"] == op and all(r["params"].get(k) == v for k, v in params.items()):
            return r
    return None


def table(head, rows):
    print("| " + " | ".join(head) + " |")
    print("|" + "|".join("---" for _ in head) + "|")
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")
    print()


def item1():
    print("### Section 1\n")
    sizes = [(100, 1434), (1000, 14989), (10000, 150169), (100000, 1503579)]
    ops = ["init", "check ok", "submit ok", "submit bad", "query", "explain", "brief", "prove", "replay", "lpk check"]
    head = ["operation"] + [f"{b:,} facts" for _, b in sizes]
    rows = []
    for op in ops:
        rows.append([f"`{op}`"] + [cell(find("ops", op, persons=p)) for p, _ in sizes])
    table(head, rows)
    rows = []
    for op in ops:
        rows.append([f"`{op}`"] + [mem(find("ops", op, persons=p)) for p, _ in sizes])
    print("Peak memory, MB (median):\n")
    table(head, rows)
    rows = []
    for p, b in sizes:
        lk = find("ops", "lpk check", persons=p)["wall_median"]
        rows.append([f"{b:,}"] + [f"{find('ops', op, persons=p)['wall_median'] / lk:.1f}×" for op in ("submit ok", "submit bad", "query", "replay")])
    print("Gate time over `lpk check` time on the same view:\n")
    table(["base facts", "submit ok", "submit bad", "query", "replay"], rows)
    rows = []
    for p, b in sizes:
        rows.append([f"{b:,}", find("ops", "submit bad", persons=p)["out_bytes"], find("ops", "submit bad --json", persons=p)["out_bytes"]])
    print("Diagnostic size of the rejected contribution (bytes):\n")
    table(["base facts", "text", "--json"], rows)
    rows = []
    for p in (1000, 10000):
        rows.append([f"bare, {p * 15 // 1000}k facts".replace("15k", "15k").replace("150k", "150k")] + [cell(find("mul", op, sweep="bare", persons=p)) for op in ("init", "submit ok", "replay", "lpk check")])
    print("Bare worlds (one continuity; no unknowns, claim sets, closures, expectations or proofs):\n")
    table(["world", "init", "submit ok", "replay", "lpk check"], rows)


def item2():
    print("### Section 2\n")
    rows = []
    for b in R["log_series"]["buckets"]:
        rows.append([b["entries_before"], b["submits"], f"{b['median_of_rep_medians']:.3f}", " / ".join(f"{x:.3f}" for x in b["rep_medians"]), f"{b['min']:.3f}–{b['max']:.3f}", f"{b['rss_mb_median']:.0f}"])
    table(["log entries before the submit", "submits", "median s", "per-rep medians", "min–max", "peak MB"], rows)
    rows = []
    for n in (10, 100, 1000):
        rows.append([n + 1] + [cell(find("log", op, submitted=n)) for op in ("replay", "check bad", "status")] + [mem(find("log", "replay", submitted=n))])
    table(["entries", "replay", "check bad", "status", "replay peak MB"], rows)
    print("Total time of the 1,000 submits per repetition:", R["log_series"]["total_submit_seconds_per_rep"], "\n")


def item3():
    print("### Section 3\n")
    def sweep(name, key, vals, label, extra=None):
        rows = []
        for v in vals:
            kw = {"sweep": name, key: v}
            row = [label(v)] + [cell(find("mul", op, **kw)) for op in ("init", "submit ok", "replay")] + [mem(find("mul", "submit ok", **kw)), cell(find("mul", "lpk check", **kw))]
            rows.append(row)
        table([key, "init", "submit ok", "replay", "submit peak MB", "lpk check"], rows)
    print("Numeric unknowns (each with a `before` fact; 3 need repair by the search):\n")
    rows = []
    for name, u, real in (("unknowns", 0, 0), ("unknowns", 10, 10), ("unknowns", 100, 100), ("unknowns", 1000, 873), ("unknowns", 3000, 873), ("unknowns2", 2000, 2000), ("unknowns2", 3000, 3000)):
        kw = {"sweep": name, "unknowns": u}
        rows.append([real, u if name == "unknowns" and u >= 1000 else u] + [cell(find("mul", op, **kw)) for op in ("init", "submit ok", "replay")] + [mem(find("mul", "submit ok", **kw)), cell(find("mul", "lpk check", **kw))])
    table(["unknowns", "before facts", "init", "submit ok", "replay", "submit peak MB", "lpk check"], rows)
    print("Unknowns whose starting value violates a constraint (100 unknowns, 100 before facts):\n")
    rows = []
    for l in (0, 10, 30, 60, 70):
        r = find("mul", "init", sweep="learn", learn=l)
        rows.append([l, cell(r), "accepted" if r["rc"] == [0] else f"rejected (exit {r['rc']})", cell(find("mul", "submit ok", sweep="learn", learn=l))])
    table(["repairs needed", "init", "init verdict", "later submit ok"], rows)
    print("Candidates of the sealed unknown:\n")
    sweep("sealed", "sealed_cands", (2, 8, 32, 128), str)
    print("Continuities:\n")
    sweep("conts", "conts", (1, 2, 4, 8), str)
    print("Claim-set facts (half found in the model, half hypothetical):\n")
    sweep("claims", "claim_facts", (10, 100, 1000), str)
    print("Expectations:\n")
    sweep("expects", "expects", (10, 100, 1000, 10000), str)
    print("Stored proofs:\n")
    sweep("proofs", "proofs", (10, 100, 1000, 10000), str)


def item4():
    print("### Section 4\n")
    rows = []
    for r in S:
        if r["exp"] == "conc" and r["op"].endswith("submits"):
            n, p = r["params"]["n"], r["params"].get("persons", 1000)
            rp = find("conc", f"replay after {n}", n=n, **({"persons": p} if "persons" in r["params"] else {}))
            rows.append([f"{p * 15 // 1000}k facts", n, cell(r), " / ".join(str(x) for x in r["per_s"]), " / ".join(str(x) for x in r["accepted"]), " / ".join(str(x) for x in r["failed"]), " / ".join(str(x - 1) for x in r["log_entries"]), cell(rp)])
    table(["world", "processes", "total wall", "submits/s", "accepted", "failed", "entries added", "replay afterwards"], rows)


def item5():
    print("### Section 5\n")
    ops = ["init", "check ok", "submit ok", "query", "explain", "explain --json", "brief", "prove", "prove long", "replay", "lpk check", "lpk check --max-work 2e8"]
    rows = []
    for w in ("worst-chain", "worst-rulers"):
        for op in ops:
            r = find("worst", op, world=w)
            if r and not (op == "lpk check" and r["rc"] == [2]):
                rows.append([w, f"`{op}`", cell(r), mem(r), r["rc"], r["out_bytes"]])
    table(["world", "operation", "wall", "peak MB", "exit", "output bytes"], rows)
    rows = []
    for n in (5000, 10000, 14000, 16000):
        rows.append([n] + [cell(find("rulers", op, rulers=n)) for op in ("init", "submit ok", "replay", "lpk check")] + [find("rulers", "init", rulers=n)["rc"] if find("rulers", "init", rulers=n) else "–"])
    table(["rulers", "init", "submit ok", "replay", "lpk check", "init exit"], rows)
    rows = []
    for r in S:
        if r["exp"] == "worst" and "wide" in r["op"]:
            rows.append([r["params"]["world"], f"`{r['op']}`", cell(r), mem(r), r["rc"], r["out_bytes"]])
    table(["world", "operation", "time to verdict", "peak MB", "exit", "output bytes"], rows)


for f in (item1, item2, item3, item4, item5):
    f()
