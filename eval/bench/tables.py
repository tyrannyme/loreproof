#!/usr/bin/env python3
"""Prints the Markdown tables of RESULTS.md from results.json (run aggregate.py first).

    tables.py [results.json]

A cell is the median wall time with the minimum and maximum of the repetitions in brackets; † marks a spread
(max - min) of more than a fifth of the median; "1 run" marks a measurement that took over 120 s and was not
repeated; ✗ marks a run whose exit status or first word is not what the measurement's name says.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results.json")))
S = R["summary"]


def num(x):
    return f"{x:.3g}" if x < 100 else f"{x:.0f}"


def cell(row, mem=False):
    if row is None:
        return "–"
    if 124 in row["rc"]:
        return f"timeout at {row['wall_max']:.0f} s"
    if mem:
        return "–" if row["rss_mb_median"] is None else f"{row['rss_mb_median']:,.0f}"
    t = f"{num(row['wall_median'])} s"
    if row["n"] == 1:
        t += " (1 run)"
    else:
        t += f" ({num(row['wall_min'])}–{num(row['wall_max'])})"
        if row["spread"] > 0.2:
            t += " †"
    if not row["as_named"]:
        t += f" ✗ exit {row['rc']}"
    return t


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


def parts(exp, label, **params):
    r = find(exp, "parts: " + label, **params)
    if not r:
        return "–"
    rec = next(x for x in R["records"] if x["exp"] == exp and x["label"] == "parts: " + label and all(x["params"].get(k) == v for k, v in params.items()))
    p = rec.get("parts", {})
    top = sorted(((k, v) for k, v in p.items() if isinstance(v, dict)), key=lambda kv: -kv[1]["seconds"])[:4]
    return f"{p.get('kernel checks', '?')} checks; " + ", ".join(f"{k} {v['seconds']:.2f} s/{v['checks']}" for k, v in top)


SIZES = sorted({r["params"]["persons"] for r in S if r["exp"] == "ops"})


def item_ops():
    print("### Per-operation cost against world size\n")
    bf = {p: find("ops", "init", persons=p)["params"]["base_facts"] for p in SIZES}
    head = ["operation"] + [f"{bf[p]:,} facts" for p in SIZES]
    ops = ["init", "check ok", "submit ok", "submit bad", "query", "explain", "brief", "prove", "replay", "lpk check",
           "lpx check --json", "lpk check bad", "lpx check --json bad"]
    table(head, [[f"`{op}`"] + [cell(find("ops", op, persons=p)) for p in SIZES] for op in ops])
    print("Peak memory, MB (median):\n")
    table(head, [[f"`{op}`"] + [cell(find("ops", op, persons=p), mem=True) for p in SIZES] for op in ops])
    print("Gate time over `lpk check` on the same view:\n")
    rows = []
    for p in SIZES:
        lk = find("ops", "lpk check", persons=p)
        if lk and find("ops", "submit ok", persons=p):
            rows.append([f"{bf[p]:,}"] + [f"{find('ops', op, persons=p)['wall_median'] / lk['wall_median']:.1f}×" for op in ("submit ok", "submit bad", "query", "replay")])
    table(["base facts", "submit ok", "submit bad", "query", "replay"], rows)
    print("Rejection output (bytes):", {bf[p]: (find("ops", "submit bad", persons=p) or {}).get("out_bytes") for p in SIZES},
          {bf[p]: (find("ops", "submit bad --json", persons=p) or {}).get("out_bytes") for p in SIZES}, "\n")
    print("Parts:\n")
    for p in SIZES:
        for lab in ("check ok", "check bad", "replay"):
            print(f"- {bf[p]:,} {lab}: {parts('ops', lab, persons=p)}")
    print()


def item_log():
    print("### Log length\n")
    rows = []
    for b in R["log_series"]["buckets"]:
        rows.append([b["entries_before"], b["submits"], f"{b['median_of_rep_medians']:.3f}", " / ".join(f"{x:.3f}" for x in b["rep_medians"]),
                     f"{b['min']:.3f}–{b['max']:.3f}", f"{b['rss_mb_median']:.0f}"])
    table(["entries before the submit", "submits", "median s", "per-rep medians", "min–max", "peak MB"], rows)
    rows = []
    for n in (10, 100, 1000):
        rows.append([n + 1] + [cell(find("log", op, submitted=n)) for op in ("replay", "check bad", "status")] + [cell(find("log", "replay", submitted=n), mem=True)])
    table(["entries", "replay", "check bad", "status", "replay peak MB"], rows)
    print("Total submit seconds per repetition:", R["log_series"]["total_submit_seconds_per_rep"], "\n")
    for n in (10, 100, 1000):
        for lab in ("check ok", "replay"):
            print(f"- after {n}: {lab}: {parts('log', lab, submitted=n)}")
    print()


def item_mul():
    print("### Multipliers\n")
    sweeps = {}
    for r in S:
        if r["exp"] == "mul":
            sweeps.setdefault(r["params"]["sweep"], []).append(r)
    keys = {"bare": "persons", "unknowns": "unknowns", "unknowns2": "unknowns", "learn": "learn", "sealed": "sealed_cands",
            "conts": "conts", "claims": "claim_facts", "expects": "expects", "proofs": "proofs"}
    for name, rows_ in sweeps.items():
        k = keys[name]
        vals = sorted({r["params"][k] for r in rows_})
        print(f"{name}:\n")
        rows = []
        for v in vals:
            kw = {"sweep": name, k: v}
            init = find("mul", "init", **kw)
            rows.append([v] + [cell(find("mul", op, **kw)) for op in ("init", "submit ok", "replay")]
                        + [cell(find("mul", "submit ok", **kw), mem=True), cell(find("mul", "lpk check", **kw)),
                           "" if init is None or init["as_named"] else f"init exit {init['rc']}", parts("mul", "check ok", **kw)])
        table([k, "init", "submit ok", "replay", "submit MB", "lpk check", "note", "parts of check ok"], rows)


def item_conc():
    print("### Concurrency\n")
    rows = []
    for r in S:
        if r["exp"] == "conc" and r["op"].endswith("submits"):
            p = r["params"]
            rp = find("conc", f"replay after {p['n']}", n=p["n"], persons=p["persons"], wait=p["wait"])
            rows.append([p["persons"], p["n"], p["wait"], cell(r), " / ".join(str(x) for x in r["per_s"]), " / ".join(str(x) for x in r["accepted"]),
                         " / ".join(str(x) for x in r["failed"]), cell(r, mem=True), cell(rp)])
    table(["persons", "processes", "lock wait", "total wall", "submits/s", "accepted", "failed", "largest process MB", "replay afterwards"], rows)


def item_worst():
    print("### Worst cases\n")
    rows = []
    for r in S:
        if r["exp"] == "worst":
            rows.append([json.dumps(r["params"]), f"`{r['op']}`", cell(r), cell(r, mem=True), r["rc"], r["out_bytes"]])
    table(["world", "operation", "wall", "peak MB", "exit", "output bytes"], rows)
    rows = []
    for r in S:
        if r["exp"] == "rulers":
            rows.append([r["params"]["rulers"], f"`{r['op']}`", cell(r), cell(r, mem=True), r["rc"]])
    table(["rulers", "operation", "wall", "peak MB", "exit"], rows)


def item_new():
    for exp in ("choices", "accounts", "merged", "upgrade", "explainer", "cores"):
        print(f"### {exp}\n")
        rows = []
        for r in S:
            if r["exp"] == exp and not r["op"].startswith("parts"):
                rows.append([json.dumps(r["params"]), f"`{r['op']}`", cell(r), cell(r, mem=True), r["rc"], r["verdicts"][:3], r["out_bytes"]])
        table(["params", "operation", "wall", "peak MB", "exit", "first word", "output bytes"], rows)
        for r in S:
            if r["exp"] == exp and r["op"].startswith("parts"):
                print(f"- {json.dumps(r['params'])} {r['op']}: {parts(exp, r['op'][7:], **r['params'])}")
        print()


for f in (item_ops, item_log, item_mul, item_conc, item_worst, item_new):
    try:
        f()
    except (KeyError, TypeError, StopIteration) as e:
        print(f"({f.__name__}: no data, {e!r})\n")
