#!/usr/bin/env python3
"""Aggregates runs/bench/raw.jsonl into eval/bench/results.json: every record, plus per (experiment, operation,
parameters) the median, minimum and maximum wall time and peak memory, the exit statuses, and the output size.

    aggregate.py [--print EXP]

Set BENCH_MACHINE to a short description of the machine, and BENCH_DIR and the *_BIN variables as for bench.py.
With BENCH_DIR set, the results are written there instead of over eval/bench/results.json.
"""
import json
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
RAW = os.path.join(os.path.abspath(os.environ.get("BENCH_DIR", os.path.join(ROOT, "runs", "bench"))), "raw.jsonl")
OUT = os.path.join(os.environ["BENCH_DIR"], "results.json") if os.environ.get("BENCH_DIR") else os.path.join(HERE, "results.json")


def load():
    with open(RAW) as f:
        return [json.loads(l) for l in f if l.strip()]


def groups(recs):
    g = {}
    for r in recs:
        if r["exp"] == "log" and r["label"] == "submit":
            continue
        key = (r["exp"], r["label"], json.dumps(r["params"], sort_keys=True))
        g.setdefault(key, []).append(r)
    out = []
    for (exp, label, params), rs in g.items():
        w = [r["wall"] for r in rs]
        m = [r["rss_mb"] for r in rs if r["rss_mb"] is not None]
        cpu = [r["user"] + r["sys"] for r in rs if r.get("user") is not None]
        row = {"exp": exp, "op": label, "params": json.loads(params), "n": len(rs),
               "wall_median": statistics.median(w), "wall_min": min(w), "wall_max": max(w),
               "spread": round((max(w) - min(w)) / statistics.median(w), 3) if statistics.median(w) else 0,
               "cpu_median": statistics.median(cpu) if cpu else None,
               "rss_mb_median": statistics.median(m) if m else None, "rss_mb_max": max(m) if m else None,
               "rc": sorted({r["rc"] for r in rs}), "verdicts": sorted({r.get("verdict", "") for r in rs}),
               "as_named": all(r.get("ok", True) for r in rs), "out_bytes": rs[-1]["out_bytes"]}
        for k in ("accepted", "failed", "per_s", "log_entries"):
            if k in rs[-1]:
                row[k] = [r[k] for r in rs]
        out.append(row)
    return out


def log_series(recs):
    """Per-submit time against log length: per bucket of entries, median over all submits in it and all reps."""
    subs = [r for r in recs if r["exp"] == "log" and r["label"] == "submit"]
    buckets = [(1, 10), (11, 100), (101, 200), (201, 400), (401, 600), (601, 800), (801, 1000)]
    out = []
    for lo, hi in buckets:
        per_rep = {}
        for r in subs:
            if lo <= r["params"]["entries_before"] <= hi:
                per_rep.setdefault(r["rep"], []).append(r["wall"])
        if per_rep:
            meds = [statistics.median(v) for v in per_rep.values()]
            allw = [x for v in per_rep.values() for x in v]
            rss = [r["rss_mb"] for r in subs if lo <= r["params"]["entries_before"] <= hi]
            out.append({"entries_before": f"{lo}-{hi}", "submits": len(allw), "median_of_rep_medians": statistics.median(meds),
                        "rep_medians": [round(x, 4) for x in meds], "min": min(allw), "max": max(allw),
                        "rss_mb_median": statistics.median(rss)})
    totals = {}
    for r in subs:
        totals.setdefault(r["rep"], 0.0)
        totals[r["rep"]] += r["wall"]
    return {"buckets": out, "total_submit_seconds_per_rep": {k: round(v, 1) for k, v in totals.items()}}


def main():
    recs = load()
    profiles = {}
    bench = os.path.dirname(RAW)
    for f in sorted(os.listdir(bench)):
        if f.startswith("prof-") and f.endswith(".json"):
            with open(os.path.join(bench, f)) as h:
                profiles[f[:-5]] = json.load(h)
    binaries = [os.environ.get(v, d) for v, d in (("LOREPROOF_BIN", "target/release/loreproof"), ("LPK_BIN", "target/release/lpk"),
                                                  ("LPX_BIN", "target/release/lpx"), ("OLD_LOREPROOF_BIN", "not used"))]
    res = {"machine": os.environ.get("BENCH_MACHINE", "not recorded"), "binaries": binaries,
           "versions": os.environ.get("BENCH_VERSIONS", "not recorded"),
           "caps": "ulimit -v 12000000; nice -n 19; timeout 600", "summary": groups(recs), "log_series": log_series(recs),
           "profiles": profiles, "records": recs}
    with open(OUT, "w") as f:
        json.dump(res, f, indent=1)
        f.write("\n")
    if "--print" in sys.argv:
        exp = sys.argv[sys.argv.index("--print") + 1]
        for row in res["summary"]:
            if row["exp"] == exp:
                ps = " ".join(f"{k}={v}" for k, v in row["params"].items())
                extra = " ".join(f"{k}={row[k]}" for k in ("accepted", "failed", "per_s", "log_entries") if k in row)
                print(f"{row['op']:24} {ps:50} {row['wall_median']:9.3f} [{row['wall_min']:.3f}-{row['wall_max']:.3f}] {row['rss_mb_median'] or 0:8.1f}MB rc={row['rc']} out={row['out_bytes']} {extra}")
        if exp == "log":
            print(json.dumps(res["log_series"], indent=1))


if __name__ == "__main__":
    main()
