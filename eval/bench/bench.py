#!/usr/bin/env python3
"""Scaling measurements of the loreproof gate (see RESULTS.md). Standard library only.

    bench.py EXPERIMENT [--reps 3]

Experiments, by section of RESULTS.md: ops (1), log (2), multipliers (3), concurrency (4), worst and rulers (5).
Every measured command runs as `bash -c 'ulimit -v 12000000; exec nice -n 19 timeout 600 CMD'`, one at a time.
Wall time is taken around the process; peak memory is the maximum resident set size of the process tree from
wait4(2). Each record is appended to runs/bench/raw.jsonl as soon as it is taken.

The binaries measured are target/release/loreproof and target/release/lpk (build them with
`cargo build --release` first); set LOREPROOF_BIN and LPK_BIN to measure others, and BENCH_DIR to write
somewhere other than runs/bench. The smallest run: `PERSONS=100 bench.py ops --reps 1`.
"""
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
BENCH = os.path.abspath(os.environ.get("BENCH_DIR", os.path.join(ROOT, "runs", "bench")))
LP = os.path.abspath(os.environ.get("LOREPROOF_BIN", os.path.join(ROOT, "target", "release", "loreproof")))
LPK = os.path.abspath(os.environ.get("LPK_BIN", os.path.join(ROOT, "target", "release", "lpk")))
RAW = os.path.join(BENCH, "raw.jsonl")
CAP_KB = 12000000
TIMEOUT = 600
REPS = 3
SLOW = 120


def run(cmd, out=None):
    """One capped, timed run. Returns wall seconds, peak RSS in MB (GNU time's %M for the command; for a shell
    script, the largest single process), exit status, output size and CPU times."""
    out = out or os.path.join(BENCH, "last.out")
    tf = os.path.join(BENCH, "last.time")
    if os.path.exists(tf):
        os.remove(tf)
    with open(out, "wb") as f:
        t0 = time.perf_counter()
        p = subprocess.Popen(["bash", "-c", f'ulimit -v {CAP_KB}; exec nice -n 19 timeout {TIMEOUT} /usr/bin/time -f "%M %U %S" -o {tf} "$@"', "bench", *cmd],
                             stdout=f, stderr=subprocess.STDOUT)
        _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter() - t0
    rc = os.waitstatus_to_exitcode(status)
    rss, user, sys_ = None, None, None
    try:
        last = [l for l in open(tf).read().splitlines() if l.strip()][-1].split()
        rss, user, sys_ = round(int(last[0]) / 1024, 1), float(last[1]), float(last[2])
    except (OSError, IndexError, ValueError):
        pass
    if rss is None or cmd[0].endswith(".sh"):
        rss = round(ru.ru_maxrss / 1024, 1)
    return {"wall": round(wall, 4), "rss_mb": rss, "rc": rc, "out_bytes": os.path.getsize(out), "user": user, "sys": sys_}


def record(exp, label, params, rep, r, **extra):
    rec = {"exp": exp, "label": label, "params": params, "rep": rep, **r, **extra}
    with open(RAW, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(f"{exp:12} {label:28} {json.dumps(params):60} rep{rep} {r['wall']:9.3f}s {r['rss_mb'] or -1:8.1f}MB rc={r['rc']} out={r['out_bytes']}", flush=True)
    return rec


def repeat(exp, label, params, reps, cmd, setup=None):
    """Runs cmd up to `reps` times; a run that times out or takes over SLOW seconds is not repeated."""
    r = None
    for rep in range(reps):
        if setup:
            setup()
        r = run(cmd)
        record(exp, label, params, rep, r)
        if r["rc"] == 124 or r["wall"] > SLOW:
            break
    return r


def gen(name, **kw):
    d = os.path.join(BENCH, name)
    if not os.path.exists(os.path.join(d, "meta.json")):
        args = [sys.executable, os.path.join(HERE, "gen_world.py"), d]
        for k, v in kw.items():
            args += [f"--{k.replace('_', '-')}", str(v)]
        subprocess.run(args, check=True, stdout=subprocess.DEVNULL)
    with open(os.path.join(d, "meta.json")) as f:
        return d, json.load(f)


def fresh(src, dst):
    if os.path.exists(dst):
        shutil.rmtree(dst)
    if src:
        subprocess.run(["cp", "-r", "--reflink=auto", src, dst], check=True)


def init_world(exp, gdir, wdir, params, reps=REPS):
    """Measures `init` `reps` times; leaves the last world in place. Returns the last result."""
    return repeat(exp, "init", params, reps, [LP, "init", wdir, os.path.join(gdir, "genesis.lore")], lambda: fresh(None, wdir))


def ops_on(exp, gdir, meta, wdir, params, reps=REPS, queries=True, bad=True):
    tmp = wdir + ".tmp"
    ok = os.path.join(gdir, "seq", "ok_0.lore")
    cp = lambda: fresh(wdir, tmp)
    repeat(exp, "check ok", params, reps, [LP, "check", wdir, ok, "--as", "agent:bench"])
    repeat(exp, "submit ok", params, reps, [LP, "submit", tmp, ok, "--as", "agent:bench"], cp)
    if bad:
        b = os.path.join(gdir, "bad.lore")
        repeat(exp, "submit bad", params, reps, [LP, "submit", tmp, b, "--as", "agent:bench"], cp)
        repeat(exp, "submit bad --json", params, 1, [LP, "submit", tmp, b, "--as", "agent:bench", "--json"], cp)
    if queries:
        for op in ("query", "explain", "brief", "prove"):
            if meta.get(op):
                repeat(exp, op, params, reps, [LP, op, wdir, meta[op]])
    repeat(exp, "replay", params, reps, [LP, "replay", wdir])
    w = os.path.join(gdir, "witness.txt")
    args = [LPK, "check"] + (["--witness", w] if os.path.getsize(w) else []) + [os.path.join(gdir, "view.lore")]
    repeat(exp, "lpk check", params, reps, args)
    if os.path.exists(tmp):
        shutil.rmtree(tmp)


def exp_ops(reps):
    for persons in [int(x) for x in os.environ.get("PERSONS", "100,1000,10000,100000").split(",")]:
        gdir, meta = gen(f"ops-p{persons}", persons=persons, seq=3)
        params = {"persons": persons, "base_facts": meta["base_facts"]}
        wdir = os.path.join(BENCH, f"w-ops-p{persons}")
        r = init_world("ops", gdir, wdir, params, reps)
        if r["rc"] != 0:
            print("init failed; stopping the size series", flush=True)
            break
        ops_on("ops", gdir, meta, wdir, params, reps)
        shutil.rmtree(wdir)


def exp_log(reps):
    n = int(os.environ.get("LOGN", "1000"))
    gdir, meta = gen("log-p1000", persons=1000, seq=1000)
    marks = {10, 100, 1000}
    for rep in range(reps):
        wdir = os.path.join(BENCH, "w-log")
        fresh(None, wdir)
        r = run([LP, "init", wdir, os.path.join(gdir, "genesis.lore")])
        record("log", "init", {}, rep, r)
        for k in range(n):
            r = run([LP, "submit", wdir, os.path.join(gdir, "seq", f"ok_{k}.lore"), "--as", "agent:bench"])
            record("log", "submit", {"entries_before": k + 1}, rep, r)
            if r["rc"] != 0:
                print(open(os.path.join(BENCH, "last.out")).read()[:2000])
                return
            if k + 1 in marks:
                r = run([LP, "replay", wdir])
                record("log", "replay", {"submitted": k + 1, "entries": k + 2}, rep, r)
                r = run([LP, "check", wdir, os.path.join(gdir, "bad.lore"), "--as", "agent:bench"])
                record("log", "check bad", {"submitted": k + 1, "entries": k + 2}, rep, r)
                r = run([LP, "status", wdir])
                record("log", "status", {"submitted": k + 1, "entries": k + 2}, rep, r)
        shutil.rmtree(wdir)


def exp_multipliers(reps):
    which = os.environ.get("ONLY", "bare,unknowns,learn,sealed,conts,claims,expects,proofs").split(",")
    bare = dict(unknowns=0, befores=0, learn=0, ent_unknowns=0, closures=0, claim_facts=0, conts=1, expects=0, proofs=0)
    sweeps = {
        "bare": [dict(bare, persons=1000), dict(bare, persons=10000)],
        "unknowns": [dict(unknowns=u, befores=u, learn=min(3, u)) for u in (0, 10, 100, 1000, 3000)],
        "unknowns2": [dict(unknowns=u, befores=u, learn=3) for u in (2000, 3000)],
        "learn": [dict(unknowns=100, befores=100, learn=l) for l in (0, 10, 30, 60, 70)],
        "sealed": [dict(sealed_cands=k) for k in (2, 8, 32, 128)],
        "conts": [dict(conts=c) for c in (1, 2, 4, 8)],
        "claims": [dict(claim_facts=c) for c in (10, 100, 1000)],
        "expects": [dict(expects=x) for x in (10, 100, 1000, 10000)],
        "proofs": [dict(proofs=y) for y in (10, 100, 1000, 10000)],
    }
    for s in which:
        for kw in sweeps[s]:
            name = "mul-" + s + "-" + "-".join(f"{k}{v}" for k, v in kw.items())
            gdir, meta = gen(name, **{"persons": 1000, "seq": 1, **kw})
            params = {"sweep": s, **kw}
            wdir = os.path.join(BENCH, "w-" + name)
            r = init_world("mul", gdir, wdir, params, reps)
            if r["rc"] == 0:
                ops_on("mul", gdir, meta, wdir, params, reps, queries=False, bad=False)
            else:
                print(open(os.path.join(BENCH, "last.out")).read()[:1500], flush=True)
            shutil.rmtree(wdir, ignore_errors=True)


def exp_concurrency(reps):
    persons = int(os.environ.get("CONC_PERSONS", "1000"))
    ns = [int(x) for x in os.environ.get("CONC_NS", "8,32,128").split(",")]
    gdir, meta = gen("log-p1000", persons=1000, seq=1000) if persons == 1000 else gen(f"conc-p{persons}", persons=persons, seq=max(ns))
    base = os.path.join(BENCH, "w-conc-base")
    fresh(None, base)
    assert run([LP, "init", base, os.path.join(gdir, "genesis.lore")])["rc"] == 0
    script = os.path.join(BENCH, "conc.sh")
    with open(script, "w") as f:
        f.write('#!/bin/bash\n# conc.sh WORLD N GENDIR LP: start N submits together, wait, print each exit status\n'
                'w=$1; n=$2; g=$3; lp=$4; d=$(mktemp -d)\n'
                'for ((i=0;i<n;i++)); do ( "$lp" submit "$w" "$g/seq/ok_$i.lore" --as agent:bench > "$d/$i.out" 2>&1; echo $? > "$d/$i.rc" ) & done\n'
                'wait\nfor ((i=0;i<n;i++)); do echo "rc $i $(cat $d/$i.rc)"; done\n'
                'grep -l -i "lock" $d/*.out | sed "s/^/lockmsg /"\ngrep -h -i "lock" $d/*.out | sort | uniq -c | head -5\nrm -rf "$d"\n')
    os.chmod(script, 0o755)
    for n in ns:
        for rep in range(reps):
            w = os.path.join(BENCH, "w-conc")
            fresh(base, w)
            out = os.path.join(BENCH, "conc.out")
            r = run([script, w, str(n), gdir, LP], out=out)
            text = open(out).read()
            rcs = [int(l.split()[2]) for l in text.splitlines() if l.startswith("rc ")]
            entries = len(os.listdir(os.path.join(w, "log")))
            lock_msgs = [l for l in text.splitlines() if not l.startswith(("rc ", "lockmsg "))]
            record("conc", f"{n} submits", {"n": n, "persons": persons}, rep, r, accepted=rcs.count(0), failed=len(rcs) - rcs.count(0),
                   rcs=sorted(set(rcs)), log_entries=entries, per_s=round(n / r["wall"], 2), lock_msgs=lock_msgs)
            replay = run([LP, "replay", w])
            record("conc", f"replay after {n}", {"n": n, "persons": persons}, rep, replay)
    shutil.rmtree(os.path.join(BENCH, "w-conc"), ignore_errors=True)
    shutil.rmtree(base, ignore_errors=True)


def exp_worst(reps):
    for name, kw in (("worst-chain", {"chain": 5000}), ("worst-rulers", {"rulers": 20000})):
        gdir, meta = gen(name, **kw)
        params = {"world": name, **kw}
        wdir = os.path.join(BENCH, "w-" + name)
        r = init_world("worst", gdir, wdir, params, reps)
        w = os.path.join(gdir, "witness.txt")
        for rep in range(reps):
            record("worst", "lpk check", params, rep, run([LPK, "check", os.path.join(gdir, "view.lore")]))
        if r["rc"] != 0:
            print(open(os.path.join(BENCH, "last.out")).read()[:1500], flush=True)
            # The kernel itself with the gate's work budget, for comparison.
            for rep in range(reps):
                record("worst", "lpk check --max-work 2e8", params, rep, run([LPK, "check", "--max-work", "200000000", os.path.join(gdir, "view.lore")]))
            continue
        ops_on("worst", gdir, meta, wdir, params, reps, bad=False)
        if meta.get("prove_long"):
            for rep in range(reps):
                record("worst", "prove long", params, rep, run([LP, "prove", wdir, meta["prove_long"]]))
        shutil.rmtree(wdir, ignore_errors=True)
    # A deliberately wide constraint, against the 10^4 world and the 10^5 world.
    for persons in (1000, 10000):
        gdir, meta = gen(f"ops-p{persons}", persons=persons, seq=3)
        wdir = os.path.join(BENCH, f"w-wide-p{persons}")
        fresh(None, wdir)
        assert run([LP, "init", wdir, os.path.join(gdir, "genesis.lore")])["rc"] == 0
        params = {"world": f"synthetic p{persons}", "base_facts": meta["base_facts"]}
        for rep in range(reps):
            record("worst", "check wide", params, rep, run([LP, "check", wdir, os.path.join(gdir, "wide.lore"), "--as", "agent:bench"]))
        tmp = wdir + ".tmp"
        for rep in range(reps):
            fresh(wdir, tmp)
            record("worst", "submit wide", params, rep, run([LP, "submit", tmp, os.path.join(gdir, "wide.lore"), "--as", "agent:bench"]))
        shutil.rmtree(tmp, ignore_errors=True)
        shutil.rmtree(wdir, ignore_errors=True)


def exp_rulers(reps):
    """The many-rulers world at sizes around the gate's work budget."""
    for n in [int(x) for x in os.environ.get("RULERS", "5000,10000,14000,16000").split(",")]:
        gdir, meta = gen(f"rulers-{n}", rulers=n)
        params = {"world": "rulers", "rulers": n}
        wdir = os.path.join(BENCH, f"w-rulers-{n}")
        r = init_world("rulers", gdir, wdir, params, reps)
        if r["rc"] == 0:
            ops_on("rulers", gdir, meta, wdir, params, reps, bad=False)
        else:
            repeat("rulers", "lpk check", params, reps, [LPK, "check", os.path.join(gdir, "view.lore")])
        shutil.rmtree(wdir, ignore_errors=True)


if __name__ == "__main__":
    os.makedirs(BENCH, exist_ok=True)
    exp = sys.argv[1]
    reps = int(sys.argv[sys.argv.index("--reps") + 1]) if "--reps" in sys.argv else REPS
    {"ops": exp_ops, "log": exp_log, "multipliers": exp_multipliers, "concurrency": exp_concurrency, "worst": exp_worst, "rulers": exp_rulers}[exp](reps)
