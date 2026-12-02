#!/usr/bin/env python3
"""Scaling measurements of the loreproof gate (see RESULTS.md). Standard library only.

    bench.py EXPERIMENT [--reps 3]

Experiments, by section of RESULTS.md: ops, opsparts and cores (1), log (2), multipliers (3), concurrency (4),
worst, rulers and rulers_submit (5), choices (6), accounts and merged (7), explainer (8), upgrade (9).
Every measured command runs as `bash -c 'ulimit -v 12000000; exec nice -n 19 timeout 600 CMD'`, one at a time.
Wall time is taken around the process; peak memory is GNU time's maximum resident set size of the command (for the
concurrency script, the largest single process). Each record is appended to runs/bench/raw.jsonl as soon as it is
taken, with the first word of the command's output (ACCEPTED, PENDING, REJECTED...) as `verdict`, and with
`ok: false` when the exit status or verdict is not what the measurement's name says (a `submit ok` that parked
instead of applying, for instance).

The binaries measured are target/release/loreproof, target/release/lpk and target/release/lpx (build them with
`cargo build --release` first); set LOREPROOF_BIN, LPK_BIN and LPX_BIN to measure others (copies, so that a
rebuild during a long run does not change what is measured), OLD_LOREPROOF_BIN for the build that writes the
old-format worlds of `upgrade`, and BENCH_DIR to write somewhere other than runs/bench.
The smallest run: `PERSONS=100 bench.py ops --reps 1`.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
BENCH = os.path.abspath(os.environ.get("BENCH_DIR", os.path.join(ROOT, "runs", "bench")))
LP = os.path.abspath(os.environ.get("LOREPROOF_BIN", os.path.join(ROOT, "target", "release", "loreproof")))
LPK = os.path.abspath(os.environ.get("LPK_BIN", os.path.join(ROOT, "target", "release", "lpk")))
LPX = os.path.abspath(os.environ.get("LPX_BIN", os.path.join(ROOT, "target", "release", "lpx")))
OLD_LP = os.environ.get("OLD_LOREPROOF_BIN")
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
    with open(out, "rb") as f:
        head = f.read(200).decode("utf-8", "replace").split()
    return {"wall": round(wall, 4), "rss_mb": rss, "rc": rc, "out_bytes": os.path.getsize(out), "user": user, "sys": sys_,
            "verdict": head[0] if head else ""}


# What each measurement's name promises: (exit status, first word of the output), None for "anything".
EXPECT = {"submit ok": (0, "ACCEPTED"), "check ok": (0, "ACCEPTED"), "submit bad": (1, "REJECTED"),
          "check bad": (1, "REJECTED"), "init": (0, "ACCEPTED"), "submit wide": (1, "REJECTED"),
          "check wide": (1, "REJECTED")}


def as_expected(label, r):
    want = EXPECT.get(label)
    if want is None or r["rc"] == 124:
        return True
    return r["rc"] == want[0] and r["verdict"] == want[1]


def record(exp, label, params, rep, r, **extra):
    rec = {"exp": exp, "label": label, "params": params, "rep": rep, **r, **extra}
    rec["ok"] = as_expected(label, r)
    with open(RAW, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(f"{exp:12} {label:28} {json.dumps(params):60} rep{rep} {r['wall']:9.3f}s {r['rss_mb'] or -1:8.1f}MB rc={r['rc']} {r['verdict'][:10]} out={r['out_bytes']}{'' if rec['ok'] else '  NOT AS NAMED'}", flush=True)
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


def parts(exp, label, params, cmd, setup=None):
    """One extra run of a gate command with LP_TIME set, which makes the gate print, on stderr, its kernel checks and
    the time and kernel checks of each named part of the command (parts can overlap, as some run side by side).
    Recorded under `parts: LABEL`, apart from the timed runs."""
    if setup:
        setup()
    r = run(["env", "LP_TIME=1"] + cmd)
    text = open(os.path.join(BENCH, "last.out"), errors="replace").read()
    got = {}
    for line in text.splitlines():
        if line.startswith("kernel checks: "):
            got["kernel checks"] = int(line.split(": ")[1])
        elif ": " in line and line.rstrip().endswith(" calls") and ", " in line:
            name, rest = line.split(": ", 1)
            t, c, n = rest.split(", ")
            num, unit = re.fullmatch(r"([0-9.]+)([a-zµ]+)", t).groups()
            sec = float(num) * {"s": 1, "ms": 1e-3, "µs": 1e-6, "ns": 1e-9}[unit]
            got[name] = {"seconds": sec, "checks": int(c.split()[0]), "calls": int(n.split()[0])}
    return record(exp, "parts: " + label, params, 0, r, parts=got)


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


def kernel_on(exp, gdir, params, reps=REPS, explainer=True):
    """`lpk check` on the trunk view, and `lpx check --json` on it and on the view with the invalid contribution."""
    w = os.path.join(gdir, "witness.txt")
    wit = ["--witness", w] if os.path.getsize(w) else []
    view, bad = os.path.join(gdir, "view.lore"), os.path.join(gdir, "view-bad.lore")
    repeat(exp, "lpk check", params, reps, [LPK, "check"] + wit + [view])
    if explainer:
        repeat(exp, "lpx check --json", params, reps, [LPX, "check", "--json"] + wit + [view])
        if os.path.exists(bad):
            repeat(exp, "lpk check bad", params, reps, [LPK, "check"] + wit + [bad])
            repeat(exp, "lpx check --json bad", params, reps, [LPX, "check", "--json"] + wit + [bad])


def ops_on(exp, gdir, meta, wdir, params, reps=REPS, queries=True, bad=True, explainer=True, only_submit=False):
    tmp = wdir + ".tmp"
    ok = os.path.join(gdir, "seq", "ok_0.lore")
    cp = lambda: fresh(wdir, tmp)
    who = meta.get("submit_as", "agent:bench")
    repeat(exp, "check ok", params, reps, [LP, "check", wdir, ok, "--as", who])
    repeat(exp, "submit ok", params, reps, [LP, "submit", tmp, ok, "--as", who], cp)
    if only_submit:
        shutil.rmtree(tmp, ignore_errors=True)
        parts(exp, "check ok", params, [LP, "check", wdir, ok, "--as", who])
        return
    if bad:
        b = os.path.join(gdir, "bad.lore")
        repeat(exp, "submit bad", params, reps, [LP, "submit", tmp, b, "--as", "agent:bench"], cp)
        repeat(exp, "submit bad --json", params, 1, [LP, "submit", tmp, b, "--as", "agent:bench", "--json"], cp)
    if queries:
        for op in ("query", "explain", "brief", "prove"):
            if meta.get(op):
                repeat(exp, op, params, reps, [LP, op, wdir, meta[op]])
    repeat(exp, "replay", params, reps, [LP, "replay", wdir])
    kernel_on(exp, gdir, params, reps, explainer)
    parts(exp, "check ok", params, [LP, "check", wdir, ok, "--as", who])
    if bad:
        parts(exp, "check bad", params, [LP, "check", wdir, os.path.join(gdir, "bad.lore"), "--as", "agent:bench"])
    parts(exp, "replay", params, [LP, "replay", wdir])
    if os.path.exists(tmp):
        shutil.rmtree(tmp)


def exp_ops(reps):
    for persons in [int(x) for x in os.environ.get("PERSONS", "100,1000,10000,100000").split(",")]:
        gdir, meta = gen(f"ops-p{persons}", persons=persons, seq=3)
        params = {"persons": persons, "base_facts": meta["base_facts"]}
        wdir = os.path.join(BENCH, f"w-ops-p{persons}")
        r = init_world("ops", gdir, wdir, params, reps)
        if r["rc"] != 0:
            print("init failed; measuring the kernel alone and stopping the size series", flush=True)
            kernel_on("ops", gdir, params, reps)
            break
        ops_on("ops", gdir, meta, wdir, params, reps)
        shutil.rmtree(wdir)


def exp_log(reps):
    n = int(os.environ.get("LOGN", "1000"))
    gdir, meta = gen("log-p1000", persons=1000, seq=1000)
    marks = {10, 100, 1000}
    first = int(os.environ.get("LOG_FIRST_REP", "0"))     # to run the repetitions as separate invocations
    for rep in range(first, first + reps):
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
                if rep == first and k + 1 < n:
                    parts("log", "check ok", {"submitted": k + 1}, [LP, "check", wdir, os.path.join(gdir, "seq", f"ok_{k + 1}.lore"), "--as", "agent:bench"])
                    parts("log", "replay", {"submitted": k + 1}, [LP, "replay", wdir])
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
                ops_on("mul", gdir, meta, wdir, params, reps, queries=False, bad=False, explainer=False)
            else:
                print(open(os.path.join(BENCH, "last.out")).read()[:1500], flush=True)
            shutil.rmtree(wdir, ignore_errors=True)


def exp_concurrency(reps):
    persons = int(os.environ.get("CONC_PERSONS", "1000"))
    ns = [int(x) for x in os.environ.get("CONC_NS", "8,32,128").split(",")]
    wait = int(os.environ.get("CONC_WAIT", "120"))      # --lock-wait of every submit (the gate's default is 120)
    gdir, meta = gen("log-p1000", persons=1000, seq=1000) if persons == 1000 else gen(f"conc-p{persons}", persons=persons, seq=max(ns))
    base = os.path.join(BENCH, "w-conc-base")
    fresh(None, base)
    assert run([LP, "init", base, os.path.join(gdir, "genesis.lore")])["rc"] == 0
    script = os.path.join(BENCH, "conc.sh")
    with open(script, "w") as f:
        f.write('#!/bin/bash\n# conc.sh WORLD N GENDIR LP: start N submits together, wait, print each exit status\n'
                'w=$1; n=$2; g=$3; lp=$4; wait_s=$5; d=$(mktemp -d "$w.out.XXXXXX")\n'
                'for ((i=0;i<n;i++)); do ( "$lp" submit "$w" "$g/seq/ok_$i.lore" --as agent:bench --lock-wait "$wait_s" > "$d/$i.out" 2>&1; echo $? > "$d/$i.rc" ) & done\n'
                'wait\nfor ((i=0;i<n;i++)); do echo "rc $i $(cat $d/$i.rc)"; done\n'
                'grep -l -i "lock" $d/*.out | sed "s/^/lockmsg /"\ngrep -h -i "lock" $d/*.out | sort | uniq -c | head -5\nrm -rf "$d"\n')
    os.chmod(script, 0o755)
    for n in ns:
        for rep in range(reps):
            w = os.path.join(BENCH, "w-conc")
            fresh(base, w)
            out = os.path.join(BENCH, "conc.out")
            r = run([script, w, str(n), gdir, LP, str(wait)], out=out)
            text = open(out).read()
            rcs = [int(l.split()[2]) for l in text.splitlines() if l.startswith("rc ")]
            entries = len(os.listdir(os.path.join(w, "log")))
            lock_msgs = [l for l in text.splitlines() if not l.startswith(("rc ", "lockmsg "))]
            record("conc", f"{n} submits", {"n": n, "persons": persons, "wait": wait}, rep, r, accepted=rcs.count(0), failed=len(rcs) - rcs.count(0),
                   rcs=sorted(set(rcs)), log_entries=entries, per_s=round(n / r["wall"], 2), lock_msgs=lock_msgs)
            if rep == 0:        # the replay afterwards is a check that the log is intact; once per group
                replay = run([LP, "replay", w])
                record("conc", f"replay after {n}", {"n": n, "persons": persons, "wait": wait}, rep, replay)
    shutil.rmtree(os.path.join(BENCH, "w-conc"), ignore_errors=True)
    shutil.rmtree(base, ignore_errors=True)


def exp_worst(reps):
    for name, kw in (("worst-chain", {"chain": 5000}), ("worst-rulers", {"rulers": 20000})):
        gdir, meta = gen(name, **kw)
        params = {"world": name, **kw}
        wdir = os.path.join(BENCH, "w-" + name)
        r = init_world("worst", gdir, wdir, params, reps)
        if r["rc"] != 0:
            for rep in range(reps):
                record("worst", "lpk check", params, rep, run([LPK, "check", os.path.join(gdir, "view.lore")]))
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


def exp_rulers_submit(reps):
    """`check ok` and `submit ok` alone on the many-rulers worlds (the worst case's and the series')."""
    for n in [int(x) for x in os.environ.get("RULERS", "20000,5000,10000,40000").split(",")]:
        exp, name = ("worst", "worst-rulers") if n == 20000 and os.environ.get("WORST", "1") == "1" else ("rulers", f"rulers-{n}")
        gdir, meta = gen(name, rulers=n)
        params = {"world": name, "rulers": n} if exp == "worst" else {"world": "rulers", "rulers": n}
        wdir = os.path.join(BENCH, f"w-rs-{n}")
        fresh(None, wdir)
        if run([LP, "init", wdir, os.path.join(gdir, "genesis.lore")])["rc"] == 0:
            ops_on(exp, gdir, meta, wdir, params, reps, only_submit=True)
        shutil.rmtree(wdir, ignore_errors=True)


def exp_rulers(reps):
    """The many-rulers world at sizes around the gate's work budget."""
    for n in [int(x) for x in os.environ.get("RULERS", "5000,10000,14000,16000").split(",")]:
        gdir, meta = gen(f"rulers-{n}", rulers=n)
        params = {"world": "rulers", "rulers": n}
        wdir = os.path.join(BENCH, f"w-rulers-{n}")
        r = init_world("rulers", gdir, wdir, params, reps)
        if r["rc"] == 0:
            ops_on("rulers", gdir, meta, wdir, params, reps, queries=False, bad=False, explainer=False)
        else:
            repeat("rulers", "lpk check", params, reps, [LPK, "check", os.path.join(gdir, "view.lore")])
        shutil.rmtree(wdir, ignore_errors=True)


def exp_choices(reps):
    """Choices at about 10^4 facts: 1, 10, 100 and 1,000 combinations, touching one predicate (`one`) or the
    predicate most rules depend on (`wide`); then the same with an `unreachable` statement that rules out half."""
    modes = os.environ.get("MODES", "one,wide").split(",")
    combos = [int(x) for x in os.environ.get("COMBOS", "1,10,100,1000").split(",")]
    cases = [(m, c, 0) for m in modes for c in combos] + [(m, c, 1) for m in modes for c in combos if c >= 100]
    for mode, c, half in cases:
        name = f"ch-{mode}-{c}-u{half}"
        gdir, meta = gen(name, persons=1000, seq=3, choices=c, choice_mode=mode, unreachable_half=half)
        params = {"mode": mode, "combos": c, "unreachable_half": half}
        wdir = os.path.join(BENCH, "w-" + name)
        r = init_world("choices", gdir, wdir, params, reps)
        if r["rc"] == 0:
            tmp = wdir + ".tmp"
            ok = os.path.join(gdir, "seq", "ok_0.lore")
            repeat("choices", "check ok", params, reps, [LP, "check", wdir, ok, "--as", "agent:bench"])
            repeat("choices", "submit ok", params, reps, [LP, "submit", tmp, ok, "--as", "agent:bench"], lambda: fresh(wdir, tmp))
            repeat("choices", "query", params, reps, [LP, "query", wdir, meta["query_choice"]])
            parts("choices", "check ok", params, [LP, "check", wdir, ok, "--as", "agent:bench"])
            kernel_on("choices", gdir, params, reps, explainer=False)
            shutil.rmtree(tmp, ignore_errors=True)
        shutil.rmtree(wdir, ignore_errors=True)


def exp_accounts(reps):
    """`accounts` on one dispute of 4, 8 and 16 claim sets (each clashes with the next), at about 10^4 facts."""
    # ACC_CLOSURES=0: no closures in the world. With the default ten closures over `member`, which the dispute's
    # claim sets state, the gate must try every subset and computes families only up to 10 claim sets.
    closures = int(os.environ.get("ACC_CLOSURES", "10"))
    for n in [int(x) for x in os.environ.get("DISPUTE", "4,8,16").split(",")]:
        gdir, meta = gen(f"acc-{n}" + ("" if closures == 10 else f"-z{closures}"), persons=1000, seq=3, dispute=n, claim_facts=0, closures=closures)
        params = {"claim_sets": n} if closures == 10 else {"claim_sets": n, "closures": closures}
        wdir = os.path.join(BENCH, f"w-acc-{n}")
        r = init_world("accounts", gdir, wdir, params, reps)
        if r["rc"] == 0:
            repeat("accounts", "accounts", params, reps, [LP, "accounts", wdir])
            tmp = wdir + ".tmp"
            repeat("accounts", "submit ok", params, reps, [LP, "submit", tmp, os.path.join(gdir, "seq", "ok_0.lore"), "--as", "agent:bench"], lambda: fresh(wdir, tmp))
            shutil.rmtree(tmp, ignore_errors=True)
        shutil.rmtree(wdir, ignore_errors=True)


def exp_merged(reps):
    """A merged continuity over 3 and over 7 strands, against the same strands without it, at about 10^4 facts."""
    for k in [int(x) for x in os.environ.get("STRANDS", "3,7").split(",")]:
        for merged in (0, 1):
            gdir, meta = gen(f"mg-{k}-{merged}", persons=1000, seq=3, strands=k, merged=merged)
            params = {"strands": k, "merged": merged}
            wdir = os.path.join(BENCH, f"w-mg-{k}-{merged}")
            r = init_world("merged", gdir, wdir, params, reps)
            if r["rc"] != 0:
                continue
            tmp = wdir + ".tmp"
            ok = os.path.join(gdir, "seq", "ok_0.lore")
            repeat("merged", "check ok", params, reps, [LP, "check", wdir, ok, "--as", "agent:bench"])
            repeat("merged", "submit ok", params, reps, [LP, "submit", tmp, ok, "--as", "agent:bench"], lambda: fresh(wdir, tmp))
            if merged:
                repeat("merged", "strands", params, reps, [LP, "strands", wdir, "after", meta["strands_query"]])
            repeat("merged", "replay", params, reps, [LP, "replay", wdir])
            shutil.rmtree(tmp, ignore_errors=True)
            shutil.rmtree(wdir, ignore_errors=True)


def exp_upgrade(reps):
    """Replay of a world written by an older gate in the old log format (format 1), read-only, after
    `replay --write --upgrade`, and of a native world with the same entries written by the build measured."""
    assert OLD_LP, "set OLD_LOREPROOF_BIN to a gate that writes format 1"
    gdir, meta = gen("log-p1000", persons=1000, seq=1000)
    for n in [int(x) for x in os.environ.get("UPGRADE_NS", "10,100").split(",")]:
        params = {"submitted": n, "entries": n + 1}
        worlds = {}
        for tag, lp in (("old", os.path.abspath(OLD_LP)), ("native", LP)):
            wdir = os.path.join(BENCH, f"w-up-{tag}-{n}")
            fresh(None, wdir)
            assert run([lp, "init", wdir, os.path.join(gdir, "genesis.lore")])["rc"] == 0
            for k in range(n):
                r = run([lp, "submit", wdir, os.path.join(gdir, "seq", f"ok_{k}.lore"), "--as", "agent:bench"])
                assert r["rc"] == 0 and r["verdict"] == "ACCEPTED", (tag, k, r)
            worlds[tag] = wdir
        old, native = worlds["old"], worlds["native"]
        repeat("upgrade", "replay format 1 (read-only)", params, reps, [LP, "replay", old])
        up = old + ".up"
        repeat("upgrade", "replay --write --upgrade", params, reps, [LP, "replay", up, "--write", "--upgrade"], lambda: fresh(old, up))
        repeat("upgrade", "replay upgraded", params, reps, [LP, "replay", up])
        repeat("upgrade", "replay native", params, reps, [LP, "replay", native])
        for d in (old, up, native):
            shutil.rmtree(d, ignore_errors=True)


def exp_opsparts(reps):
    """Only the LP_TIME breakdowns of section 1 (for a run of `ops` made before they were part of it)."""
    for persons in [int(x) for x in os.environ.get("PERSONS", "100,1000,10000").split(",")]:
        gdir, meta = gen(f"ops-p{persons}", persons=persons, seq=3)
        params = {"persons": persons, "base_facts": meta["base_facts"]}
        wdir = os.path.join(BENCH, f"w-ops-p{persons}")
        fresh(None, wdir)
        assert run([LP, "init", wdir, os.path.join(gdir, "genesis.lore")])["rc"] == 0
        ok = os.path.join(gdir, "seq", "ok_0.lore")
        parts("ops", "check ok", params, [LP, "check", wdir, ok, "--as", "agent:bench"])
        parts("ops", "check bad", params, [LP, "check", wdir, os.path.join(gdir, "bad.lore"), "--as", "agent:bench"])
        parts("ops", "replay", params, [LP, "replay", wdir])
        shutil.rmtree(wdir)


def exp_cores(reps):
    """`check ok`, `submit ok` and `replay` with the gate held to one core (`taskset -c 0`): the gate sizes its pool
    of parallel workers, at most eight, from the cores it may use, so this shows what the parallel work costs in memory
    and buys in time."""
    for persons in [int(x) for x in os.environ.get("PERSONS", "1000,10000").split(",")]:
        gdir, meta = gen(f"ops-p{persons}", persons=persons, seq=3)
        params = {"persons": persons, "base_facts": meta["base_facts"], "cores": 1}
        wdir = os.path.join(BENCH, f"w-cores-p{persons}")
        fresh(None, wdir)
        assert run([LP, "init", wdir, os.path.join(gdir, "genesis.lore")])["rc"] == 0
        ok = os.path.join(gdir, "seq", "ok_0.lore")
        one = ["taskset", "-c", "0"]
        repeat("cores", "check ok", params, reps, one + [LP, "check", wdir, ok, "--as", "agent:bench"])
        tmp = wdir + ".tmp"
        repeat("cores", "submit ok", params, reps, one + [LP, "submit", tmp, ok, "--as", "agent:bench"], lambda: fresh(wdir, tmp))
        repeat("cores", "replay", params, reps, one + [LP, "replay", wdir])
        for d in (wdir, tmp):
            shutil.rmtree(d, ignore_errors=True)


def exp_explainer(reps):
    """`lpk check` against `lpx check --json` on kernel views of the synthetic world with K injected cases of all ten
    violations (12 violations per case), at about 10^4 and 10^5 facts: what an explanation costs."""
    for scale in os.environ.get("SCALES", "m,l").split(","):
        for k in [int(x) for x in os.environ.get("INJECT", "0,10,100,1000").split(",")]:
            d = os.path.join(BENCH, f"syn-{scale}-k{k}")
            view = d + ".lore"
            if not os.path.exists(view):
                subprocess.run([sys.executable, os.path.join(HERE, "synthetic", "gen.py"), "--scale", scale, "--inject", str(k), "--out", d], check=True, stdout=subprocess.DEVNULL)
                subprocess.run([sys.executable, os.path.join(ROOT, "kernel", "bench", "tsv_to_lore.py"), "convert", d, view], check=True)
            params = {"scale": scale, "injected": k, "violations": 12 * k}
            repeat("explainer", "lpk check", params, reps, [LPK, "check", view])
            repeat("explainer", "lpx check --json", params, reps, [LPX, "check", "--json", view])


if __name__ == "__main__":
    os.makedirs(BENCH, exist_ok=True)
    exp = sys.argv[1]
    reps = int(sys.argv[sys.argv.index("--reps") + 1]) if "--reps" in sys.argv else REPS
    {"ops": exp_ops, "log": exp_log, "multipliers": exp_multipliers, "concurrency": exp_concurrency, "worst": exp_worst,
     "rulers": exp_rulers, "choices": exp_choices, "accounts": exp_accounts, "merged": exp_merged, "upgrade": exp_upgrade,
     "explainer": exp_explainer, "opsparts": exp_opsparts, "rulers_submit": exp_rulers_submit,
     "cores": exp_cores}[exp](reps)
