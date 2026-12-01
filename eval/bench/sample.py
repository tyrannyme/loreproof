#!/usr/bin/env python3
"""A poor man's sampling profiler (no perf on this machine): runs a command under the same caps as bench.py and
takes a stack with eu-stack every INTERVAL seconds, then reports, for chosen gate and kernel functions, the share
of samples whose stack contains them (inclusive), and the most common innermost gate/kernel frames.

    sample.py [--interval 0.05] [--out FILE.json] -- CMD...

Sampling stops the process briefly, so a profiled run is slower than a measured one; only the shares are used.
"""
import collections
import json
import re
import subprocess
import sys
import time

MARKERS = [
    "loreproof::store::Store::load", "loreproof::store::Store::replay", "loreproof::store::Store::append",
    "loreproof::store::Store::lock", "loreproof::pipeline::run", "loreproof::pipeline::eval_cont", "loreproof::pipeline::load",
    "loreproof::search::Search::run", "loreproof::search::Graph::solve", "loreproof::just::check", "loreproof::just::justify",
    "loreproof::claims::statuses", "loreproof::claims::hypothetical", "loreproof::prover::certificate",
    "loreproof::report::diagnose", "loreproof::query::why_not_lines", "loreproof::canon::Canon::build", "loreproof::canon::Canon::apply",
    "loreproof::authority::classify", "loreproof::contrib::parse", "loreproof_kernel::load", "loreproof_kernel::check",
    "loreproof_kernel::verify", "loreproof_kernel::eval", "loreproof_kernel::syntax", "loreproof_kernel::justify",
    "serde_json", "sha2", "loreproof::store::state_json", "loreproof::store::Store::state_file",
]


def frames(text):
    out = []
    for line in text.splitlines():
        m = re.match(r"#\d+\s+0x[0-9a-f]+\s+(.*)$", line.strip())
        if m:
            out.append(m.group(1))
    return out


def main():
    argv = sys.argv[1:]
    interval, outp = 0.05, None
    while argv and argv[0] != "--":
        if argv[0] == "--interval":
            interval = float(argv[1]); argv = argv[2:]
        elif argv[0] == "--out":
            outp = argv[1]; argv = argv[2:]
        else:
            sys.exit(__doc__)
    cmd = argv[1:]
    p = subprocess.Popen(["bash", "-c", 'ulimit -v 12000000; exec nice -n 19 timeout 600 "$@"', "s", *cmd], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(0.02)
    # bash execs nice, which execs timeout, which forks the command: find the child of timeout.
    samples, incl, inner = 0, collections.Counter(), collections.Counter()
    t0 = time.time()
    target = None
    stacks = []
    while p.poll() is None:
        if target is None:
            r = subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True)
            target = r.stdout.split()[0] if r.stdout.split() else None
            if target is None:
                time.sleep(0.005)
                continue
        r = subprocess.run(["eu-stack", "-p", target], capture_output=True, text=True)
        fs = frames(r.stdout)
        if fs:
            stacks.append(fs)
        time.sleep(interval)
    names = sorted({f for st in stacks for f in st})
    dem = subprocess.run(["c++filt"], input="\n".join(names), capture_output=True, text=True).stdout.splitlines()
    clean = {n: re.sub(r"\[[0-9a-f]+\]|[<>]", "", d) for n, d in zip(names, dem)}
    for st in stacks:
        fs = [clean.get(f, f) for f in st]
        samples += 1
        joined = "\n".join(fs)
        for mk in MARKERS:
            if mk in joined:
                incl[mk] += 1
        own = next((f for f in fs if "loreproof" in f), fs[0])
        inner[own[:140]] += 1
    res = {"cmd": cmd, "wall": round(time.time() - t0, 2), "samples": samples,
           "inclusive": {k: round(v / samples, 3) for k, v in incl.most_common()} if samples else {},
           "innermost": [(k, round(v / samples, 3)) for k, v in inner.most_common(15)] if samples else []}
    text = json.dumps(res, indent=1)
    if outp:
        with open(outp, "w") as f:
            f.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
