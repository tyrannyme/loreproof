#!/usr/bin/env python3
"""A poor man's sampling profiler (no perf on this machine): runs a command under the same caps as bench.py and
takes a stack of every thread with eu-stack every INTERVAL seconds, then reports, for each gate, kernel and explainer
module and function, the share of samples in which some thread's stack contains it (inclusive), and the most
common innermost gate/kernel frames.

    sample.py [--interval 0.05] [--out FILE.json] -- CMD...

Sampling stops the process briefly, so a profiled run is slower than a measured one; only the shares are used.
"""
import collections
import json
import re
import subprocess
import sys
import time

# Inclusive shares are reported per module (`loreproof::claims`, `loreproof_kernel::eval`, ...) and per function, for
# every gate, kernel and explainer function seen; a stack counts once per module and once per function.
CRATES = ("loreproof::", "loreproof_kernel::", "loreproof_explain::", "lpx::", "lpk::", "rayon", "std::thread")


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
    mods, funcs = collections.Counter(), collections.Counter()
    for st in stacks:
        fs = [clean.get(f, f) for f in st]
        samples += 1
        seen_m, seen_f = set(), set()
        for f in fs:
            name = re.sub(r"\s*\(.*$|::h[0-9a-f]{16}$", "", f)
            if not any(name.startswith(c) or ("<" + c) in name for c in CRATES):
                continue
            parts = name.split("::")
            seen_m.add("::".join(parts[:2]))
            seen_f.add(name[:120])
        for m in seen_m:
            mods[m] += 1
        for f in seen_f:
            funcs[f] += 1
        own = next((f for f in fs if "loreproof" in f), fs[0])
        inner[own[:140]] += 1
    res = {"cmd": cmd, "wall": round(time.time() - t0, 2), "samples": samples,
           "modules": {k: round(v / samples, 3) for k, v in mods.most_common()} if samples else {},
           "functions": {k: round(v / samples, 3) for k, v in funcs.most_common(40)} if samples else {},
           "innermost": [(k, round(v / samples, 3)) for k, v in inner.most_common(15)] if samples else []}
    text = json.dumps(res, indent=1)
    if outp:
        with open(outp, "w") as f:
            f.write(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
