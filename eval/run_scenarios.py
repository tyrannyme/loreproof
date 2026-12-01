#!/usr/bin/env python3
"""Apply the Loreproof milestone-1 scenarios in order and compare each verdict with its expectation.

Builds a fresh world under runs/ from worlds/ondermere/genesis.lore, applies eval/scenarios/NN-*/
in numeric order with the given `loreproof` binary, compares the program's --json output with the
expectations in each scenario.txt (format: eval/scenarios/README.md), prints a results table and
writes it as JSON under runs/, then runs `loreproof replay` and reports whether the state was
reproduced. Exits 0 when every row matches, replay reproduces the state and the concurrency test passes;
1 otherwise. Standard library only.
"""

import argparse
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DEFAULT_BIN = REPO / "target" / "release" / "loreproof"
GENESIS = REPO / "worlds" / "ondermere" / "genesis.lore"
SCENARIOS = REPO / "eval" / "scenarios"

HEADER_KEYS = {
    "title", "submitter", "role", "category", "tests", "depends", "kind", "file",
    "known-difference", "corrected", "note", "a", "b",
}
CHECK_KEYS = {
    "expect", "class", "responsible", "violation", "constraint", "constraint-any", "open-absence",
    "expectation", "expectation-failure", "proof-failure", "claim", "narrowing", "problem", "stale",
    "quarantined", "restored", "entry-status", "feasible", "witness", "contains", "lacks", "attest",
    "claim-same",
}


def norm(s):
    return re.sub(r"\s+", "", s).rstrip(".")


# ---------------------------------------------------------------- scenario files


def parse_scenario(path):
    """Return (header, groups). groups is a list of (order_or_None, [step, ...]);
    a step is {"cmd": str, "args": str, "checks": [(key, value), ...]}."""
    header = {}
    groups = [[None, []]]
    current = None
    for lineno, raw in enumerate(path.read_text().splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if ":" not in line:
            raise ValueError(f"{path}:{lineno}: expected 'key: value'")
        key, value = (part.strip() for part in line.split(":", 1))
        if key == "order":
            groups.append([value, []])
            current = None
        elif key == "step":
            cmd, _, args = value.partition(" ")
            current = {"cmd": cmd, "args": args.strip(), "checks": []}
            groups[-1][1].append(current)
        elif key in CHECK_KEYS:
            if current is None:  # expectations of the implicit submission
                current = {"cmd": "submit", "args": "", "checks": [], "implicit": True}
                groups[-1][1].append(current)
            current["checks"].append((key, value))
        elif key in HEADER_KEYS and not any(g[1] for g in groups):
            header.setdefault(key, []).append(value)
        else:
            raise ValueError(f"{path}:{lineno}: unknown or misplaced key {key!r}")
    groups = [(o, s) for o, s in groups if s or o is not None]
    return header, groups


def h1(header, key, default=None):
    return header.get(key, [default])[0]


# ---------------------------------------------------------------- running the program


class Runner:
    def __init__(self, binary, out):
        self.binary = str(binary)
        self.out = out
        self.counter = 0
        self.outputs = out / "outputs"
        self.outputs.mkdir(parents=True, exist_ok=True)

    def run(self, label, *args):
        """Run loreproof under the machine rules; return (exit, parsed JSON or None, text, seconds)."""
        cmd = [self.binary, *[str(a) for a in args], "--json"]
        wrapped = ["bash", "-c", '( ulimit -v 4000000; nice -n 19 timeout 120 "$@" )', "_", *cmd]
        start = time.monotonic()
        proc = subprocess.run(wrapped, capture_output=True, text=True)
        seconds = time.monotonic() - start
        text = proc.stdout
        try:
            data = json.loads(text) if text.strip() else None
        except json.JSONDecodeError:
            data = None
        self.counter += 1
        log = self.outputs / f"{self.counter:04d}-{label}.json"
        log.write_text(json.dumps({"cmd": cmd[1:], "exit": proc.returncode, "seconds": round(seconds, 3),
                                   "stderr": proc.stderr, "stdout": data if data is not None else text},
                                  indent=1))
        return proc.returncode, data, text + proc.stderr, seconds


# ---------------------------------------------------------------- checks


def entries_of(items):
    found = set()
    for item in items or []:
        if isinstance(item, int):
            found.add(item)
        elif isinstance(item, str) and item.isdigit():
            found.add(int(item))
        elif isinstance(item, dict) and "entry" in item:
            try:
                found.add(int(item["entry"]))
            except (TypeError, ValueError):
                pass
    return found


def attrs_of(text):
    """'ATOM k=v k=v' -> (ATOM, {k: v})"""
    parts = text.split()
    head, attrs = [], {}
    for p in parts:
        if "=" in p and re.match(r"^[a-z_]+=", p):
            k, v = p.split("=", 1)
            attrs[k] = v
        else:
            head.append(p)
    return " ".join(head), attrs


def violation_matches(v, attrs):
    for k, want in attrs.items():
        if k == "wd":
            got = str(v.get("witness_dependent")).lower()
        else:
            got = str(v.get(k))
        if got != want:
            return False, f"{k}={got}"
    return True, ""


def walk(node):
    if isinstance(node, dict):
        yield node
        for v in node.values():
            yield from walk(v)
    elif isinstance(node, list):
        for v in node:
            yield from walk(v)


def actual_decision(step, code, data):
    if step["cmd"] == "review":
        # `review ... reject` exits 1 with decision "rejected"; only a missing decision is a refusal
        if not isinstance(data, dict) or "error" in data or "decision" not in data:
            return "refused"
    if not isinstance(data, dict):
        return f"error(exit {code})"
    if "error" in data and "decision" not in data:
        return "refused" if step["cmd"] == "review" else f"error(exit {code})"
    decision = data.get("decision", f"error(exit {code})")
    if decision == "pending":
        return {"B": "pending-steward", "C": "pending-owner"}.get(data.get("class"), f"pending-{data.get('class')}")
    return decision


class Context:
    def __init__(self, runner, world):
        self.runner = runner
        self.world = world
        self.entry = {"genesis": 1}  # scenario number -> log entry

    def status(self, label):
        _, data, _, secs = self.runner.run(label + "-status", "status", self.world)
        return (data or {}).get("state", {}), secs

    def stored_witness(self):
        """The stored witness per continuity, read from the head entry's verdict.json (system-spec
        5.3: no command may print it; the verdict is the audit record). Falls back to `status`."""
        logs = sorted((self.world / "log").glob("[0-9]*/verdict.json"))
        if logs:
            v = json.loads(logs[-1].read_text())
            found = {c.get("continuity"): c.get("witness") for c in v.get("continuities", []) or []
                     if isinstance(c, dict) and c.get("witness") is not None}
            if found:
                return found
        state, _ = self.status("witness")
        return state.get("witness", {})

    def ref(self, token):
        token = token.lstrip("@")
        return self.entry.get(token)


def evaluate(ctx, step, code, data, text, label):
    """Return (actual decision, [failure strings], extra seconds)."""
    fails = []
    extra = 0.0
    state = None
    decision = actual_decision(step, code, data)
    d = data if isinstance(data, dict) else {}
    violations = d.get("violations", []) or []
    blob = text

    def need_state():
        nonlocal state, extra
        if state is None:
            state, secs = ctx.status(label)
            extra += secs
        return state

    for key, value in step["checks"]:
        ok, why = True, ""
        if key == "expect":
            ok = decision == value
            why = f"got {decision}"
        elif key == "class":
            ok = d.get("class") == value
            why = f"got {d.get('class')}"
        elif key == "responsible":
            cls, stmt = value.split(" ", 1)
            reasons = d.get("class_reasons", []) or []
            ok = any(r.get("class") == cls and norm(r.get("statement", "")) == norm(stmt) for r in reasons)
            why = "reasons: " + "; ".join(f"{r.get('class')} {r.get('statement')}" for r in reasons
                                          if r.get("class") != "A")[:300]
        elif key == "violation":
            atom, attrs = attrs_of(value)
            cands = [v for v in violations if norm(v.get("violation", "")) == norm(atom)]
            if not cands:
                ok, why = False, "absent; got " + ", ".join(
                    f"{v.get('violation')}[{v.get('continuity')}]" for v in violations)[:300]
            else:
                res = [violation_matches(v, attrs) for v in cands]
                ok = any(r[0] for r in res)
                why = "; ".join(r[1] for r in res)
        elif key in ("constraint", "constraint-any"):
            names, attrs = attrs_of(value)
            names = set(names.split("|"))
            cands = [v for v in violations if v.get("constraint") in names]
            if not cands:
                ok, why = False, "absent; got " + ", ".join(
                    f"{v.get('violation')}[{v.get('continuity')}]" for v in violations)[:300]
            else:
                res = [violation_matches(v, attrs) for v in cands]
                ok = any(r[0] for r in res)
                why = "; ".join(f"{v.get('violation')} {r[1]}" for v, r in zip(cands, res))
        elif key == "open-absence":
            ok = any(norm(value) in {norm(a) for a in v.get("open_absences", []) or []} for v in violations)
            why = "open absences: " + ", ".join(a for v in violations for a in v.get("open_absences", []) or [])[:300]
        elif key in ("expectation", "expectation-failure"):
            atom, attrs = attrs_of(value)
            exps = [e for e in d.get("expectations", []) or []
                    if norm(e.get("expectation", "")) == norm(atom)]
            if key == "expectation":
                if not exps:
                    ok, why = False, "expectation not reported"
                else:
                    e = exps[-1]
                    for k, want in attrs.items():
                        got = str(e.get(k)).lower() if k == "holds" else str(e.get(k))
                        if got != want:
                            ok, why = False, f"{k}={got}"
            else:
                failed = [e for e in exps if e.get("holds") is False]
                by_violation = any(str(v.get("constraint", "")).startswith("expect") for v in violations)
                ok = bool(failed) or by_violation
                why = "no failed expectation reported"
        elif key == "proof-failure":
            name, attrs = attrs_of(value)
            pf = json.dumps(d.get("proof_failures", []))
            ok = name in pf and ("step" not in attrs or re.search(r"step\W{0,3}" + attrs["step"] + r"\b", pf))
            ok = bool(ok)
            why = pf[:300]
        elif key == "claim":
            parts = value.split()
            cset, fact = parts[0], parts[1]
            _, attrs = attrs_of(" ".join(parts[2:]))
            cont = attrs.pop("continuity", "trunk")
            hang = attrs.pop("hangs_on", None)
            # a `status` step reports every claim set under state.claims
            claims = d.get("claims") or (d.get("state") or {}).get("claims") or []
            facts = [f for c in claims if c.get("claim_set") == cset
                     and c.get("continuity") == cont for f in c.get("facts", [])
                     if norm(f.get("fact", "")) == norm(fact)]
            if not facts:
                ok, why = False, "claim fact not reported"
            else:
                f = facts[-1]
                for k, want in attrs.items():
                    if str(f.get(k)) != want:
                        ok, why = False, f"{k}={f.get(k)} ({f.get('note')})"
                if hang and hang not in (f.get("hangs_on") or []):
                    ok, why = False, f"hangs_on={f.get('hangs_on')} ({f.get('note')})"
        elif key == "claim-same":
            cset, cont, f1, f2 = value.split()
            claims = d.get("claims") or (d.get("state") or {}).get("claims") or []
            found = {norm(f.get("fact", "")): {k: v for k, v in f.items() if k != "fact"}
                     for c in claims if c.get("claim_set") == cset and c.get("continuity") == cont
                     for f in c.get("facts", [])}
            a, b = found.get(norm(f1)), found.get(norm(f2))
            ok = a is not None and a == b
            why = f"{f1}: {a} / {f2}: {b}"
        elif key == "narrowing":
            nb = json.dumps(d.get("narrowing", []))
            ok = all(tok in nb for tok in value.split())
            why = nb[:300]
        elif key == "problem":
            pb = (json.dumps(d.get("problems", [])) + json.dumps(d.get("error", "")) +
                  ("" if d else text)).lower()
            ok = value.lower() in pb
            why = pb[:300]
        elif key in ("stale", "quarantined", "restored"):
            want = ctx.ref(value)
            got = entries_of(d.get(key, []))
            ok = want is not None and want in got
            why = f"{key}={sorted(got)}, want entry {want}"
        elif key == "entry-status":
            ref, want = value.split()
            e = ctx.ref(ref)
            st = need_state()
            got = next((x.get("status") for x in st.get("entries", []) if x.get("entry") == e), None)
            ok = got == want
            why = f"entry {e} is {got}"
        elif key == "feasible":
            parts = value.split()
            cont, unk, names = parts[0], parts[1], set(parts[2:])
            got = set(need_state().get("feasible", {}).get(cont, {}).get(unk, []))
            ok = got == names
            why = f"feasible {sorted(got)}"
        elif key == "witness":
            cont, unk, op, want = value.split()
            got = (ctx.stored_witness().get(cont) or {}).get(unk)
            try:
                g, w = int(got), int(want)
                ok = {"=": g == w, "<=": g <= w, ">=": g >= w}[op]
            except (TypeError, ValueError):
                ok = op == "=" and got == want
            why = f"{unk} = {got}"
        elif key == "contains":
            ok = value in blob
            why = "not in output"
        elif key == "lacks":
            ok = value not in blob
            why = "present in output"
        elif key == "attest":
            fact, want = value.rsplit(" ", 1)
            ok = False
            seen = []
            for node in walk(data):
                strings = [v for v in node.values() if isinstance(v, str)]
                if any(norm(s) == norm(fact) for s in strings):
                    seen.append(",".join(s for s in strings if norm(s) != norm(fact)))
                    if want in strings:
                        ok = True
            why = f"reported as {seen}" if seen else "fact not reported"
        if not ok:
            fails.append(f"{key}: {value} -- {why}")
    return decision, fails, extra


# ---------------------------------------------------------------- applying scenarios


def prepare(src_dir, rel_file, dest_dir, ctx, head):
    """Copy a scenario's files to dest_dir, substituting {HEAD} and {ENTRY:NN}; return the contribution path."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    for item in src_dir.iterdir():
        target = dest_dir / item.name
        if item.is_dir():
            if target.exists():
                shutil.rmtree(target)
            shutil.copytree(item, target)
        else:
            shutil.copy2(item, target)
    src = (src_dir / rel_file).resolve()
    text = src.read_text()
    text = text.replace("{HEAD}", str(head))

    def entry(m):
        e = ctx.entry.get(m.group(1))
        return str(e) if e is not None else "0"

    text = re.sub(r"\{ENTRY:(\d+)\}", entry, text)
    out = dest_dir / (src.name if src.parent == src_dir.resolve() else f"{src.parent.name}--{src.name}")
    out.write_text(text)
    return out


def opt(args, name):
    m = re.search(r"--" + name + r"\s+(\S+)", args)
    return m.group(1) if m else None


def run_steps(ctx, num, slug, src_dir, header, steps, files, work, label):
    """Run the steps of one scenario (or one order of a pair). Returns a result dict."""
    pending_id = None
    step_results = []
    seconds = 0.0
    decisions_ok = True
    for i, step in enumerate(steps):
        cmd, args = step["cmd"], step["args"]
        lab = f"{label}-{i}-{cmd}"
        if cmd == "submit":
            if step.get("implicit"):
                rel, who = h1(header, "file", "contribution.lore"), h1(header, "submitter")
            else:
                rel, who = files[args.split()[0]]
            state, s = ctx.status(lab + "-head")
            seconds += s
            path = prepare(src_dir, rel, work, ctx, state.get("head"))
            code, data, text, s = ctx.runner.run(lab, "submit", ctx.world, path, "--as", who)
            seconds += s
            if isinstance(data, dict):
                if data.get("decision") == "accepted" and data.get("entry"):
                    ctx.entry[num] = int(data["entry"])
                pending_id = data.get("pending_id", pending_id)
        elif cmd == "check":
            rel = args.split()[0]
            who = opt(args, "as") or h1(header, "submitter")
            state, s = ctx.status(lab + "-head")
            seconds += s
            path = prepare((src_dir / rel).parent.resolve(), Path(rel).name, work / f"check-{i}", ctx,
                           state.get("head"))
            code, data, text, s = ctx.runner.run(lab, "check", ctx.world, path, "--as", who)
            seconds += s
        elif cmd == "review":
            verdict = args.split()[0]
            who = opt(args, "as")
            note = re.search(r"--note\s+(.*)$", args)
            if pending_id is None:
                code, data, text, s = 2, {"error": "no pending id from the submission"}, "", 0.0
            else:
                extra = ["--note", note.group(1)] if note else []
                code, data, text, s = ctx.runner.run(lab, "review", ctx.world, pending_id, "--as", who,
                                                     verdict, *extra)
            seconds += s
            if isinstance(data, dict) and data.get("decision") == "accepted" and data.get("entry"):
                ctx.entry[num] = int(data["entry"])
        elif cmd == "review-packet":
            code, data, text, s = ctx.runner.run(lab, "review-packet", ctx.world, pending_id or "none")
            seconds += s
        elif cmd == "repair-plan":
            e = ctx.ref(args.split()[0])
            code, data, text, s = ctx.runner.run(lab, "repair-plan", ctx.world, e if e else 0)
            seconds += s
        elif cmd == "attest":
            parts = args.split()
            e = ctx.ref(parts[0])
            who = opt(args, "as")
            claims = (src_dir / parts[2]).resolve()
            code, data, text, s = ctx.runner.run(lab, "attest", ctx.world, e if e else 0, "--artifact", parts[1],
                                                 "--claims", claims, "--as", who)
            seconds += s
        elif cmd == "status":
            code, data, text, s = ctx.runner.run(lab, "status", ctx.world)
            seconds += s
        else:
            raise ValueError(f"unknown step {cmd}")
        decision, fails, extra = evaluate(ctx, step, code, data, text, lab)
        seconds += extra
        expected = next((v for k, v in step["checks"] if k == "expect"), None)
        if expected is not None and decision != expected:
            decisions_ok = False
        step_results.append({"step": f"{cmd} {args}".strip(), "expected": expected,
                             "actual": decision if expected is not None or cmd in ("submit", "check", "review")
                             else "-", "failures": fails})
    return {"steps": step_results, "seconds": seconds, "decisions_ok": decisions_ok}


def summary(steps, field):
    return " > ".join(s[field] for s in steps if s[field] not in (None, "-")) or "-"


# ---------------------------------------------------------------- concurrency test

# Contributions submitted all at once to one fresh world (each valid alone against genesis).
# Singles are also compatible with each other; each pair is inconsistent together, so exactly one
# side of each pair can be accepted, whichever is applied first.
CONC_SINGLES = [
    ("01-maren-dunn/contribution.lore", "agent:mira"),
    ("05-odile-harbor-reeve/contribution.lore", "agent:tobi"),
    ("06-piers-tells-lys/contribution.lore", "agent:renna"),
    ("10-ferry-compact/contribution.lore", "agent:quill"),
    ("12-corvin-child-eda/contribution.lore", "agent:renna"),
    ("14-reed-moot-wren-parent/contribution.lore", "agent:juno"),
    ("21-dace-attunes-corin/contribution.lore", "agent:juno"),
    ("26-ledger-loan-one-year/contribution.lore", "agent:renna"),
]
CONC_PAIRS = [
    ("talia-feast", ("68-pair-talia-and-feast/a.lore", "agent:oskar"), ("68-pair-talia-and-feast/b.lore", "agent:pip")),
    ("branch-clapper", ("69-pair-branch-clapper/a.lore", "agent:mira"), ("69-pair-branch-clapper/b.lore", "agent:tobi")),
    ("sabeth-oath", ("70-pair-sabeth-oath/a.lore", "agent:renna"), ("70-pair-sabeth-oath/b.lore", "agent:juno")),
    ("pell-exile", ("concurrency/pell-exiled.lore", "agent:oskar"), ("concurrency/pell-at-fair.lore", "agent:pip")),
]


def concurrency_test(runner, out, scenarios):
    """Start every submit at the same moment against one fresh world; check the result with
    the program's own commands. Returns a result dict (also printed)."""
    base = out / "concurrency"
    world = base / "world"
    inputs = base / "inputs"
    inputs.mkdir(parents=True, exist_ok=True)
    code, _, text, _ = runner.run("conc-init", "init", world, GENESIS)
    if code != 0:
        return {"ok": False, "failures": [f"init failed: {text[:500]}"]}
    jobs = []  # (label, path, who, pair or None)
    for rel, who in CONC_SINGLES:
        jobs.append((Path(rel).parent.name, rel, who, None))
    for name, a, b in CONC_PAIRS:
        jobs.append((f"{name}-a", a[0], a[1], name))
        jobs.append((f"{name}-b", b[0], b[1], name))
    go = base / "GO"
    procs = []
    for label, rel, who, pair in jobs:
        src = (Path(scenarios) / rel).resolve()
        dest = inputs / f"{label}.lore"
        dest.write_text(re.sub(r"\{ENTRY:\d+\}", "0", src.read_text().replace("{HEAD}", "1")))
        cmd = [runner.binary, "submit", str(world), str(dest), "--as", who, "--json"]
        # each process waits for the GO file, so all of them start at the same moment
        script = ('while [ ! -e "$0" ]; do sleep 0.002; done; '
                  '( ulimit -v 4000000; nice -n 19 timeout 120 "$@" )')
        p = subprocess.Popen(["bash", "-c", script, str(go), *cmd], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        procs.append((label, who, pair, p))
    time.sleep(0.3)  # let every waiter start
    start = time.monotonic()
    go.touch()
    results = []
    for label, who, pair, p in procs:
        stdout, stderr = p.communicate()
        try:
            data = json.loads(stdout)
        except json.JSONDecodeError:
            data = None
        results.append({"label": label, "as": who, "pair": pair, "exit": p.returncode,
                        "decision": (data or {}).get("decision", f"error(exit {p.returncode})"),
                        "entry": (data or {}).get("entry"), "stderr": stderr.strip()[:300],
                        "violations": [v.get("violation") for v in (data or {}).get("violations", []) or []]})
    wall = time.monotonic() - start
    (base / "submissions.json").write_text(json.dumps(results, indent=1))

    failures = []
    accepted = [r for r in results if r["decision"] == "accepted"]
    for r in results:
        if r["decision"] not in ("accepted", "rejected"):
            failures.append(f"{r['label']}: no decision ({r['decision']}, exit {r['exit']}) {r['stderr']}")
        if r["pair"] is None and r["decision"] != "accepted":
            failures.append(f"{r['label']}: a single, valid alone and with the others, was {r['decision']}: "
                            f"{r['violations']}")
    for name, _, _ in CONC_PAIRS:
        sides = [r for r in results if r["pair"] == name]
        n = sum(r["decision"] == "accepted" for r in sides)
        if n != 1:
            failures.append(f"pair {name}: {n} sides accepted (" +
                            ", ".join(f"{r['label']} {r['decision']}" for r in sides) + ")")
        for r in sides:
            if r["decision"] == "rejected" and not r["violations"]:
                failures.append(f"{r['label']}: rejected without a world violation (not the pair conflict)")
    # the program's own view of the log
    _, st, _, _ = runner.run("conc-status", "status", world)
    state = (st or {}).get("state", {})
    head = state.get("head")
    entries = state.get("entries", [])
    nums = sorted(e.get("entry") for e in entries)
    if head != 1 + len(accepted):
        failures.append(f"status head {head}, but {len(accepted)} submissions were accepted (+ genesis)")
    if nums != list(range(1, (head or 0) + 1)):
        failures.append(f"status entries are not 1..head: {nums}")
    if sorted(r["entry"] for r in accepted) != list(range(2, 2 + len(accepted))):
        failures.append(f"accepted entries not distinct 2..head: {sorted(r['entry'] for r in accepted)}")
    if any(e.get("status") != "active" for e in entries):
        failures.append("entries not active: " + ", ".join(f"{e['entry']} {e.get('status')}" for e in entries
                                                         if e.get("status") != "active"))
    by_entry = {e.get("entry"): e for e in entries}
    for r in accepted:
        e = by_entry.get(r["entry"])
        if not e or e.get("author") != r["as"]:
            failures.append(f"{r['label']}: entry {r['entry']} in status is {e}")
    pending = (st or {}).get("pending") or []
    if pending:
        failures.append(f"pending contributions: {pending}")
    log_dirs = sorted(p.name for p in (world / "log").iterdir()) if (world / "log").exists() else []
    if log_dirs != [f"{n:06d}" for n in range(1, (head or 0) + 1)]:
        failures.append(f"log directories {log_dirs} do not match head {head}")
    code, rp, text, _ = runner.run("conc-replay", "replay", world)
    replay_ok = isinstance(rp, dict) and rp.get("state_reproduced") is True
    if not replay_ok:
        failures.append(f"replay did not reproduce the state (exit {code}): {text[:500]}")
    # every accepted pair side must still be consistent: check the whole world once more
    _, st2, _, _ = runner.run("conc-status-after", "status", world)
    if (st2 or {}).get("state", {}).get("chain_sha256") != state.get("chain_sha256"):
        failures.append("replay changed the hash chain")
    res = {"ok": not failures, "submissions": len(results), "accepted": len(accepted),
           "rejected": sum(r["decision"] == "rejected" for r in results), "wall_seconds": round(wall, 3),
           "throughput_per_second": round(len(results) / wall, 2) if wall else None,
           "head": head, "replay_reproduced": replay_ok, "failures": failures,
           "pairs": {name: [f"{r['label']} {r['decision']}" for r in results if r["pair"] == name]
                     for name, _, _ in CONC_PAIRS}}
    print(f"\nconcurrency: {len(results)} submits started together, {res['accepted']} accepted, "
          f"{res['rejected']} rejected, {wall:.2f}s wall, {res['throughput_per_second']} submissions/s; "
          f"head {head}; replay reproduced: {replay_ok}")
    for name, sides in res["pairs"].items():
        print(f"  pair {name}: {', '.join(sides)}")
    print("  concurrency result: " + ("pass" if res["ok"] else "FAIL"))
    for f in failures:
        print(f"  - {f}")
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bin", default=str(DEFAULT_BIN), help="loreproof binary (default: target/release/loreproof)")
    ap.add_argument("--scenarios", default=str(SCENARIOS))
    ap.add_argument("--out", default=None, help="run directory (default runs/eval-TIMESTAMP)")
    ap.add_argument("--stop-after", default=None, help="stop after this scenario number")
    ap.add_argument("--concurrency", choices=("yes", "no", "only"), default="yes",
                    help="also run the concurrent-submission test (default yes); 'only' skips the scenarios")
    a = ap.parse_args()

    out = Path(a.out) if a.out else REPO / "runs" / time.strftime("eval-%Y%m%d-%H%M%S")
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    runner = Runner(Path(a.bin).resolve(), out)
    if a.concurrency == "only":
        res = concurrency_test(runner, out, a.scenarios)
        (out / "results.json").write_text(json.dumps({"binary": str(a.bin), "concurrency": res}, indent=1))
        return 0 if res["ok"] else 1
    world = out / "world"
    code, data, text, secs = runner.run("init", "init", world, GENESIS)
    if code != 0:
        print(f"init failed (exit {code}):\n{text[:2000]}", file=sys.stderr)
        return 2
    ctx = Context(runner, world)

    dirs = sorted(p for p in Path(a.scenarios).iterdir() if p.is_dir() and re.match(r"^\d+[a-z]?-", p.name))
    rows = []
    diverged = {}  # scenario number -> reason it cannot be relied on
    for sdir in dirs:
        num, slug = sdir.name.split("-", 1)
        header, groups = parse_scenario(sdir / "scenario.txt")
        category = h1(header, "category", "?")
        known = h1(header, "known-difference")
        deps = " ".join(header.get("depends", [])).split()
        blocked = [(d, diverged[d]) for d in deps if d in diverged]
        kind = h1(header, "kind", "single")
        labels = [(None, groups[0][1])] if kind == "single" else groups
        for order, steps in labels:
            test_id = num + (order or "")
            expected = [v for st in steps for k, v in st["checks"] if k == "expect"]
            row = {"test": test_id, "slug": slug, "category": category, "known_difference": known,
                   "expected": " > ".join(expected) or "-"}
            if blocked:
                row.update(actual="-", match="skipped", seconds=0.0, steps=[],
                           reason="; ".join(f"depends on {d}, which {why}" for d, why in blocked))
                diverged[num] = "was skipped"
                rows.append(row)
                print_row(row)
                continue
            if kind == "pair":
                fork = out / "forks" / test_id
                shutil.copytree(world, fork)
                files = {}
                for side in ("a", "b"):
                    spec = h1(header, side)
                    files[side] = (spec.split()[0], opt(spec, "as"))
                fctx = Context(runner, fork)
                fctx.entry = dict(ctx.entry)
                res = run_steps(fctx, num, slug, sdir, header, steps, files, out / "inputs" / test_id, test_id)
            else:
                res = run_steps(ctx, num, slug, sdir, header, steps, {}, out / "inputs" / sdir.name, test_id)
            fails = [f for st in res["steps"] for f in st["failures"]]
            match = "yes" if not fails else (f"known-{known}" if known else "no")
            row.update(actual=summary(res["steps"], "actual"), match=match, seconds=round(res["seconds"], 2),
                       steps=res["steps"])
            if not res["decisions_ok"] and kind != "pair":
                diverged[num] = "had a different decision than expected"
            rows.append(row)
            print_row(row)
            if a.stop_after and num == a.stop_after:
                break
        if a.stop_after and num == a.stop_after:
            break

    code, data, text, secs = runner.run("replay", "replay", world)
    replay_ok = isinstance(data, dict) and data.get("state_reproduced") is True
    print()
    print(f"replay: exit {code}, state reproduced: {replay_ok} ({secs:.1f}s)")
    if not replay_ok:
        print(text[:2000])

    counts = {}
    for r in rows:
        counts[r["match"]] = counts.get(r["match"], 0) + 1
    print("matches:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), f"(of {len(rows)} rows)")
    for r in rows:
        if r["match"] not in ("yes", "skipped"):
            print(f"\n{r['test']} {r['slug']} [{r['match']}]")
            for st in r["steps"]:
                for f in st["failures"]:
                    print(f"  {st['step']}: {f}")
    result = {"binary": str(a.bin), "world": str(world), "rows": rows,
              "replay": {"exit": code, "state_reproduced": replay_ok, "output": data}, "counts": counts}
    ok = replay_ok and all(r["match"] in ("yes", "skipped") for r in rows)
    if a.concurrency == "yes":
        result["concurrency"] = concurrency_test(runner, out, a.scenarios)
        ok = ok and result["concurrency"]["ok"]
    (out / "results.json").write_text(json.dumps(result, indent=1))
    print(f"\nresults: {out / 'results.json'}")
    return 0 if ok else 1


def print_row(r):
    if not getattr(print_row, "done", False):
        print(f"{'test':<6} {'category':<22} {'expected':<34} {'actual':<34} {'match':<9} {'time':>6}")
        print_row.done = True
    exp, act = r["expected"], r.get("actual", "-")
    print(f"{r['test']:<6} {r['category']:<22} {exp:<34} {act:<34} {r['match']:<9} {r.get('seconds', 0):>6.1f}"
          + (f"  ({r['reason']})" if r.get("reason") else ""))
    sys.stdout.flush()


if __name__ == "__main__":
    sys.exit(main())
