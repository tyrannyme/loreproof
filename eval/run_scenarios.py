#!/usr/bin/env python3
"""Apply the Loreproof scenario sequences in order and compare each verdict with its expectation.

For each ordered sequence (1: eval/scenarios/NN-*/, 2: eval/scenarios/sequence-2/NNN-*/, 3:
eval/scenarios/sequence-3/NNN-*/), builds a fresh world under runs/ from its genesis
(worlds/ondermere/genesis.lore for 1 and 2, eval/scenarios/sequence-3/world/genesis.lore for 3),
applies the sequence's scenarios in numeric
order with the given `loreproof` binary, compares the program's --json output with the expectations in
each scenario.txt (format: eval/scenarios/README.md), prints a results table and writes it as JSON under
runs/, then runs `loreproof replay` on that world and reports whether the state was reproduced. Exits 0
when every row matches, every replay reproduces its state and the concurrency test passes; 1 otherwise.
Standard library only; runs on Linux, macOS and Windows without a shell.
"""

import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
EXE = ".exe" if os.name == "nt" else ""
DEFAULT_BIN = REPO / "target" / "release" / ("loreproof" + EXE)
GENESIS = REPO / "worlds" / "ondermere" / "genesis.lore"
SCENARIOS = REPO / "eval" / "scenarios"
SCENARIOS2 = SCENARIOS / "sequence-2"
SCENARIOS3 = SCENARIOS / "sequence-3"
GENESIS3 = SCENARIOS3 / "world" / "genesis.lore"

HEADER_KEYS = {
    "title", "submitter", "role", "category", "tests", "depends", "kind", "file",
    "known-difference", "corrected", "note", "a", "b",
}
CHECK_KEYS = {
    "expect", "class", "responsible", "violation", "constraint", "constraint-any", "open-absence",
    "expectation", "expectation-failure", "proof-failure", "claim", "narrowing", "problem", "stale",
    "quarantined", "restored", "entry-status", "feasible", "witness", "contains", "lacks", "attest",
    "claim-same",
    # added for sequence 2
    "expect-not", "choice", "exit", "answer", "no-answer", "answers", "left-out", "proposal",
    "proposal-absent", "history", "violations", "claimset-contains",
    # added for sequence 3
    "account", "account-line", "account-contains", "account-same", "no-pair", "family", "families",
    "no-family", "field", "hyp-marked", "every-line", "head-unchanged", "strand-answer", "strand-answers",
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
    for lineno, raw in enumerate(read_text(path).splitlines(), 1):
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


# ---------------------------------------------------------------- limits on every program run

TIME_LIMIT = 120  # seconds of wall time per command
REPLAY_TIME_LIMIT = 600  # seconds of wall time for `replay`, which re-checks every entry of a world
MEMORY_LIMIT_KIB = 4_000_000  # address space per command, where the platform lets a process lower it


def _probe_memory_limit():
    """Whether a child process can lower its address-space limit (RLIMIT_AS) to MEMORY_LIMIT_KIB. Linux can; macOS
    refuses, and Windows has no resource module."""
    try:
        import resource  # noqa: F401  (POSIX only)
    except ImportError:
        return False
    probe = ("import resource; resource.setrlimit(resource.RLIMIT_AS, "
             f"({MEMORY_LIMIT_KIB * 1024}, resource.getrlimit(resource.RLIMIT_AS)[1]))")
    return subprocess.run([sys.executable, "-c", probe], capture_output=True).returncode == 0


MEMORY_LIMITED = _probe_memory_limit()


def _lower_limits():
    """Runs in the child before it executes the program (POSIX): the memory cap where available, and nice 19."""
    if MEMORY_LIMITED:
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT_KIB * 1024, resource.getrlimit(resource.RLIMIT_AS)[1]))
    os.nice(19)


def limit_kwargs():
    """Popen arguments that run a program at the lowest priority with the memory cap where there is one."""
    if os.name == "nt":
        return {"creationflags": subprocess.BELOW_NORMAL_PRIORITY_CLASS}
    return {"preexec_fn": _lower_limits}


def limits_line():
    memory = (f"address space {MEMORY_LIMIT_KIB} KiB (RLIMIT_AS)" if MEMORY_LIMITED else
              "no memory limit (" + ("Windows offers none through the standard library" if os.name == "nt"
                                     else f"{sys.platform} does not let a process lower RLIMIT_AS") + ")")
    priority = "below-normal priority" if os.name == "nt" else "nice 19"
    return (f"limits per command: {TIME_LIMIT} s wall time ({REPLAY_TIME_LIMIT} s for replay, which re-checks every "
            f"entry), {memory}, {priority}")


def kill_tree(proc):
    """Ends a process and, on Windows, its children (a POSIX child is the program itself)."""
    if os.name == "nt":
        subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)
    proc.kill()


def communicate(proc, timeout):
    """(stdout, stderr, exit) of a started process, killed at the time limit; a timeout exits 124, as timeout(1)."""
    try:
        out, err = proc.communicate(timeout=timeout)
        return out, err, proc.returncode
    except subprocess.TimeoutExpired:
        kill_tree(proc)
        out, err = proc.communicate()
        return out, (err or "") + f"\nkilled at the time limit of {timeout} s\n", 124


def read_text(path):
    return Path(path).read_text(encoding="utf-8")


def write_text(path, text):
    """Writes text exactly as given: UTF-8, with no newline translation on any platform."""
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)


def read_exact(path):
    """Reads text exactly as stored (no newline translation)."""
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


# ---------------------------------------------------------------- running the program


class Runner:
    def __init__(self, binary, out):
        self.binary = str(binary)
        self.out = out
        self.counter = 0
        self.outputs = out / "outputs"
        self.outputs.mkdir(parents=True, exist_ok=True)

    def run(self, label, *args, json_out=True):
        """Run loreproof under the machine rules; return (exit, parsed JSON or None, text, seconds).
        With json_out=False the command runs without --json (its text output is in self.last_stdout)."""
        cmd = [self.binary, *[str(a) for a in args]] + (["--json"] if json_out else [])
        start = time.monotonic()
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8",
                                errors="replace", **limit_kwargs())
        stdout, stderr, code = communicate(proc, REPLAY_TIME_LIMIT if args and args[0] == "replay" else TIME_LIMIT)
        seconds = time.monotonic() - start
        text = stdout
        self.last_stdout = stdout
        try:
            data = json.loads(text) if text.strip() else None
        except json.JSONDecodeError:
            data = None
        self.counter += 1
        log = self.outputs / f"{self.counter:04d}-{label}.json"
        write_text(log, json.dumps({"cmd": cmd[1:], "exit": code, "seconds": round(seconds, 3),
                                    "stderr": stderr, "stdout": data if data is not None else text}, indent=1))
        return code, data, text + stderr, seconds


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
        13.1: no command may print it; the verdict is the audit record). Falls back to `status`."""
        logs = sorted((self.world / "log").glob("[0-9]*/verdict.json"))
        if logs:
            v = json.loads(read_text(logs[-1]))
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
            # SET LINE [k=v ...]; LINE may contain spaces (`not a`, `a or b`, `a if b, not c`)
            parts = value.split()
            cset = parts[0]
            fact, attrs = attrs_of(" ".join(parts[1:]))
            cont = attrs.pop("continuity", "trunk")
            hang = attrs.pop("hangs_on", None)
            vacuous = attrs.pop("vacuous", None)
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
                    got = str(f.get(k))
                    # `entailed (vacuously)` may be written in the status itself; `vacuous=` checks that part
                    if (got.split(" ")[0] if k == "status" else got) != want:
                        ok, why = False, f"{k}={f.get(k)} ({f.get('note')})"
                if hang and hang not in (f.get("hangs_on") or []):
                    ok, why = False, f"hangs_on={f.get('hangs_on')} ({f.get('note')})"
                if vacuous is not None:
                    says = "vacuous" in json.dumps(f).lower()
                    if says != (vacuous == "yes"):
                        ok, why = False, f"vacuous: report says {f.get('status')} ({f.get('note')})"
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
                ok = {"=": g == w, "!=": g != w, "<=": g <= w, ">=": g >= w}[op]
            except (TypeError, ValueError):
                ok = (op == "=" and got == want) or (op == "!=" and got is not None and got != want)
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
        elif key in NEW_CHECKS:
            ok, why = NEW_CHECKS[key](ctx, value, code, data, d, decision)
        elif key in SEQ3_CHECKS:
            ok, why = SEQ3_CHECKS[key](ctx, value, code, data, d, decision)
        if not ok:
            fails.append(f"{key}: {value} -- {why}")
    return decision, fails, extra


# ---------------------------------------------------------------- checks added for sequence 2


def count_ok(spec, n):
    """'3' or '>=3' or '<=3' against n."""
    m = re.match(r"^(>=|<=)?(\d+)$", spec.strip())
    if not m:
        return False
    w = int(m.group(2))
    return {">=": n >= w, "<=": n <= w, None: n == w}[m.group(1)]


def parse_bindings(text):
    """'A=x,B=?u' -> {'A': 'x', 'B': '?u'}"""
    out = {}
    for part in text.split(","):
        k, _, v = part.partition("=")
        out[k.strip()] = v.strip()
    return out


def answers_of(d):
    return [a for a in d.get("answers", []) or [] if isinstance(a, dict)]


def answer_matches(a, want):
    b = a.get("bindings") or {}
    return all(norm(str(b.get(k, ""))) == norm(v) for k, v in want.items())


def chk_expect_not(ctx, value, code, data, d, decision):
    return decision != value, f"got {decision}"


def chk_choice(ctx, value, code, data, d, decision):
    """`?c=VAL`: the output names this choice assignment, as text `?c=VAL` or as {"?c": "VAL"}."""
    name, _, val = value.partition("=")
    text = json.dumps(data) if data is not None else ""
    if re.search(re.escape(name) + r"\s*=\s*" + re.escape(val) + r"(?![A-Za-z0-9_])", text):
        return True, ""
    for node in walk(data):
        if isinstance(node, dict) and str(node.get(name)) == val:
            return True, ""
    found = sorted(set(re.findall(re.escape(name) + r"\s*=\s*[A-Za-z0-9_-]+", text)))
    return False, f"assignment not named; seen {found[:5]}"


def chk_exit(ctx, value, code, data, d, decision):
    return str(code) == value, f"exit {code}"


def chk_answer(ctx, value, code, data, d, decision):
    spec, attrs = attrs_of(value)
    want = parse_bindings(spec)
    cands = [a for a in answers_of(d) if answer_matches(a, want)]
    if not cands:
        return False, "answers: " + json.dumps([a.get("bindings") for a in answers_of(d)])[:300]
    for k, v in attrs.items():
        if not any(str(a.get(k)) == v for a in cands):
            return False, f"{k}: " + ", ".join(str(a.get(k)) for a in cands)
    return True, ""


def chk_no_answer(ctx, value, code, data, d, decision):
    want = parse_bindings(value)
    cands = [a for a in answers_of(d) if answer_matches(a, want)]
    return not cands, f"shown: {json.dumps(cands)[:300]}"


def chk_answers(ctx, value, code, data, d, decision):
    n = len(answers_of(d))
    return count_ok(value, n), f"{n} answers"


def chk_left_out(ctx, value, code, data, d, decision):
    spec, attrs = attrs_of(value)
    lo = d.get("left_out") or {}
    n = lo.get("count")
    ok = isinstance(n, int) and count_ok(spec, n)
    hang = attrs.get("hangs_on")
    if hang and hang not in (lo.get("hangs_on") or []):
        ok = False
    return ok, f"left_out {json.dumps(lo)[:300]}"


def proposal_items(d):
    return [p for p in d.get("proposals", []) or [] if isinstance(p, dict)]


def proposal_entry_matches(p, entry):
    for k in ("entry", "proposal", "id"):
        if k in p and str(p.get(k)) == str(entry):
            return True
    return False


def chk_proposal(ctx, value, code, data, d, decision):
    ref, status = value.split()
    e = ctx.ref(ref)
    items = [p for p in proposal_items(d) if proposal_entry_matches(p, e)]
    if not items:
        return False, f"entry {e} not listed; listed: " + ", ".join(
            str(p.get("entry", p.get("id"))) for p in proposal_items(d))
    p = items[-1]
    strings = [v for v in p.values() if isinstance(v, str)]
    ok = any(s == status or s.split(" ")[0] == status for s in strings)
    return ok, "status " + ", ".join(strings)[:200]


def chk_proposal_absent(ctx, value, code, data, d, decision):
    e = ctx.ref(value)
    items = [p for p in proposal_items(d) if proposal_entry_matches(p, e)]
    return e is not None and not items, f"entry {e} listed: {json.dumps(items)[:300]}"


def chk_history(ctx, value, code, data, d, decision):
    stmt, attrs = attrs_of(value)
    rows = [r for r in d.get("statements", []) or [] if isinstance(r, dict)
            and norm(r.get("statement", "")) == norm(stmt)]
    if not rows:
        return False, "statement not in history; got " + ", ".join(
            r.get("statement", "") for r in d.get("statements", []) or [])[:300]
    for r in rows:
        if all(str(r.get(k)).lower() == v.lower() for k, v in attrs.items()):
            return True, ""
    return False, "; ".join(json.dumps({k: r.get(k) for k in attrs}) for r in rows)[:300]


def chk_violations(ctx, value, code, data, d, decision):
    n = len(d.get("violations", []) or [])
    return count_ok(value, n), f"{n} violations"


def chk_claimset_contains(ctx, value, code, data, d, decision):
    cset, _, text = value.partition(" ")
    claims = d.get("claims") or (d.get("state") or {}).get("claims") or []
    sets = [c for c in claims if c.get("claim_set") == cset]
    return any(text.strip() in json.dumps(c) for c in sets), json.dumps(sets)[:300]


NEW_CHECKS = {
    "expect-not": chk_expect_not, "choice": chk_choice, "exit": chk_exit, "answer": chk_answer,
    "no-answer": chk_no_answer, "answers": chk_answers, "left-out": chk_left_out,
    "proposal": chk_proposal, "proposal-absent": chk_proposal_absent, "history": chk_history,
    "violations": chk_violations, "claimset-contains": chk_claimset_contains,
}


# ---------------------------------------------------------------- checks added for sequence 3


def hyp_records(d, kinds=("singles", "pairs", "hypothesis")):
    """Hypothesis reports in an `accounts` output (singles, pairs) or a `suppose` output (hypothesis)."""
    recs = []
    for k in kinds:
        v = d.get(k)
        if isinstance(v, dict):
            recs.append(v)
        elif isinstance(v, list):
            recs += [r for r in v if isinstance(r, dict)]
    return recs


def find_hyp(d, names, kinds=("singles", "pairs", "hypothesis")):
    """Reports whose claim sets are exactly NAMES ('a' or 'a+b+c')."""
    want = sorted(names.split("+"))
    return [r for r in hyp_records(d, kinds) if sorted(r.get("claim_sets") or []) == want]


def assurance_ok(got, want):
    """`proved` and `checked` name the first word (`checked` never `unresolved`); `unresolved` may appear
    anywhere (section 5.6 writes it `checked: unresolved`)."""
    g = (got or "").lower()
    if want == "unresolved":
        return "unresolved" in g
    first = g.split(" ")[0].rstrip(":,")
    if want == "checked":
        return first == "checked" and "unresolved" not in g
    return first == want


def reported(d):
    return ", ".join("+".join(r.get("claim_sets") or []) + f" {r.get('status')}" for r in hyp_records(d))[:300]


def chk_account(ctx, value, code, data, d, decision):
    """`NAMES STATUS [assurance=..] [choice=?c=v]`: the report for exactly these claim sets."""
    spec, attrs = attrs_of(value)
    names, status = spec.split()
    recs = find_hyp(d, names)
    if not recs:
        return False, "not reported; reported: " + reported(d)
    r = recs[0]
    if r.get("status") != status:
        return False, f"status {r.get('status')} ({r.get('assurance')})"
    if "assurance" in attrs and not assurance_ok(r.get("assurance"), attrs["assurance"]):
        return False, f"assurance {r.get('assurance')!r}"
    if "choice" in attrs:
        ok, why = chk_choice(ctx, attrs["choice"], code, r, r, decision)
        if not ok:
            return False, why
    return True, ""


def chk_account_line(ctx, value, code, data, d, decision):
    """`NAMES LINE`: the report for these claim sets names LINE among the lines responsible."""
    names, _, line = value.partition(" ")
    recs = find_hyp(d, names)
    if not recs:
        return False, "not reported; reported: " + reported(d)
    texts = [ln.get("text", "") for r in recs for ln in r.get("lines") or [] if isinstance(ln, dict)]
    return any(norm(t) == norm(line) for t in texts), f"lines: {texts}"


def chk_account_contains(ctx, value, code, data, d, decision):
    names, _, text = value.partition(" ")
    recs = find_hyp(d, names)
    blob = json.dumps(recs)
    return bool(recs) and text.strip() in blob, blob[:300] if recs else "not reported; reported: " + reported(d)


def chk_account_same(ctx, value, code, data, d, decision):
    """`S1 S2 ...`: the single reports agree in everything but the names (status, assurance, cases,
    number of lines and contradictions, and which fields are present)."""
    shapes = []
    for name in value.split():
        recs = find_hyp(d, name, ("singles",))
        if not recs:
            return False, f"{name} not reported"
        r = recs[0]
        shapes.append((name, json.dumps({"keys": sorted(r), "status": r.get("status"),
                                         "assurance": r.get("assurance"), "cases": r.get("cases"),
                                         "lines": len(r.get("lines") or []),
                                         "contradictions": len(r.get("contradictions") or []),
                                         "missing": len(r.get("missing") or r.get("unsupported") or [])},
                                        sort_keys=True)))
    return len({s for _, s in shapes}) == 1, "; ".join(f"{n}: {s}" for n, s in shapes)[:400]


def chk_no_pair(ctx, value, code, data, d, decision):
    recs = find_hyp(d, value, ("pairs",))
    return not recs, f"listed: {json.dumps(recs)[:300]}"


def families_of(d):
    """Every family listed anywhere in the output: under a top-level `families` key, or under the
    `families` key of each dispute (system-spec 6.4 reports families per dispute)."""
    found = []
    for node in walk(d):
        if isinstance(node, dict) and isinstance(node.get("families"), list):
            found += [set(f) for f in node["families"]
                      if isinstance(f, list) and all(isinstance(x, str) for x in f)]
    return found


def chk_family(ctx, value, code, data, d, decision):
    want = set(value.split())
    fams = families_of(d)
    return any(f == want for f in fams), f"families: {[sorted(f) for f in fams]}"[:400]


def chk_families(ctx, value, code, data, d, decision):
    n = len(families_of(d))
    return count_ok(value, n), f"{n} families"


def chk_no_family(ctx, value, code, data, d, decision):
    want = set(value.split())
    fams = [sorted(f) for f in families_of(d) if want <= f]
    return not fams, f"contained in {fams}"[:300]


def chk_field(ctx, value, code, data, d, decision):
    """`PATH=VALUE`: a field of the JSON output (dotted path); booleans as true/false."""
    path, _, want = value.partition("=")
    cur = d
    for part in path.split("."):
        cur = cur.get(part) if isinstance(cur, dict) else None
    got = str(cur).lower() if isinstance(cur, bool) else str(cur)
    return got == want, f"{path} = {got}"


def chk_hyp_marked(ctx, value, code, data, d, decision):
    """Every answer of `suppose --query` is marked as holding under the hypothesis and carries no
    assurance word that could be read as one about canon (section 6.4)."""
    if not d.get("supposed"):
        return False, "the output does not name the claim sets supposed"
    bad = []
    for a in answers_of(d):
        strings = [v for k, v in a.items() if isinstance(v, str)]
        if not any("hypothes" in s for s in strings):
            bad.append(f"unmarked {a.get('bindings')}")
        assurance = a.get("assurance")
        if isinstance(assurance, str) and "hypothes" not in assurance:
            bad.append(f"assurance {assurance!r} for {a.get('bindings')}")
    return not bad, "; ".join(bad)[:300]


def chk_every_line(ctx, value, code, data, d, decision):
    lines = [ln for ln in getattr(ctx.runner, "last_stdout", "").splitlines() if ln.strip()]
    bad = [ln for ln in lines if value not in ln]
    return bool(lines) and not bad, f"{len(bad)} of {len(lines)} lines without it, e.g. {bad[:2]}"


def chk_head_unchanged(ctx, value, code, data, d, decision):
    state, _ = ctx.status("head-unchanged")
    return state.get("head") == ctx.start_head, f"head {state.get('head')}, at the start {ctx.start_head}"


def strand_query(d, cont):
    for r in d.get("results") or []:
        if isinstance(r, dict) and r.get("continuity") == cont:
            return r.get("query") or {}
    return None


def chk_strand_answer(ctx, value, code, data, d, decision):
    cont, _, spec = value.partition(" ")
    spec, attrs = attrs_of(spec)
    q = strand_query(d, cont)
    if q is None:
        return False, f"{cont} not in the strands output"
    ok, why = chk_answer(ctx, value.partition(" ")[2], code, q, q, decision)
    return ok, f"{cont}: {why}"


def chk_strand_answers(ctx, value, code, data, d, decision):
    cont, n = value.split()
    q = strand_query(d, cont)
    if q is None:
        return False, f"{cont} not in the strands output"
    got = len(answers_of(q))
    return count_ok(n, got), f"{cont}: {got} answers"


SEQ3_CHECKS = {
    "account": chk_account, "account-line": chk_account_line, "account-contains": chk_account_contains,
    "account-same": chk_account_same, "no-pair": chk_no_pair, "family": chk_family,
    "families": chk_families, "no-family": chk_no_family, "field": chk_field, "hyp-marked": chk_hyp_marked,
    "every-line": chk_every_line, "head-unchanged": chk_head_unchanged, "strand-answer": chk_strand_answer,
    "strand-answers": chk_strand_answers,
}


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
    text = read_exact(src)
    text = text.replace("{HEAD}", str(head))

    def entry(m):
        e = ctx.entry.get(m.group(1))
        return str(e) if e is not None else "0"

    text = re.sub(r"\{ENTRY:(\d+)\}", entry, text)
    out = dest_dir / (src.name if src.parent == src_dir.resolve() else f"{src.parent.name}--{src.name}")
    write_text(out, text)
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
    if any(k == "head-unchanged" for st in steps for k, _ in st["checks"]):
        state, s = ctx.status(f"{label}-start")
        seconds += s
        ctx.start_head = state.get("head")
    for i, step in enumerate(steps):
        cmd, args = step["cmd"], step["args"]
        lab = f"{label}-{i}-{cmd}"
        if cmd == "submit":
            if step.get("implicit"):
                rel, who = h1(header, "file", "contribution.lore"), h1(header, "submitter")
            elif args.split()[0] in files:
                rel, who = files[args.split()[0]]
            else:  # `submit FILE --as ID`: another file of this scenario
                rel, who = args.split()[0], opt(args, "as") or h1(header, "submitter")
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
            extra = []
            if parts[2] != "-":
                extra += ["--claims", (src_dir / parts[2]).resolve()]
            telling = opt(args, "telling")
            if telling:
                extra += ["--telling", (src_dir / telling).resolve()]
            code, data, text, s = ctx.runner.run(lab, "attest", ctx.world, e if e else 0, "--artifact", parts[1],
                                                 *extra, "--as", who)
            seconds += s
        elif cmd == "run":
            # any read command: `run CMD ARGS...` runs `loreproof CMD WORLD ARGS...`; `@NN` becomes an entry
            words = shlex.split(args)
            rest = [str(ctx.ref(w) or 0) if re.match(r"^@(\d+[a-z]?|genesis)$", w) else w for w in words[1:]]
            code, data, text, s = ctx.runner.run(lab, words[0], ctx.world, *rest)
            seconds += s
        elif cmd == "status":
            code, data, text, s = ctx.runner.run(lab, "status", ctx.world)
            seconds += s
        elif cmd == "text":
            # `text CMD ARGS...`: as `run`, without --json, for checks on the text output
            words = shlex.split(args)
            rest = [str(ctx.ref(w) or 0) if re.match(r"^@(\d+[a-z]?|genesis)$", w) else w for w in words[1:]]
            code, data, text, s = ctx.runner.run(lab, words[0], ctx.world, *rest, json_out=False)
            seconds += s
        else:
            raise ValueError(f"unknown step {cmd}")
        decision, fails, extra = evaluate(ctx, step, code, data, text, lab)
        seconds += extra
        expected = next((v for k, v in step["checks"] if k == "expect"), None)
        if expected is not None and decision != expected:
            decisions_ok = False
        unwanted = next((v for k, v in step["checks"] if k == "expect-not"), None)
        if unwanted is not None:
            if decision == unwanted:
                decisions_ok = False
            if expected is None:
                expected = f"not {unwanted}"
        step_results.append({"step": f"{cmd} {args}".strip(), "expected": expected,
                             "actual": decision if expected is not None or cmd in ("submit", "check", "review", "attest")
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


# Says it is ready (a file next to the start file), waits for the start file (argv[1]), then becomes the command
# (argv[2:]): exec on POSIX, so the submit is the waiter's own process; a child on Windows, whose exit status the
# waiter passes on.
WAITER = """
import os, subprocess, sys, time
open(sys.argv[1] + ".ready-" + str(os.getpid()), "w").close()
while not os.path.exists(sys.argv[1]):
    time.sleep(0.002)
if os.name == "nt":
    sys.exit(subprocess.run(sys.argv[2:]).returncode)
os.execv(sys.argv[2], sys.argv[2:])
"""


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
        write_text(dest, re.sub(r"\{ENTRY:\d+\}", "0", read_exact(src).replace("{HEAD}", "1")))
        cmd = [runner.binary, "submit", str(world), str(dest), "--as", who, "--json"]
        # each process is a small Python waiter that polls for the GO file, so all of the submits start at the
        # same moment, under the same limits as every other command
        p = subprocess.Popen([sys.executable, "-c", WAITER, str(go), *cmd], stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, encoding="utf-8", errors="replace", **limit_kwargs())
        procs.append((label, who, pair, p))
    deadline = time.monotonic() + 60
    while len(list(base.glob("GO.ready-*"))) < len(procs) and time.monotonic() < deadline:
        time.sleep(0.01)  # until every waiter is ready
    start = time.monotonic()
    go.touch()
    results = []
    for label, who, pair, p in procs:
        stdout, stderr, _ = communicate(p, TIME_LIMIT)
        try:
            data = json.loads(stdout)
        except json.JSONDecodeError:
            data = None
        results.append({"label": label, "as": who, "pair": pair, "exit": p.returncode,
                        "decision": (data or {}).get("decision", f"error(exit {p.returncode})"),
                        "entry": (data or {}).get("entry"), "stderr": stderr.strip()[:300],
                        "violations": [v.get("violation") for v in (data or {}).get("violations", []) or []]})
    wall = time.monotonic() - start
    write_text(base / "submissions.json", json.dumps(results, indent=1))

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


def run_sequence(runner, out, scen_dir, world_name, stop_after, genesis=GENESIS):
    """Apply one ordered sequence of scenarios to a fresh world; return (rows, replay result)."""
    world = out / world_name
    code, data, text, secs = runner.run(f"init-{world_name}", "init", world, genesis)
    if code != 0:
        print(f"init failed (exit {code}):\n{text[:2000]}", file=sys.stderr)
        return None, None
    ctx = Context(runner, world)

    dirs = sorted((p for p in Path(scen_dir).iterdir() if p.is_dir() and re.match(r"^\d+[a-z]?-", p.name)),
                  key=lambda p: (int(re.match(r"^\d+", p.name).group(0)), p.name))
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
            expected = [v if k == "expect" else f"not {v}" for st in steps for k, v in st["checks"]
                        if k in ("expect", "expect-not")]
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
            if stop_after and num == stop_after:
                break
        if stop_after and num == stop_after:
            break

    code, data, text, secs = runner.run(f"replay-{world_name}", "replay", world)
    replay_ok = isinstance(data, dict) and data.get("state_reproduced") is True
    print()
    print(f"replay of {world_name}: exit {code}, state reproduced: {replay_ok} ({secs:.1f}s)")
    if not replay_ok:
        print(text[:2000])
    return rows, {"world": str(world), "exit": code, "state_reproduced": replay_ok, "output": data}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bin", default=str(DEFAULT_BIN), help="loreproof binary (default: target/release/loreproof)")
    ap.add_argument("--scenarios", default=str(SCENARIOS), help="sequence 1 (default eval/scenarios)")
    ap.add_argument("--scenarios2", default=str(SCENARIOS2), help="sequence 2 (default eval/scenarios/sequence-2)")
    ap.add_argument("--scenarios3", default=str(SCENARIOS3),
                    help="sequence 3 (default eval/scenarios/sequence-3; its genesis is world/genesis.lore there)")
    ap.add_argument("--sequence", choices=("1", "2", "3", "all"), default="all",
                    help="which ordered sequence to run, each on its own fresh world (default all)")
    ap.add_argument("--out", default=None, help="run directory (default runs/eval-TIMESTAMP)")
    ap.add_argument("--stop-after", default=None, help="stop after this scenario number")
    ap.add_argument("--concurrency", choices=("yes", "no", "only"), default="yes",
                    help="also run the concurrent-submission test (default yes); 'only' skips the scenarios")
    a = ap.parse_args()
    for stream in (sys.stdout, sys.stderr):  # a console that cannot show a character gets an escape, not a crash
        stream.reconfigure(errors="backslashreplace")

    out = Path(a.out) if a.out else REPO / "runs" / time.strftime("eval-%Y%m%d-%H%M%S")
    binary = Path(a.bin)
    if not binary.is_file() and Path(a.bin + EXE).is_file():  # `--bin target/release/loreproof` on Windows
        binary = Path(a.bin + EXE)
    if not binary.is_file():
        ap.error(f"no loreproof binary at {binary} (build it with cargo build --release, or pass --bin)")
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    runner = Runner(binary.resolve(), out)
    print(f"binary: {runner.binary}")
    print(limits_line())
    if a.concurrency == "only":
        res = concurrency_test(runner, out, a.scenarios)
        write_text(out / "results.json", json.dumps({"binary": str(a.bin), "concurrency": res}, indent=1))
        return 0 if res["ok"] else 1

    sequences = [("1", a.scenarios, "world", GENESIS), ("2", a.scenarios2, "world-2", GENESIS),
                 ("3", a.scenarios3, "world-3", Path(a.scenarios3) / "world" / "genesis.lore")]
    rows, replays = [], {}
    for name, sdir, world_name, genesis in sequences:
        if a.sequence not in ("all", name):
            continue
        print(f"\n== sequence {name}: {sdir}")
        print_row.done = False
        seq_rows, replay = run_sequence(runner, out, sdir, world_name, a.stop_after, genesis)
        if seq_rows is None:
            return 2
        for r in seq_rows:
            r["sequence"] = name
        rows += seq_rows
        replays[name] = replay

    counts = {}
    for r in rows:
        counts[r["match"]] = counts.get(r["match"], 0) + 1
    print()
    for name in replays:
        sub = {}
        for r in rows:
            if r["sequence"] == name:
                sub[r["match"]] = sub.get(r["match"], 0) + 1
        print(f"sequence {name}:", ", ".join(f"{k} {v}" for k, v in sorted(sub.items())),
              f"(of {sum(sub.values())} rows); replay reproduced: {replays[name]['state_reproduced']}")
    print("matches:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), f"(of {len(rows)} rows)")
    for r in rows:
        if r["match"] not in ("yes", "skipped"):
            print(f"\n{r['test']} {r['slug']} [{r['match']}]")
            for st in r["steps"]:
                for f in st["failures"]:
                    print(f"  {st['step']}: {f}")
    result = {"binary": str(a.bin), "limits": limits_line(), "rows": rows, "replay": replays, "counts": counts}
    ok = all(r["state_reproduced"] for r in replays.values()) and all(
        r["match"] in ("yes", "skipped") for r in rows)
    if a.concurrency == "yes":
        result["concurrency"] = concurrency_test(runner, out, a.scenarios)
        ok = ok and result["concurrency"]["ok"]
    write_text(out / "results.json", json.dumps(result, indent=1))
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
