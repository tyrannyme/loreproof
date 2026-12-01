#!/usr/bin/env python3
"""Convert a synthetic benchmark directory (eval/bench/synthetic/README.md) into one .lore view, or compare violations.

    tsv_to_lore.py convert DATA_DIR OUT.lore
    tsv_to_lore.py compare DATA_DIR LPK_TEXT_OUTPUT     # against DATA_DIR/expected_violations.tsv

Standard library only. Only the base data is converted; delta_ok/ and delta_bad/ are ignored.
"""
import os
import re
import sys

# predicate -> column types; a type that is not int/time is a sort whose entities are collected from the data.
PREDS = {
    "person": ["person"],
    "born": ["person", "time"],
    "died": ["person", "time"],
    "parent": ["person", "person"],
    "place": ["place"],
    "faction": ["faction"],
    "member": ["person", "faction", "time", "time"],
    "reign": ["person", "place", "time", "time"],
    "event": ["event", "kind", "place", "time"],
    "attended": ["person", "event"],
    "secret": ["secret"],
    "origin": ["secret", "event"],
    "told": ["person", "person", "secret", "time"],
    "claims_knows": ["person", "secret", "time"],
}

RULES = """
pred ancestor(person, person).
pred learns(person, secret, time).
pred knew(person, secret, time).
pred affiliated(person, time).
ancestor(A, D) :- parent(A, D).
ancestor(A, D) :- parent(A, X), ancestor(X, D).
learns(P, S, Y) :- origin(S, E), attended(P, E), event(E, _, _, Y).
learns(B, S, Y) :- told(A, B, S, Y), learns(A, S, Y0), Y0 <= Y.
knew(P, S, Y) :- claims_knows(P, S, Y), learns(P, S, Y0), Y0 <= Y.
affiliated(P, Y) :- reign(P, _, Y, _), member(P, _, A, B), A <= Y, Y <= B.
constraint death_before_birth(P, B, D) :- born(P, B), died(P, D), D < B.
constraint parent_too_young(A, C, YA, YC) :- parent(A, C), born(A, YA), born(C, YC), YC < YA + 12.
constraint attended_before_birth(P, E, Y, B) :- attended(P, E), event(E, _, _, Y), born(P, B), Y < B.
constraint attended_after_death(P, E, Y, D) :- attended(P, E), event(E, _, _, Y), died(P, D), Y > D.
constraint two_rulers(P1, PL, F1, T1, P2, F2, T2) :- reign(P1, PL, F1, T1), reign(P2, PL, F2, T2), P1 < P2, F1 < T2, F2 < T1.
constraint ruler_too_young(P, F, B) :- reign(P, _, F, _), born(P, B), F < B + 16.
constraint ruler_dead(P, T, D) :- reign(P, _, _, T), died(P, D), T > D.
constraint own_ancestor(X) :- ancestor(X, X).
constraint unexplained_knowledge(P, S, Y) :- claims_knows(P, S, Y), not knew(P, S, Y).
constraint unaffiliated_ruler(P, Y) :- reign(P, _, Y, _), not affiliated(P, Y).
"""

CODES = {
    "death_before_birth": "V1", "parent_too_young": "V2", "attended_before_birth": "V3a",
    "attended_after_death": "V3b", "two_rulers": "V4", "ruler_too_young": "V5a", "ruler_dead": "V5b",
    "own_ancestor": "V6", "unexplained_knowledge": "V7", "unaffiliated_ruler": "V8",
}

RESERVED = set("sort pred entity unknown choice closed constraint not in int time guarded sealed undecided "
               "unknowable proof fact absent derive with from using violation qed".split())


def rows(path):
    if not os.path.exists(path):
        return []
    with open(path) as f:
        return [line.rstrip("\n").split("\t") for line in f if line.strip()]


def convert(data, out):
    facts, entities = [], {}
    for pred, cols in PREDS.items():
        for row in rows(os.path.join(data, pred + ".tsv")):
            assert len(row) == len(cols), (pred, row)
            for value, ty in zip(row, cols):
                if ty in ("int", "time"):
                    int(value)
                    continue
                assert re.fullmatch(r"[a-z][a-z0-9_]*", value) and value not in RESERVED, value
                assert entities.setdefault(value, ty) == ty, f"{value} has two sorts"
            facts.append(f"{pred}({', '.join(row)}).")
    sorts = sorted({ty for cols in PREDS.values() for ty in cols if ty not in ("int", "time")})
    with open(out, "w") as f:
        f.write("".join(f"sort {s}.\n" for s in sorts))
        f.write("".join(f"pred {p}({', '.join(c)}).\n" for p, c in PREDS.items()))
        f.write("".join(f"entity {e} : {s}.\n" for e, s in sorted(entities.items())))
        f.write(RULES)
        f.write("\n".join(facts) + "\n")


def compare(data, lpk_output):
    want = sorted("\t".join(r) for r in rows(os.path.join(data, "expected_violations.tsv")))
    got = []
    with open(lpk_output) as f:
        for line in f:
            m = re.fullmatch(r"violation (\w+)\((.*)\)\n?", line)
            if m:
                got.append("\t".join([CODES[m.group(1)]] + m.group(2).split(",")))
    got.sort()
    missing, extra = sorted(set(want) - set(got)), sorted(set(got) - set(want))
    print(f"expected {len(want)}, got {len(got)}, missing {len(missing)}, extra {len(extra)}")
    for line in missing[:10]:
        print("missing", line)
    for line in extra[:10]:
        print("extra", line)
    return 0 if want == got else 1


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "convert":
        convert(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 4 and sys.argv[1] == "compare":
        sys.exit(compare(sys.argv[2], sys.argv[3]))
    else:
        sys.exit(__doc__)
