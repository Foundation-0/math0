"""Pair-deleted instance, binary expansion and sector transport."""
import json
from itertools import combinations, permutations
import sys
from pathlib import Path

SHIFTS = [
    [87, 80, 116, 121, 46, 109, 115, 3],
    [106, 43, 51, 57, 5, 69, 92, 107],
    [15, 84, 115, 11, 102, 56, 101, 104],
    [121, 104, 49, 40, 70, 115, 21, 78],
]
PHASE = [81, 63, 125, 67, 87]
PERIOD = 127


def expand():
    x, z = [], []
    for i, shifts in enumerate(SHIFTS):
        blocks = [j for j in range(10) if j//2 != i]
        for r in range(PERIOD):
            x.append([j*PERIOD+(r+a) % PERIOD for j, a in zip(blocks, shifts)])
            z.append(sorted((j ^ 1)*PERIOD+(r+PHASE[j//2]-a) % PERIOD
                            for j, a in zip(blocks, shifts)))
    return x, z


def build(path, witness, lower):
    x, z = expand()
    v = sorted(witness)
    u = sorted((q//PERIOD ^ 1)*PERIOD+(PHASE[q//(2*PERIOD)]-q) % PERIOD for q in v)
    doc = dict(n=1270, k=254, rank_X=508, rank_Z=508, period=PERIOD, w=8,
               status="interval" if lower else "d_upper_bound_only",
               lower_X=lower, lower_Z=lower, upper_X=len(u), upper_Z=len(v),
               logical_witnesses=dict(X=u, Z=v), H_X=x, H_Z=z)
    Path(path).write_text(json.dumps(doc, separators=(",", ":"))+"\n")


def minors():
    matrix = [dict(zip([j for j in range(10) if j//2 != i], row))
              for i, row in enumerate(SHIFTS)]
    for columns in combinations(range(10), 5):
        word = 0
        for j in columns:
            for other in permutations(c for c in columns if c != j):
                if all(c in r for r, c in zip(matrix, other)):
                    shift = -sum(r[c] for r, c in zip(matrix, other))
                    word ^= 1 << (j*PERIOD + shift % PERIOD)
        yield word


def shorten():
    # Bounded search for an upper witness only. Adding checks preserves its class.
    _, z = expand()
    checks = [sum(1 << q for q in row) for row in z]
    pool = dict.fromkeys(minors())
    visited = set()
    for _ in range(5):
        future = {}
        for v in pool:
            if v.bit_count() <= 32:
                return [q for q in range(1270) if (v >> q) & 1]
            visited.add(v)
            for row in checks:
                if (v & row).bit_count() >= 2 and (v ^ row) not in visited:
                    future[v ^ row] = None
        pool = sorted(future, key=int.bit_count)[:1500]
    raise ValueError("no witness")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        print(1270, 127, 508, 508)
        for rows in expand():
            for row in rows:
                print(*row)
    else:
        build(sys.argv[1], shorten(), 25)
