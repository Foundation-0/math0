"""Additional heuristic screening and bounded exact point search for C15."""

import json
from math import gcd
from pathlib import Path
import sys
import time
import tempfile
import subprocess

BASE = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(BASE / "hunt"), str(BASE)]
from families import F, K, tate, radical
from lattice import lattice, candidates
from verify_torsquad_exact import parse, local_orders, verify_curve, independent_indices


def chart(axis, t):
    if axis == "x":
        x = t
        b = x * x + x + 1
        y = (radical(b * b - 4 * x * x) - b) / 2
    else:
        y = t
        x = (-y + radical(y * y - 4 * y * (y + 1) ** 2)) / (2 * (y + 1))
    r = 1 + (x * y + y * y) / (x * x * (x + y + 1))
    s = 1 + y / (x * (x + 1))
    E = tate(r, s)
    row = dict(
        id=f"C15-{axis}-{t}",
        orders=[15],
        d=K.d,
        rank=0,
        points=[],
        a=[z.dump() for z in E],
        torsion=[[0, 0]],
        source="targeted/search15.py",
    )
    return E, row


def screen():
    # A truncated local product over split places, used only to prioritize.
    # This is a heuristic, even though computed with fractions.
    pool = []
    for a in range(-10, 11):
        for b in range(1, 11):
            if gcd(a, b) != 1 or a in (0, -b):
                continue
            for axis in ("x", "y"):
                t = F(a, b)
                try:
                    _, row = chart(axis, t)
                    A, _, _ = parse(row)
                except (ZeroDivisionError, ValueError):
                    continue
                score = F(1)
                for p, _, n, _, _ in local_orders(A, [], 499):
                    score *= F(n, p)
                pool.append((score, axis, t))
    return sorted(pool, reverse=True)


def main():
    start = time.monotonic_ns()
    pool = screen()
    print("screened", len(pool), flush=True)
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "lattice"
        subprocess.run(
            ["gcc", "-O3", "-std=c11", BASE / "hunt/lattice.c", "-o", exe], check=True
        )
        selected = pool[:30] + [
            v
            for v in pool[30:]
            if v[1:] in [("y", F(-8, 5)), ("y", F(-5, 8)), ("x", F(2, 3))]
        ]
        for score, axis, t in selected:
            E, row = chart(axis, t)
            u, v, _ = lattice(E, 15)
            pts = []
            for k in (1, 2, 3, 4, 5, 9):
                pts.extend(candidates(E, u / k, v / k, 21000, 9900, exe))
            row["points"] = pts
            cols = independent_indices(row, 7, 650)
            row.update(points=[pts[i] for i in cols], rank=len(cols))
            print(
                row["id"],
                row["d"],
                "score_floor_1e6",
                int(10**6 * score),
                "lifts",
                len(pts),
                "columns",
                len(cols),
                flush=True,
            )
            if cols:
                verify_curve(row)
                print(json.dumps(row, sort_keys=True), flush=True)
    print("elapsed_ns", time.monotonic_ns() - start)


if __name__ == "__main__":
    main()
