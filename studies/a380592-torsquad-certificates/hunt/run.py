"""Build C11 sieves and search ten torsion families. One active CPU worker."""

import json
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from families import F, cyclic, row
from lattice import lattice, candidates, second18
from rational import rational_points
from verify_torsquad_exact import independent_indices, verify_curve, parse


def parameters(m):
    if m in [36, 44, 210, 212]:
        for u in range(1, 13):
            for v in range(1, 13):
                if u != v and gcd(u, v) == 1:
                    yield F(u, v), (12, 100000)
    elif m == 16:
        yield F(9), (96, 1000000)
        yield F(26, 51), (16, 20000000)
    elif m == 15:
        yield F(-8, 5), (160000, 10500, 10)
        for u in range(1, 7):
            for v in range(1, 7):
                if gcd(u, v) == 1:
                    yield F(u, v), (7500, 3200, 3)
    else:
        yield {
            11: (F(15, 14), (7000, 3000, 7)),
            13: (F(2), (500, 500, 1)),
            14: (F(8, 3), (20000, 4000, 6)),
            18: (F(5, 3), (22000, 22000, 1)),
        }[m]


def trial(m, x, limits, tmp):
    try:
        item = row(m, x)
    except ZeroDivisionError:
        return None, 0
    try:
        parse(item)
    except ValueError as exc:
        if str(exc) != "singular curve":
            raise
        return None, 0
    if len(limits) == 2:
        points = list(rational_points(m, x, tmp / "quartic", *limits))
    else:
        H, J, den = limits
        E = cyclic(m, x)[0]
        U, V, _ = lattice(E, m)
        points = []
        for k in range(1, den + 1):
            points.extend(candidates(E, U / k, V / k, H, J, tmp / "lattice"))
        if m == 18:
            for P in points[:]:
                try:
                    points.append(second18(E, P))
                except ZeroDivisionError:
                    continue
    item["points"] = points
    indices = independent_indices(item, 7 if m in (15, 210) else 5, 650)
    item["points"] = [points[i] for i in indices]
    item["rank"] = len(indices)
    return item, len(points)


def main(out):
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1")
    out.mkdir(parents=True, exist_ok=True)
    results = []
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name, libs in [("lattice", []), ("quartic", ["-lgmp"])]:
            subprocess.run(
                [
                    "gcc",
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    HERE / (name + ".c"),
                    *libs,
                    "-o",
                    tmp / name,
                ],
                check=True,
            )
        for m in [11, 13, 14, 15, 16, 18, 210, 212, 36, 44]:
            best = None
            trials = valid = lifts = 0
            for x, limits in parameters(m):
                trials += 1
                item, count = trial(m, x, limits, tmp)
                if item is None:
                    continue
                valid += 1
                lifts += count
                if best is None or item["rank"] > best["rank"]:
                    verify_curve(item)
                    best = item
            results.append(best)
            print(
                f"m={m} tried={trials} nonsingular={valid} lifts={lifts} "
                f"retained={best['id']} d={best['d']} certified>={best['rank']}",
                flush=True,
            )
    (out / "hunt_curves.json").write_text(
        json.dumps(results, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    start = time.monotonic_ns()
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE)
    print("wall_ns", time.monotonic_ns() - start)
