"""Reproduce the shipped corpus deterministically. Check by default."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert import drift, lawson, mesh, planar
from delaunay_cert.records import PREDICATES, encode, parse


def predicates():
    rng = Random(271828)
    m, e = 2**100, Q(1, 2**160)
    special = {
        "orient2d": [
            [(0, 0), (1, 2), (2, 4)],
            [(0, 0), (m, m - 1), (m + 1, m)],
            [(1, 1), (2, 2), (3, 3 + e)],
        ],
        "orient3d": [
            [(0, 0, 0), (1, 0, 1), (0, 1, 2), (1, 1, 3)],
            [(0, 0, 0), (m, m - 1, 0), (m + 1, m, 0), (0, 0, 1)],
            [(0, 0, 0), (1, 0, 1), (0, 1, 2), (1, 1, 3 - e)],
        ],
        "incircle": [
            [(0, 0), (1, 0), (1, 1), (0, 1)],
            [(0, 0), (m, 0), (m, m), (0, m - 1)],
            [(0, 0), (1, 0), (1, 1), (0, 1 + e)],
        ],
        "insphere": [
            [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)],
            [(0, 0, 0), (m, 0, 0), (0, m, 0), (0, 0, m), (m, m, m + 1)],
            [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1 - e)],
        ],
    }
    for kind, (fn, arity) in PREDICATES.items():
        dimension = len(special[kind][0][0])
        cases = special[kind]
        for i in range(29):
            scale = 97 if i % 2 else 1
            cases.append([tuple(Q(rng.randrange(-999, 1000), rng.randint(1, scale))
                                for _ in range(dimension)) for _ in range(arity)])
        for pts in cases:
            for points in (pts, [pts[1], pts[0], *pts[2:]]):
                det = fn(*points)
                yield {"kind": kind, "points": points, "det": det,
                       "sign": (det > 0) - (det < 0)}


def clouds():
    yield [(0, 0), (4, 0), (4, 3), (0, 2)]
    yield [(0, 0), (1, 0), (1, 1), (0, 1)]
    yield [(0, 0), (Q(1, 3), 0), (0, Q(1, 5))]
    yield [(0, 0), (3, 0), (2, 0), (0, 3), (1, 1), (1, 0), (2, 1)]
    yield [(0, 0), (1, 1), (2, 2), (3, 3 + Q(1, 2**100)), (4, 4)]
    yield [(Q(x, 7), Q(y, 5)) for x, y in [(0, 0), (4, 0), (5, 3), (0, 2), (2, 1), (1, 2)]]
    yield list(product(range(4), repeat=2))
    # Enumerate every lattice point on the circle of radius five.
    circle = []
    for x in range(-5, 6):
        y = isqrt(25 - x*x)
        if x*x + y*y == 25:
            circle.extend((x, v) for v in sorted({-y, y}))
    yield circle
    rng = Random(314159)
    for n in (6, 9, 15, 24):
        yield [divmod(i, 50) for i in rng.sample(range(2500), n)]


def corpus():
    yield from predicates()
    for points in clouds():
        yield {"kind": "hull", "points": points, "cycle": planar.hull(points)}
        initial, flips, final = lawson.triangulate(points)
        yield {"kind": "mesh", "points": points, "initial": initial, "flips": flips,
               "final": final, "proof": mesh.certify(points, final)}
    for polygon in (
        [(0, 0), (1, 0), (0, 1)],
        [(0, 0), (4, 0), (4, 3), (0, 2)],
        [(0, 0), (8, 0), (8, 5), (5, 5), (5, 1), (2, 1), (2, 5), (0, 5)],
        [(-3, -1), (3, 2), (3, -4)],
        [(0, 0), (2, 0), (5, 0), (5, 4), (0, 4)],
        [(0, 0), (3, 0), (3, 10**80), (0, 10**80)],
        [(3, 0), (4, 3), (3, 7), (2, 3), (0, 2)],
        [(0, -1), (2, 2), (4, -1), (4, 5), (0, 5)],
    ):
        yield {"kind": "pick", "points": polygon, "counts": planar.pick(polygon)}
    yield from drift.records()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the checked-in corpus")
    args = parser.parse_args()
    path = ROOT / "data" / "certificates.jsonl"
    lines = []
    for item in corpus():
        line = json.dumps(encode(item), sort_keys=True, separators=(",", ":")) + "\n"
        parse(line)
        lines.append(line)
    data = "".join(lines).encode("ascii")
    if args.write:
        path.write_bytes(data)
    elif path.read_bytes() != data:
        raise SystemExit("corpus differs from regenerated records")
    print(f"Reproduced {len(lines)} records")


if __name__ == "__main__":
    main()
