"""Emit closed-form witnesses and affine incidence lists for exact replay."""

import json
from itertools import product
from pathlib import Path


def quaternion_witness():
    # Each entry has components in the order 1, i, j, k.
    z = [0, 0, 0, 0]
    e = [1, 0, 0, 0]
    i, j, k = [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]
    u, v, w = [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]
    return {
        "kind": "quaternion",
        "bases": [
            [[e, z, z], [e, z, e], [i, z, e]],
            [[z, e, z], [z, e, e], [z, j, e]],
        ],
        "intersections": [
            [e, e, e],
            [[1, 1, 1, -1], [1, 1, 1, 1], [2, 0, 0, 0]],
            [i, j, e],
        ],
        "center": [e, e, e],
        "triangles": [
            [[e, z, z], [z, e, z], [z, z, e]],
            [[[1, 1, 0, 0], i, i], [j, [1, 0, 1, 0], j], [k, k, [1, 0, 0, 1]]],
        ],
        "side_meets": [[z, v, k], [i, z, w], [u, j, z]],
        "axis": [i, j, k],
    }


def normal_frame():
    return {
        "kind": "rational",
        "vertices": [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]],
        "diagonals": [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
        "det": 2,
    }


def affine_completion(q):
    # For q=4, the nonzero elements 1, 2, 3 are successive powers of a
    # primitive cube root of unity. Addition uses the basis 1, 2.
    def add(a, b):
        return a ^ b if q == 4 else (a + b) % q

    def mul(a, b):
        if q == 4 and a and b:
            return 1 + (a + b - 2) % 3
        return a * b % q

    def neg(a):
        return a if q == 4 else -a % q

    field = range(q)
    points = [(x, y, 1) for x, y in product(field, repeat=2)]
    points += [(1, slope, 0) for slope in field] + [(0, 1, 0)]
    ids = {point: index for index, point in enumerate(points)}
    lines, rows = [], []
    for slope, offset in product(field, repeat=2):
        lines.append([slope, neg(1), offset])
        affine = [ids[x, add(mul(slope, x), offset), 1] for x in field]
        rows.append(affine + [ids[1, slope, 0]])
    for x in field:
        lines.append([1, 0, neg(x)])
        rows.append([ids[x, y, 1] for y in field] + [ids[0, 1, 0]])
    lines.append([0, 0, 1])
    rows.append(list(range(q * q, len(points))))
    # Each ordered quadrangle is a projective frame.
    frames = (q**3 - 1) * (q**3 - q) * (q**3 - q**2) // (q - 1)
    return {
        "kind": "finite",
        "q": q,
        "points": points,
        "lines": lines,
        "rows": rows,
        "quadrangles": frames // 24,
        "collinear": frames // 24 if q in (2, 4) else 0,
    }


def obstruction(n, prime, a, b, c, d):
    return {
        "kind": "bruck_ryser",
        "n": n,
        "v": n * n + n + 1,
        "prime": prime,
        "valuation": 1,
        "four_squares": [
            [a, -b, -c, -d],
            [b, a, -d, c],
            [c, d, a, -b],
            [d, -c, b, a],
        ],
    }


def records():
    yield quaternion_witness()
    yield normal_frame()
    for q in (2, 3, 4, 5, 7):
        yield affine_completion(q)
    yield obstruction(6, 3, 2, 1, 1, 0)
    yield obstruction(14, 7, 3, 2, 1, 0)


if __name__ == "__main__":
    path = Path(__file__).resolve().parent / "data" / "obstructions.jsonl"
    with path.open("w", encoding="ascii", newline="\n") as output:
        for record in records():
            print(json.dumps(record, sort_keys=True, separators=(",", ":")), file=output)
