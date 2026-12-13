"""Replay the native sample stream with arbitrary precision, field by field."""

import subprocess
from collections import Counter
from itertools import chain, combinations, product
from pathlib import Path

ENGINE = Path(__file__).resolve().parents[1] / "build" / "geometry"
SIZES = dict(det=3, desargues=6, pappus=6, pascal=6, brianchon=6, ratio=7)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def cofactor(a, b):
    return [(-1)**i * (a[j]*b[k] - a[k]*b[j])
            for i, (j, k) in enumerate(((1, 2), (0, 2), (0, 1)))]


def volume(a, b, c):
    return (a[0]*b[1]*c[2] + a[1]*b[2]*c[0] + a[2]*b[0]*c[1]
            - a[0]*b[2]*c[1] - a[1]*b[0]*c[2] - a[2]*b[1]*c[0])


def chart(a, b, c, d):
    axes = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    projection = next(axis for axis in axes if volume(b, c, axis))

    def bracket(p, q):
        return volume(p, q, projection)
    return bracket(a, c)*bracket(b, d), bracket(b, c)*bracket(a, d)


def replay(kind, vectors):
    if kind == "det":
        return cofactor(*vectors[:2]), volume(*vectors)
    if kind == "ratio":
        points, h = vectors[:4], vectors[4:]
        image = [[sum(x*y for x, y in zip(row, p)) for row in h] for p in points]
        n, d = chart(*points)
        u, v = chart(*image)
        return list(chain(*image)) + [n, d, u, v], n*v - d*u

    if kind == "desargues":
        ends = [(1, 2), (2, 0), (0, 1), (4, 5), (5, 3), (3, 4)]
    elif kind == "pappus":
        ends = [(0, 4), (1, 5), (2, 3), (3, 1), (4, 2), (5, 0)]
    else:
        ends = [(i, (i + 1) % 6) for i in range(6)]
    sides = [cofactor(vectors[i], vectors[j]) for i, j in ends]
    meets = [cofactor(l, r) for l, r in zip(sides[:3], sides[3:])]
    return list(chain(*(sides + meets))), volume(*meets)


def premises(kind, vectors):
    if kind == "det":
        require(any(cofactor(*vectors[:2])), "dependent determinant inputs")
    elif kind == "ratio":
        points, h = vectors[:4], vectors[4:]
        require(volume(*h) and all(not volume(*t) for t in combinations(points, 3)),
                "ratio domain")
        require(all(any(cofactor(p, q)) for p, q in combinations(points, 2)), "collision")
    elif kind == "desargues":
        a, b = vectors[:3], vectors[3:]
        rays = [cofactor(x, y) for x, y in zip(a, b)]
        require(volume(*a) and volume(*b) and not volume(*rays), "perspective")
        require(all(any(cofactor(p, q)) for p, q in combinations(rays, 2)), "rays")
    elif kind == "pappus":
        require(not volume(*vectors[:3]) and not volume(*vectors[3:]), "base lines")
        require(volume(*vectors[:2], vectors[3]), "coincident bases")
        require(all(any(cofactor(p, q)) for p, q in combinations(vectors, 2)), "collision")
    else:
        scale = 1 if kind == "pascal" else 4
        require(all(scale*x*z == y*y for x, y, z in vectors), "primal or dual conic")
        require(all(volume(*t) for t in combinations(vectors, 3)), "degenerate hexagon")


def main():
    output = subprocess.check_output([ENGINE, "--samples"], text=True)
    counts = Counter()
    words = 0
    charts = set()
    tangents = None
    for line, row in enumerate(output.splitlines(), 1):
        kind, *fields = row.split()
        n = 3*SIZES[kind]
        raw = list(map(int, fields))
        vectors = [raw[i:i+3] for i in range(0, n, 3)]
        data, residual = replay(kind, vectors)
        expected = data + [residual, -int(residual == 0)]
        require(raw[n:] == expected, f"{kind} disagreement on line {line}")
        if residual == 0:
            premises(kind, vectors)
            if kind == "pascal":
                tangents = [[z, -2*y, x] for x, y, z in vectors]
            if kind == "brianchon":
                require(vectors == tangents, "tangency correspondence")
                tangents = None
            if kind == "ratio":
                pair = []
                for b, c in ((vectors[1], vectors[2]), (data[3:6], data[6:9])):
                    x, _, z = cofactor(b, c)
                    pair.append("xy" if z else "yz" if x else "zx")
                charts.add(tuple(pair))
        counts[kind, residual == 0] += 1
        words += len(expected)
    require(counts == {(k, b): 8192 if b else 64 for k in SIZES for b in (False, True)},
            "sample coverage")
    require(charts == set(product(("xy", "yz", "zx"), repeat=2)), "missing ratio projection")
    print(f"Native oracle PASS lanes={sum(counts.values())} words={words} differing_bits=0")


if __name__ == "__main__":
    main()
