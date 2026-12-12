"""Produce integer lifts from normal forms. No dependency on the checkers."""

import hashlib
import json
from itertools import count, islice
from math import gcd
from pathlib import Path


def stream(domain):
    for block in count():
        yield from hashlib.sha256(f"{domain}/{block}".encode()).digest()


def draw(source):
    return next(source) % 23 - 11


def triple(source):
    return [draw(source) for _ in range(3)]


def cofactors(matrix):
    rows = []
    for i in range(3):
        a, b, c = matrix[i - 2]
        d, e, f = matrix[i - 1]
        rows.append([b*f - c*e, c*d - a*f, a*e - b*d])
    return rows


def combine(weights, rows):
    return [sum(t*x for t, x in zip(weights, column)) for column in zip(*rows)]


def frame(source):
    while True:
        rows = [triple(source) for _ in range(3)]
        if sum(a*b for a, b in zip(rows[0], cofactors(rows)[0])):
            return rows


def primitive(row):
    scale = gcd(*row)
    if next(x for x in row if x) < 0:
        scale *= -1
    return [x // scale for x in row]


def project(matrix, vector):
    return primitive(combine(vector, list(zip(*matrix))))


def ranges(source):
    for i in count():
        u, v, _ = frame(source)
        matrix = frame(source)
        params = []
        if i % 8 == 0:
            params = [[1, 0], [0, 1], [1, 1], [1, -1]]
        while len(params) < 4:
            a, b = draw(source), draw(source)
            if (a or b) and all(a*d != b*c for c, d in params):
                params.append([a, b])
        points = [combine(pair, (u, v)) for pair in params]
        images = [project(matrix, point) for point in points]
        (a, b), (c, d), (e, f), (g, h) = params
        ratio = primitive([(a*f-b*e)*(c*h-d*g), (c*f-d*e)*(a*h-b*g)])
        yield dict(basis=[u, v], parameters=params, points=points, H=matrix,
                   images=images, ratio=ratio)


def harmonic(source):
    while True:
        a, b, e = frame(source)
        c = combine((1, 1), (a, b))
        f = combine((1, 1), (c, e))
        m = combine((1, 1), (a, e))
        n = combine((1, 1), (b, e))
        d = combine((1, -1), (a, b))
        yield dict(range=[a, b, c, d], quadrangle=[e, f, m, n])


def perspective(source, dual):
    while True:
        left = frame(source)
        coords, weights = triple(source), triple(source)
        if 0 in coords + weights:
            continue
        if sum(a*b for a, b in zip(coords, weights)) == -1:
            continue  # rank-one update would be singular
        o = combine(coords, left)
        right = [combine((1, w), (p, o)) for w, p in zip(weights, left)]
        axis = combine(weights, cofactors(left))
        witnesses = [primitive(combine((weights[i-1], -weights[i-2]),
                                       (left[i-2], left[i-1]))) for i in range(3)]
        if dual:
            left, right = cofactors(left), cofactors(right)
            o, axis = axis, o
        yield dict(left=list(map(primitive, left)), right=list(map(primitive, right)),
                   center=primitive(o), axis=primitive(axis), witnesses=witnesses)


def pappus(source):
    while True:
        u, v, w = frame(source)
        a, b = triple(source), triple(source)
        if len(set(a)) != 3 or len(set(b)) != 3:
            continue
        left = [combine((1, t), (u, w)) for t in a]
        right = [combine((1, t), (v, w)) for t in b]
        # Consecutive differences in lifted coordinates telescope.
        lifts = [combine((y, x, x*y), (u, v, w)) for x, y in zip(a, b)]
        points = [primitive(combine((1, -1), (lifts[i], lifts[i-1]))) for i in (1, 2, 0)]
        yield dict(left=left, right=right, points=points)


def main():
    for name, size, records in (
        ("ranges", 512, ranges(stream("ranges"))),
        ("harmonic", 512, harmonic(stream("harmonic"))),
        ("desargues", 2048, perspective(stream("center"), False)),
        ("converse", 2048, perspective(stream("axis"), True)),
        ("pappus", 2048, pappus(stream("hexagon"))),
    ):
        path = Path(__file__).resolve().parent / "data" / (name + ".jsonl")
        with path.open("w", encoding="ascii", newline="\n") as output:
            for record in islice(records, size):
                print(json.dumps(record, separators=(",", ":"), sort_keys=True), file=output)


if __name__ == "__main__":
    main()
