"""Generate conic witnesses via the alternating cubic and its polar point."""

import json
from fractions import Fraction
from itertools import count, permutations, product
from math import gcd, lcm
from pathlib import Path


def primitive(entries):
    entries = tuple(entries)
    scale = lcm(*(e.denominator for e in entries))
    numerators = [int(e * scale) for e in entries]
    divisor = gcd(*numerators)
    if next(e for e in numerators if e) < 0:
        divisor = -divisor
    return [e // divisor for e in numerators]


def apply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def inverse(matrix):
    rows = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(3)]
            for i, row in enumerate(matrix)]
    for i in range(3):
        pivot = next((j for j in range(i, 3) if rows[j][i]), None)
        if pivot is None:
            return None
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(3):
            if i != j:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return [row[3:] for row in rows]


def conic_matrix(inverted):
    # Pull back the form 2(xz - y²) along the inverse coordinate map.
    columns = list(zip(*inverted))
    entries = primitive(x * c + z * a - 2 * y * b
                        for x, y, z in columns for a, b, c in columns)
    return [entries[i:i + 3] for i in range(0, 9, 3)]


def cubic(first, second, third):
    coefficients = {}
    for i, j, k in product(range(3), repeat=3):
        term = tuple(sorted((i, j, k)))
        coefficients[term] = coefficients.get(term, 0) + first[i] * second[j] * third[k]
    return coefficients


def pascal_coefficients(parameters):
    sides = [(v * t, -u * t - v * s, u * s)
             for (u, v), (s, t) in zip(parameters, parameters[1:] + parameters[:1])]
    even, odd = cubic(*sides[::2]), cubic(*sides[1::2])
    # The difference vanishes on the Veronese conic. In (xz-y²)(Ax+By+Cz)
    # the coefficients of x²z, xyz and xz² recover the linear factor.
    return [even[term] - odd[term] for term in ((0, 0, 2), (0, 1, 2), (0, 2, 2))]


def record(matrix, parameters, inverted, conic):
    points = [primitive(apply(matrix, (u * u, u * v, v * v))) for u, v in parameters]
    covariant = list(zip(*inverted))
    witnesses = []
    for tail in permutations(range(1, 6)):
        if tail[0] > tail[-1]:
            continue
        cycle = (0,) + tail
        a, b, c = pascal_coefficients([parameters[i] for i in cycle])
        line = primitive(apply(covariant, (a, b, c)))
        pole = primitive(apply(matrix, (2 * c, -b, 2 * a)))
        witnesses.append([''.join(map(str, cycle)), line, pole])
    return dict(conic=conic, points=points, witnesses=witnesses)


def examples():
    frame = [(0, 1), (1, 0), (1, 1)]
    yield [[1, 0, 0], [0, 1, 0], [0, 0, 1]], frame + [(1, -1), (1, 2), (1, -2)]
    yield [[1, 0, -1], [0, 2, 0], [1, 0, 1]], frame + [(1, 2), (1, 7), (1, 19)]
    for n in count(2):
        matrix = [[1, n % 7 - 3, n % 11 - 5],
                  [n % 5 - 2, 1, n % 13 - 6],
                  [n % 3 - 1, n % 17 - 8, 1]]
        yield matrix, frame + [(1, -n), (2, n + 3), (n + 1, -1)]


def generate():
    path = Path(__file__).resolve().parent / "data" / "conics.jsonl"
    seen = set()
    with path.open("w", encoding="ascii", newline="\n") as stream:
        for matrix, parameters in examples():
            inverted = inverse(matrix)
            if inverted is None:
                continue
            conic = conic_matrix(inverted)
            key = tuple(map(tuple, conic))
            if key in seen:
                continue
            seen.add(key)
            row = record(matrix, parameters, inverted, conic)
            print(json.dumps(row, separators=(",", ":"), sort_keys=True), file=stream)
            if len(seen) == 64:
                break


if __name__ == "__main__":
    generate()
