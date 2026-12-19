"""Verify Pascal lines and Brianchon points using raw joins and meets."""

import json
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


class InvalidCertificate(ValueError):
    pass


def require(condition, detail):
    if not condition:
        raise InvalidCertificate(detail)


def cross(left, right):
    a, b, c = left
    x, y, z = right
    return b * z - c * y, c * x - a * z, a * y - b * x


def dot(left, right):
    return left[0] * right[0] + left[1] * right[1] + left[2] * right[2]


def polar(matrix, point):
    return tuple(dot(row, point) for row in matrix)


def determinant(triple):
    a, b, c = triple
    return dot(a, cross(b, c))


def opposite(ordered):
    """Input points give three meets. Input lines give three diagonals."""
    edges = [cross(ordered[i], ordered[(i + 1) % 6]) for i in range(6)]
    return tuple(cross(edges[i], edges[i + 3]) for i in range(3))


def interpolation_certificate():
    """Both determinants are polynomials of degree at most four in each t_i.

    Each point or tangent is quadratic in one parameter and occurs twice.
    Five distinct values per variable suffice by successive interpolation.
    Keeping every product unscaled is essential for this degree argument.
    The forms homogenize to degree four per parameter pair on P¹.
    """
    grid = [range(i, i + 30, 6) for i in range(6)]
    checked = 0
    for values in product(*grid):
        points = [(1, t, t * t) for t in values]
        tangents = [(t * t, -2 * t, 1) for t in values]
        require(determinant(opposite(points)) == 0, "Pascal polynomial")
        require(determinant(opposite(tangents)) == 0, "Brianchon polynomial")
        checked += 1
    require(checked == 5 ** 6, "incomplete interpolation grid")
    return checked


def canonical(cycle):
    return min(direction[i:] + direction[:i]
               for direction in (cycle, cycle[::-1]) for i in range(6))


CYCLES = {canonical("".join(p)) for p in permutations("012345")}


def vector(value):
    require(type(value) is list and len(value) == 3, "expected a triple")
    require(all(type(n) is int for n in value) and any(value), "invalid projective data")
    return value


def projective_key(values):
    pivot = next(x for x in values if x)
    return tuple(Fraction(x, pivot) for x in values)


def distinct(triple):
    return all(any(cross(a, b)) for a, b in combinations(triple, 2))


def verify_order(matrix, points, tangents, witness):
    require(type(witness) is list and len(witness) == 3, "malformed witness")
    cycle, line, pole = witness
    require(type(cycle) is str and cycle in CYCLES, "invalid cycle")
    vector(line)
    vector(pole)
    meets = opposite([points[int(i)] for i in cycle])
    diagonals = opposite([tangents[int(i)] for i in cycle])
    require(distinct(meets) and distinct(diagonals), "degenerate construction")
    require(determinant(meets) == 0, "Pascal determinant")
    require(determinant(diagonals) == 0, "Brianchon determinant")
    require(all(dot(x, line) == 0 for x in meets), "incorrect Pascal line")
    require(all(dot(d, pole) == 0 for d in diagonals), "incorrect Brianchon point")
    require(not any(cross(polar(matrix, pole), line)), "inconsistent polarity")
    return cycle, projective_key(line)


def verify_sextuple(row):
    require(type(row) is dict and set(row) == {"conic", "points", "witnesses"}, "schema")
    matrix, points, witnesses = row["conic"], row["points"], row["witnesses"]
    require(type(matrix) is list and len(matrix) == 3, "matrix dimensions")
    for line in matrix:
        vector(line)
    require(matrix == list(map(list, zip(*matrix))), "asymmetric form")
    require(determinant(matrix) != 0, "singular form")
    require(type(points) is list and len(points) == 6, "need six points")
    for point in points:
        vector(point)
    require(distinct(points), "repeated point")
    tangents = [polar(matrix, p) for p in points]
    require(all(dot(p, t) == 0 for p, t in zip(points, tangents)), "point off conic")
    require(type(witnesses) is list and len(witnesses) == 60, "witness count")
    cycles, lines = set(), set()
    for witness in witnesses:
        cycle, key = verify_order(matrix, points, tangents, witness)
        cycles.add(cycle)
        lines.add(key)
    require(cycles == CYCLES, "missing cycle")
    return len(lines)


def reject_mutations(source):
    def reject(row):
        try:
            verify_sextuple(row)
        except InvalidCertificate:
            return
        raise RuntimeError("conic mutation accepted")

    # Damage the geometry, then each claimed line and pole separately.
    edits = [
        ("conic", 0, [1, 0, 1]),
        ("conic", 1, [1, -2, 0]),
        ("points", 0, [1, 0, 1]),
        ("points", 1, [0, 0, 2]),
        ("points", 2, [1, 1, True]),
        ("points", 2, [1, 1, 1.0]),
        ("witnesses", 0, source["witnesses"][1]),
        ("witnesses", 1, ["543210", [1, 2, 3], [3, 2, 1]]),
    ]
    for field, index, replacement in edits:
        row = deepcopy(source)
        row[field][index] = replacement
        reject(row)
    row = deepcopy(source)
    row["conic"] = [[1, 1, 1]] * 3
    reject(row)
    count = len(edits) + 1
    for index, witness in enumerate(source["witnesses"]):
        for part in (1, 2):
            row = deepcopy(source)
            damaged = row["witnesses"][index][part]
            pivot = next(i for i, x in enumerate(witness[part]) if x)
            damaged[(pivot + 1) % 3] += 1
            reject(row)
            count += 1
    return count


def unique_keys(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate field")
    return fields


def main():
    require(len(CYCLES) == 60, "dihedral orbit count")
    grid = interpolation_certificate()
    forms = set()
    counts = []
    path = Path(__file__).resolve().parent / "data" / "conics.jsonl"
    with path.open(encoding="ascii") as stream:
        for index, text in enumerate(stream):
            row = json.loads(text, object_pairs_hook=unique_keys)
            counts.append(verify_sextuple(row))
            forms.add(projective_key(sum(row["conic"], [])))
            if index == 0:
                mutations = reject_mutations(row)
    require(len(forms) == len(counts) == 64, "conic coverage")
    require(counts.count(60) == 63 and counts[0] == 52, "distinct line counts")
    print(f"Conics PASS forms={len(forms)} Pascal={60 * len(counts)} "
          f"Brianchon={60 * len(counts)} grid={grid} mutations={mutations}")


if __name__ == "__main__":
    main()
