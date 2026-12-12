"""Verify incidence certificates independently of their affine construction."""

import json
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, count, product
from math import isqrt
from pathlib import Path


class Invalid(ValueError):
    """An exact certificate condition failed."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def integer_array(value, *shape):
    if not shape:
        require(type(value) is int, "expected an integer")
    else:
        require(type(value) is list and len(value) == shape[0], "wrong dimension")
        for part in value:
            integer_array(part, *shape[1:])


def fields(row, kind, names):
    require(type(row) is dict and set(row) == {"kind", *names.split()}, "wrong fields")
    require(row["kind"] == kind, "wrong record type")


# Hamilton algebra over the rationals. Points scale on the right, lines on the left.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def conjugate(q):
    a, b, c, d = q
    return a, -b, -c, -d


def neg(q):
    return tuple(-x for x in q)


def plus(*qs):
    return tuple(map(sum, zip(*qs)))


def times(q, r):
    a, b, c, d = q
    w, x, y, z = r
    return (a*w - b*x - c*y - d*z, a*x + b*w + c*z - d*y,
            a*y - b*z + c*w + d*x, a*z + b*y - c*x + d*w)


def inverse(q):
    norm = sum(a*a for a in q)
    require(norm > 0, "division by zero")
    result = tuple(Fraction(a, norm) for a in conjugate(q))
    require(times(q, result) == times(result, q) == ONE, "inverse")
    return result


def evaluate(line, point):
    return plus(*(times(a, x) for a, x in zip(line, point)))


def pivot(v):
    for index, x in enumerate(v):
        if x != ZERO:
            return index
    raise Invalid("zero vector or dependent pair")


def point(v):
    scale = inverse(v[pivot(v)])
    return tuple(times(x, scale) for x in v)


def adjoint(v):
    return tuple(map(conjugate, v))


def line(v):
    return adjoint(point(adjoint(v)))


def join(p, q):
    # Column elimination first. The last free row coefficient is set to 1.
    a = pivot(p)
    scale = times(inverse(p[a]), q[a])
    r = [plus(y, neg(times(x, scale))) for x, y in zip(p, q)]
    b = pivot(r)
    c = 3 - a - b
    h = [ZERO] * 3
    h[c] = ONE
    h[b] = times(neg(r[c]), inverse(r[b]))
    h[a] = times(neg(plus(p[c], times(h[b], p[b]))), inverse(p[a]))
    require(evaluate(h, p) == evaluate(h, q) == ZERO, "invalid join")
    return line(h)


def meet(l1, l2):
    result = adjoint(join(adjoint(l1), adjoint(l2)))
    require(evaluate(l1, result) == evaluate(l2, result) == ZERO, "invalid meet")
    return result


def quaternion(row):
    fields(row, "quaternion", "bases intersections center triangles side_meets axis")
    i, j, k = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
    require(times(i, j) == k and times(j, i) == neg(k), "commutator")
    for unit in (i, j, k):
        require(times(unit, unit) == neg(ONE), "unit square")

    def vector(v):
        integer_array(v, 3, 4)
        return tuple(map(tuple, v))

    def triple(vs):
        integer_array(vs, 3, 3, 4)
        return tuple(point(vector(v)) for v in vs)

    for name in ("bases", "triangles"):
        integer_array(row[name], 2, 3, 3, 4)
    first, second = map(triple, row["bases"])
    require(len(set(first + second)) == 6, "hexagon collision")
    bases = [join(a, b) for a, b, _ in (first, second)]
    require(bases[0] != bases[1], "coincident bases")
    for base, vertices in zip(bases, (first, second)):
        require(evaluate(base, vertices[2]) == ZERO, "point off base")
    intersections = []
    for u, v in ((0, 1), (1, 2), (2, 0)):
        intersections.append(meet(join(first[u], second[v]), join(second[u], first[v])))
    x, y, z = intersections
    require((x, y, z) == triple(row["intersections"]), "wrong Pappus meets")
    residual = evaluate(join(x, y), z)
    require(residual != ZERO, "Pappus unexpectedly holds")

    t, s = map(triple, row["triangles"])
    center = point(vector(row["center"]))
    require(len(set(t + s + (center,))) == 7, "perspective collision")
    for a, b, c in (t, s):
        require(evaluate(join(a, b), c) != ZERO, "degenerate triangle")
    rays = [join(a, b) for a, b in zip(t, s)]
    require(len(set(rays)) == 3, "coincident rays")
    require(all(evaluate(h, center) == ZERO for h in rays), "wrong center")
    sides = []
    for u, v in ((1, 2), (2, 0), (0, 1)):
        sides.append(meet(join(t[u], t[v]), join(s[u], s[v])))
    require(len(set(sides)) == 3 and tuple(sides) == triple(row["side_meets"]),
            "wrong Desargues meets")
    axis = join(sides[0], sides[1])
    require(axis == line(vector(row["axis"])), "wrong axis")
    require(evaluate(axis, sides[2]) == ZERO, "Desargues failure")
    return residual


def rescale(witness):
    """Vary every lift by a noncentral unit, on the appropriate side."""
    row = deepcopy(witness)
    indices = count(1)

    def change(v):
        m = next(indices)
        return [list(times(q, (1, -m, m*m, 2-m))) for q in v]

    for name in ("bases", "triangles"):
        row[name] = [list(map(change, group)) for group in row[name]]
    for name in ("intersections", "side_meets"):
        row[name] = list(map(change, row[name]))
    row["center"] = change(row["center"])
    row["axis"] = [list(times((2, -7, 1, 2), q)) for q in row["axis"]]
    return row


def rational(row):
    fields(row, "rational", "vertices diagonals det")
    integer_array(row["vertices"], 4, 3)
    integer_array(row["diagonals"], 3, 3)
    integer_array(row["det"])

    def det(x, y, z):
        a, b, c = x
        d, e, f = y
        g, h, i = z
        return a*(e*i - f*h) + b*(f*g - d*i) + c*(d*h - e*g)

    vertices = row["vertices"]
    require(all(det(*t) for t in combinations(vertices, 3)), "dependent vertices")
    a, b, c, d = vertices
    for p, (u, v, w) in zip(row["diagonals"], ((a, b, c), (b, c, a), (c, a, b))):
        require(det(p, u, v) == 0 and det(p, w, d) == 0, "wrong diagonal point")
    require(det(*row["diagonals"]) == row["det"] == 2, "frame determinant")


def arithmetic(q):
    # GF(4) as binary polynomials modulo X^2 + X + 1.
    def add(a, b):
        return (a ^ b) if q == 4 else (a + b) % q

    def mul(a, b):
        if q != 4:
            return (a*b) % q
        polynomial = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return polynomial ^ 7 if polynomial & 4 else polynomial

    for a, b, c in product(range(q), repeat=3):
        require(add(a, 0) == mul(a, 1) == a and mul(a, 0) == 0, "identities")
        require(mul(a, b) == mul(b, a) and add(a, b) == add(b, a), "symmetry")
        require(mul(a, mul(b, c)) == mul(mul(a, b), c), "multiplication")
        require(add(a, add(b, c)) == add(add(a, b), c), "addition")
        require(mul(a, add(b, c)) == add(mul(a, b), mul(a, c)), "distributivity")
    for a in range(q):
        require(any(add(a, b) == 0 for b in range(q)), "additive inverses")
        require(a == 0 or any(mul(a, b) == 1 for b in range(q)), "field inverses")
    return add, mul


def pair_table(masks, q):
    # Masks represent either the rows or the columns of the incidence matrix.
    # Their integer Gram matrix must be q I + J.
    size = len(masks)
    table = [[None] * size for _ in masks]
    for a, left in enumerate(masks):
        require(left.bit_count() == q + 1, "wrong degree")
        for b in range(a):
            common = left & masks[b]
            require(common.bit_count() == 1, "wrong pair incidence")
            table[a][b] = table[b][a] = common.bit_length() - 1
    return table


def finite(row, q):
    fields(row, "finite", "q points lines rows quadrangles collinear")
    for name in ("q", "quadrangles", "collinear"):
        integer_array(row[name])
    require(row["q"] == q, "wrong order")
    add, mul = arithmetic(q)
    size = q*q + q + 1
    for name in ("points", "lines"):
        integer_array(row[name], size, 3)
        # Partition the entire punctured vector space into scalar orbits.
        covered = set()
        for v in row[name]:
            require(any(v) and all(0 <= x < q for x in v), "invalid vector")
            covered.update(tuple(mul(x, r) for x in v) for r in range(1, q))
        require(len(covered) == q**3 - 1, "incomplete projective space")
    integer_array(row["rows"], size, q + 1)
    rows, columns = [], [0] * size
    for index, (a, b, c) in enumerate(row["lines"]):
        incident = [p for p, (x, y, z) in enumerate(row["points"])
                    if add(add(mul(a, x), mul(b, y)), mul(c, z)) == 0]
        require(incident == row["rows"][index], "incidence mismatch")
        rows.append(sum(1 << p for p in incident))
        for p in incident:
            columns[p] |= 1 << index
    meets = pair_table(rows, q)
    joins = pair_table(columns, q)
    total = collinear = 0
    for a, b, c, d in combinations(range(size), 4):
        ab, ac, ad = joins[a][b], joins[a][c], joins[a][d]
        if ab == ac or ab == ad or ac == ad or joins[b][c] == joins[b][d]:
            continue
        x = meets[ab][joins[c][d]]
        y = meets[ac][joins[b][d]]
        z = meets[ad][joins[b][c]]
        require(x != y and y != z and x != z, "repeated diagonal point")
        total += 1
        collinear += joins[x][y] == joins[x][z]
    require(total == row["quadrangles"] > 0, "quadrangle count")
    require(collinear == row["collinear"] == (total if add(1, 1) == 0 else 0),
            "diagonal theorem")
    return total, collinear


def bruck_ryser(row, n):
    fields(row, "bruck_ryser", "n v prime valuation four_squares")
    for name in ("n", "v", "prime", "valuation"):
        integer_array(row[name])
    v, p = row["v"], row["prime"]
    require(row["n"] == n and n % 4 in (1, 2), "order hypothesis")
    require(v == n*n + n + 1 and (v + 1) % 4 == 0 and v + n == (n + 1)**2,
            "quadratic form reduction")
    matrix = row["four_squares"]
    integer_array(matrix, 4, 4)
    for i, j in product(range(4), repeat=2):
        entry = sum(r[i] * r[j] for r in matrix)
        require(entry == (n if i == j else 0), "wrong four-square matrix")
    require(3 <= p <= n and p % 4 == 3 and all(p % d for d in range(2, isqrt(p) + 1)),
            "bad prime")
    m, exponent = n, 0
    while m % p == 0:
        m //= p
        exponent += 1
    require(exponent == row["valuation"] and exponent % 2 == 1, "wrong valuation")
    zeros = [(x, y) for x, y in product(range(p), repeat=2) if (x*x + y*y) % p == 0]
    require(zeros == [(0, 0)], "isotropic sum of two squares")
    squares = {x*x for x in range(isqrt(n) + 1)}
    require(all(n - square not in squares for square in squares), "sum of two squares")


CHECKS = [
    (quaternion, ()), (rational, ()),
    *((finite, (q,)) for q in (2, 3, 4, 5, 7)),
    (bruck_ryser, (6,)), (bruck_ryser, (14,)),
]


def mutations(records):
    # Run the mathematical checks directly, bypassing file integrity checks.
    edits = [
        (0, ("bases", 0, 2, 1, 0), 1),
        (0, ("intersections", 1, 0, 3), 1),
        (0, ("intersections", 0, 2, 0), True),
        (0, ("triangles", 1, 1, 0, 2), -1),
        (0, ("center", 1, 3), 1),
        (0, ("side_meets", 0, 1, 2), 1),
        (0, ("axis", 2, 3), 0),
        (1, ("vertices", 3, 1), 0),
        (1, ("diagonals", 0, 2), 1),
        (1, ("det",), -2),
    ]
    for i in range(2, 7):
        edits.extend([
            (i, ("q",), 6),
            (i, ("points", 0, 2), 0),
            (i, ("lines", 0, 1), 0),
            (i, ("rows", 0, 0), 1),
            (i, ("quadrangles",), 0),
            (i, ("collinear",), 1),
        ])
    for i in range(7, 9):
        edits.extend([
            (i, ("n",), 5),
            (i, ("v",), 11),
            (i, ("four_squares", 2, 1), 1),
            (i, ("prime",), 2),
            (i, ("valuation",), 2),
        ])
    for i, path, value in edits:
        mutated = deepcopy(records[i])
        target = mutated
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        check, args = CHECKS[i]
        try:
            check(mutated, *args)
        except Invalid:
            continue
        raise Invalid(f"accepted alteration in row {i + 1} at {path}")
    return len(edits)


def main():
    path = Path(__file__).resolve().parent / "data" / "obstructions.jsonl"
    records = []
    for raw in path.read_bytes().splitlines(keepends=True):
        row = json.loads(raw)
        canonical = json.dumps(row, sort_keys=True, separators=(",", ":")).encode()
        require(raw == canonical + b"\n", "noncanonical JSON line")
        records.append(row)
    require(len(records) == len(CHECKS), "certificate count")
    for (check, args), row in zip(CHECKS, records):
        result = check(row, *args)
        if check is quaternion:
            require(quaternion(rescale(row)) == result, "lift dependence")
            print(f"Quaternion Pappus residual ({','.join(map(str, result))}), Desargues exact")
        elif check is finite:
            total, aligned = result
            print(f"PG(2,{row['q']}) size={len(row['points'])} "
                  f"quadrangles={total} collinear={aligned}")
    count = mutations(records)
    print(f"PASS obstructions rows={len(records)} rational_det=2 "
          f"excluded_orders=6,14 mutations_rejected={count}")


if __name__ == "__main__":
    main()
