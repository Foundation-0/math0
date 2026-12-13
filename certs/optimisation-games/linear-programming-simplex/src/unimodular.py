"""Exhaustive minor and vertex certificates for four small integral matrices."""

from fractions import Fraction
from itertools import combinations, product


def _incidence(nodes, arcs):
    """Outflow minus inflow, with one row per node."""
    return [[int(i == u) - int(i == v) for u, v in arcs] for i in range(nodes)]


def _cofactor(matrix):
    """Expand across the first row, including the empty determinant."""
    if not matrix:
        return 1
    return sum(
        (-1) ** j * value * _cofactor([r[:j] + r[j + 1:] for r in matrix[1:]])
        for j, value in enumerate(matrix[0]) if value
    )


def _cramer(matrix, rhs):
    det = _cofactor(matrix)
    if not det:
        return None
    return tuple(
        Fraction(_cofactor([row[:j] + [t] + row[j + 1:]
                            for row, t in zip(matrix, rhs, strict=True)]), det)
        for j in range(len(matrix))
    )


def _network():
    """Solve T A = N for signed paths, dropping the last node from both matrices."""
    tree = _incidence(5, [(0, 1), (2, 1), (1, 3), (4, 3)])[:-1]
    arcs = _incidence(5, [(0, 2), (0, 3), (0, 4), (2, 3), (2, 4)])[:-1]
    if abs(_cofactor(tree)) != 1:
        raise ValueError("invalid tree")
    paths = [_cramer(tree, pair) for pair in zip(*arcs)]
    return [[v.numerator for v in row] for row in zip(*paths)]


def _examples():
    # Each tuple gives A, b, c and a dual optimum for max c.x subject to Ax <= b, x >= 0.
    intervals = [(0, 2), (1, 4), (2, 4), (0, 3), (1, 3)]
    return {
        "incidence": (
            _incidence(4, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]),
            [4, 1, -2, -3], [2, 1, 4, 1, 3], [9, 7, 3, 0],
        ),
        "network": (_network(), [4, 2, 5, -2], [1, 2, 3, 4, 5], [1, 0, 5, 0]),
        "interval": (
            [[int(start <= i < end) for start, end in intervals] for i in range(4)],
            [3, 4, 4, 2], [2, 5, 3, 6, 4], [1, 2, 3, 0],
        ),
        "odd-cycle": (
            [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
            [1] * 3, [Fraction(1, 3)] * 3, [Fraction(1, 6)] * 3,
        ),
    }


def _dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def _feasible(matrix, rhs, x):
    return min(x) >= 0 and all(_dot(r, x) <= t for r, t in zip(matrix, rhs, strict=True))


def _blocks(matrix, k):
    """Order k, then row set, then column set, all lexicographic."""
    for rows in combinations(range(len(matrix)), k):
        for cols in combinations(range(len(matrix[0])), k):
            yield rows, cols, [[matrix[i][j] for j in cols] for i in rows]


def _construct(name, matrix, rhs, cost, dual):
    # Choosing k free coordinates and k tight rows leaves n-k coordinates set to zero.
    minors = []
    bases = []
    for k in range(min(len(matrix), len(cost)) + 1):
        values = []
        for rows, cols, block in _blocks(matrix, k):
            values.append(_cofactor(block))
            if values[-1]:
                solution = _cramer(block, [rhs[i] for i in rows])
                x = [0] * len(cost)
                for j, value in zip(cols, solution, strict=True):
                    x[j] = value
                if _feasible(matrix, rhs, x):
                    bases.append(tuple(x))
        if k:
            minors.append(values)
    vertices = sorted(set(bases))
    # An integral vertex gives a lower bound. The verifier proves the upper bound.
    integral = [x for x in vertices if all(v.denominator == 1 for v in x)]
    return {
        "kind": "tu", "name": name, "A": matrix, "b": rhs,
        "c": list(map(str, cost)), "dual": list(map(str, dual)),
        "tu": all(abs(d) <= 1 for group in minors for d in group),
        "minors": minors, "bases": len(bases),
        "vertices": [list(map(str, x)) for x in vertices],
        "optimum": str(max(_dot(cost, x) for x in vertices)),
        "integer_optimum": str(max(_dot(cost, x) for x in integral)),
    }


def records():
    return [_construct(name, *instance) for name, instance in _examples().items()]


def _eliminate(matrix, rhs):
    """Return determinant and solution by exact row reduction with row exchanges."""
    rows = [list(map(Fraction, row)) + [Fraction(t)] for row, t in zip(matrix, rhs, strict=True)]
    det = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0, None
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            det = -det
        scale = rows[j][j]
        det *= scale
        rows[j] = [v / scale for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v - row[j] * w for v, w in zip(row, rows[j], strict=True)]
    if det.denominator != 1:
        raise ValueError("nonintegral determinant")
    return det.numerator, tuple(row[-1] for row in rows)


def _require(value, expected, field):
    if type(value) is not type(expected):
        raise ValueError(f"wrong type in {field}")
    if isinstance(expected, list):
        for left, right in zip(value, expected, strict=True):
            _require(left, right, field)
    elif value != expected:
        raise ValueError(f"incorrect {field}")


def verify(record):
    """Check all nonempty minors and all bases after adjoining the lower bounds."""
    examples = _examples()
    if type(record) is not dict or type(record.get("name")) is not str:
        raise ValueError("missing matrix name")
    if record["name"] not in examples:
        raise ValueError("unknown matrix")
    name = record["name"]
    matrix, rhs, cost, dual = examples[name]
    inputs = {"kind": "tu", "name": name, "A": matrix, "b": rhs,
              "c": list(map(str, cost)), "dual": list(map(str, dual))}
    outputs = {"tu", "minors", "bases", "vertices", "optimum", "integer_optimum"}
    if record.keys() != inputs.keys() | outputs:
        raise ValueError("incorrect fields")
    for field, expected in inputs.items():
        _require(record[field], expected, field)

    m, n = len(rhs), len(cost)
    # Independently enumerate the transposed blocks. Transposition preserves det.
    minors = []
    for k in range(1, min(m, n) + 1):
        minors.append([
            _eliminate(columns, [0] * k)[0]
            for rows in combinations(matrix, k)
            for columns in combinations(zip(*rows), k)
        ])
    _require(record["minors"], minors, "minors")
    tu = all(abs(det) <= 1 for group in minors for det in group)
    _require(record["tu"], tu, "tu")
    if tu != (name != "odd-cycle"):
        raise ValueError("unexpected minor obstruction")

    # Check every choice of n tight inequalities, including coordinate bounds.
    rows = matrix + [[-int(i == j) for j in range(n)] for i in range(n)]
    bounds = rhs + [0] * n
    bases = []
    for active in combinations(range(m + n), n):
        det, x = _eliminate([rows[i] for i in active], [bounds[i] for i in active])
        if det and _feasible(matrix, rhs, x):
            if tu and (abs(det) != 1 or any(v.denominator != 1 for v in x)):
                raise ValueError("nonintegral basis in a TU instance")
            bases.append(x)
    vertices = sorted(set(bases))
    _require(record["bases"], len(bases), "bases")
    _require(record["vertices"], [list(map(str, x)) for x in vertices], "vertices")

    optimum = max(_dot(cost, x) for x in vertices)
    if min(dual) < 0 or any(_dot(col, dual) < c for col, c in zip(zip(*matrix), cost, strict=True)):
        raise ValueError("dual infeasible")
    if _dot(rhs, dual) != optimum:
        raise ValueError("duality gap")
    _require(record["optimum"], str(optimum), "optimum")
    if tu:
        integer = optimum
    else:
        # Every coordinate is bounded by one in the triangle relaxation.
        integer = max(_dot(cost, x) for x in product(range(2), repeat=n)
                      if _feasible(matrix, rhs, x))
        if integer >= optimum or optimum != Fraction(1, 2):
            raise ValueError("missing strict integrality gap")
    _require(record["integer_optimum"], str(integer), "integer_optimum")


if __name__ == "__main__":
    for certificate in records():
        verify(certificate)
        print(certificate["name"], certificate["bases"], len(certificate["vertices"]),
              certificate["optimum"])
