"""Exact sign matrices, determinant bounds and divisibility witnesses."""

from fractions import Fraction
from itertools import product


def bareiss(matrix):
    """Fraction-free elimination, with row pivoting and checked exact divisions."""
    n = len(matrix)
    if any(len(row) != n or any(type(x) is not int for x in row) for row in matrix):
        raise ValueError("expected a square integer matrix")
    if n == 0:
        return 1
    work = [list(row) for row in matrix]
    sign = previous = 1
    for k in range(n - 1):
        if work[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if work[i][k]), None)
            if pivot is None:
                return 0
            work[pivot], work[k] = work[k], work[pivot]
            sign = -sign
        diagonal = work[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = diagonal * work[i][j] - work[i][k] * work[k][j]
                value, remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss division")
                work[i][j] = value
            work[i][k] = 0
        previous = diagonal
    return sign * work[-1][-1]


def gram(matrix):
    """Return M^T M by direct column dot products."""
    columns = list(zip(*matrix, strict=True))
    return [[sum(x * y for x, y in zip(a, b)) for b in columns] for a in columns]


def _field(q):
    # Coefficients in increasing degree. Neither extension polynomial has
    # a root in F_3, hence each is irreducible (degrees two and three).
    polynomial = {9: (1, 0, 1), 27: (-1, -1, 0, 1)}.get(q)
    if polynomial is None:
        if q not in (5, 11, 13, 17, 19, 23):
            raise ValueError("unsupported field")
        return {(x * x) % q for x in range(1, q)}, lambda i, j: (j - i) % q

    degree = len(polynomial) - 1
    elements = list(product(range(3), repeat=degree))

    def square(x):
        coeff = [0] * (2 * degree - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(x):
                coeff[i + j] += a * b
        for k in range(len(coeff) - 1, degree - 1, -1):
            for j, a in enumerate(polynomial):
                coeff[k - degree + j] -= a * coeff[k]
        return tuple(c % 3 for c in coeff[:degree])

    def difference(i, j):
        return tuple((b - a) % 3 for a, b in zip(elements[i], elements[j]))

    return {square(x) for x in elements[1:]}, difference


def conference(order):
    """Border the quadratic character table with the point at infinity."""
    q = order - 1
    squares, difference = _field(q)
    first = 1 if q % 4 == 1 else -1
    rows = [[0] + [1] * q]
    for i in range(q):
        rows.append([first] + [
            0 if i == j else (1 if difference(i, j) in squares else -1)
            for j in range(q)
        ])
    return rows


def hadamard(n, construction):
    if construction == "Sylvester" and n in (4, 8, 16):
        return [[(-1) ** (i & j).bit_count() for j in range(n)] for i in range(n)]
    if construction == "Paley I" and n in (12, 20, 24, 28):
        c = conference(n)
        return [[x + (i == j) for j, x in enumerate(row)] for i, row in enumerate(c)]
    if construction == "Paley II" and n in (12, 28, 36):
        c = conference(n // 2)
        plus = [[x + (i == j) for j, x in enumerate(row)] for i, row in enumerate(c)]
        minus = [[x - (i == j) for j, x in enumerate(row)] for i, row in enumerate(c)]
        return ([a + b for a, b in zip(plus, minus)] +
                [b + [-x for x in a] for a, b in zip(plus, minus)])
    raise ValueError("construction and order disagree")


def check_matrix(matrix, symmetry=None):
    """Certify a supplied matrix independently of its construction."""
    n = len(matrix)
    if n < 2 or n % 2 or symmetry not in (None, "symmetric", "skew"):
        raise ValueError("invalid order or symmetry")
    if any(type(row) is not list or len(row) != n for row in matrix):
        raise ValueError("expected square rows")
    for i, row in enumerate(matrix):
        for j, x in enumerate(row):
            diagonal_zero = symmetry is not None and i == j
            if type(x) is not int or abs(x) != (0 if diagonal_zero else 1):
                raise ValueError("invalid matrix alphabet")
    if symmetry:
        sign = 1 if symmetry == "symmetric" else -1
        if any(matrix[i][j] != sign * matrix[j][i] for i in range(n) for j in range(i)):
            raise ValueError("wrong conference symmetry")
    weight = n if symmetry is None else n - 1
    for i, row in enumerate(gram(matrix)):
        for j, dot in enumerate(row):
            if dot != (weight if i == j else 0):
                raise ValueError(f"Gram entry ({i},{j}) is {dot}")
    determinant = bareiss(matrix)
    if abs(determinant) != weight ** (n // 2):
        raise ValueError("determinant bound mismatch")
    return determinant


def obstruction(n, target):
    """Normalize row one to +1. Rows two and three each have n/2 pluses.

    With a shared plus count a, their shared minus count is also a. Thus
    their dot product is 4a-n. A skew conference would give H = I+C.
    """
    if type(n) is not int or n <= 2 or n % 4 != 2:
        raise ValueError("this obstruction needs order 2 mod 4 above two")
    if target not in ("hadamard", "skew conference"):
        raise ValueError("unsupported obstruction")
    overlap = Fraction(n, 4)
    if overlap.denominator == 1:
        raise ValueError("integral overlap")
    return dict(kind="divisibility", name=f"{target}-{n}-impossible", target=target,
                order=n, row_pluses=n // 2, required_overlap=str(overlap))


def _positive(kind, n, construction, matrix):
    symmetry = construction if kind == "conference" else None
    determinant = check_matrix(matrix, symmetry)
    return dict(kind=kind, name=f"{construction}-{n}", order=n, construction=construction,
                matrix=matrix, determinant=determinant)


def records():
    result = []
    for construction, orders in (("Sylvester", (4, 8, 16)), ("Paley I", (12, 20, 24, 28)),
                                 ("Paley II", (12, 28, 36))):
        for n in orders:
            result.append(_positive("hadamard", n, construction, hadamard(n, construction)))
    for n in (6, 10, 14, 18, 12, 20, 24, 28):
        symmetry = "skew" if n % 4 == 0 else "symmetric"
        result.append(_positive("conference", n, symmetry, conference(n)))
    result.extend(obstruction(n, "hadamard") for n in (6, 10))
    result.extend(obstruction(n, "skew conference") for n in (6, 10, 14, 18))
    return result


def verify(record):
    if type(record) is not dict:
        raise ValueError("expected a record")
    kind, n = record.get("kind"), record.get("order")
    if type(n) is not int or not 2 <= n <= 36:
        raise ValueError("invalid order")
    if kind == "divisibility":
        expected = obstruction(n, record.get("target"))
        if type(record.get("row_pluses")) is not int:
            raise ValueError("invalid row count")
    elif kind in ("hadamard", "conference"):
        matrix, label = record.get("matrix"), record.get("construction")
        if type(matrix) is not list or len(matrix) != n or type(label) is not str:
            raise ValueError("invalid matrix or label")
        if type(record.get("determinant")) is not int:
            raise ValueError("expected integer determinant")
        expected = _positive(kind, n, label, matrix)
        canonical = hadamard(n, label) if kind == "hadamard" else conference(n)
        if matrix != canonical:
            raise ValueError("matrix differs from claimed construction")
    else:
        raise ValueError("unknown sign matrix record")
    if record != expected:
        raise ValueError("incorrect certificate fields")
