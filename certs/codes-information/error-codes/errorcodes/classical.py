"""Prime-field constructions and exhaustive certificates of their two spectra."""

from collections.abc import Iterator
from itertools import chain, product

from .common import macwilliams, require

Matrix = list[list[int]]

# Coefficients in ascending order, for cyclic codes of lengths 11 and 23.
_TERNARY = (2, 0, 1, 2, 1, 1)
_BINARY = (1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1)


def _reduce(rows: Matrix, q: int) -> tuple[Matrix, list[int]]:
    """Return reduced rows and their pivot columns, preserving the input."""
    matrix = [row.copy() for row in rows]
    pivots = []
    for col in range(len(matrix[0])):
        index = len(pivots)
        pivot = next((i for i in range(index, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[index], matrix[pivot] = matrix[pivot], matrix[index]
        inverse = pow(matrix[index][col], -1, q)
        base = matrix[index] = [x * inverse % q for x in matrix[index]]
        for i, row in enumerate(matrix):
            if i != index and row[col]:
                matrix[i] = [(x - row[col] * y) % q for x, y in zip(row, base)]
        pivots.append(col)
    return matrix, pivots


def _dual(rows: Matrix, q: int) -> Matrix:
    """Set one free coordinate at a time to one, then solve for the pivots."""
    reduced, pivots = _reduce(rows, q)
    n = len(rows[0])
    basis = []
    for j in range(n):
        if j not in pivots:
            word = [0] * n
            word[j] = 1
            for i, col in enumerate(pivots):
                word[col] = -reduced[i][j] % q
            basis.append(word)
    return basis


def _orthogonal(left: Matrix, right: Matrix, q: int) -> bool:
    return all(sum(x * y for x, y in zip(u, v)) % q == 0
               for u in left for v in right)


def _bits(row) -> int:
    return sum(x << i for i, x in enumerate(row))


def _enumerate(rows: Matrix, q: int) -> list[int]:
    """Count the weight of every message times the given matrix."""
    histogram = [0] * (len(rows[0]) + 1)
    if q == 2:
        masks = [_bits(col) for col in zip(*rows)]
        for message in range(1 << len(rows)):
            weight = sum((message & col).bit_count() & 1 for col in masks)
            histogram[weight] += 1
    else:
        columns = list(zip(*rows))
        for digits in product(range(q), repeat=len(rows)):
            word = (sum(x * y for x, y in zip(digits, col)) % q for col in columns)
            histogram[sum(x != 0 for x in word)] += 1
    require(histogram[0] == 1 and sum(histogram) == q ** len(rows), "word count")
    return histogram


def _cyclic(n: int, coefficients: tuple[int, ...]) -> Matrix:
    degree = len(coefficients) - 1
    k = n - degree
    return [[0] * i + list(coefficients) + [0] * (k - 1 - i) for i in range(k)]


def binary_golay_checks() -> list[int]:
    """Parity checks with coordinate j at bit j, also usable as CSS checks."""
    return [_bits(row) for row in _dual(_cyclic(23, _BINARY), 2)]


def _constructions() -> Iterator[tuple[int, Matrix]]:
    checks = [[(j >> i) & 1 for j in range(1, 8)] for i in range(3)]
    for q, rows in ((2, _dual(checks, 2)),
                    (3, _cyclic(11, _TERNARY)),
                    (2, _cyclic(23, _BINARY))):
        yield q, rows
        yield q, [row + [-sum(row) % q] for row in rows]

    for q, n, k in ((7, 6, 3), (7, 6, 2), (5, 5, 3)):
        yield q, [[pow(x, degree, q) for x in range(n)] for degree in range(k)]

    yield 2, checks  # The dual Hamming (simplex) code attains Plotkin.

    # RM(1,4) is the evaluation of the constant and four coordinate functions.
    yield 2, [[1] * 16] + [[(x >> i) & 1 for x in range(16)] for i in range(4)]


def records() -> Iterator[list[int]]:
    """Produce the parameters, both bases and both enumerators."""
    for q, rows in _constructions():
        k, n = len(rows), len(rows[0])
        checks = _dual(rows, q)
        primal, dual = _enumerate(rows, q), _enumerate(checks, q)
        d = next(i for i in range(1, n + 1) if primal[i])
        selfdual = int(2 * k == n and _orthogonal(rows, rows, q))
        yield [q, n, k, d, selfdual, *chain(*rows), *chain(*checks), *primal, *dual]


def verify(data: list[int]) -> None:
    """Validate a classical record after the caller checks its catalog key."""
    require(len(data) >= 5, "classical header")
    q, n, k, d, selfdual = data[:5]
    require(q in (2, 3, 5, 7) and 0 < k < n <= 24 and 1 <= d <= n, "parameters")
    require(q ** max(k, n - k) <= 4096, "enumeration limit")
    end = 5 + n * n
    require(len(data) == end + 2 * (n + 1), "classical record length")
    require(all(0 <= x < q for x in data[5:end]), "field element")
    matrix = [data[i:i + n] for i in range(5, end, n)]
    rows, checks = matrix[:k], matrix[k:]
    for basis in (rows, checks):
        require(len(_reduce(basis, q)[1]) == len(basis), "dependent basis")
    require(_orthogonal(rows, checks, q), "generator times check transpose")
    # At half dimension, containment in the dual proves equality of spaces.
    require(selfdual == (2 * k == n and _orthogonal(rows, rows, q)), "self-duality")

    primal = _enumerate(rows, q)
    dual = _enumerate(checks, q)
    require(primal[d] and not any(primal[1:d]), "minimum distance")
    for i in range(n + 1):
        require(primal[i] == data[end + i], "primal enumerator")
        require(dual[i] == data[end + n + 1 + i], "dual enumerator")
    require(macwilliams(primal, q) == dual, "MacWilliams coefficients")
