"""Generate dual witnesses by solving the primal distance-distribution LP."""

from fractions import Fraction
from math import lcm

from .common import krawtchouk, require


def solve(q: int, n: int, d: int) -> tuple[list[int], list[int]]:
    """Return homogeneous integer coordinates for a primal and a dual point.

    A_0 = 1. Maximize sum(A_d,...,A_n) with distance-distribution
    constraints -sum_j K_i(j) A_j <= K_i(0), i = 1,...,n.
    Slack variables give the initial basis. Use Bland's pivot rule.
    """
    distances = range(d, n + 1)
    width = len(distances)
    basis = list(range(width, width + n))
    rows = []
    for i in range(1, n + 1):
        row = [-krawtchouk(i, j, n, q) for j in distances]
        row.extend(int(i == j) for j in range(1, n + 1))
        rows.append(list(map(Fraction, row + [krawtchouk(i, 0, n, q)])))
    rows.append(list(map(Fraction, [-1] * width + [0] * (n + 1))))

    while True:
        column = next((i for i, v in enumerate(rows[-1][:-1]) if v < 0), None)
        if column is None:
            break
        ratios = [(row[-1] / row[column], basis[i], i)
                  for i, row in enumerate(rows[:-1]) if row[column] > 0]
        require(bool(ratios), "unbounded program")
        pivot = min(ratios)[-1]
        divisor = rows[pivot][column]
        unit = [a / divisor for a in rows[pivot]]
        for i, row in enumerate(rows):
            if i != pivot and row[column]:
                rows[i] = [a - row[column] * b for a, b in zip(row, unit)]
        rows[pivot] = unit
        basis[pivot] = column

    primal = [Fraction(1)] + [Fraction(0)] * n
    for var, row in zip(basis, rows):
        if var < width:
            primal[d + var] = row[-1]
    dual = [Fraction(1), *rows[-1][width:-1]]
    return _scale(primal), _scale(dual)


def _scale(values: list[Fraction]) -> list[int]:
    denominator = lcm(*(v.denominator for v in values))
    return [int(v * denominator) for v in values]
