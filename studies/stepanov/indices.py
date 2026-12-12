"""Exact jet constraints for a two-variable index and a simultaneous Padé problem."""

from fractions import Fraction
from math import comb, factorial, lcm, prod


def _kernel(rows):
    """Return nullity, one integral relation if present, and signed pivot product."""
    matrix = [list(map(Fraction, row)) for row in rows]
    width = len(matrix[0])
    pivots = []
    determinant = 1
    for j in range(width):
        r = len(pivots)
        i = next((i for i in range(r, len(matrix)) if matrix[i][j]), None)
        if i is None:
            continue
        matrix[r], matrix[i] = matrix[i], matrix[r]
        divisor = matrix[r][j]
        determinant *= divisor if r == i else -divisor
        row = matrix[r] = [x / divisor for x in matrix[r]]
        for i, other in enumerate(matrix):
            if i != r and other[j]:
                matrix[i] = [x - other[j] * y for x, y in zip(other, row)]
        pivots.append(j)
    free = sorted(set(range(width)) - set(pivots))
    if not free:
        return 0, [], determinant
    j = free[0]
    vector = [Fraction(int(i == j)) for i in range(width)]
    for p, row in zip(pivots, matrix):
        vector[p] = -row[j]
    scale = lcm(*(v.denominator for v in vector))
    return len(free), [int(v * scale) for v in vector], 0


def _jets(level):
    """Vanish at (t,t), t³=2, and at (5/4,63/50) for index < level/6."""
    for v in range(3):
        for u in range(level - 3 * v):
            block = [[] for _ in range(4)]
            for i in range(7):
                for j in range(3):
                    c = comb(i, u) * comb(j, v)
                    e, r = divmod(i + j - u - v, 3)
                    for h in range(3):
                        block[h].append(c * 2**e if c and r == h else 0)
                    block[3].append(c * Fraction(5, 4)**(i - u) * Fraction(63, 50)**(j - v))
            yield from block


def dyson():
    """Solve the two systems on either side of the sharp feasible index."""
    dim, vector, _ = _kernel(_jets(4))
    blocked, _, _ = _kernel(_jets(5))
    if dim != 1 or blocked:
        raise ArithmeticError("unexpected index ranks")
    return dict(coefficients=vector, nullities=[dim, blocked], indices=["2/3", "5/6"],
                volume=str(4 * Fraction(5, 6)**2 / 2), ceiling=str(1 + Fraction(2, 6)))


def simultaneous():
    """Degree-four common denominator for two roots and two logarithms."""
    series = []
    for k, sign in ((3, -1), (4, 1)):
        root = [Fraction(1)]
        for i in range(1, 6):
            root.append(root[-1] * sign * (Fraction(1, k) - i + 1) / i)
        series.extend([root, [0] + [Fraction(-(-sign)**i, i) for i in range(1, 6)]])
    # Cancel degree 5 of each product Q*f, then truncate to get P.
    dim, Q, _ = _kernel(f[:0:-1] for f in series)
    if dim != 1 or not Q[0]:
        raise ArithmeticError("degenerate simultaneous constraints")
    forms = [Q] + [[sum(Q[j] * f[i - j] for j in range(i + 1)) for i in range(5)]
                   for f in series]
    _, _, det = _kernel(forms)
    W = det * prod(factorial(i) for i in range(5))
    if not W:
        raise ArithmeticError("dependent forms")
    return dict(forms=[list(map(str, p)) for p in forms], W=str(W))
