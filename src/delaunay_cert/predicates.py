"""Signed determinants in homogeneous coordinates, with the ones column last."""

from fractions import Fraction
from math import lcm


def check_point(point, dimension):
    if (type(point) not in (list, tuple) or len(point) != dimension
            or any(type(x) not in (int, Fraction) for x in point)):
        raise ValueError(f"expected {dimension} exact coordinates")


def _bareiss(matrix):
    """Fraction-free elimination on a fresh square integer matrix."""
    n = len(matrix)
    parity = previous = 1
    for j in range(n - 1):
        if not matrix[j][j]:
            for i in range(j + 1, n):
                if matrix[i][j]:
                    matrix[i], matrix[j] = matrix[j], matrix[i]
                    parity = -parity
                    break
            else:
                return 0
        pivot = matrix[j]
        for row in matrix[j + 1:]:
            for k in range(j + 1, n):
                row[k] = (row[k] * pivot[j] - row[j] * pivot[k]) // previous
        previous = pivot[j]
    return parity * matrix[-1][-1]


def _det(points, dimension, lift):
    # Denominator clearing is per row. The lift coordinate needs the square
    # of the row scale, so form it before computing the common denominator.
    rows = []
    denominator = 1
    for point in points:
        check_point(point, dimension)
        row = list(point)
        if lift:
            row.append(sum(t * t for t in point))
        row.append(1)
        if any(type(t) is Fraction for t in row):
            scale = lcm(*(t.denominator for t in row))
            row = [t.numerator * (scale // t.denominator) for t in row]
            denominator *= scale
        rows.append(row)
    result = _bareiss(rows)
    return result if denominator == 1 else Fraction(result, denominator)


def orient2d(a, b, c):
    """Twice the signed area. Positive for counterclockwise order."""
    return _det((a, b, c), 2, False)


def orient3d(a, b, c, d):
    """Return det[x,y,z,1]. The origin followed by the unit axes gives -1."""
    return _det((a, b, c, d), 3, False)


def incircle(a, b, c, d):
    """Return det[x,y,x²+y²,1]. Positive inside for a CCW triple."""
    return _det((a, b, c, d), 2, True)


def insphere(a, b, c, d, e):
    """Return det[x,y,z,x²+y²+z²,1]. Inside agrees with orient3d."""
    return _det((a, b, c, d, e), 3, True)
