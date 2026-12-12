"""Binary64 diagnostic only. No certificates depend on this module."""

from math import isfinite
from sys import float_info


def elimination(matrix):
    """Gaussian elimination with partial pivoting and an ordered pivot product."""
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("diagnostic requires binary64 arithmetic")
    work = [list(map(float, row)) for row in matrix]
    result = 1.0
    n = len(matrix)
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(work[j][i]))
        if work[p][i] == 0:
            return 0.0
        if i != p:
            work[i], work[p] = work[p], work[i]
            result = -result
        result *= work[i][i]
        for j in range(i + 1, n):
            factor = work[j][i] / work[i][i]
            for k in range(i + 1, n):
                work[j][k] -= factor * work[i][k]
    if not isfinite(result):
        raise ArithmeticError("non-finite floating determinant")
    return result


def comparison(record):
    bound = abs(record["determinant"])
    return int(float(bound)) - bound, int(abs(elimination(record["matrix"]))) - bound
