"""Independent coefficient matching. No polynomial or jet engine dependency."""

from fractions import Fraction


def _fraction(x):
    if type(x) not in (Fraction, int):
        raise TypeError("inexact coefficient")
    return Fraction(x)


def _expand(factors, leading):
    result = [leading]
    for root in factors:
        result.append(Fraction(0))
        for i in range(len(result) - 1, 0, -1):
            result[i] = result[i - 1] - root * result[i]
        result[0] *= -root
    return result


def match(num, den, poles):
    """Solve N = sum r[a,k] D/(s-a)^k by exact Gauss-Jordan elimination."""
    d = list(map(_fraction, den))
    n = list(map(_fraction, num))
    while n and not n[-1]:
        n.pop()
    factors, keys = [], []
    for a, count in sorted(poles.items()):
        if type(count) is not int or count <= 0:
            raise ValueError("invalid factor count")
        for k in range(1, count + 1):
            factors.append(_fraction(a))
            keys.append((a, k))
    size = len(keys)
    if not d or not d[-1] or _expand(factors, d[-1]) != d or len(n) > size:
        raise ValueError("invalid strictly proper input or pole list")
    columns = []
    for a, k in keys:
        remaining = factors.copy()
        for _ in range(k):
            remaining.remove(a)
        columns.append(_expand(remaining, d[-1]) + [Fraction(0)] * (k - 1))
    n.extend([Fraction(0)] * (size - len(n)))
    rows = [list(row) for row in zip(*columns, n, strict=True)]
    for i in range(size):
        pivot = next((j for j in range(i, size) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("singular coefficient matrix")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(size):
            if i != j and rows[j][i]:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i], strict=True)]
    return {key: row[-1] for key, row in zip(keys, rows, strict=True)}
