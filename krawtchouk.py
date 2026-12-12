"""Two independent integer tables. The first index is always degree."""
from functools import cache
from math import comb


@cache
def binomial(n, q):
    return [[sum((-1)**r * (q - 1)**(j - r) * comb(i, r) * comb(n - i, j - r)
                 for r in range(max(0, j + i - n), min(i, j) + 1))
             for i in range(n + 1)] for j in range(n + 1)]


@cache
def recurrence(n, q):
    """Coefficient comparison after logarithmic differentiation."""
    table = [[1] * (n + 1)]
    for j in range(n):
        row = []
        for i in range(n + 1):
            t = ((q - 1)*n - q*i - (q - 2)*j) * table[j][i]
            if j:
                t -= (q - 1)*(n - j + 1) * table[j - 1][i]
            value, rem = divmod(t, j + 1)
            if rem:
                raise ValueError("nonintegral recurrence")
            row.append(value)
        table.append(row)
    return table


GRID = ([(n, q) for q in (2, 3, 5) for n in range(25)]
        + [(n, 2) for n in range(48, 65)])


def identities(n, q, table):
    """Evaluate both matrix products and symmetry entry by entry."""
    if len(table) != n + 1 or any(len(row) != n + 1 for row in table):
        raise ValueError("table shape")
    indices = range(n + 1)
    v = [comb(n, i)*(q - 1)**i for i in indices]
    size = q**n
    columns = list(zip(*table))
    for r, row in enumerate(table):
        weighted = [a*b for a, b in zip(row, v)]
        for s in indices:
            diag = size if r == s else 0
            if row[s]*v[s] != table[s][r]*v[r]:
                raise ValueError("symmetry")
            if sum(x*y for x, y in zip(row, columns[s])) != diag:
                raise ValueError("involution")
            if sum(x*y for x, y in zip(weighted, table[s])) != v[r]*diag:
                raise ValueError("orthogonality")


def build():
    return [dict(n=n, q=q, K=binomial(n, q)) for n, q in GRID]


def verify(rows):
    if [(r["n"], r["q"]) for r in rows] != GRID:
        raise ValueError("missing Krawtchouk case")
    for row in rows:
        n, q, table = row["n"], row["q"], row["K"]
        if table != recurrence(n, q):
            raise ValueError("independent table disagreement")
        identities(n, q, table)


def mutations():
    count = 0
    for n, q in GRID:
        data = [row.copy() for row in binomial(n, q)]
        data[n // 2][n] += 1
        try:
            identities(n, q, data)
        except ValueError:
            count += 1
        else:
            raise ValueError("accepted corrupt polynomial")
    return count
