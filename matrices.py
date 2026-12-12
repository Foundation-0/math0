"""Characteristic polynomials in descending coefficient order, over Q."""

from fractions import Fraction as Q


def leibniz(a):
    """Expand det(tI-A) one row at a time, combining equal sets of used columns."""
    n = len(a)
    partial = {0: [1]}
    for i, row in enumerate(a):
        next_row = {}
        for mask, polynomial in partial.items():
            for j, entry in enumerate(row):
                if mask & (1 << j):
                    continue
                inversions = (mask >> (j + 1)).bit_count()
                sign = (-1) ** inversions
                dest = next_row.setdefault(mask | (1 << j), [0] * (i + 2))
                for k, c in enumerate(polynomial):
                    if i == j:
                        dest[k] += sign * c
                    dest[k + 1] -= sign * entry * c
        partial = next_row
    return partial[(1 << n) - 1]


def traces(a):
    n = len(a)
    power = a
    result = [n]
    for k in range(1, n + 1):
        if k > 1:
            power = [[sum(x * y for x, y in zip(row, column))
                      for column in zip(*a)] for row in power]
        result.append(sum(power[i][i] for i in range(n)))
    return result


def leverrier(p):
    coefficients = [Q(1)]
    for k in range(1, len(p)):
        coefficients.append(-sum(coefficients[k - i] * p[i] for i in range(1, k + 1)) / k)
    return coefficients


def annihilation(a, c):
    """Matrix Horner evaluation by left multiplication, independent of traces."""
    n = len(a)
    b = [[0] * n for _ in a]
    for term in c:
        b = [[sum(a[i][k] * b[k][j] for k in range(n)) + (term if i == j else 0)
              for j in range(n)] for i in range(n)]
    if any(any(row) for row in b):
        raise ValueError("nonzero Cayley-Hamilton residual")


def certify(a):
    if not a or any(len(row) != len(a) for row in a):
        raise ValueError("expected a nonempty square matrix")
    if any(type(v) not in (int, Q) for row in a for v in row):
        raise ValueError("expected exact rational entries")
    c = leibniz(a)
    p = traces(a)
    if c != leverrier(p):
        raise ValueError("determinant and traces disagree")
    annihilation(a, c)
    return dict(matrix=a, characteristic=c, traces=p)


def certificates():
    rows = []
    for n in range(1, 9):
        def matrix(entry):
            return [[entry(i, j) for j in range(n)] for i in range(n)]

        examples = {
            "dense": matrix(lambda i, j: (13 * i + 7 * j + 3 * i * j + n) % 17 - 8),
            "rational": matrix(lambda i, j: Q((-1) ** j, i + j + 1)),
            "jordan": matrix(lambda i, j: Q(-2, 3) if i == j else int(i + 1 == j)),
            "nilpotent": matrix(lambda i, j: int(i + 1 == j)),
            "outer": matrix(lambda i, j: (i + 2) * (j - 1)),
            "negacyclic": matrix(lambda i, j: int(i + 1 == j) - int(i == n - 1 and j == 0)),
        }
        for name, a in examples.items():
            rows.append(dict(family=name, **certify(a)))
    return {"matrices": rows}


def mutations():
    a = [[Q(1, i + j + 1) for i in range(4)] for j in range(4)]
    c = leibniz(a)
    p = traces(a)
    count = 0
    for i in range(len(c)):
        wrong = c[:]
        wrong[i] += Q(1, 11)
        try:
            annihilation(a, wrong)
        except ValueError:
            count += 1
        else:
            raise ValueError("undetected characteristic coefficient fault")
    for i in range(1, len(p)):
        wrong = p[:]
        wrong[i] -= Q(1, 7)
        if leverrier(wrong) == c:
            raise ValueError("undetected trace fault")
        count += 1
    for bad in ([], [[1, 2]], [[1.5]]):
        try:
            certify(bad)
        except ValueError:
            count += 1
        else:
            raise ValueError("undetected matrix domain fault")
    return count
