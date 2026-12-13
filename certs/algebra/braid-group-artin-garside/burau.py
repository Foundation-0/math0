"""Sparse integer Laurent polynomials and two Burau matrix constructions.

A polynomial maps exponents to nonzero coefficients. Operations return new
values, including for negative powers. Matrices act on column vectors.
"""

from functools import lru_cache

ONE = {0: 1}


def add(a, b):
    c = a.copy()
    for exponent, coefficient in b.items():
        value = c.get(exponent, 0) + coefficient
        if value:
            c[exponent] = value
        else:
            c.pop(exponent, None)
    return c


def negative(a):
    return {e: -v for e, v in a.items()}


def mul(a, b):
    c = {}
    for i, u in a.items():
        for j, v in b.items():
            c[i + j] = c.get(i + j, 0) + u * v
    return {i: u for i, u in c.items() if u}


def divide_geometric(poly, n):
    """Exact division by 1+t+...+t^(n-1) after clearing negative powers."""
    if not poly:
        return {}
    low = min(poly)
    remainder = dict(poly)
    quotient = {}
    while remainder:
        e = max(remainder)
        if e - low < n - 1:
            raise ArithmeticError("nonzero Alexander remainder")
        v = remainder[e]
        quotient[e - n + 1] = v
        remainder = add(remainder, {e - k: -v for k in range(n)})
    return quotient


def identity(d):
    return [[{0: 1} if i == j else {} for j in range(d)] for i in range(d)]


def multiply(a, b):
    if len(a[0]) != len(b):
        raise ValueError("incompatible matrix shapes")
    product = [[{} for _ in b[0]] for _ in a]
    for i, row in enumerate(a):
        for k, p in enumerate(row):
            if p:
                for j, q in enumerate(b[k]):
                    if q:
                        product[i][j] = add(product[i][j], mul(p, q))
    return product


def determinant(matrix):
    """Laplace expansion with subproblems indexed by remaining columns."""
    n = len(matrix)

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return ONE
        row = matrix[n - len(cols)]
        result = {}
        for k, j in enumerate(cols):
            if row[j]:
                term = mul(row[j], minor(cols[:k] + cols[k + 1:]))
                result = add(result, negative(term) if k % 2 else term)
        return result

    return minor(tuple(range(n)))


def unreduced(n, word):
    """Block [[1-t,1],[t,0]], preserving the sum of coordinates."""
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    result = identity(n)
    for letter in word:
        if type(letter) is not int or not 0 < abs(letter) < n:
            raise ValueError("invalid unreduced generator")
        i = abs(letter) - 1
        g = identity(n)
        if letter > 0:
            g[i][i:i+2] = [{0: 1, 1: -1}, ONE]
            g[i+1][i:i+2] = [{1: 1}, {}]
        else:
            g[i][i:i+2] = [{}, {-1: 1}]
            g[i+1][i:i+2] = [ONE, {0: 1, -1: -1}]
        result = multiply(result, g)
    return result


def reduced(n, word):
    """Left multiply in reverse order, updating just row i in the root basis."""
    if type(n) is not int or n < 2:
        raise ValueError("invalid rank")
    d = n - 1
    m = identity(d)
    for s in reversed(tuple(word)):
        if type(s) is not int or not 1 <= abs(s) <= d:
            raise ValueError("invalid reduced generator")
        i = abs(s) - 1
        left, diag, right = (({1: 1}, {1: -1}, ONE) if s > 0
                             else (ONE, {-1: -1}, {-1: 1}))
        row = []
        for j in range(d):
            p = mul(diag, m[i][j])
            if i > 0:
                p = add(p, mul(left, m[i - 1][j]))
            if i + 1 < d:
                p = add(p, mul(right, m[i + 1][j]))
            row.append(p)
        m[i] = row
    return m


def specialize(matrix, sign):
    if sign not in (-1, 1):
        raise ValueError("expected a unit of the integers")
    return [[sum(c * (sign if e % 2 else 1) for e, c in p.items()) for p in row]
            for row in matrix]


def alexander(representation):
    """Normalize a knot closure by symmetry and value +1 at t=1."""
    d = len(representation)
    difference = identity(d)
    for i in range(d):
        for j in range(d):
            difference[i][j] = add(difference[i][j], negative(representation[i][j]))
    numerator = determinant(difference)
    raw = divide_geometric(numerator, d + 1)
    if not raw or abs(sum(raw.values())) != 1:
        raise ArithmeticError("expected a knot closure")
    width_sum = min(raw) + max(raw)
    if width_sum % 2:
        raise ArithmeticError("nonintegral center")
    normalized = {e - width_sum // 2: c * sum(raw.values()) for e, c in raw.items()}
    if normalized != {-e: c for e, c in normalized.items()}:
        raise ArithmeticError("asymmetric Alexander polynomial")
    return numerator, raw, normalized
