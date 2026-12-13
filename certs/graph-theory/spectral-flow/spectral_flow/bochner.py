"""Weighted incidence Laplacian and signed connection energy at any degree.

Store L[i,j] divided by sqrt(w[i] w[j]). Each diagonal of the connection
part and each Forman value is an exact rational sum of squarefree radicals.
"""

from fractions import Fraction as F
from itertools import combinations

from .core import require


def examples():
    # d1 of a square with its cyclic orientation, d2 of its single filling.
    square = [[int((j+1) % 4 == i) - int(i == j) for j in range(4)] for i in range(4)]
    disk = [[1] for _ in range(4)]
    # d2,d3 of an oriented solid tetrahedron.
    faces = list(combinations(range(4), 3))
    d2 = [[sum((-1)**k for k in range(3) if t[:k] + t[k+1:] == e)
           for t in faces] for e in combinations(range(4), 2)]
    d3 = [[(-1)**k] for k in reversed(range(4))]
    return {
        "square": (square, disk, [1]*9),
        "weighted_square": (square, disk, [1, 4, 9, 16, 1, 4, 9, F(1, 4), 4]),
        "weighted_solid": (d2, d3, [1, 3, 2, F(1, 2), 1, 5, 2, 3, F(3, 2), 5, 7]),
    }


def _root(x):
    """Return (r, c) such that sqrt(x) = c sqrt(r), r squarefree."""
    r, c = x.numerator * x.denominator, F(1, x.denominator)
    p = 2
    while p*p <= r:
        while r % (p*p) == 0:
            c *= p
            r //= p*p
        p += 1
    return r, c


def _form(terms):
    out = {}
    for radicand, factor in terms:
        r, c = _root(radicand)
        out[r] = out.get(r, 0) + factor*c
    return [(r, a) for r, a in sorted(out.items()) if a]


def _line(items):
    return " ".join(map(str, items)) + "\n"


def _expr(items):
    return _line([len(items), *(x for term in items for x in term)])


def generate(down, up, weights):
    a, n, b = len(down), len(up), len(up[0])
    w = list(map(F, weights))
    d = w[a:a+n]
    rows = [_line([3, a, n, b]), _line(w)]
    for m in (down, up):
        rows.append(_line(x for row in m for x in row))
    for i in range(n):
        row = []
        for j in range(n):
            lower = sum(w[k]*down[k][i]*down[k][j] for k in range(a))
            upper = sum(up[i][k]*up[j][k]/w[a+n+k] for k in range(b))
            row.append(lower/(d[i]*d[j]) + upper)
        rows.append(_line(row))
        degree = [(d[i]*d[j], abs(row[j])) for j in range(n) if i != j]
        rows.append(_expr(_form(degree)))
        rows.append(_expr(_form([(1, d[i]**2*row[i])] +
                                [(x, -d[i]*v) for x, v in degree])))
    return "".join(rows)


def _check_expr(r, expected):
    require(r.integer() == len(expected), "radical count")
    for rad, coef in expected:
        require(r.integer() == rad and r.rational() == coef, "radical term")


def verify(a, n, b, r):
    require(0 <= a <= 16 and 1 <= n <= 16 and 0 <= b <= 16, "incidence dimensions")
    w = [r.rational() for _ in range(a+n+b)]
    require(all(0 < x.numerator <= 32 and x.denominator <= 32 for x in w), "cell weight")
    d = w[a:a+n]
    down = [[r.integer() for _ in d] for _ in range(a)]
    up = [[r.integer() for _ in range(b)] for _ in d]
    require(all(abs(x) <= 1 for row in down+up for x in row), "incidence")
    for row in down:
        for col in zip(*up):
            require(sum(x*y for x, y in zip(row, col)) == 0, "boundary squared")

    # Accumulate the two Gram matrices by rank-one contributions.
    gram = [[F(0) for _ in d] for _ in d]
    vectors = [[F(x)/v for x, v in zip(row, d)] for row in down] + list(zip(*up))
    scalars = w[:a] + [1/x for x in w[a+n:]]
    for vector, s in zip(vectors, scalars):
        for i, x in enumerate(vector):
            for j, y in enumerate(vector):
                gram[i][j] += s*x*y

    for i, row in enumerate(gram):
        require([r.rational() for _ in d] == row, "weighted Laplacian")
        degree = _form((d[i]*d[j], abs(v)) for j, v in enumerate(row) if j != i)
        _check_expr(r, degree)
        residual = [(1, d[i]*d[i]*row[i])] + [(F(k), -d[i]*v) for k, v in degree]
        _check_expr(r, _form(residual))
