"""Rational Runge–Kutta certificates for a finite catalogue of tableaux."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations
from math import comb, factorial, prod


@dataclass(frozen=True)
class Tableau:
    name: str
    order: int
    pade: tuple[int, int]
    a: tuple[tuple[F, ...], ...]
    b: tuple[F, ...]
    c: tuple[F, ...]


def tableau(name, order, degrees, rows, weights, nodes):
    def vector(row):
        return tuple(map(F, row.split()))

    return Tableau(name, order, degrees, tuple(map(vector, rows)),
                   vector(weights), vector(nodes))


METHODS = (
    tableau("euler", 1, (1, 0), ["0"], "1", "0"),
    tableau("midpoint", 2, (2, 0), ["0 0", "1/2 0"], "0 1", "0 1/2"),
    tableau("heun", 2, (2, 0), ["0 0", "1 0"], "1/2 1/2", "0 1"),
    tableau("rk4", 4, (4, 0),
            ["0 0 0 0", "1/2 0 0 0", "0 1/2 0 0", "0 0 1 0"],
            "1/6 1/3 1/3 1/6", "0 1/2 1/2 1"),
    tableau("backward_euler", 1, (0, 1), ["1"], "1", "1"),
    tableau("gauss1", 2, (1, 1), ["1/2"], "1", "1/2"),
    tableau("trapezoidal", 2, (1, 1), ["0 0", "1/2 1/2"], "1/2 1/2", "0 1"),
    tableau("radau2", 3, (1, 2), ["5/12 -1/12", "3/4 1/4"], "3/4 1/4", "1/3 1"),
    tableau("lobatto_iiic2", 2, (0, 2), ["1/2 -1/2", "1/2 1/2"], "1/2 1/2", "0 1"),
    tableau("lobatto_iiic3", 4, (1, 3),
            ["1/6 -1/3 1/6", "1/6 5/12 -1/12", "1/6 2/3 1/6"],
            "1/6 2/3 1/6", "0 1/2 1"),
)

# (tree expression, number of vertices, required moment)
TREES = (
    ("b1", 1, F(1)), ("bc", 2, F(1, 2)),
    ("bc^2", 3, F(1, 3)), ("bAc", 3, F(1, 6)),
    ("bc^3", 4, F(1, 4)), ("bCAc", 4, F(1, 8)),
    ("bAc^2", 4, F(1, 12)), ("bAAc", 4, F(1, 24)),
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum((u * v for u, v in zip(x, y, strict=True)), F(0))


def moments(method):
    a, b, c = method.a, method.b, method.c
    s = len(b)
    check(s == len(a) == len(c) and 1 <= s <= 4, "stage count")
    check(all(len(row) == s for row in a), "matrix shape")
    check(all(type(v) is F for row in (*a, b, c) for v in row), "non-rational entry")
    check(type(method.order) is int and 1 <= method.order <= 4, "order range")
    check(len(method.pade) == 2 and all(type(k) is int and 0 <= k <= s for k in method.pade),
          "Padé degrees")
    check(tuple(map(sum, a)) == c, "stage abscissae")
    ac = [dot(row, c) for row in a]
    c2 = [x**2 for x in c]
    return (sum(b), dot(b, c), dot(b, c2), dot(b, ac),
            dot(b, [x**3 for x in c]), dot(b, [x * y for x, y in zip(c, ac)]),
            dot(b, [dot(row, c2) for row in a]), dot(b, [dot(row, ac) for row in a]))


def signed_permutations(n):
    for perm in permutations(range(n)):
        count = sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:])
        yield (-1)**count, perm


def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def determinant_polynomial(a, weights):
    """det(I - z A + z 1 weights^T), in ascending powers of z."""
    size = len(a)
    result = [F(0)] * (size + 1)
    for sign, perm in signed_permutations(size):
        term = [F(sign)]
        for i, j in enumerate(perm):
            linear = weights[j] - a[i][j]
            term.append(F(0))
            for k in range(i + 1, 0, -1):
                term[k] = (i == j) * term[k] + linear * term[k - 1]
            term[0] *= i == j
        result = [x + y for x, y in zip(result, term, strict=True)]
    return trim(result)


def stability(method):
    return (determinant_polynomial(method.a, method.b),
            determinant_polynomial(method.a, [F(0)] * len(method.b)))


def pade(m, n):
    def coefficients(degree, sign):
        return [F(sign**k * comb(degree, k), factorial(k) * comb(m + n, k))
                for k in range(degree + 1)]

    return coefficients(m, 1), coefficients(n, -1)


def taylor_defect(p, q, through=8):
    """[z^k](Q(z) exp(z) - P(z))."""
    return [sum(coef / factorial(k - i) for i, coef in enumerate(q[:k + 1]))
            - (p[k] if k < len(p) else F(0)) for k in range(through + 1)]


def e_polynomial(p, q):
    """Return coefficients of E as a polynomial in y^2."""
    def norm(poly, k):
        return sum(((-1)**(k + i) * v * poly[2*k - i]
                    for i, v in enumerate(poly) if 0 <= 2*k - i < len(poly)), F(0))

    return trim([norm(q, k) - norm(p, k) for k in range(max(len(p), len(q)))])


def hurwitz_minors(q):
    """Leading Hurwitz minors of Q(-s) with a positive leading coefficient."""
    a = [v * (-1)**k for k, v in reversed(list(enumerate(q)))]
    if a[0] < 0:
        a = [-v for v in a]

    def entry(i, j):
        k = 2*j + 1 - i
        return a[k] if 0 <= k < len(a) else F(0)

    return [sum(sign * prod(entry(i, j) for i, j in enumerate(perm))
                for sign, perm in signed_permutations(n)) for n in range(1, len(a))]


def evaluate(p, x):
    acc = F(0)
    for coef in reversed(p):
        acc = x * acc + coef
    return acc


def ratio(p, q, x):
    return evaluate(p, x) / evaluate(q, x)


def algebraic(method):
    """Prove PSD by an exact unit-lower LDL^T or exhibit negative curvature."""
    a, b = method.a, method.b
    size = len(b)
    indices = range(size)
    check(min(b) >= 0, "negative weight")
    matrix = [[b[i]*a[i][j] + b[j]*a[j][i] - b[i]*b[j] for j in indices]
              for i in indices]
    result = {"M": matrix}
    for j in indices:
        if matrix[j][j] < 0:
            result.update(psd=False, direction=[int(i == j) for i in indices],
                          quadratic_form=matrix[j][j])
            return result
    lower = [[F(i == j) for j in indices] for i in indices]
    diag = []

    def residual(i, j):
        return matrix[i][j] - sum(lower[i][k] * d * lower[j][k]
                                 for k, d in enumerate(diag))

    for j in indices:
        pivot = residual(j, j)
        check(pivot >= 0, "negative Schur pivot")
        for i in range(j + 1, size):
            r = residual(i, j)
            check(pivot or not r, "nonzero column at a zero pivot")
            if pivot:
                lower[i][j] = r / pivot
        diag.append(pivot)
    check(all(residual(i, j) == 0 for i in indices for j in indices), "LDL transpose")
    result.update(psd=True, lower=lower, diagonal=diag)
    return result


def rational_strings(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, (tuple, list)):
        return [rational_strings(v) for v in value]
    if isinstance(value, dict):
        return {k: rational_strings(v) for k, v in value.items()}
    return value


def certificate(method):
    values = moments(method)
    failures = [degree for (_, degree, target), value in zip(TREES, values, strict=True)
                if value != target]
    check(min(failures, default=5) == method.order + 1, "tree order")
    p, q = stability(method)
    check((p, q) == pade(*method.pade), "Padé identity")
    defect = taylor_defect(p, q)
    check(not any(defect[:method.order + 1]) and defect[method.order + 1],
          "first nonzero defect")
    e = e_polynomial(p, q)
    minors = hurwitz_minors(q)
    check(all(x > 0 for x in minors), "pole location")
    a_stable = all(x >= 0 for x in e) and len(p) <= len(q)
    boundary = {} if a_stable else {"y": 4, "value": evaluate(e, 16)}
    check(a_stable or boundary["value"] < 0, "unresolved boundary sign")
    if len(p) < len(q):
        limit = F(0)
    elif len(p) == len(q):
        limit = p[-1] / q[-1]
    else:
        limit = "unbounded"
    return rational_strings({
        "id": method.name, "A": method.a, "b": method.b, "c": method.c,
        "order": method.order,
        "moments": {tree[0]: value for tree, value in zip(TREES, values)},
        "pade": method.pade, "P": p, "Q": q, "Q_exp_minus_P": defect,
        "E_in_y2": e, "hurwitz": minors, "boundary_violation": boundary,
        "a_stable": a_stable, "limit_minus_infinity": limit,
        "l_stable": a_stable and limit == 0, "algebraic": algebraic(method),
    })


def records():
    return [certificate(method) for method in METHODS]
