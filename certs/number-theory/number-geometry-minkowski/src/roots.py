"""Finite certificates for integral root forms and their rational duals."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt, lcm, prod

# determinant, Hermite invariant to the rank, number of minimal vectors
TARGETS = {
    "A2": (3, "4/3", 6),
    "A3": (4, "2", 12),
    "D4": (4, "4", 24),
    "E6": (3, "64/3", 72),
    "E7": (2, "64", 126),
    "E8": (1, "256", 240),
}


def cartan(name):
    """Number a chain from zero, then attach the final leaf in types D and E."""
    if name not in TARGETS:
        raise ValueError("unknown root system")
    n = int(name[1])
    matrix = [[2 * int(i == j) for j in range(n)] for i in range(n)]
    for i in range(1, n):
        j = i - 1
        if i == n - 1 and name[0] != "A":
            j = 1 if name[0] == "D" else 2
        matrix[i][j] = matrix[j][i] = -1
    return matrix


def grams():
    return {name: cartan(name) for name in TARGETS}


def _validate(g):
    n = len(g)
    if not n or any(len(row) != n for row in g):
        raise ValueError("expected a nonempty square matrix")
    if any(type(x) not in (int, Q) for row in g for x in row):
        raise ValueError("expected rational entries")
    if any(g[i][j] != g[j][i] for i in range(n) for j in range(i)):
        raise ValueError("asymmetric form")


def form(g, z):
    _validate(g)
    if any(type(x) not in (int, Q) for x in z):
        raise ValueError("expected rational vector")
    return sum(x * y * a for x, row in zip(z, g, strict=True) for y, a in zip(z, row))


def dual(g):
    """Gauss-Jordan on a positive form. The leading pivots are positive."""
    _validate(g)
    n = len(g)
    a = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(g)]
    det = Q(1)
    for i in range(n):
        pivot = a[i][i]
        if pivot <= 0:
            raise ValueError("nonpositive pivot")
        det *= pivot
        a[i] = [x / pivot for x in a[i]]
        for j, row in enumerate(a):
            if j != i:
                a[j] = [x - row[i] * y for x, y in zip(row, a[i])]
    return det, [row[n:] for row in a]


def _squares(g):
    """Write q as a sum of positive weights times integral linear forms squared."""
    a = [[Q(x) for x in row] for row in g]
    for i, row in enumerate(a):
        pivot = row[i]
        if pivot <= 0:
            raise ValueError("form must be positive definite")
        coeff = [x / pivot for x in row[i:]]
        d = lcm(*(x.denominator for x in coeff))
        yield pivot / d**2, tuple(int(x * d) for x in coeff)
        for j in range(i + 1, len(g)):
            for k in range(i + 1, len(g)):
                a[j][k] -= a[j][i] * coeff[k - i]


def ball(g, limit):
    """Enumerate (q(z), z) for 0 < q(z) <= limit without a guessed search box."""
    _validate(g)
    n = len(g)
    if type(limit) not in (int, Q) or limit < 0:
        raise ValueError("invalid squared radius")
    terms = list(_squares(g))
    scale = lcm(Q(limit).denominator, *(w.denominator for w, _ in terms))
    budget = int(limit * scale)
    rows = [(int(w * scale), c) for w, c in terms]
    z = [0] * n

    def visit(i, remaining):
        if i < 0:
            if remaining < budget:
                yield Q(budget - remaining, scale), tuple(z)
            return
        w, c = rows[i]
        offset = sum(a * b for a, b in zip(c[1:], z[i + 1:]))
        radius = isqrt(remaining // w)
        # -radius <= c[0] * x + offset <= radius
        low = -((radius + offset) // c[0])
        high = (radius - offset) // c[0]
        for x in range(low, high + 1):
            z[i] = x
            yield from visit(i - 1, remaining - w * (c[0] * x + offset)**2)

    yield from visit(n - 1, budget)


@lru_cache(maxsize=12)
def _catalog(name, reciprocal):
    # Only trusted fixed matrices and radii enter this cache.
    g = cartan(name)
    if reciprocal:
        _, g = dual(g)
        bound = min(row[i] for i, row in enumerate(g))
    elif name in ("A2", "A3", "D4"):
        # Each nonzero coset has a binary representative.
        bound = max(form(g, [(m >> i) & 1 for i in range(len(g))])
                    for m in range(1, 1 << len(g)))
    else:
        bound = 4 if name == "E8" else 2
    return tuple(sorted(ball(g, bound)))


def mask(z):
    return sum((x & 1) << i for i, x in enumerate(z))


def _cosets(shells, n):
    rows = []
    for m in range(1, 1 << n):
        coset = [(q, z) for q, z in shells if mask(z) == m]
        best = coset[0][0]
        vectors = [list(z) for q, z in coset if q == best]
        pair = len(vectors) == 2 and vectors[0] == [-x for x in vectors[1]]
        rows.append(dict(mask=m, minimum=int(best), vectors=vectors, relevant=pair))
    return rows


def density(n, minimum, det):
    """Packing fraction = pi^pi_power * sqrt(squared_coefficient)."""
    if (type(n) is not int or n < 1 or type(minimum) not in (int, Q)
            or type(det) not in (int, Q) or min(minimum, det) <= 0):
        raise ValueError("invalid density inputs")
    m = n // 2
    unit = Q(2**(m + 1), prod(range(1, n + 1, 2))) if n % 2 else Q(1, factorial(m))
    return dict(pi_power=m, squared_coefficient=str(unit**2 * (Q(minimum) / 4)**n / det))


def certificate(name):
    g = cartan(name)
    n = len(g)
    det, inv = dual(g)
    shells = _catalog(name, False)
    q = shells[0][0]
    d_shells = _catalog(name, True)
    dq = d_shells[0][0]
    roots = [list(v) for a, v in shells if a == q]
    dual_vectors = [list(v) for a, v in d_shells if a == dq]
    row = dict(kind="root", id=name, name=name, gram=g, determinant=int(det),
               minimum=int(q), hermite_power=str(q**n / det), kissing=len(roots),
               roots=roots, density=density(n, q, det),
               dual=dict(gram=[[str(x) for x in line] for line in inv],
                         minimum=str(dq), vectors=dual_vectors,
                         density=density(n, dq, 1 / det)))
    if name == "E8":
        row["norm4"] = [list(v) for a, v in shells if a == 4]
    if name in ("A2", "A3", "D4"):
        row["cosets"] = _cosets(shells, n)
        row["relevant"] = sorted(v for c in row["cosets"] if c["relevant"]
                                 for v in c["vectors"])
        row["obstruction"] = dict(candidate=[3 * x for x in roots[0]], shorter=roots[0][:])
    return row


def records():
    return [certificate(name) for name in TARGETS]


def _same(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(b, dict):
        return a.keys() == b.keys() and all(_same(a[k], v) for k, v in b.items())
    if isinstance(b, list):
        return len(a) == len(b) and all(_same(x, y) for x, y in zip(a, b))
    return a == b


def verify(row):
    """Reconstruct all shells, including ties, and check the geometric invariants."""
    if type(row) is not dict or type(row.get("name")) is not str or row["name"] not in TARGETS:
        raise ValueError("unknown root system")
    name = row["name"]
    expected = certificate(name)
    if row.keys() != expected.keys():
        raise ValueError("root fields")
    for k, v in expected.items():
        if not _same(row[k], v):
            raise ValueError(f"{name}: inconsistent {k}")
    g = row["gram"]
    if (row["determinant"], row["hermite_power"], row["kissing"]) != TARGETS[name]:
        raise ValueError("extremal target")
    if row["minimum"] != 2 or any(form(g, v) != 2 for v in row["roots"]):
        raise ValueError("minimal shell")
    if name == "E8" and (len(row["norm4"]) != 2160 or any(form(g, z) != 4 for z in row["norm4"])):
        raise ValueError("second shell")
    d = row["dual"]
    inv = [[Q(x) for x in line] for line in d["gram"]]
    for i, line in enumerate(g):
        for j, col in enumerate(zip(*inv)):
            if sum(x * y for x, y in zip(line, col)) != int(i == j):
                raise ValueError("dual Gram inverse")
    if any(form(inv, z) != Q(d["minimum"]) for z in d["vectors"]):
        raise ValueError("dual vector norm")
    if "cosets" in row:
        v, w = row["obstruction"]["candidate"], row["obstruction"]["shorter"]
        if mask(v) != mask(w) or form(g, v) <= form(g, w) or row["relevant"] != row["roots"]:
            raise ValueError("Voronoi witness")
