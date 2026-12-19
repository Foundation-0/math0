"""Exact column-basis reduction and verification in a positive definite metric.

The producer updates a triangular Gram factorization. The checker orthogonalizes
the supplied columns directly. Only the binary64 comparison uses floating point.
"""

from fractions import Fraction
from math import isqrt

STANDARD = Fraction(3, 4)
STRONG = Fraction(99, 100)
HALF = Fraction(1, 2)


def _require(ok, error):
    if not ok:
        raise ValueError(error)


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _mul(a, b):
    columns = _transpose(b)
    return [[_dot(row, col) for col in columns] for row in a]


def _congruence(g, u):
    return _mul(_transpose(u), _mul(g, u))


def _matrix(a, rows, cols, types=(int,)):
    return (type(a) is list and len(a) == rows
            and all(type(row) is list and len(row) == cols
                    and all(type(x) in types for x in row) for row in a))


def gram_schmidt(gram):
    """Return mu and D such that gram = mu diag(D) mu^T, with unit diagonal mu."""
    n = len(gram)
    _require(n and _matrix(gram, n, n, (int, Fraction)) and gram == _transpose(gram),
             "expected a symmetric rational Gram matrix")
    mu = _identity(n)
    norms = []
    for i in range(n):
        for j in range(i + 1):
            residual = Fraction(gram[i][j]) - sum(
                mu[i][k] * mu[j][k] * norms[k] for k in range(j))
            if i == j:
                _require(residual > 0, "Gram matrix is not positive definite")
                norms.append(residual)
            else:
                mu[i][j] = residual / norms[j]
    return mu, norms


def _gram(basis, metric):
    n = len(basis)
    _require(n and basis[0] and _matrix(basis, n, len(basis[0]), (int, Fraction)),
             "expected a nonempty rational column basis")
    if metric is None:
        metric = _identity(n)
    _require(len(metric) == n, "incompatible metric")
    gram_schmidt(metric)
    return _congruence(metric, basis)


def _size_reduce(u, mu, i):
    # Adding earlier columns preserves all orthogonalized vectors.
    for j in range(i - 1, -1, -1):
        q = round(mu[i][j])
        if q:
            for row in u:
                row[i] -= q * row[j]
            for k in range(j + 1):
                mu[i][k] -= q * mu[j][k]


def _swap(u, i):
    for row in u:
        row[i - 1], row[i] = row[i], row[i - 1]


def gauss(basis, metric=None):
    """Return (reduced basis, U) by rank-two Lagrange–Gauss reduction."""
    gram = _gram(basis, metric)
    _require(len(gram) == 2, "Gauss reduction requires rank two")
    u = _identity(2)
    while True:
        mu, norms = gram_schmidt(_congruence(gram, u))
        _size_reduce(u, mu, 1)
        if norms[0] <= norms[1] + mu[1][0] ** 2 * norms[0]:
            return _mul(basis, u), u
        _swap(u, 1)


def _lll_tail(gram, u, delta, start):
    """Reduce the projected tail without permuting the fixed prefix."""
    mu, norms = gram_schmidt(_congruence(gram, u))
    i = start
    while i < len(gram):
        _size_reduce(u, mu, i)
        if i > start and (delta - mu[i][i - 1] ** 2) * norms[i - 1] > norms[i]:
            _swap(u, i)
            mu, norms = gram_schmidt(_congruence(gram, u))
            i = max(start, i - 1)
        else:
            i += 1
    return mu, norms


def lll(basis, metric=None, delta=STANDARD):
    """Return (LLL-reduced basis, U), for exact 1/4 < delta < 1."""
    _require(type(delta) is Fraction and Fraction(1, 4) < delta < 1,
             "delta must be an exact Fraction in (1/4,1)")
    gram = _gram(basis, metric)
    u = _identity(len(gram))
    _lll_tail(gram, u, delta, 0)
    return _mul(basis, u), u


def projected_shortest(mu, norms, start):
    """Return minimum squared norm, one witness and multiplicity after projection.

    Search the closed ellipsoid through the first projected column. If the
    center of a slice is p/d and its squared radius is r, the integer constraint
    is |d*z - p| <= floor(sqrt(d*d*r)). Boundary ties are retained.
    """
    n = len(norms)
    _require(0 <= start < n, "invalid projection")
    best = norms[start]
    witness = [1] + [0] * (n - start - 1)
    count = 0
    z = [0] * n

    def visit(i, partial):
        nonlocal best, witness, count
        if i < start:
            if partial and partial <= best:
                if partial < best:
                    best, witness, count = partial, z[start:], 0
                count += 1
            return
        center = -sum((mu[j][i] * z[j] for j in range(i + 1, n)), Fraction())
        p, d = center.numerator, center.denominator
        radius2 = (best - partial) / norms[i]
        width = isqrt((radius2.numerator * d * d) // radius2.denominator)
        for a in range((p - width + d - 1) // d, (p + width) // d + 1):
            cost = partial + norms[i] * (a - center) ** 2
            if cost <= best:
                z[i] = a
                visit(i - 1, cost)

    visit(n - 1, Fraction())
    _require(count > 0, "projection search lost its first column")
    return best, witness, count


def _completion(vector):
    """Complete a primitive column using inverse Euclidean row operations."""
    x = list(vector)
    u = _identity(len(x))
    # u*x is invariant while x is reduced to plus or minus the first unit vector.
    for i in range(1, len(x)):
        while x[i]:
            q, remainder = divmod(x[0], x[i])
            x[0], x[i] = x[i], remainder
            for row in u:
                row[0], row[i] = q * row[0] + row[i], row[0]
    _require(abs(x[0]) == 1, "nonprimitive shortest vector")
    if x[0] < 0:
        for row in u:
            row[0] = -row[0]
    return u


def hkz(basis, metric=None):
    """Return (HKZ-reduced basis, U) by exact projected shortest-vector search."""
    gram = _gram(basis, metric)
    u = _identity(len(gram))
    mu, norms = _lll_tail(gram, u, STRONG, 0)
    for i in range(len(gram) - 1):
        best, z, _ = projected_shortest(mu, norms, i)
        if best < norms[i]:
            block = _completion(z)
            for row in u:
                row[i:] = _mul([row[i:]], block)[0]
            mu, norms = gram_schmidt(_congruence(gram, u))
            _size_reduce(u, mu, i)
            mu, norms = _lll_tail(gram, u, STRONG, i + 1)
    return _mul(basis, u), u


def _inverse_det(u):
    """Return an integral inverse and the signed determinant by elimination."""
    n = len(u)
    a = [list(map(Fraction, row + e)) for row, e in zip(u, _identity(n), strict=True)]
    det = Fraction(1)
    for i in range(n):
        pivot = next((k for k in range(i, n) if a[k][i]), None)
        _require(pivot is not None, "singular transform")
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            det = -det
        p = a[i][i]
        det *= p
        a[i] = [x / p for x in a[i]]
        for k, row in enumerate(a):
            if k != i and row[i]:
                a[k] = [x - row[i] * y for x, y in zip(row, a[i], strict=True)]
    _require(abs(det) == 1, "non-unimodular transform")
    return [[int(x) for x in row[n:]] for row in a], int(det)


def _check_transform(basis, reduced, u, inverse, det):
    n = len(u)
    _require(_matrix(u, n, n) and _matrix(inverse, n, n), "nonintegral transform")
    _require(type(det) is int and det in (-1, 1) and _inverse_det(u)[1] == det,
             "incorrect determinant")
    _require(_mul(u, inverse) == _mul(inverse, u) == _identity(n), "inverse mismatch")
    _require(_mul(basis, u) == reduced, "basis mismatch")


def _orthogonalize(basis, metric):
    """Verify in ambient coordinates without using the producer's LDL factors."""
    mu = _identity(len(basis[0]))
    stars, norms = [], []
    for i, col in enumerate(_transpose(basis)):
        dual = [_dot(row, col) for row in metric]
        v = list(map(Fraction, col))
        for j, star in enumerate(stars):
            q = _dot(dual, star) / norms[j]
            mu[i][j] = q
            v = [x - q * y for x, y in zip(v, star, strict=True)]
        stars.append(v)
        norm = _dot(v, dual)
        _require(norm > 0, "rank deficiency")
        norms.append(norm)
    return mu, norms


def _check_conditions(mu, norms, algorithm, delta):
    for i in range(1, len(norms)):
        _require(all(abs(mu[i][j]) <= HALF for j in range(i)), "size reduction failed")
        rhs = norms[i] + mu[i][i - 1] ** 2 * norms[i - 1]
        _require(delta * norms[i - 1] <= rhs, "Lovasz condition failed")
        if algorithm == "gauss":
            _require(norms[i - 1] <= rhs, "Gauss length order failed")


def _counts(mu, norms, algorithm, drift):
    depth = len(norms) if algorithm == "hkz" else int(algorithm == "gauss" or drift)
    counts = []
    for i in range(depth):
        best, _, count = projected_shortest(mu, norms, i)
        _require(best == norms[i], "shorter projected vector exists")
        counts.append(count)
    return counts


def _drift_bases():
    n = 2**27
    p = 2**31 - 1
    a = p // 3 + 1
    w = 2**40
    return {
        "parallel": [[n, n + 1], [n - 1, n]],
        "modular": [[p, a, a + 1], [0, 1, 0], [0, 0, 1]],
        "knapsack": _identity(3) + [[w, w + 1, w + 2]],
    }


def _binary64(basis):
    """Replay only the first projection, in left-to-right binary64 arithmetic."""
    def scalar_dot(x, y):
        total = 0.0
        for a, b in zip(x, y, strict=True):
            total += a * b
        return total

    x, y = [list(map(float, col)) for col in _transpose(basis)[:2]]
    coefficient = scalar_dot(x, y) / scalar_dot(x, x)
    residual = [b - coefficient * a for a, b in zip(x, y, strict=True)]
    dot, norm = scalar_dot(x, residual), scalar_dot(residual, residual)
    exact = gram_schmidt(_gram(basis, None))[1][1]
    _require(norm == 0 or dot != 0, "no binary64 failure")
    return {"failure": "collapse" if norm == 0 else "nonorthogonal",
            "coefficient_hex": coefficient.hex(), "dot_hex": dot.hex(),
            "squared_norm_hex": norm.hex(), "exact_squared_norm": str(exact)}


def _scramble(n):
    b = _identity(n)
    for j in range(1, n):
        b[j - 1][j] = (-1)**j * (j + 2)
    _swap(b, 1)
    return b


def _methods(n):
    if n == 2:
        yield "gauss", STRONG
    yield "lll", STANDARD
    yield "lll", STRONG
    yield "hkz", STRONG


def ids(grams):
    """Expected identifiers in corpus order, without running reduction."""
    inputs = {**grams, **_drift_bases()}
    return [f"{name}/{algorithm}/{delta}" for name, matrix in inputs.items()
            for algorithm, delta in _methods(len(matrix[0]))]


def records(grams):
    """Build deterministic JSON-ready records for root metrics and drift cases."""
    out = []
    drifts = _drift_bases()
    for name in [*grams, *drifts]:
        if name in drifts:
            b = drifts[name]
            metric = _identity(len(b))
            drift = _binary64(b)
        else:
            metric = grams[name]
            b = _scramble(len(metric))
            drift = {}
        for algorithm, delta in _methods(len(b[0])):
            if algorithm == "lll":
                reduced, u = lll(b, metric, delta)
            else:
                reduced, u = (hkz if algorithm == "hkz" else gauss)(b, metric)
            inverse, det = _inverse_det(u)
            mu, norms = gram_schmidt(_gram(reduced, metric))
            out.append({
                "kind": "reduction", "id": f"{name}/{algorithm}/{delta}",
                "name": name, "algorithm": algorithm, "delta": str(delta),
                "metric": [row[:] for row in metric], "basis": [row[:] for row in b],
                "reduced": reduced,
                "U": u, "inverse": inverse, "det": det,
                "mu": [list(map(str, row)) for row in mu], "norms": list(map(str, norms)),
                "projected_counts": _counts(mu, norms, algorithm, bool(drift)),
                "drift": drift.copy(),
            })
    return out


_FIELDS = frozenset("kind id name algorithm delta metric basis reduced U inverse det "
                    "mu norms projected_counts drift".split())


def verify(record, grams=None):
    """Check a reduction certificate against the given or standard root metrics."""
    r = record
    _require(type(r) is dict and r.keys() == _FIELDS and r["kind"] == "reduction",
             "invalid reduction fields")
    name, algorithm = r["name"], r["algorithm"]
    _require(type(name) is str and type(algorithm) is str, "invalid labels")
    drifts = _drift_bases()
    metric = r["metric"]
    if name in drifts:
        b = drifts[name]
        expected_metric = _identity(len(b))
        drift = _binary64(b)
    else:
        _require(name in ("A2", "A3", "D4", "E6", "E7", "E8"), "unknown root metric")
        if grams is None:
            if __package__:
                from . import roots
            else:
                import roots
            grams = roots.grams()
        _require(name in grams, "missing root metric")
        b = _scramble(int(name[1]))
        expected_metric = grams[name]
        drift = {}
    n, rank = len(b), len(b[0])
    _require(_matrix(metric, n, n) and metric == expected_metric, "metric mismatch")
    gram_schmidt(metric)
    _require(_matrix(r["basis"], n, rank) and r["basis"] == b, "input mismatch")
    _require(_matrix(r["reduced"], n, rank), "invalid reduced basis")
    _require(r["drift"] == drift, "binary64 witness mismatch")
    _require((algorithm, r["delta"]) in [(a, str(d)) for a, d in _methods(rank)],
             "unsupported algorithm or delta")
    delta = Fraction(r["delta"])
    _require(r["id"] == f"{name}/{algorithm}/{delta}", "identifier mismatch")
    _require(_matrix(r["U"], rank, rank), "invalid transform")
    _check_transform(b, r["reduced"], r["U"], r["inverse"], r["det"])
    mu, norms = _orthogonalize(r["reduced"], metric)
    _require(r["mu"] == [list(map(str, row)) for row in mu], "GS coefficients mismatch")
    _require(r["norms"] == list(map(str, norms)), "GS lengths mismatch")
    _check_conditions(mu, norms, algorithm, delta)
    counts = r["projected_counts"]
    _require(type(counts) is list and all(type(x) is int for x in counts)
             and counts == _counts(mu, norms, algorithm, bool(drift)),
             "projected multiplicity mismatch")
