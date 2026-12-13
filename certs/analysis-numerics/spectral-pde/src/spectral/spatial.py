"""Rational spatial operators and certificates on unit, x-fast Cartesian grids.

The producer sums stencil rows. The checker reconstructs the bilinear form
from oriented faces, including the exterior edges for zero Dirichlet data.
"""

from fractions import Fraction as Q
from math import prod
import re


_BOUNDARIES = ("dirichlet", "neumann", "periodic")
_CASES = {
    f"space-{len(shape)}d-{boundary}-{kind}": (shape, boundary, kind)
    for shape in ((5,), (3, 3))
    for boundary in _BOUNDARIES
    for kind in ("laplacian", "variable")
}
_CASES["space-1d-dirichlet-centered"] = ((5,), "dirichlet", "centered")
CASE_IDS = tuple(_CASES)
_SCALE = 4096
_COMMON = {
    "id", "shape", "boundary", "kind", "matrix", "rows", "inverse",
    "maximum", "negative",
}
_SYMMETRIC = {
    "faces", "potential", "lower", "pivots", "gershgorin", "rayleigh",
    "characteristic", "sturm", "intervals",
}


def _require(test, label):
    if not test:
        raise ValueError(f"spatial certificate failed at {label}")


def _identity(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def _multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def inverse(matrix):
    """Gauss–Jordan inverse of a nonsingular rational matrix."""
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("a nonempty square matrix is required")
    if any(type(x) not in (int, Q) for row in matrix for x in row):
        raise TypeError("inverse requires int or Fraction entries")
    aug = [list(map(Q, row)) + e for row, e in zip(matrix, _identity(n))]
    for k in range(n):
        pos = next((i for i in range(k, n) if aug[i][k]), None)
        if pos is None:
            raise ValueError("singular matrix")
        aug[k], aug[pos] = aug[pos], aug[k]
        aug[k] = [x / aug[k][k] for x in aug[k]]
        for i in range(n):
            if i != k and aug[i][k]:
                aug[i] = [x - aug[i][k] * y for x, y in zip(aug[i], aug[k])]
    return [row[n:] for row in aug]


def operator(shape, boundary, kind="laplacian"):
    """Return -div(a grad) + q, or -Δ + 6 D₀ for centered 1D transport.

    A forward face along axis r leaving site i has variable weight
    1 + (i+1+r)/4. The lower exterior has i = -1. The reaction is
    (i+1)/8. Missing Neumann faces carry zero flux.
    """
    if (not isinstance(shape, (list, tuple)) or len(shape) not in (1, 2)
            or any(type(d) is not int or d < 1 for d in shape)
            or boundary not in _BOUNDARIES or kind not in ("laplacian", "variable", "centered")):
        raise ValueError("invalid grid or operator")
    if kind == "centered" and (len(shape) != 1 or boundary != "dirichlet"):
        raise ValueError("centered transport requires a 1D Dirichlet grid")
    n = prod(shape)
    a = [[Q(0)] * n for _ in range(n)]
    for i, row in enumerate(a):
        if kind == "variable":
            row[i] = Q(i + 1, 8)
        for axis, length in enumerate(shape):
            stride = prod(shape[:axis])
            for sign in (-1, 1):
                coord = (i // stride) % length + sign
                j = i + sign * stride
                if not 0 <= coord < length:
                    if boundary == "neumann":
                        continue
                    j = j - sign * length * stride if boundary == "periodic" else -1
                owner = i if sign == 1 else j
                weight = 1 + Q(owner + 1 + axis, 4) if kind == "variable" else 1
                row[i] += weight
                if j >= 0:
                    row[j] -= weight
                    if kind == "centered":
                        row[j] += 3 * sign
    return a


def _coefficients(shape, boundary, variable):
    """Enumerate each face once, including parallel edges on two-site cycles."""
    n = prod(shape)
    faces = []
    for axis, length in enumerate(shape):
        stride = prod(shape[:axis])
        for i in range(n):
            coord = i // stride % length
            if coord == 0 and boundary == "dirichlet":
                faces.append([-1, i, 1 + Q(axis, 4) if variable else Q(1)])
            j = i + stride
            if coord == length - 1:
                if boundary == "neumann":
                    continue
                j = i - (length - 1) * stride if boundary == "periodic" else -1
            faces.append([i, j, 1 + Q(i + axis + 1, 4) if variable else Q(1)])
    return faces, [Q(i + 1, 8) if variable else Q(0) for i in range(n)]


def _green_form(faces, potential):
    """Return Dᵀ diag(a) D + diag(q) in the nodal basis."""
    n = len(potential)
    d = [[int(j == k) - int(i == k) for k in range(n)] for i, j, _ in faces]
    weighted = [[w * x for x in row] for row, (_, _, w) in zip(d, faces)]
    gram = _multiply(zip(*d), weighted) if d else [[Q(0)] * n for _ in range(n)]
    for i, q in enumerate(potential):
        gram[i][i] += q
    return gram


def _ldl(a):
    """Unpivoted symmetric elimination, permitting a terminal zero pivot."""
    n = len(a)
    lower = _identity(n)
    d = []
    for j in range(n):
        d.append(a[j][j] - sum(lower[j][k] ** 2 * d[k] for k in range(j)))
        if j + 1 < n and not d[j]:
            raise ValueError("nonterminal zero pivot")
        for i in range(j + 1, n):
            correction = sum(lower[i][k] * d[k] * lower[j][k] for k in range(j))
            lower[i][j] = (a[i][j] - correction) / d[j]
    return lower, d


def _bounds(a, shape):
    radii = [sum(map(abs, row)) - abs(row[i]) for i, row in enumerate(a)]
    discs = [min(a[i][i] - r for i, r in enumerate(radii)),
             max(a[i][i] + r for i, r in enumerate(radii))]
    n = len(a)
    signs = [(-1) ** (i % shape[0] + i // shape[0]) for i in range(n)]
    high = sum(signs[i] * x * signs[j] for i, row in enumerate(a) for j, x in enumerate(row))
    return discs, [sum(map(sum, a)) / n, high / n]


def _characteristic(a):
    """Faddeev–LeVerrier coefficients of det(xI - A) in ascending order."""
    n = len(a)
    b = _identity(n)
    p = [Q(1)]
    for k in range(1, n + 1):
        b = _multiply(a, b)
        coeff = -sum(b[i][i] for i in range(n)) / k
        p.append(coeff)
        for i in range(n):
            b[i][i] += coeff
    return p[::-1]


def _det_shift(a, x):
    """Independent determinant evaluation by row elimination."""
    n = len(a)
    b = [[x * int(i == j) - v for j, v in enumerate(row)] for i, row in enumerate(a)]
    det = Q(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if b[i][j]), None)
        if pivot is None:
            return Q(0)
        if pivot != j:
            b[j], b[pivot] = b[pivot], b[j]
            det = -det
        det *= b[j][j]
        for i in range(j + 1, n):
            if b[i][j]:
                factor = b[i][j] / b[j][j]
                for k in range(j + 1, n):
                    b[i][k] -= factor * b[j][k]
    return det


def _derivative(p):
    return [k * p[k] for k in range(1, len(p))]


def _eval(p, x):
    y = Q(0)
    for c in reversed(p):
        y = y * x + c
    return y


def _sturm(p):
    """Signed Euclidean chain with positive normalization of each remainder."""
    chain = [p, _derivative(p)]
    while True:
        rem, divisor = list(chain[-2]), chain[-1]
        while len(rem) >= len(divisor):
            factor = rem[-1] / divisor[-1]
            offset = len(rem) - len(divisor)
            for i, c in enumerate(divisor):
                rem[i + offset] -= factor * c
            while rem and rem[-1] == 0:
                rem.pop()
        if not rem:
            return chain
        chain.append([-c / abs(rem[-1]) for c in rem])


def _variations(values):
    signs = [x < 0 for x in values if x]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def _cut(i):
    # 8A is integral for these grids. A rational eigenvalue of 8A must
    # be integral. Thus no half-cell cut can hit a root, even of a minor.
    return Q(2 * i - 1, 2 * _SCALE)


def _isolate(chain, bounds):
    # Descartes' rule is exact for a real-rooted polynomial. The sign
    # variations of p(x + t) count roots right of t, with multiplicity.
    derivatives = [chain[0]]
    while len(derivatives[-1]) > 1:
        derivatives.append(_derivative(derivatives[-1]))

    def count(polys, i):
        return _variations(_eval(p, _cut(i)) for p in polys)

    def bisect(i, j, left, right):
        if left == right:
            return
        if j == i + 1:
            if left - right != 1:
                raise ValueError("distinct eigenvalues share a cell")
            yield [_cut(i), _cut(j), count(derivatives, i) - count(derivatives, j)]
            return
        k = (i + j) // 2
        middle = count(chain, k)
        yield from bisect(i, k, left, middle)
        yield from bisect(k, j, middle, right)

    lo = bounds[0] // 1 * _SCALE
    hi = (bounds[1] // 1 + 2) * _SCALE
    return list(bisect(lo, hi, count(chain, lo), count(chain, hi)))


def _encode(value):
    if isinstance(value, Q):
        return str(value)
    if isinstance(value, list):
        return [_encode(x) for x in value]
    return value


def _negative(inv):
    for i, row in enumerate(inv):
        for j, x in enumerate(row):
            if x < 0:
                return [i, j, x]
    return []


def records():
    """Yield deterministic JSON witnesses for the prescribed grid family."""
    for name, (shape, boundary, kind) in _CASES.items():
        a = operator(shape, boundary, kind)
        rows = list(map(sum, a))
        singular = not any(rows)
        inv = [] if singular else inverse(a)
        negative = _negative(inv)
        maximum = "strict" if min(rows) > 0 else "weak"
        if singular or negative:
            maximum = "singular" if singular else "violation"
        out = dict(id=name, shape=list(shape), boundary=boundary, kind=kind,
                   matrix=a, rows=rows, inverse=inv, maximum=maximum, negative=negative)
        if kind != "centered":
            faces, potential = _coefficients(shape, boundary, kind == "variable")
            lower, pivots = _ldl(a)
            discs, rayleigh = _bounds(a, shape)
            p = _characteristic(a)
            chain = _sturm(p)
            out.update(faces=faces, potential=potential, lower=lower, pivots=pivots,
                       gershgorin=discs, rayleigh=rayleigh, characteristic=p,
                       sturm=chain, intervals=_isolate(chain, discs))
        yield {k: _encode(v) for k, v in out.items()}


def _same(actual, expected):
    """Compare typed lists so a boolean cannot pass for an integer index."""
    if type(actual) is not type(expected):
        return False
    if type(actual) is list:
        return len(actual) == len(expected) and all(
            _same(a, b) for a, b in zip(actual, expected)
        )
    return actual == expected


def _rational(s):
    _require(type(s) is str and len(s) <= 256 and re.fullmatch(
        r"-?[0-9]+(?:/[1-9][0-9]*)?", s), "rational syntax")
    q = Q(s)
    _require(s == str(q), "reduced rational")
    return q


def _array(xs, n, parse=_rational):
    _require(type(xs) is list and len(xs) == n, "array length")
    return [parse(x) for x in xs]


def _check_maximum(a, rec, singular, centered):
    n = len(a)
    off = [x for i, row in enumerate(a) for j, x in enumerate(row) if i != j]
    rows = list(map(sum, a))
    _require(_same(rec["rows"], _encode(rows)), "row sums")
    if singular:
        _require(not any(rows) and rec["inverse"] == [] and rec["negative"] == []
                 and rec["maximum"] == "singular", "constant nullspace")
        return
    inv = _array(rec["inverse"], n, lambda row: _array(row, n))
    _require(_multiply(a, inv) == _identity(n), "right inverse")
    negative = _negative(inv)
    _require(_same(rec["negative"], _encode(negative)), "inverse witness")
    if centered:
        _require(max(off) > 0 and negative and rec["maximum"] == "violation",
                 "centered obstruction")
    else:
        status = "strict" if min(rows) > 0 else "weak"
        _require(max(off) <= 0 and min(rows) >= 0 and not negative
                 and rec["maximum"] == status, "maximum principle")


def _check_ldl(a, rec, singular):
    n = len(a)
    lower = _array(rec["lower"], n, lambda row: _array(row, n))
    pivots = _array(rec["pivots"], n)
    for i, row in enumerate(lower):
        _require(row[i] == 1 and not any(row[i + 1:]), "unit lower triangle")
    _require(all(x > 0 for x in pivots[:-1]) and
             (pivots[-1] == 0 if singular else pivots[-1] > 0), "pivot signs")
    ld = [[x * d for x, d in zip(row, pivots)] for row in lower]
    _require(_multiply(ld, list(zip(*lower))) == a, "LDL reconstruction")


def _inertia(a, t):
    shifted = [row.copy() for row in a]
    for i, row in enumerate(shifted):
        row[i] -= t
    _, d = _ldl(shifted)
    return sum(x < 0 for x in d)


def _check_spectrum(a, rec, shape):
    n = len(a)
    discs, rayleigh = _bounds(a, shape)
    _require(_same(rec["gershgorin"], _encode(discs)) and
             _same(rec["rayleigh"], _encode(rayleigh)), "spectral bounds")
    p = _array(rec["characteristic"], n + 1)
    _require(p[-1] == 1 and all(_eval(p, k) == _det_shift(a, k)
                                for k in range(n + 1)), "determinant polynomial")
    chain = _sturm(p)
    _require(_same(rec["sturm"], _encode(chain)), "Sturm recurrence")
    boxes = rec["intervals"]
    _require(type(boxes) is list and 1 <= len(boxes) <= n, "cell count")
    end = None
    count = 0
    for box in boxes:
        _require(type(box) is list and len(box) == 3, "cell shape")
        lo, hi, m = _rational(box[0]), _rational(box[1]), box[2]
        _require(type(m) is int and 1 <= m <= n and (end is None or end <= lo)
                 and hi - lo == Q(1, _SCALE) and lo == _cut(hi * _SCALE // 1)
                 and hi >= discs[0] and lo <= discs[1], "spectral cell")
        left = _variations(_eval(f, lo) for f in chain)
        right = _variations(_eval(f, hi) for f in chain)
        _require(_eval(p, lo) and _eval(p, hi) and left - right == 1,
                 "Sturm root isolation")
        _require(_inertia(a, hi) - _inertia(a, lo) == m, "eigenvalue multiplicity")
        count += m
        end = hi
    _require(count == n, "spectrum coverage")


def verify(record):
    """Check one catalog entry by witness identities. Raise ValueError on failure."""
    _require(type(record) is dict and type(record.get("id")) is str
             and record["id"] in _CASES, "identifier")
    shape, boundary, kind = _CASES[record["id"]]
    centered = kind == "centered"
    singular = kind == "laplacian" and boundary != "dirichlet"
    _require(record.keys() == (_COMMON if centered else _COMMON | _SYMMETRIC)
             and _same(record["shape"], list(shape)) and record["boundary"] == boundary
             and record["kind"] == kind, "problem specification")
    if centered:
        n = shape[0]
        a = [[Q({-1: -4, 0: 2, 1: 2}.get(j - i, 0)) for j in range(n)] for i in range(n)]
    else:
        faces, potential = _coefficients(shape, boundary, kind == "variable")
        _require(_same(record["faces"], _encode(faces)) and
                 _same(record["potential"], _encode(potential)), "face and site data")
        a = _green_form(faces, potential)
        _require(a == [list(col) for col in zip(*a)], "self-adjointness")
    _require(_same(record["matrix"], _encode(a)), "operator reconstruction")
    _check_maximum(a, record, singular, centered)
    if not centered:
        _check_ldl(a, record, singular)
        _check_spectrum(a, record, shape)
