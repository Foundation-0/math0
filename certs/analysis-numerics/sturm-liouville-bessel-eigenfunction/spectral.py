"""Certificates for separated finite chains, exact eigenbases and two failures."""

from fractions import Fraction as Q
from math import ceil, comb
from unittest.mock import patch

import inertia

FAMILIES = ("sine", "binomial", "dirichlet", "neumann", "robin")


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def chain(family, n):
    """Return p[0..n], q, w and the two ghost-to-interior ratios."""
    _require(family in FAMILIES and n >= 1, "unknown chain")
    if family == "sine":
        return (Q(1),) * (n + 1), (Q(0),) * n, (Q(1),) * n, (Q(0), Q(0))
    if family == "binomial":
        w = tuple(Q(comb(n - 1, i)) for i in range(n))
        interior = tuple((n - i) * w[i - 1] for i in range(1, n))
        return (Q(1), *interior, Q(1)), (Q(0),) * n, w, (Q(1), Q(1))

    p = tuple(Q(2 + (7 * j + n) % 11, 2 + j % 3) for j in range(n + 1))
    q = tuple(Q((5 * j + n) % 13 - 6, 1 + j % 4) for j in range(n))
    w = tuple(Q(3 + (2 * j + n) % 7, 2 + j % 5) for j in range(n))
    ends = {"dirichlet": (Q(0), Q(0)), "neumann": (Q(1), Q(1)),
            "robin": (Q(2, 3), Q(-1, 4))}
    return p, q, w, ends[family]


def _extend(u, ends):
    return [ends[0] * u[0], *u, ends[1] * u[-1]]


def _apply(p, q, u):
    flux = [t * (u[j + 1] - u[j]) for j, t in enumerate(p)]
    return [flux[j] - flux[j + 1] + a * u[j + 1] for j, a in enumerate(q)]


def _trace(p, u, v):
    return (p[-1] * (u[-2] * v[-1] - u[-1] * v[-2])
            - p[0] * (u[0] * v[1] - u[1] * v[0]))


def _green(boundary, n):
    p, q, _, ends = chain("dirichlet" if boundary == "free" else boundary, n)
    u = [Q(j + 1, j + 2) for j in range(n + 2)]
    v = [Q((-1)**j * (2 * j + 1), j + 3) for j in range(n + 2)]
    if boundary != "free":
        u, v = _extend(u[1:-1], ends), _extend(v[1:-1], ends)
    return dict(kind="green", n=n, boundary=boundary,
                u=list(map(str, u)), v=list(map(str, v)), trace=str(_trace(p, u, v)))


def _verify_green(row):
    n, boundary = row["n"], row["boundary"]
    free = boundary == "free"
    p, q, w, ends = chain("dirichlet" if free else boundary, n)
    u, v = [list(map(Q, row[key])) for key in ("u", "v")]
    _require(len(u) == len(v) == n + 2, "boundary vector length")
    if not free:
        for z in (u, v):
            _require(z == _extend(z[1:-1], ends), "incorrect exterior value")
    lu, lv = _apply(p, q, u), _apply(p, q, v)
    bulk = sum(lu[i] * v[i + 1] - lv[i] * u[i + 1] for i in range(n))
    _require(bulk == _trace(p, u, v) == Q(row["trace"]), "Green boundary form")
    _require(free or not bulk, "boundary form did not vanish")

    # Compare every coefficient of the alternating bilinear form, including
    # the exterior columns for free traces. B = W^{-1} L acts on the interior.
    dim = n + 2 if free else n
    basis = [[int(i == j) for i in range(dim)] for j in range(dim)]
    if not free:
        basis = [_extend(z, ends) for z in basis]
    b = [[x / t for x, t in zip(_apply(p, q, z), w, strict=True)] for z in basis]
    for i, z in enumerate(basis):
        for j in range(i):
            y = basis[j]
            coeff = sum(w[k] * (b[i][k] * y[k + 1] - b[j][k] * z[k + 1])
                        for k in range(n) if y[k + 1] or z[k + 1])
            _require(coeff == _trace(p, z, y) and (free or not coeff),
                     "weighted Green coefficient")


def _diagonal(p, q, ends):
    d = [p[i] + p[i + 1] + a for i, a in enumerate(q)]
    d[0] -= p[0] * ends[0]
    d[-1] -= p[-1] * ends[1]
    return d


def minors(p, d, w, x):
    """D_j(x) = det(L_j - x W_j) in increasing leading order."""
    values = [Q(1), d[0] - x * w[0]]
    for i in range(1, len(d)):
        values.append((d[i] - x * w[i]) * values[-1] - p[i]**2 * values[-2])
    return values


def _variations(v):
    # Delete zeros, including a possible terminal zero at the query eigenvalue.
    signs = [x > 0 for x in v if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def _separators(p, d, w):
    """Separate the combined spectrum of the two largest leading blocks."""
    limit = 1 + ceil(max((abs(a) + p[i] + p[i + 1]) / w[i] for i, a in enumerate(d)))
    cuts = [Q(-limit)]

    def split(left, right, lo, hi):
        if hi == lo:
            return
        if hi == lo + 1:
            cuts.append(right)
            return
        # Shift away from roots before using a point as an open bracket end.
        x = (left + right) / 2
        ds = minors(p, d, w, x)
        while not ds[-1] or not ds[-2]:
            x = (x + right) / 2
            ds = minors(p, d, w, x)
        mid = _variations(ds) + _variations(ds[:-1])
        split(left, x, lo, mid)
        split(x, right, mid, hi)

    split(cuts[0], Q(limit), 0, 2 * len(d) - 1)
    return cuts


def _queries(family, n, d, w):
    xs = {Q(-1, 3), Q(0), Q(1), Q(2), Q(3), d[0] / w[0], d[-1] / w[-1]}
    if family == "binomial":
        xs.update(Q(2 * k) for k in range(n))
    return sorted(xs)


def _binomial_vector(n, k):
    # [t^k] (1-t)^i (1+t)^(n-1-i) at i = 0,...,n-1.
    return [sum((-1)**r * comb(i, r) * comb(n - 1 - i, k - r) for r in range(k + 1))
            for i in range(n)]


def _signs(family, n):
    if family == "sine":
        # Exact sign of sin(pi*i*m/(n+1)) by its position on the unit circle.
        def sign(j):
            r = j % (2 * n + 2)
            return 0 if r in (0, n + 1) else (1 if r <= n else -1)
        return [[sign(i * m) for i in range(1, n + 1)] for m in range(1, n + 1)]
    if family == "binomial":
        return [[(v > 0) - (v < 0) for v in _binomial_vector(n, k)] for k in range(n)]
    return []


def _spectrum(family, n):
    p, q, w, ends = chain(family, n)
    d = _diagonal(p, q, ends)
    probes = []
    for x in _queries(family, n, d, w):
        ds = minors(p, d, w, x)
        probes.append([str(x), _variations(ds), int(ds[-1] == 0)])
    return dict(kind="spectrum", n=n, family=family,
                p=list(map(str, p)), q=list(map(str, q)), w=list(map(str, w)),
                ends=list(map(str, ends)), separators=list(map(str, _separators(p, d, w))),
                probes=probes, signs=_signs(family, n))


def _verify_sine(n):
    """Check recurrence and Gram matrix in Z[t]/(t^(2n+2)-1)."""
    order = 2 * (n + 1)

    def wave(j):
        c = [0] * order
        c[j % order] += 1
        c[-j % order] -= 1
        return c

    for m in range(1, n + 1):
        # At t = exp(pi*i/(n+1)), wave(j*m) = 2i sin(pi*j*m/(n+1)).
        # D_j(2-t^m-t^-m) wave(m) = wave((j+1)*m).
        prev, cur = wave(0), wave(m)
        for j in range(1, n + 1):
            nxt = [cur[(h - m) % order] + cur[(h + m) % order] - prev[h]
                   for h in range(order)]
            _require(nxt == wave((j + 1) * m), "Chebyshev recurrence")
            prev, cur = cur, nxt
        _require(not any(cur), "sine endpoint")

        for k in range(1, m + 1):
            gram = [0] * order
            for j in range(1, n + 1):
                for a in (-1, 1):
                    for b in (-1, 1):
                        gram[(j * (a * m + b * k)) % order] += a * b
            if m == k:
                gram[0] += order   # (2i)^2 * (n+1)/2 = -order
            # Cancel geometric sums. Each factor 1-t^d is nonzero at a
            # primitive root, so multiplying the residual by it is reversible.
            for d in (m + k, m - k):
                if d:
                    gram = [gram[h] - gram[h - d] for h in range(order)]
            _require(not any(gram), "sine inner product")


def _check_vector(p, q, w, ends, x, vector, k):
    y = _apply(p, q, _extend(vector, ends))
    _require(y == [x * t * u for t, u in zip(w, vector, strict=True)], "eigenvector residual")
    _require(vector[0] and vector[-1] and _variations(vector) == k, "nodal count")


def _check_counts(p, q, w, ends, x, ds):
    size = len(ds) - 1
    sig = inertia.signature(p, q, w, ends, x, size)
    v, z = _variations(ds), int(ds[-1] == 0)
    _require(sig == (v, z, size - v - z), "Sturm vs inertia")
    for i in range(1, size):
        _require(ds[i] or ds[i - 1] * ds[i + 1] < 0, "unbracketed zero")
    return v, z


def _verify_spectrum(row):
    n, family = row["n"], row["family"]
    params = tuple(tuple(map(Q, row[key])) for key in ("p", "q", "w", "ends"))
    p, q, w, ends = params
    _require(min(p) > 0 and min(w) > 0, "positivity")
    _require(params == chain(family, n), "coefficient mismatch")
    d = _diagonal(p, q, ends)
    cuts = list(map(Q, row["separators"]))
    _require(len(cuts) == 2 * n and all(a < b for a, b in zip(cuts, cuts[1:])),
             "separator order")
    for i, x in enumerate(cuts):
        ds = minors(p, d, w, x)
        for prefix, expected in ((ds, (i + 1) // 2), (ds[:-1], i // 2)):
            # Alternating strict flips exhaust degrees n and n-1. Thus in
            # each full-root bracket V(D_0,...,D_{n-1}) is constant at k,
            # the sign changes of the eigenvector D_j/(p_1 ... p_j).
            _require(prefix[-1] * (-1)**expected > 0, "interlacing sign")
            _require(_check_counts(*params, x, prefix) == (expected, 0),
                     "interlacing count")

    xs = _queries(family, n, d, w)
    _require(len(row["probes"]) == len(xs), "probe count")
    for x, probe in zip(xs, row["probes"], strict=True):
        ds = minors(p, d, w, x)
        k, nullity = _check_counts(*params, x, ds)
        _require(probe == [str(x), k, nullity], "shift certificate")
        if nullity:
            vector = [Q(1)]
            scale = Q(1)
            for j in range(1, n):
                scale *= p[j]
                vector.append(ds[j] / scale)
            _check_vector(*params, x, vector, k)

    _require(row["signs"] == _signs(family, n), "corrupt sign word")
    for k, signs in enumerate(row["signs"]):
        _require(_variations(signs) == k, "wrong sign changes")
    if family == "sine":
        _require(d == [2] * n and w == (1,) * n and p[1:-1] == (1,) * (n - 1),
                 "sine stencil")
        _verify_sine(n)
    if family == "binomial":
        basis = []
        for k in range(n):
            v = _binomial_vector(n, k)
            _check_vector(*params, Q(2 * k), v, k)
            for prev in basis:
                _require(not sum(w[i] * v[i] * prev[i] for i in range(n)),
                         "weighted orthogonality")
            basis.append(v)


def _split():
    return dict(kind="split", p=[1, 1, 0, 1, 1], q=[0, 1, 1, 0], repeated=[1, 3])


def _verify_split(row):
    p, q = row["p"], row["q"]
    ends, w = (0, 0), [1] * 4
    _require(len(p) == 5 and len(q) == 4 and p[2] == 0 and row["repeated"] == [1, 3],
             "split data")
    d = _diagonal(p, q, ends)
    # Five point evaluations determine these degree <= 4 polynomials.
    for x in range(5):
        ds = minors(p, d, w, x)
        block = (x - 1) * (x - 3)
        _require(ds[2:] == [block, (2 - x) * block, block**2], "block factorization")
    for x in row["repeated"]:
        for size, nullity in ((3, 1), (4, 2)):
            _require(inertia.signature(p, q, w, ends, x, size)[1] == nullity,
                     "shared and repeated roots")


def _drift():
    return dict(kind="drift", matrix=[[2, 1], [-3, 2]], skew=-4,
                trace=4, determinant=7, discriminant=-12, overlap=-2)


def _verify_drift(row):
    # Unit step, Dirichlet, -u'' + 4u' with centered differences.
    a = row["matrix"]
    _require(a == [[2, -1 + 4 // 2], [-1 - 4 // 2, 2]], "drift stencil")
    gap = a[1][0] - a[0][1]   # <A e_1, e_2> - <e_1, A e_2>
    tr = a[0][0] + a[1][1]
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    disc = tr**2 - 4 * det
    _require(gap == row["skew"] != 0 and tr == row["trace"] and det == row["determinant"],
             "drift invariants")
    _require(disc == row["discriminant"] < 0, "drift discriminant")
    # Vectors (1, +/-i sqrt(3)) have Hermitian cross product 1 - 3.
    _require(1 + Q(disc, 4) == row["overlap"] != 0, "complex orthogonality")


def records():
    for n in range(1, 13):
        for boundary in ("free", "dirichlet", "neumann", "robin"):
            yield _green(boundary, n)
        for family in FAMILIES:
            yield _spectrum(family, n)
    yield _split()
    yield _drift()


def verify(row):
    checks = {"green": _verify_green, "spectrum": _verify_spectrum,
              "split": _verify_split, "drift": _verify_drift}
    try:
        checks[row["kind"]](row)
    except (KeyError, IndexError, TypeError, ZeroDivisionError) as error:
        raise ValueError("malformed spectral certificate") from error


def mutations():
    """Exercise proof failures independently of byte and hash verification."""
    killed = 0

    def reject(row, message):
        nonlocal killed
        try:
            verify(row)
        except ValueError as error:
            if str(error) != message:
                raise
            killed += 1
        else:
            raise ValueError("undetected mutation in " + message)

    free = _green("free", 4)
    robin = _green("robin", 4)
    sine = _spectrum("sine", 5)
    rational = _spectrum("binomial", 4)

    # Inject algorithm faults with intact certificates.
    trace = _trace
    with patch(__name__ + "._trace", lambda p, u, v: -trace(p, u, v)):
        reject(free, "Green boundary form")
    recurrence = minors
    with patch(__name__ + ".minors", lambda *args: recurrence(*args)[:-1] + [0]):
        reject(sine, "interlacing sign")
    variation = _variations
    with patch(__name__ + "._variations", lambda v: variation(v) + int(v[-1] == 0)):
        reject(sine, "Sturm vs inertia")

    ldl = inertia.signature

    def count_closed(*args):
        negative, null, positive = ldl(*args)
        return negative + null, 0, positive

    with patch.object(inertia, "signature", count_closed):
        reject(rational, "Sturm vs inertia")
    vector = _binomial_vector
    with patch(__name__ + "._binomial_vector", lambda n, k: [2 * vector(n, k)[0],
                                                             *vector(n, k)[1:]]):
        reject(rational, "eigenvector residual")

    # Corrupt individual fields after generation.
    reject(dict(robin, u=["0", *robin["u"][1:]]), "incorrect exterior value")
    for key in ("p", "w"):
        reject({**sine, key: ["0", *sine[key][1:]]}, "positivity")
    reject(dict(sine, separators=sine["separators"][1:]), "separator order")
    sine["probes"][0][1] += 1
    reject(sine, "shift certificate")
    rational["signs"][0][0] *= -1
    reject(rational, "corrupt sign word")
    reject(dict(_split(), q=[0, 1, 0, 0]), "block factorization")
    reject(dict(_drift(), skew=0), "drift invariants")
    reject(dict(_drift(), discriminant=12), "drift discriminant")
    reject(dict(_drift(), overlap=0), "complex orthogonality")
    return killed
