"""Finite-length dual polynomials and comparisons with the optimized LP."""
from fractions import Fraction
from math import comb


def _volume(n, q, j):
    return comb(n, j) * (q - 1)**j


def _sphere(n, q, d):
    """Best constant-weight Elias–Bassalygo comparison on the near side."""
    for w in range(1, (q - 1)*n//q + 1):
        mean = 2*w - Fraction(q*w*w, (q - 1)*n)
        if mean < d:
            yield Fraction(q**n*d, _volume(n, q, w)) / (d - mean), w


def _recover(K, values):
    """(K^T)^2 = q^n I. The common factor cancels at normalization."""
    return [sum(x*y for x, y in zip(values, col)) for col in zip(*K)]


def _normalize(coeff):
    if coeff[0] <= 0 or min(coeff) < 0:
        raise ValueError("invalid polynomial")
    return [str(Fraction(x, coeff[0])) for x in coeff]


def _spectral(n, d, K):
    # Truncate a radial adjacency eigenfunction just before its first sign change.
    for s in (d, d-1):
        v = []
        for x in K[s]:
            if x <= 0:
                break
            v.append(x)
        if len(v) < 2:
            continue
        p = [sum(x*y for x, y in zip(v, col)) for col in zip(*K)]
        raw = _recover(K, [(d-i)*z*z for i, z in enumerate(p)])
        if raw[0] > 0 and min(raw) >= 0:
            yield Fraction(sum(a*b[0] for a, b in zip(raw, K)), raw[0]), s, raw


def _families(q, n, d, K):
    t = (d-1)//2
    yield "Hamming", t, [sum(row[j] for row in K[:t+1])**2 for j in range(n+1)]
    if q*d > (q-1)*n:
        yield "Plotkin", 0, [q*d-(q-1)*n, 1] + [0]*(n-1)

    _, w = min(_sphere(n, q, d))
    a = [x*x for x in K[w]] + [0]
    # Multiply the sphere autocorrelation by q(d-i) in the K basis.
    yield "Elias-Bassalygo", w, [
        (q-1)*(n-j)*a[j+1] + j*a[j-1] + ((q-2)*j-K[1][d])*a[j]
        for j in range(n+1)
    ]
    if q*d <= (q-1)*n:
        _, s, raw = min(_spectral(n, d, K))
        yield "MRRW", s, raw
    if q == 2:
        fixed = n-d-1
        yield "Singleton obstruction", fixed, _recover(
            K, [comb(n-i, fixed)*(d-i) for i in range(n+1)])


def build(optima, matrix):
    rows = []
    for lp in optima:
        q, n, d = lp["q"], lp["n"], lp["d"]
        K = matrix(n, q)
        for method, parameter, raw in _families(q, n, d, K):
            bound = Fraction(sum(x*y[0] for x, y in zip(raw, K)), raw[0])
            rows.append(dict(q=q, n=n, d=d, method=method, parameter=parameter,
                             f=_normalize(raw), bound=str(bound),
                             excess=str(bound - Fraction(lp["bound"]))))
    return rows


def _intersection(n, q, i, w, ball):
    """Count points within two radius-w balls or on both radius-w spheres."""
    total = 0
    # On the i differing sites, a symbols match center 1 and b match center 2.
    for a in range(i+1):
        for b in range(i-a+1):
            ways = comb(i, a)*comb(i-a, b)*(q-2)**(i-a-b)
            for h in range(min(w, n-i)+1):
                x, y = i-a+h, i-b+h
                if (max(x, y) <= w if ball else x == y == w):
                    total += ways*comb(n-i, h)*(q-1)**h
    return total


def _shape(row, K):
    n, q, d = row["n"], row["q"], row["d"]
    method, t = row["method"], row["parameter"]
    indices = range(n+1)
    if method == "Hamming" and t == (d-1)//2:
        return [_intersection(n, q, i, t, True) for i in indices]
    if method == "Plotkin" and t == 0:
        return [d-i for i in indices]
    if method == "Elias-Bassalygo" and 1 <= t <= (q-1)*n//q:
        return [(d-i)*_intersection(n, q, i, t, False) for i in indices]
    if method == "Singleton obstruction" and t == n-d-1 and q == 2:
        return [(d-i)*comb(n-i, t) for i in indices]
    if method == "MRRW" and t in (d, d-1):
        # By weighted symmetry, K_t(j) is proportional to K_j(t)/K_j(0).
        a = [Fraction(poly[t], poly[0]) for poly in K]
        cut = next(j for j, c in enumerate(a) if c <= 0)
        if cut < 2:
            raise ValueError("trivial spectral support")
        p = [sum(a[j]*K[j][i] for j in range(cut)) for i in indices]
        return [(d-i)*p[i]**2 for i in indices]
    raise ValueError("family or parameter")


def _check(row, optimum, matrix):
    n, q, d = row["n"], row["q"], row["d"]
    K = matrix(n, q)
    f = list(map(Fraction, row["f"]))
    if len(f) != n+1 or f[0] != 1 or min(f) < 0:
        raise ValueError("classical coefficient")
    values = [sum(f[j]*K[j][i] for j in range(n+1)) for i in range(n+1)]
    if max(values[d:]) > 0 or str(values[0]) != row["bound"]:
        raise ValueError("classical inequality")
    if values[0] < optimum or str(values[0]-optimum) != row["excess"]:
        raise ValueError("invalid LP comparison")
    shape = _shape(row, K)
    if shape[0] <= 0 or any(x*shape[0] != y*values[0] for x, y in zip(values, shape)):
        raise ValueError("polynomial has wrong shape")
    if row["method"] == "Elias-Bassalygo":
        # Independent comparison via a cleared, integer Plotkin denominator.
        neighbors = n*(q-1)
        candidates = []
        for w in range(1, neighbors//q + 1):
            slack = d*neighbors - 2*w*neighbors + q*w*w
            if slack > 0:
                candidates.append((Fraction(q**n*d*neighbors, K[w][0]*slack), w))
        if (values[0], row["parameter"]) != min(candidates):
            raise ValueError("nonminimal sphere comparison")
    if row["method"] == "Singleton obstruction":
        limit = 2**(n-d+1)
        if values[0] != Fraction(limit*d, 2*(d-1)) or values[0] >= limit:
            raise ValueError("missing strict Singleton gap")


def verify(rows, optima, matrix):
    expected = {}
    for lp in optima:
        q, n, d = lp["q"], lp["n"], lp["d"]
        methods = ["Hamming", "Elias-Bassalygo", "Plotkin" if q*d > (q-1)*n else "MRRW"]
        if q == 2:
            methods.append("Singleton obstruction")
        for method in methods:
            expected[q, n, d, method] = Fraction(lp["bound"])
    for row in rows:
        key = row["q"], row["n"], row["d"], row["method"]
        if key not in expected:
            raise ValueError("duplicate or unknown family")
        _check(row, expected.pop(key), matrix)
    if expected:
        raise ValueError("missing comparison")


def mutations(rows, matrix):
    count = 0
    for row in rows:
        optimum = Fraction(row["bound"]) - Fraction(row["excess"])
        for key, bad in (("f", ["1"] + ["0"]*row["n"]), ("parameter", -1), ("excess", "-1")):
            try:
                _check({**row, key: bad}, optimum, matrix)
            except ValueError:
                count += 1
            else:
                raise ValueError("undetected classical corruption")
    return count
