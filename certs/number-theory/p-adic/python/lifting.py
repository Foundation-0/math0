"""Hensel, Teichmüller and Dixon certificates over the integers."""

from fractions import Fraction
from math import comb, gcd, isqrt, lcm

from common import check, prime, vp


def _poly(f, x):
    value = 0
    for c in reversed(f):
        value = value * x + c
    return value


def _derivative(f):
    return [i * c for i, c in enumerate(f) if i]


def hensel(p, f, seed, k=1, steps=1):
    """Return a Newton trace, with k the initial certified precision."""
    check(prime(p) and k > 0 and steps > 0 and len(f) > 1 and f[-1])
    df = _derivative(f)
    d = vp(_poly(df, seed), p)
    check(k > d and _poly(f, seed) % p**(k+d) == 0, "Hensel hypothesis")
    x = seed % p**k
    trace = [[k, x]]
    for _ in range(steps):
        unit = _poly(df, x) // p**d
        increment = -(_poly(f, x) // p**d) * pow(unit, -1, p**(2*k-d))
        k = 2*k - d
        x = (x + increment) % p**k
        trace.append([k, x])
    return [30, p, f, d, trace]


def _verify_hensel(r, bounded):
    _, p, f, d, trace = r
    check(2 <= len(f) <= 65 and f[-1] != 0 and 0 <= d and (not bounded or d < 62))
    check(2 <= len(trace) and (not bounded or len(trace) <= 62))
    df = _derivative(f)
    for index, (k, x) in enumerate(trace):
        check(d < k)
        if bounded:
            check(k+d < 62 and p**(k+d) < 1 << 62)
        check(0 <= x < p**k and vp(_poly(df, x), p) == d, "derivative")
        check(_poly(f, x) % p**(k+d) == 0, "root precision")
        if index:
            j, y = trace[index-1]
            check(k == 2*j - d, "precision growth")
            q = p**(j-d)
            unit = _poly(df, y) // p**d
            digit = -(_poly(f, y) // p**(j+d)) * pow(unit, -1, q) % q
            check(x == y + digit * p**j, "Newton correction")


def _verify_obstruction(r):
    _, p, f, seed, e, d, k = r
    check(2 <= len(f) <= 65 and f[-1] == 1, "monic polynomial")
    check(1 <= k <= 12 and p**k <= 4096)
    check(0 <= e <= 2*d and e < 61 and d < 61)
    check(p**(max(e, d)+1) < 1 << 62)
    check(vp(_poly(f, seed), p) == e and vp(_poly(_derivative(f), seed), p) == d)
    m = p**k
    check(all(_poly(f, x) % m for x in range(m)), "root exists")


def teichmuller(p, k):
    """All nonzero representatives, with unrestricted Python precision."""
    check(prime(p) and 2 <= p <= 257 and k >= 1)
    m = p**k
    return [32, p, k, [pow(a, m // p, m) for a in range(1, p)]]


def _verify_teichmuller(r, bounded):
    _, p, k, units = r
    check(2 <= p <= 257 and k >= 1 and len(units) == p-1)
    check(not bounded or k < 62)
    m = p**k
    check(not bounded or m < 1 << 62)
    for a, x in enumerate(units, 1):
        check(0 < x < m and x % p == a and pow(x, p-1, m) == 1, "unit lift")
        for b, y in enumerate(units, 1):
            check(x*y % m == units[a*b % p - 1], "Teichmüller product")


def _dot(row, col):
    return sum(x*y for x, y in zip(row, col, strict=True))


def _inverse_mod(A, p):
    n = len(A)
    rows = [row + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        j = next((j for j in range(i, n) if rows[j][i] % p), None)
        check(j is not None, "singular modulo p")
        rows[i], rows[j] = rows[j], rows[i]
        factor = pow(rows[i][i], -1, p)
        rows[i] = [x*factor % p for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [(x - rows[j][i]*y) % p for x, y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def _reconstruct(residue, modulus):
    bound = isqrt((modulus-1) // 2)
    a, b, t, u = modulus, residue, 0, 1
    while b > bound:
        q, r = divmod(a, b)
        a, b, t, u = b, r, u, t-q*u
    check(abs(u) <= bound and gcd(u, modulus) == 1 and gcd(b, u) == 1,
          "insufficient precision for rational reconstruction")
    return Fraction(b, u)


def dixon(p, A, b, k):
    """Lift k digits and recover a primitive common-denominator solution."""
    check(prime(p) and k > 0 and len(A) == len(b) > 0)
    check(all(len(row) == len(A) for row in A))
    inverse = _inverse_mod(A, p)
    digits = []
    residual = b
    for _ in range(k):
        digit = [_dot(row, residual) % p for row in inverse]
        digits.append(digit)
        residual = [(x - _dot(row, digit)) // p for row, x in zip(A, residual)]
    values = [_reconstruct(sum(x*p**j for j, x in enumerate(col)), p**k)
              for col in zip(*digits)]
    v = lcm(*(x.denominator for x in values))
    u = [x.numerator * (v // x.denominator) for x in values]
    check(2*max(v, *map(abs, u))**2 < p**k, "increase digit count")
    check(all(_dot(row, u) == v*y for row, y in zip(A, b)), "increase digit count")
    return [50, p, A, b, inverse, digits, u, v]


def _norm(A):
    return max(sum(map(abs, row)) for row in A)


def _verify_hilbert(A, b, p, m, scale, B):
    n = len(A)
    check(scale > 0 and len(B) == n and all(len(row) == n for row in B))
    check(b.count(1) == 1 and b.count(0) == n-1)
    for i, row in enumerate(A):
        check(all(a*(i+j+1) == scale for j, a in enumerate(row)))
        for j, col in enumerate(zip(*B)):
            check(_dot(row, col) == (scale if i == j else 0), "scaled inverse")
    kappa = Fraction(_norm(A)*_norm(B), scale)
    check(m // p <= kappa < m, "condition number bracket")


def _verify_dixon(r, bounded):
    tag, p, A, b, inverse, digits, u, v = r[:8]
    n = len(A)
    check(1 <= n <= 16 and len(b) == len(u) == len(inverse) == n)
    check(all(len(row) == n for row in A + inverse + digits))
    check(len(digits) >= 1)
    if bounded:
        check(len(digits) <= 61 and p**len(digits) < 1 << 62)
    check(inverse == _inverse_mod(A, p), "inverse modulo p")
    x = [0] * n
    m = 1
    residual = b
    for digit in digits:
        check(digit == [_dot(row, residual) % p for row in inverse], "Dixon digit")
        for i, a in enumerate(digit):
            x[i] += a*m
        residual = [y - _dot(row, digit) for row, y in zip(A, residual)]
        check(all(y % p == 0 for y in residual), "inexact division")
        residual = [y // p for y in residual]
        m *= p
    check(v > 0 and gcd(v, *u) == 1 and gcd(v, p) == 1)
    check(2*max(v, *map(abs, u))**2 < m, "uniqueness bound")
    for a, y in zip(u, x):
        check(_reconstruct(y, m) == Fraction(a, v), "rational reconstruction")
    check(all(_dot(row, u) == v*y for row, y in zip(A, b)), "residual")
    if tag == 51:
        scale, B = r[8:]
        _verify_hilbert(A, b, p, m, scale, B)
    else:
        check(len(r) == 8)


def _verify(r, bounded):
    check(prime(r[1]), "prime required")
    if r[0] == 30:
        _verify_hensel(r, bounded)
    elif r[0] == 31:
        _verify_obstruction(r)
    elif r[0] == 32:
        _verify_teichmuller(r, bounded)
    elif r[0] in (50, 51):
        _verify_dixon(r, bounded)
    else:
        raise ValueError("unknown lifting tag")


def verify(r):
    _verify(r, bounded=True)


def verify_unbounded(r):
    """Check a trusted-size Python trace beyond the shared modulus limit."""
    _verify(r, bounded=False)


def _hilbert(n, column, k, p=101):
    scale = lcm(*range(1, 2*n))
    A = [[scale // (i+j+1) for j in range(n)] for i in range(n)]
    b = [int(i == column) for i in range(1, n+1)]
    B = [[(-1)**(i+j)*(i+j-1)*comb(n+i-1, n-j)*comb(n+j-1, n-i)
          * comb(i+j-2, i-1)**2 for j in range(1, n+1)] for i in range(1, n+1)]
    return [51, *dixon(p, A, b, k)[1:], scale, B]


def records():
    yield hensel(7, [-2, 0, 1], 3, 1, 4)
    yield hensel(5, [1, 0, 1], 2, 1, 4)
    yield hensel(2, [-17, 0, 1], 3, 2, 5)
    yield hensel(2, [-17, 0, 1], 1, 3, 4)
    yield hensel(2, [-272, 0, 1], 12, 4, 5)
    yield hensel(3, [-63, 0, 1], 3, 2, 5)
    yield hensel(5, [-3750, 0, 1], 25, 3, 4)
    yield hensel(3, [-28, 0, 0, 1], 1, 2, 5)
    yield hensel(2, [2, -1, 0, 1], 0, 1, 5)
    yield hensel(7, [-6, 0, 0, 1], 3, 1, 4)
    yield hensel(3, [-7, 0, 0, 0, 1], 1, 1, 5)
    yield hensel(11, [-10, 0, 0, 0, 0, 1], 2, 1, 4)
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        for a in range(1, p):
            yield hensel(p, [-a*a-p, 0, 1], a, 1, 4 if p <= 13 else 3)

    yield [31, 2, [-5, 0, 1], 1, 2, 1, 3]
    yield [31, 2, [-3, 0, 1], 1, 1, 1, 2]
    yield [31, 7, [-7, 0, 1], 7, 1, 1, 2]
    yield [31, 3, [-18, 0, 1], 3, 2, 1, 3]
    yield [31, 3, [-2, 0, 0, 1], -1, 1, 1, 2]

    for p in (5, 7, 11, 13, 2, 3, 17, 19, 23, 29, 31, 41, 101):
        limit = max(k for k in range(1, 62) if p**k < 1 << 62)
        for k in (1, 2, 5, limit):
            yield teichmuller(p, k)

    yield dixon(5, [[2, 1], [1, 2]], [1, 0], 8)
    yield dixon(2, [[0, 3], [5, -2]], [1, -1], 16)
    yield dixon(7, [[4]], [0], 4)
    for n in range(2, 10):
        A = [[2 if i == j else -1 if abs(i-j) == 1 else 0 for j in range(n)]
             for i in range(n)]
        yield dixon(11, A, [(-1)**i*(i+1) for i in range(n)], 12)
    for args in ((8, 5, 6), (10, 5, 7), (11, 7, 8), (12, 7, 9)):
        yield _hilbert(*args)
    yield _hilbert(13, 13, 9, 107)
