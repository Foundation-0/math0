"""Integral q-series. Array index m denotes the power q^(2m)."""

from math import comb, gcd, isqrt

ORDER = 5
WIDTH = ORDER + 1
SERIES = ("E4", "E6", "Delta", "E8", "Leech")


def product(a, b):
    return [sum(a[j] * b[m-j] for j in range(m+1)) for m in range(WIDTH)]


def sigma(m, k):
    return sum(d**k for d in range(1, m+1) if m % d == 0)


def construct():
    e4 = [1] + [240 * sigma(m, 3) for m in range(1, WIDTH)]
    e6 = [1] + [-504 * sigma(m, 5) for m in range(1, WIDTH)]
    delta = [0, 1] + [0] * (ORDER - 1)
    for j in range(1, ORDER):
        term = [0] * WIDTH
        for i in range(min(ORDER // j, 24) + 1):
            term[i*j] = (-1)**i * comb(24, i)
        delta = product(delta, term)
    cube = product(product(e4, e4), e4)
    if any(x - y != 1728*z for x, y, z in zip(cube, product(e6, e6), delta)):
        raise ValueError("discriminant identity")
    for m in range(1, WIDTH):
        for n in range(1, ORDER // m + 1):
            rhs = sum(t**11 * delta[m*n // (t*t)]
                      for t in range(1, gcd(m, n)+1) if gcd(m, n) % t == 0)
            if delta[m] * delta[n] != rhs:
                raise ValueError("Hecke relation")
    leech = [x - 720*y for x, y in zip(cube, delta)]
    return dict(zip(SERIES, (e4, e6, delta, e4.copy(), leech)))


def verify_series(rows):
    expected = construct()
    for name in SERIES:
        if rows[name] != expected[name]:
            raise ValueError(f"incorrect {name} series")
    return expected


def gauss_sum(gram):
    """Evaluate sum_x (-1)^(xGx^T/2) on F_2^n by orthogonal plane splitting."""
    g = [[int(x) for x in row] for row in gram]
    n = len(g)
    if n % 2 or any(g[i][i] % 2 for i in range(n)):
        raise ValueError("expected even form in even dimension")

    def pairing(x, y):
        return sum(a * b * g[i][j] for i, a in enumerate(x) if a
                   for j, b in enumerate(y) if b) % 2

    def quadratic(x):
        return sum(a * b * g[i][j] for i, a in enumerate(x) if a
                   for j, b in enumerate(x) if b) // 2 % 2

    rows = [[int(i == j) for i in range(n)] for j in range(n)]
    value = 1
    while rows:
        x = rows.pop()
        k = next((i for i, r in enumerate(rows) if pairing(x, r)), None)
        if k is None:
            raise ValueError("singular mod-2 pairing")
        y = rows.pop(k)
        value *= -2 if quadratic(x) and quadratic(y) else 2
        for i, z in enumerate(rows):
            a, b = pairing(z, y), pairing(z, x)
            rows[i] = [(u + a*v + b*w) % 2 for u, v, w in zip(z, x, y)]
    if n % 8 or value != isqrt(1 << n):
        raise ValueError("inconsistent Gauss phase")
    return value
