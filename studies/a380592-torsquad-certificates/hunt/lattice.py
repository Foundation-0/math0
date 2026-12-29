"""Search a lattice containing the K-integral combinations of torsion abscissas."""

from families import K, F, add, lift
from math import gcd, lcm


def bez(a, b):
    if b == 0:
        return abs(a), (1 if a > 0 else -1), 0
    g, t, s = bez(b, a % b)
    return g, s, t - a // b * s


def lattice(E, m):
    P = None
    L = []
    w = K("1/2", "1/2") if K.d % 4 == 1 else K(0, 1)
    for _ in range(m // 2):
        P = add(E, P, (K(0), K(0)))
        L.extend([P[0], P[0] * w])
    den = lcm(*(u.b.denominator for u in L))
    g, z = 0, K()
    for v in L:
        g, a, b = bez(g, int(v.b * den))
        z = a * z + b * v
    coeffs = [(v - (v.b / z.b) * z).a for v in L]
    u = K(F(gcd(*(k.numerator for k in coeffs)), lcm(*(k.denominator for k in coeffs))))
    # Normalize by the abscissa of twice the marked point.
    h = L[2]

    def dot(p, q):
        x, y = p / h, q / h
        return x.a * y.a + abs(K.d) * x.b * y.b

    v = z
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        q = round(dot(u, v) / dot(u, u))
        if not q:
            break
        v = v - q * u
    return u, v, L[::2]


def candidates(E, u, v, H, J, binary):
    import subprocess

    def red(a):
        return (
            a.a.numerator * pow(a.a.denominator, -1, p)
            + s * a.b.numerator * pow(a.b.denominator, -1, p)
        ) % p

    filters = []
    for p in range(23, 601, 2):
        if any(p % f == 0 for f in range(2, p) if f * f <= p):
            continue
        for s in range(1, p):
            if (s * s - K.d) % p:
                continue
            try:
                a, b, c, d, e = map(red, E)
                U, V = map(red, (u, v))
                k = V * pow(U, -1, p) % p
            except ValueError:
                continue
            qr = {i * i % p for i in range(p)}
            good = "".join(
                "1"
                if ((a * x + c) ** 2 + 4 * (x * (x * (x + b) + d) + e)) % p in qr
                else "0"
                for x in (i * U % p for i in range(p))
            )
            filters.append((F(good.count("1"), p), f"{p} {k} {good}"))
        if len(filters) >= 48:
            break
    data = [line for _, line in sorted(filters)[:30]]
    out = subprocess.check_output(
        [binary], input=f"{len(data)} {H} {J}\n" + "\n".join(data) + "\n", text=True
    )
    for line in out.splitlines():
        i, j = map(int, line.split())
        x = i * u + j * v
        try:
            yield [z.dump() for z in lift(E, x)]
        except ZeroDivisionError:
            pass


def second18(E, point):
    from families import centered

    h, a, b = centered(E, 18)
    x = point[0]
    X = (K(*x) if isinstance(x, list) else K(x)) - h
    r = (X + a + b / X) / (-2 * a)
    return [z.dump() for z in lift(E, h + a * K(r.a, -r.b))]
