"""Produce trigonometric one-sided bounds by integer arithmetic.

All approximations in discovery are disposable. A separate verifier proves
the coefficient, sign, mean and error claims from the rational output.
"""

import json
from fractions import Fraction
from math import comb, gcd, isqrt
from pathlib import Path

H = 344
S = 1 << H
R = 1 << 268


def arctan(x):
    a, b, k = 0, x, 1
    while b:
        a += (1 if k % 4 == 1 else -1) * (b // k)
        b = (b * x // S * x) // S
        k += 2
    return a


PI = 16 * arctan(S // 5) - 4 * arctan(S // 239)


def sincos(x):
    if x < 0:
        s, c = sincos(-x)
        return -s, c
    x >>= 4
    xx = x * x >> H
    u, y, k = x, x, 1
    while u:
        u = u * xx // (S * (k + 1) * (k + 2))
        k += 2
        y += u if k % 4 == 1 else -u
    c = isqrt(S * S - y * y)
    for _ in range(4):
        y, c = y * c >> (H - 1), S - (y * y >> (H - 1))
    return y, c


def decay(x):
    x >>= 4
    y, v, k = S, S, 0
    while v:
        k += 1
        v = v * x // (S * k)
        y += -v if k % 2 else v
    for _ in range(4):
        y = y * y >> H
    return y


def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return out


def negate(f):
    return [(-1) ** j * x for j, x in enumerate(f)]


def solve(rows):
    """Fraction-free elimination with one common solution denominator."""
    pivot = 1
    n = len(rows)
    for i, row in enumerate(rows):
        for v in rows[i + 1 :]:
            for j in range(n, i, -1):
                v[j] = (v[j] * row[i] - v[i] * row[j]) // pivot
            v[i] = 0
        pivot = row[i]
    sol = [0] * n
    for j in reversed(range(n)):
        r = rows[j][n] * pivot - sum(sol[i] * rows[j][i] for i in range(j + 1, n))
        sol[j] = r // rows[j][j]
    c = gcd(pivot, *sol)
    if pivot < 0:
        c = -c
    return [x // c for x in sol], pivot // c


def pair(value):
    return [value.numerator, value.denominator]


def interval(m):
    # Approximate the negative interior contacts of the real interpolant.
    scale = 1 << 120
    phi = [scale]
    for j in range(1, (m + 1) // 2):
        x = sincos(PI * j // m)[0] * scale // S
        phi = [k // scale for k in mul(phi, [scale, scale * scale // x])]
    f = mul(phi, phi)
    if m % 2 == 0:
        f = mul(f, [1, 1])
    n = m - 1
    # Solve 2 even(f*g) = d*(scale^4 + f(x)*f(-x)).
    r = mul(f, negate(f))
    r[0] += r[0]
    rows = [
        [2 * f[2 * j - i] if 0 <= 2 * j - i <= n else 0 for i in range(m)] + [r[2 * j]]
        for j in range(m)
    ]
    g, d = solve(rows)
    u = mul(f, g)
    den = d * scale**4 * 2 ** (2 * n)
    cos = [0] * len(u)
    for j, c in enumerate(u):
        for k in range(j % 2, j + 1, 2):
            cos[k] += c * comb(j, (j - k) // 2) * 2 ** (2 * n - j + (k > 0))
    delta = Fraction(cos[0], den) - Fraction(1, 2)
    return dict(m=m, phi=phi, d=d, g=g, cos=cos, den=den, error=pair(delta))


def poisson(n):
    m = n + 1
    q = 1 << m
    c = [q * q - 1] + [2 * ((1 << (2 * m - k)) - (1 << k)) for k in range(1, m)]
    return dict(
        n=n,
        cos=c,
        upper_den=(q - 1) ** 2,
        lower_den=(q + 1) ** 2,
        upper_error=pair(Fraction(2, q - 1)),
        lower_error=pair(Fraction(2, q + 1)),
    )


def contact_angles(m, a):
    """Safeguarded Newton steps for shifted Dirichlet kernel zeros."""
    angles = []
    for j in range(1, m + 1):
        lo, hi = (2 * j - 1) * S // (2 * m), j * S // m
        t = (lo + hi) // 2
        for _ in range(32):
            s, c = sincos((t * (2 * m + 1) - 2 * j * S) * PI >> (H + 1))
            u, v = sincos((t * (2 * m - 1) - 2 * j * S) * PI >> (H + 1))
            y = s + (a * u >> H)
            dy = (2 * m + 1) * c + (2 * m - 1) * (a * v >> H)
            if abs(y) < 1 << 20:
                break
            if y > 0:
                hi = t
            else:
                lo = t
            nxt = t - 2 * y * S * S // (dy * PI) if dy else t
            t = nxt if lo < nxt < hi else (lo + hi) // 2
        else:
            raise ValueError("contact solver")
        angles.append(t)
    return angles


def leading_term(m, a, sign):
    """Leading power coefficient of the degree 2m Hermite interpolant."""
    values = []
    for t in contact_angles(m, a):
        theta = t * PI >> H
        s, c = sincos(theta)
        f = decay(theta if sign > 0 else PI - theta)
        values.append((c, f if sign > 0 else S - f, f * S // s))
    w = S
    endpoint = S if sign > 0 else S - decay(PI)
    y = 0
    for x, f, p in values:
        w = w * (S - x) >> H
        d, b = S, S * S // (x - S)
        for r, _, _ in values:
            if r != x:
                d = d * (x - r) >> H
                b += 2 * S * S // (x - r)
        y += (p - (f * b >> H)) * S**3 // (d * d * (x - S))
    return y + endpoint * S * S // (w * w)


def secant(m, sign):
    """Choose a mesh that nearly cancels the disallowed degree 2m."""
    a, b = (7 * S // 10, 9 * S // 10) if sign == 1 else (-8 * S // 10, -6 * S // 10)
    f = leading_term(m, a, sign)
    for _ in range(30):
        if not -S < b < S:
            raise ValueError("mesh parameter")
        y = leading_term(m, b, sign)
        if abs(y) < 1 << (H + 2 * m - 253):
            return b
        a, b, f = b, b - y * (b - a) // (y - f), y
    raise ValueError("secant iteration")


def gaussian(rows):
    """Fixed-point linear solve with partial pivoting."""
    r = len(rows)
    for k in range(r):
        i = max(range(k, r), key=lambda j: abs(rows[j][k]))
        rows[i], rows[k] = rows[k], rows[i]
        for j in range(k + 1, r):
            t = rows[j][k]
            for h in range(k + 1, r + 1):
                rows[j][h] -= t * rows[k][h] // rows[k][k]
    y = [0] * r
    for i in range(r - 1, -1, -1):
        v = S * rows[i][r] - sum(rows[i][k] * y[k] for k in range(i + 1, r))
        y[i] = v // rows[i][i]
    return y


def exponential(n, sign):
    """Fit an upper approximant to f(x) or to 1-f(-x)."""
    m = (n + 1) // 2
    if n % 2:
        ts = contact_angles(m, secant(m, sign))
    else:
        ts = [2 * j * S // (2 * m + 1) for j in range(1, m + 1)]
    rows = []
    for j, t in enumerate([0] + ts):
        theta = t * PI >> H
        y = decay(theta if sign > 0 else PI - theta)
        si, co = sincos(theta)
        v, w = [S], [0]
        for _ in range(2 * m):
            v.append((co * v[-1] - si * w[-1]) >> H)
            w.append((si * v[-2] + co * w[-1]) >> H)
        rows.append(v + [y if sign > 0 else S - y])
        if j:
            rows.append([k * u for k, u in enumerate(w)] + [y])
    contacts = [0] + list(range(1, 2 * m, 2))
    dual = [[rows[i][k] for i in contacts] + [S if k == 0 else 0] for k in range(m + 1)]
    weights = gaussian(dual)
    c = gaussian(rows)
    if n % 2 and abs(c[-1]) >= 1 << (H - 250):
        raise ValueError("excess highest harmonic")
    q = [v * R // S for v in c[: n + 1]]
    bound = q[0] - (R >> 234)
    q[0] += R >> 88
    if sign < 0:
        q = [-u * (-1) ** k for k, u in enumerate(q)]
        q[0] += R
    return dict(
        cos=q, angles=[t * R // S for t in ts], weights=[w * R // S for w in weights], bound=bound
    )


def exp_case(n):
    hi = exponential(n, 1)
    lo = exponential(n, -1)
    approx_mean = (S - decay(PI)) * R // PI
    errors = [hi["cos"][0] - approx_mean, approx_mean - lo["cos"][0]]
    return dict(
        n=n,
        upper=hi,
        lower=lo,
        error_floor_12=[v * 10**12 // R for v in errors],
        upper_gap=hi["cos"][0] - hi["bound"],
        lower_gap=R - lo["cos"][0] - lo["bound"],
    )


def logarithm(p):
    def log_ratio(a, b):
        k, t, total = 1, S * (a - b) // (a + b), 0
        while t:
            total += t // k
            k += 2
            t = t * (a - b) ** 2 // (a + b) ** 2
        return 2 * total

    k = p.bit_length() - 1
    return k * log_ratio(2, 1) + log_ratio(p, 1 << k)


def interval_example(arc):
    # Weights over a single period centered on the short interval.
    center = 1_000_062
    q = 244
    tally = [0, 0, 0]
    for t in range(-q // 2, q // 2):
        n = center + t
        p = next((k for k in range(2, isqrt(n) + 1) if n % k == 0), n)
        while n % p == 0:
            n //= p
        if n != 1:
            continue
        height = logarithm(p)

        def value(j):
            return (
                sum(a * sincos(2 * PI * ((j * k) % q) // q)[1] for k, a in enumerate(arc["cos"]))
                // arc["den"]
            )

        tally[0] += (S - value(t + q // 2)) * height
        tally[1] += int(abs(t) <= q // 4) * S * height
        tally[2] += value(t) * height
    return dict(center=center, q=q, millionths=[x * 10**6 // S**2 for x in tally])


def generate():
    arcs = [interval(m) for m in range(6, 32)]
    return dict(
        arcs=arcs,
        poisson=[poisson(n) for n in range(10, 61)],
        exponential=[exp_case(n) for n in range(10, 61)],
        exp_mean_floor=(S - decay(PI)) * R // PI,
        exp_scale=R,
        psi=interval_example(arcs[-1]),
    )


if __name__ == "__main__":
    out = Path("results/majorants.json")
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(generate(), indent=2, sort_keys=True) + "\n", encoding="ascii")
