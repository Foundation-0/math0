"""Independent verification of trigonometric one-sided approximations.

This module uses integer polynomial identities and directed integer
enclosures. No construction code or transcendental library is imported.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd


def check(condition, message):
    if not condition:
        raise ValueError("majorants: " + message)


def integer_tree(obj):
    if type(obj) is dict:
        for value in obj.values():
            integer_tree(value)
    elif type(obj) is list:
        for value in obj:
            integer_tree(value)
    else:
        check(type(obj) is int, "noninteger data")


def fields(obj, expected):
    check(type(obj) is dict and set(obj) == set(expected.split()), "schema")


def vector(v, size):
    check(type(v) is list and len(v) == size and all(type(x) is int for x in v), "vector")


def coefficient_product(a, b):
    return [
        sum(a[i] * b[k - i] for i in range(max(0, k + 1 - len(b)), min(k + 1, len(a))))
        for k in range(len(a) + len(b) - 1)
    ]


def chebyshev_expansion(c):
    # Polynomial Clenshaw recurrence with doubled argument 2*x.
    a = b = [0] * len(c)
    for h in reversed(c[1:]):
        a, b = [h - b[0]] + [2 * a[j - 1] - b[j] for j in range(1, len(c))], a
    return [c[0] - b[0]] + [a[j - 1] - b[j] for j in range(1, len(c))]


def check_arc(row, m):
    fields(row, "m phi g d cos den error")
    check(row["m"] == m, "arc mesh")
    phi, g, d, den = (row[k] for k in ("phi", "g", "d", "den"))
    vector(phi, (m + 1) // 2)
    vector(g, m)
    vector(row["cos"], 2 * m - 1)
    check(d > 0 and gcd(d, *g) == 1 and phi[0] == 1 << 120, "arc normalization")
    check(den == (d << (480 + 2 * m - 2)), "arc denominator")
    sq = coefficient_product(phi, phi)
    f = sq if m % 2 else coefficient_product(sq, [1, 1])
    f_neg = [(-1) ** i * y for i, y in enumerate(f)]
    g_neg = [(-1) ** i * y for i, y in enumerate(g)]
    h = [d * f[i] - g_neg[i] for i in range(m)]
    check(min(g_neg + h) >= 0, "negative arc square weight")
    scale = 1 << (2 * m - 2)
    u = chebyshev_expansion(row["cos"])
    left = coefficient_product(f_neg, g_neg)
    right = coefficient_product(f_neg, h)
    check(all((-1) ** i * y == scale * left[i] for i, y in enumerate(u)), "outside arc identity")
    check(
        all(y - int(i == 0) * den == scale * right[i] for i, y in enumerate(u)),
        "inside arc identity",
    )
    error = Fraction(row["cos"][0], den) - Fraction(1, 2)
    check(row["error"] == [error.numerator, error.denominator], "arc integral")
    # On 2m equally spaced points starting at a boundary, m+1 points
    # belong to the closed semicircle and m-1 to the open semicircle.
    floor = Fraction(1, 2 * m)
    check(0 < error - floor < Fraction(1, 1 << 190), "arc dual gap")
    # Conjugate contact abscissas are cos(pi*r/(2m)) and its negative.
    r = m - 2 if m % 2 else 2
    h = 2 * m - 1 if m % 2 else m - 1
    check(
        0 < r < m
        and (m - r) % 2 == 0
        and gcd(h, 4 * m) == 1
        and (r * h) % (4 * m) in (2 * m - r, 2 * m + r),
        "conjugate contacts",
    )
    for n in (2 * m - 2, 2 * m - 1):
        if n <= 60:
            check((error < Fraction(1, n + 1)) == (n % 2 == 0), "Selberg comparison")
    if m == 31:
        check(
            244 * (error + Fraction(1, 2)) < Fraction(125936, 1000) < 122 + 4, "cyclic large sieve"
        )


def check_poisson(row, n):
    fields(row, "n cos upper_den lower_den upper_error lower_error")
    check(row["n"] == n, "Poisson degree")
    a = row["cos"]
    vector(a, n + 1)
    # Multiply by 5 - 4*cos(theta) in the cosine basis.
    dc = [5 * v for v in a] + [0]
    dc[1] -= 4 * a[0]
    for k in range(1, n + 1):
        dc[k - 1] -= 2 * a[k]
        dc[k + 1] -= 2 * a[k]
    q = 1 << (n + 1)
    for kind, sign in (("upper", 1), ("lower", -1)):
        den = row[kind + "_den"]
        check(den == (q - sign) ** 2, "Poisson denominator")
        check(dc == [3 * den + sign * 6 * q] + [0] * n + [-6 * q], "Poisson square identity")
        error = sign * (Fraction(a[0], den) - 1)
        check(
            error == Fraction(2, q - sign)
            and row[kind + "_error"] == [error.numerator, error.denominator],
            "Poisson integral",
        )


# Closed intervals with a fixed denominator. Every operation rounds out.
D = 1 << 352


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def times(a, k):
    return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)


def over(a, k):
    return a[0] // k, -(-a[1] // k)


def product(a, b):
    p = [x * y for x in a for y in b]
    return min(p) // D, -(-max(p) // D)


def angle_unit():
    # Machin's formula. After 128 terms the next term is < 1/D.
    def partial(k):
        check(k**257 > D, "arctangent remainder")
        s = (0, 1)
        for j in range(128):
            u = (2 * j + 1) * k ** (2 * j + 1)
            s = add(s, times(over((D, D), u), (-1) ** j))
        return s

    pi = add(times(partial(5), 16), times(partial(239), -4))
    check(3 * D < pi[0] <= pi[1] < 4 * D, "angle range")
    return pi


PI = angle_unit()


@lru_cache(maxsize=None)
def taylor(j, m, derivatives):
    # e^(-x), sin(x), cos(x) each have derivative magnitude <=1 here.
    check(0 <= j <= m and m > 0, "Taylor range")
    x = over(times(PI, j), m)
    u = (0, 0)
    for k in range(120, -1, -1):
        v = D * derivatives[k % len(derivatives)]
        u = add((v, v), over(product(u, x), k + 1))
    return add(u, (-1, 1))


def trig(j, m):
    a = j % (2 * m)
    x = min(a, 2 * m - a)
    c = taylor(x, m, (1, 0, -1, 0))
    s = taylor(x, m, (0, 1, 0, -1))
    return c, times(s, -1 if a > m else 1)


def expval(j, m):
    return taylor(min(j, 2 * m - j), m, (1, -1))


def floor_at(a, scale):
    lower, upper = times(a, scale)
    check(lower // D == upper // D, "ambiguous rounding")
    return lower // D


def check_derivatives():
    # f^(k)(x) = f(x) * (1+t^2)^(k/2) * p(t), t=x/sqrt(1-x^2).
    p = [1]
    for k in range(1, 61):
        nxt = [0] * (k + 1)
        for j, c in enumerate(p):
            nxt[j] += c
            nxt[j + 1] += (j + k) * c
            if j:
                nxt[j - 1] += j * c
        p = nxt
        if k % 2 == 0 and k >= 10:
            # Expand p(t), p(-1-t) and (1+t)^k*p(-t/(1+t)).
            left = [
                sum((-1) ** i * p[i] * comb(i, j) for i in range(j, k + 1)) for j in range(k + 1)
            ]
            mid = [
                sum((-1) ** i * p[i] * comb(k - i, j - i) for i in range(j + 1))
                for j in range(k + 1)
            ]
            check(min(p + left + mid) > 0, "Hermite remainder sign")


def check_exp(row, n, scale, mean):
    fields(row, "n upper lower upper_gap lower_gap error_floor_12")
    check(row["n"] == n, "exponential degree")
    m = (n + 1) // 2
    vector(row["error_floor_12"], 2)
    for kind in ("upper", "lower"):
        data = row[kind]
        fields(data, "cos angles weights bound")
        vector(data["cos"], n + 1)
        vector(data["angles"], m)
        vector(data["weights"], m + 1)
        check(min(data["weights"]) > 0, "nonpositive quadrature weight")
        a = data["cos"][:]
        if kind == "upper":
            bottom = a[0] - mean - 1
            index = 0
        else:
            bottom = mean - a[0]
            index = 1
        check(
            0
            < bottom * 10**12 // scale
            == (bottom + 1) * 10**12 // scale
            == row["error_floor_12"][index],
            "exponential error enclosure",
        )
        # Both sides reduce to an upper approximation of a positive target.
        if kind == "lower":
            a = [(-1) ** (k + 1) * v for k, v in enumerate(a)]
            a[0] += scale
        bound = data["bound"]
        gap = a[0] - bound
        check(gap == row[kind + "_gap"] and 0 < gap < scale >> 87, "exponential dual gap")
        a[0] -= scale >> 88
        xs = []
        moments = [(0, 0)] * (n + 1)
        weighted = (0, 0)
        for i, u in enumerate([0] + data["angles"]):
            w = data["weights"][i]
            check(i == 0 or 0 < u < scale, "interior angle")
            c, s = trig(u, scale)
            y = expval(u if kind == "upper" else scale - u, scale)
            target = y if kind == "upper" else (D - y[1], D - y[0])
            xs.append(c)
            weighted = add(weighted, times(target, w))
            ck, sk = (D, D), (0, 0)
            value = times(target, -scale)
            derivative = times(y, -scale)
            for k, coeff in enumerate(a):
                value = add(value, times(ck, coeff))
                derivative = add(derivative, times(sk, k * coeff))
                moments[k] = add(moments[k], times(ck, w))
                ck, sk = (
                    add(product(c, ck), times(product(s, sk), -1)),
                    add(product(s, ck), product(c, sk)),
                )
            check(max(map(abs, value)) <= (D * scale >> 245), "Hermite value residual")
            if i:
                check(s[0] >= (D >> 16), "angular slope scaling")
                check(max(map(abs, derivative)) <= (D * scale >> 245), "Hermite slope residual")
        norm = moments[0][1] + 2 * sum(max(map(abs, x)) for x in moments[1:])
        check(bound > 0 and weighted[0] * scale >= bound * norm, "quadrature lower bound")
        # Lower bounds for the denominators of the cardinal polynomials.
        for i, xi in enumerate(xs):
            den = D
            for j, xj in enumerate(xs):
                if j != i:
                    dist = max(xi[0] - xj[1], xj[0] - xi[1])
                    check(dist >= (D >> 16), "separated contacts")
                    den = den * dist // D
                    if j:
                        den = den * dist // D
            check(den >= (D >> 64), "Hermite stability")


def log_ratio(a, b):
    # 1 <= a/b <= 2. Integrate the geometric series for 2/(1-z^2).
    check(0 < b <= a <= 2 * b, "log range")
    u, v = a - b, a + b
    check(3 * D < 3**241, "log remainder")
    res = (0, 1)
    for k in range(1, 241, 2):
        num = 2 * D * u**k
        res = add(res, over((num, num), k * v**k))
    return res


def check_psi(data, arc):
    fields(data, "q center millionths")
    check(data["q"] == 244 and data["center"] == 1000062, "short interval")
    bottom = data["center"] - 122
    # Independently enumerate prime powers in the single period.
    marked = [False] * 244
    prime_powers = {}
    composite = [False] * 1002
    for p in range(2, 1002):
        if composite[p]:
            continue
        for t in range(p * p, 1002, p):
            composite[t] = True
        for j in range((-bottom) % p, 244, p):
            marked[j] = True
        z = p * p
        while z < bottom + 244:
            if z >= bottom:
                prime_powers[z - bottom] = p
            z *= p
    for j, nonprime in enumerate(marked):
        if not nonprime:
            prime_powers[j] = j + bottom
    lg2 = log_ratio(2, 1)
    sums = [(0, 0)] * 3
    for j, p in prime_powers.items():
        k = p.bit_length() - 1
        height = add(times(lg2, k), log_ratio(p, 1 << k))
        t = j - 122
        # L(x) = 1-U(-x) and U(x), evaluated at x = cos(pi*t/122).
        hi, lo = (0, 0), (0, 0)
        for i, c in enumerate(arc["cos"]):
            co, _ = trig(i * t, 122)
            hi = add(hi, times(co, c))
            lo = add(lo, times(co, -((-1) ** i) * c))
        upper = over(hi, arc["den"])
        lower = add((D, D), over(lo, arc["den"]))
        target = D if 1_000_000 < bottom + j <= 1_000_123 else 0
        for r, v in enumerate((lower, (target, target), upper)):
            sums[r] = add(sums[r], product(v, height))
    floors = [floor_at(a, 10**6) for a in sums]
    check(floors == data["millionths"] and floors[0] < floors[1] < floors[2], "weighted psi")


def verify(data):
    fields(data, "arcs poisson exponential exp_scale exp_mean_floor psi")
    integer_tree(data)
    check(
        len(data["arcs"]) == 26 and len(data["poisson"]) == len(data["exponential"]) == 51,
        "degree count",
    )
    for m, row in enumerate(data["arcs"], 6):
        check_arc(row, m)
    for n, row in enumerate(data["poisson"], 10):
        check_poisson(row, n)
    check(D * 4**121 < factorial(121), "Taylor remainder")
    check_derivatives()
    scale = 1 << 268
    low, high = expval(1, 1)
    check(
        data["exp_scale"] == scale
        and (D - high) * scale // PI[1] == data["exp_mean_floor"] == (D - low) * scale // PI[0],
        "exponential mean",
    )
    for n, row in enumerate(data["exponential"], 10):
        check_exp(row, n, scale, data["exp_mean_floor"])
    check_psi(data["psi"], data["arcs"][-1])


if __name__ == "__main__":
    import json
    from pathlib import Path

    verify(json.loads(Path("results/majorants.json").read_text(encoding="ascii")))
    print("Verified semicircle, Poisson and exponential certificates for degrees 10 to 60.")
