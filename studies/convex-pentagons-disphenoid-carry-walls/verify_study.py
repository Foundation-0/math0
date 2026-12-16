"""Exact arithmetic for the four studies. Run with Python 3.11 or later."""

import hashlib
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def interval(x):
    return x if isinstance(x, Box) else Box(x)


class Box:
    """Closed rational interval."""

    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        require(self.lo <= self.hi, "empty interval")

    def __add__(self, other):
        b = interval(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = interval(other)
        corners = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(corners), max(corners))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.lo > 0, "singular box")
        return Box(1 / self.hi, 1 / self.lo)

    def norm(self):
        return max(-self.lo, self.hi)


def power_floor(x, exponent):
    """Bracket x**exponent in units of 2**-192 by integer comparisons."""
    n, d = exponent.as_integer_ratio()
    scale = 1 << 192
    y = x.numerator**n * scale**d // x.denominator**n
    low, high = 0, 1 << ((y.bit_length() + d - 1) // d)
    while high - low > 1:
        m = (high + low) // 2
        if m**d <= y:
            low = m
        else:
            high = m
    require(low**d <= y < (low + 1) ** d, "radical bracket")
    return Box(Q(low, scale), Q(low + 1, scale))


def field(points, center, radius, alpha, drift):
    # Use the trace and traceless parts separately.
    x, y = (Box(t - radius, t + radius) for t in center)
    require(0 <= drift <= Q(1, 2**41), "bounded exponent drift")
    s = Box(alpha + 2 - drift, alpha + 2 + drift)
    gx = gy = trace = diff = mixed = Box(0)
    for a, b, charge in points:
        u, v = a - x, b - y
        r = u * u + v * v
        require(1 < r.lo <= r.hi < 2**20, "exponent perturbation range")
        inv = r.reciprocal()
        e = 1 + alpha / 2
        w = charge * Box(power_floor(inv.lo, e).lo, power_floor(inv.hi, e).hi)
        if drift:
            # (1+2^-37)^(2^41) >= 2^16. Here |delta alpha|/2 <= 2^-42.
            w = w * Box(1 - Q(1, 2**37), 1 + Q(1, 2**37))
        gx += u * w
        gy += v * w
        trace += (s - 2) * w
        diff += s * w * inv * (u * u - v * v)
        mixed += s * w * inv * u * v
    return [gx, gy], [[(trace + diff) * Q(1, 2), mixed], [mixed, (trace - diff) * Q(1, 2)]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def isolate(points, center, radius, alpha, drift):
    force, nominal = field(points, center, Q(0), alpha, drift)
    _, jac = field(points, center, radius, alpha, drift)
    a, b = jac[0]
    d = jac[1][1]
    lower = a.lo * d.lo - b.norm() ** 2
    require(min(a.lo, d.lo, lower) > 0, "positive definite")
    # Adjugate preconditioner of an integer approximation to the Jacobian.
    A, B, D = [round((z.lo + z.hi) * 2**95) for z in (nominal[0][0], nominal[0][1], nominal[1][1])]
    require(A * D > B * B, "invertible preconditioner")
    scale = Q(2**96, A * D - B * B)
    bounds = []
    for i, row in enumerate(((D, -B), (-B, A))):
        c = [x * scale for x in row]
        loss = sum((int(i == j) - dot(c, col)).norm() for j, col in enumerate(zip(*jac)))
        bounds.append(dot(c, force).norm() + radius * loss)
    error = max(bounds)
    require(error < radius / 100, "Krawczyk contraction")
    return {
        "center": center,
        "image_fraction_up_1e12": 1 + int(error / radius * 10**12),
        "det_lower_1e48": int(lower * 10**48),
    }


def log_test(points):
    # Conjugate pairs give a real quartic numerator by logarithmic differentiation.
    (a, _, w), (b, c, v), (d, e, u) = points[:3]
    factors = [[-a, 1], [b * b + c * c, -2 * b, 1], [d * d + e * e, -2 * d, 1]]
    num = [0] * 5
    for i, q in enumerate((w, v, u)):
        part = [q * k * t for k, t in enumerate(factors[i]) if k]
        for j, f in enumerate(factors):
            if j != i:
                tmp = [0] * (len(part) + len(f) - 1)
                for k, x in enumerate(part):
                    for offset, y in enumerate(f):
                        tmp[k + offset] += x * y
                part = tmp
        num = [x + y for x, y in zip(num, part)]
    # Full degree and squarefree modulo one prime imply squarefree over Q.
    for p in (101, 103, 107, 109, 113):
        f = [x % p for x in num]
        if not f[-1]:
            continue
        g = [i * x % p for i, x in enumerate(f) if i]
        while g:
            while len(f) >= len(g):
                k = f[-1] * pow(g[-1], -1, p)
                for i in range(1, len(g) + 1):
                    f[-i] = (f[-i] - k * g[-i]) % p
                while f and not f[-1]:
                    f.pop()
            f, g = g, f
        if len(f) == 1:
            return {"numerator": num, "squarefree_mod": p}
    raise ArithmeticError("multiple logarithmic zero or bad primes")


def pentagons():
    # Coordinates use the axial tip first. The last three fields are
    # the axial centre and the positive half-plane centre in nanounits.
    examples = [
        (1, (213, 169, 145, 0, 111), (3, 1, 4), 93511641827, 127907865993, 94016006455),
        (2, (124, 117, 64, 0, 63), (2, 1, 6), 64473105092, 74022495069, 36215825935),
        (Q(1, 10), (22, 9, 22, -14, 13), (1, 1, 1), 1089877513, 3726876017, 6511470619),
        (Q(1, 4), (25, 12, 28, -15, 16), (1, 1, 1), -198279262, 5045744669, 10164159231),
        (Q(1, 2), (10, 6, 13, -6, 7), (1, 1, 1), -167806205, 2306944308, 6407206987),
        (1, (3, 2, 4, -2, 2), (1, 1, 1), 177977616, 600346685, 1716819100),
        (2, (5, 4, 8, -3, 4), (1, 1, 1), 55677455, 1782294644, 3636967892),
        (4, (22, 21, 38, -11, 19), (1, 1, 1), -72912307, 10934490419, 18709573231),
        (10, (22, 21, 38, -11, 19), (1, 1, 1), 35549381, 10834504868, 18665180008),
    ]
    radius, drift = Q(1, 10**6), Q(1, 2**41)
    require(2**16 > 2**10 and drift * 2**41 == 1, "drift")
    out = []
    for alpha, (a, b, c, d, e), (w, v, u), t, x, y in examples:
        points = [(a, 0, w), (b, c, v), (d, e, u), (d, -e, u), (b, -c, v)]
        require(min(w, v, u) > 0 and len({p[:2] for p in points}) == 5, "sites")
        centers = [(Q(h, 10**9), Q(k, 10**9)) for h, k in ((t, 0), (x, y), (x, -y))]
        for i in range(5):
            h, k, _ = points[i]
            j, top, _ = points[(i + 1) % 5]
            for offset in (2, 3, 4):
                f, g, _ = points[(i + offset) % 5]
                require((j - h) * (g - k) > (top - k) * (f - h), "strict convexity")
            for f, g in centers:
                require(
                    (j - h) * (g - k) - (top - k) * (f - h) > radius * (abs(j - h) + abs(top - k)),
                    "whole square inside",
                )
        require(Q(y, 10**9) > 2 * radius, "separation")
        boxes = [isolate(points, m, radius, Q(alpha), drift) for m in centers]
        out.append(
            {
                "sites": points,
                "alpha": alpha,
                "half_width": drift,
                "radius": radius,
                "boxes": boxes,
                "log_limit": log_test(points),
            }
        )
    return out


def small_exponents():
    # Gaussian integer arithmetic. Verify 50 P(z) and 50 P'(z).
    def evaluate(coeff, y):
        a, b = 0, 0
        for k in reversed(coeff):
            a, b = a - y * b + k, b + y * a
        return a, b

    polynomial = [0, 0, -49, 12, -5]
    derivative = [j * c for j, c in enumerate(polynomial) if j]
    for y in (-2, 2):
        require(evaluate(polynomial, y) == (50, -50 * y), "outer equilibrium")
        a, b = evaluate(derivative, y)
        require(a * a + b * b == 340 < 50**2, "outer curvature")
    require(polynomial[:2] == [0, 0], "central equilibrium")
    return {"P_times_50": polynomial, "outer_derivative_squared": Q(340, 2500)}


def mod(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def difference(p, m, s):
    # Direct integer sum. Update the first two binomials by exact ratios.
    total = 0
    factor = (-4) ** p
    for j in range(p + 1):
        total += factor * comb(p * m + s * j, s * j)
        if j < p:
            factor, rem = divmod(-factor * (p - j) * (2 * j + 1), 2 * (j + 1) ** 2)
            require(rem == 0, "binomial recurrence")
    require(factor == comb(2 * p, p), "last term")
    return total + 4 - 2 * comb(m + s, s)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def valuation(x, p):
    require(x != 0, "finite valuation")

    def order(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k

    return order(x.numerator) - order(x.denominator)


def shifted_row(weights, p, s):
    # Coefficients in X = m+1 for c < p.
    poly = [Q(0)] * ((p - 1) * s // (2 * p) + 1)
    for j, w in enumerate(weights, 1):
        c = s * j // p
        require(c < p, "unit factorials")
        part = [Q(1)]
        for k in range(c):
            part = [(a + k * b) / (k + 1) for a, b in zip([Q(0)] + part, part + [Q(0)])]
        part[0] -= 1
        for i, x in enumerate(part):
            poly[i] += w * x
    return poly


def newton(p, s):
    # Coefficients of Delta(X-1) from the original product at every j.
    def multiply(a, k, step):
        return [k * x + step * y for x, y in zip(a + [0], [0] + a)]

    out = [Q(0)] * (s * p + 1)
    for N, sign in ((p, 1), (1, -1)):
        f = [1]
        for j in range(N + 1):
            weight = Q(sign * (-4) ** (N - j) * comb(N, j) * comb(2 * j, j), factorial(s * j))
            for i, x in enumerate(f):
                out[i] += weight * x
            for t in range(s * j + 1, s * (j + 1) + 1):
                f = multiply(f, t - N, N)
    vals = [(i, valuation(x, p)) for i, x in enumerate(out) if x]
    hull = []
    for i, h in vals:
        while len(hull) >= 2:
            a, b = hull[-2]
            c, d = hull[-1]
            if (d - b) * (i - c) < (h - d) * (c - a):
                break
            hull.pop()
        hull.append((i, h))
    orders = [valuation(difference(p, p**k - 1, s), p) for k in (1, 2, 3)]
    require(p < 2 * s < 2 * p, "two surviving terms")
    require(
        out[0] == (-4) ** p + 2 * p * (-4) ** (p - 1) * (-1) ** s * comb(p - 1, s) + 4,
        "exact constant",
    )
    height = {(7, 4): (3, 2), (17, 10): (4, 1)}.get((p, s), (2, 1))
    a, b = height
    require(hull[:2] == [(0, a), (1, b)] and min(v for _, v in vals) == b, "first Newton edge")
    residues = [mod(x / p**v, p) for x, v in zip(out[:2], height)]
    require(sum(residues) % p != 0 and orders == [min(a, b + k) for k in (1, 2, 3)], "tied terms")
    return {"hull": hull, "units": residues, "sample_orders": orders}


def carries():
    rows = {}
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        require(prime(p), "small prime")
        h = p // 2
        weights = [Q(comb(2 * j, j), j * 4 ** (j - 1)) for j in range(1, h + 1)]
        w = [mod(x, p) for x in weights]
        harmonic = sum(pow(i, -1, p) for i in range(1, h + 1))
        fermat = (2 ** (p - 1) - 1) // p
        require((sum(w) + 4 * harmonic) % p == (sum(w) - 8 * fermat) % p == 0, "total weight")
        digits, exceptions = [], {}
        for s in range(3, p + 1):
            k = (p - 1) // s
            digit = (sum(w[:k]) - 8 * fermat) % p
            digits.append(digit)
            poly = shifted_row(weights, p, s)
            require(mod(poly[0], p) == digit, "constant term")
            # Test the whole shifted polynomial against the integer sum.
            for m in range(p):
                value = sum(c * (m + 1) ** i for i, c in enumerate(poly))
                require(difference(p, m, s) % p**2 == p * mod(value, p), "carry polynomial")
            if digit == 0:
                orders = [valuation(x, p) for x in poly]
                require(orders[0] == 1 and min(orders) >= 0, "Newton heights")
                require((min(orders) > 0) == ((p, s) == (7, 4)), "uniformity")
                if min(orders) == 0:
                    require(orders[1] == 0, "simple root in X")
                exceptions[s] = {
                    "delta": newton(p, s),
                    "constant": poly[0],
                    "orders": orders,
                    "residues": [mod(x, p) for x in poly],
                }
        expected = {7: [4, 5, 6], 17: list(range(9, 17))}.get(p, [])
        require(list(exceptions) == expected, "exception steps")
        tests = {}
        for s in sorted(
            set(range(3, p + 1)) | {p + 2, 2 * p - 1, p * p - 2, p * p - 1, p * p, p * p + 1}
        ):
            records = []
            for height in (1, 2, 3):
                M = p**height
                digit = -sum(v for j, v in enumerate(w, 1) if (s * j // p) % M) % p
                require(difference(p, M - 1, s) % (p * p) == digit * p, "height")
                if M > s * h // p:
                    require(digit == digits[min(s, p) - 3], "stabilised tail")
                records.append(digit)
            tests[s] = records
        require(tests[p * p] == [0, digits[-1], digits[-1]], "height control")
        rows[p] = {
            "weights": w,
            "digits": digits,
            "exceptions": exceptions,
            "height_1_to_3": tests,
            "fermat_quotient_mod_p": fermat % p,
        }
    lifts = []
    for s, p, target in ((7, 557, 239), (6, 1031, 238)):
        require(prime(p), "lift prime")
        delta = difference(p, 1, s)
        require(delta % p**3 == target * p * p and valuation(delta, p) == 2, "exact order")
        v = sum(
            (s * j // p) * comb(2 * j, j) * pow(j * 4 ** (j - 1), -1, p)
            for j in range(1, p // 2 + 1)
        )
        require(v % p == 0, "weighted carry")
        lifts.append({"s": s, "p": p, "digit_at_two": target})
    return {"rows": rows, "local": lifts}


def trifference():
    # A third word must be in the precomputed completion set for each pair.
    census = []
    for n in range(1, 4):
        words = list(product(range(3), repeat=n))
        completion = {}
        distance = {}
        for x, y in combinations(words, 2):
            completion[x, y] = {z for z in words if any(len(set(v)) == 3 for v in zip(x, y, z))}
            distance[x, y] = distance[y, x] = sum(i != j for i, j in zip(x, y))
        count = 0
        maxima = {}
        stack = [((), set(words))]
        while stack:
            code, pool = stack.pop()
            for z in sorted(pool):
                possible = {u for u in pool if u > z}
                for x in code:
                    possible &= completion[x, z]
                stack.append((code + (z,), possible))
            size = len(code)
            if not size:
                continue
            count += 1
            for x in code:
                ds = [distance[x, y] for y in code if x != y]
                row = sum(Q(1, 3**d) for d in ds)
                maxima[size] = max(row, maxima.get(size, 0))
                require(sum(Q(1, 2**d) for d in ds) <= 1, "box packing")
                if size >= 3:
                    require(row <= Q(1, 2) + Q(1, 6 * 3 ** (size - 3)), "puncturing")
                if size >= 4:
                    require(ds.count(1) <= 1 and row <= Q(5, 9), "single step")
                    if 1 in ds:
                        y = next(y for y in code if y != x and distance[x, y] == 1)
                        i = next(i for i in range(n) if x[i] != y[i])
                        short = {z[:i] + z[i + 1 :] for z in code if z != y}
                        require(
                            len(short) == size - 1
                            and all(
                                any(len(set(t)) == 3 for t in zip(*triple))
                                for triple in combinations(short, 3)
                            ),
                            "punctured code",
                        )
        census.append({"n": n, "count": count, "maxima": maxima})
    require([v["count"] for v in census] == [7, 102, 4770], "census")
    require(
        [Q(5, 9) - k * Q(1, 3) - Q(4, 9) * (1 - Q(k, 2)) for k in (0, 1)] == [Q(1, 9), 0],
        "majorant slacks",
    )
    require(2 * (1 + Q(5, 9)) == Q(28, 9) and (1 + Q(1, 2)) / 3 == Q(1, 2), "coefficients")
    require(Q(81 * 2 + 3, 2 * 27) == Q(55, 18), "line")
    return {"census": census, "one_step": Q(28, 9), "limiting_upper": 3}


def geometry():
    # The fourth derivative of the power mean, after factoring (r-1).
    # Both expressions are quadratic in r and linear in the four monomials
    # V*m^2, m*B, C, V^2 and the additional B^2/V term.
    for r in map(Q, (0, 1, 2, 3)):
        direct = (12, 8 * (2 - r), (2 - r) * (3 - r), -3 * (1 - r) ** 2, 0)
        completed = (
            12,
            24 * (2 - r) / 3,
            (2 - r) * (3 - r),
            (1 + r) * (3 - 2 * r) - (2 - r) * (3 - r),
            12 * ((2 - r) / 3) ** 2 - (2 - r) * (3 - r) + (1 + r) * (2 - r) / 3,
        )
        require(direct == completed, "chord concavity")

    # Polynomial after clearing the common squared radius, b = horizontal mode.
    # A unit circumradius triangular base has horizontal covariance I/2.
    # Coordinates (x, y*sqrt(3)) preserve rational arithmetic.
    base = [(Q(1), Q(0)), (-Q(1, 2), Q(1, 2)), (-Q(1, 2), -Q(1, 2))]
    xs, ys = zip(*base)
    require(
        sum(xs) == sum(ys) == dot(xs, ys) == 0 and dot(xs, xs) == 3 * dot(ys, ys) == Q(3, 2),
        "base modes",
    )
    for H, t in product(map(Q, (1, 2, 5)), map(Q, (0, 1, 2, 3))):
        D = 1 + H * t * t
        b = (1 - t) / (2 * D)
        require(2 * D * (1 - 3 * b) == 2 * H * t * t + 3 * t - 1, "pyramid")
        require(D * (1 - 2 * b) == t + H * t * t, "vertical mode")
        s3 = (Q(1) / (2 + H), H / (2 + H))
        require(tuple(1 / x - 2 for x in s3) == (H, 2 / H - 1), "3D crossings")
        require(
            (1 - 2 * b) * D == t * (1 + H * t)
            and (1 - 2 * (1 - 2 * b)) * D == 1 - 2 * t - H * t * t,
            "balanced point",
        )
        s4 = (Q(1) / (2 + 2 * H), H / (2 + 2 * H))
        require(tuple(1 / x - 2 for x in s4) == (2 * H, 2 / H), "4D crossings")
    for t, target in ((Q(1, 5), 1), (Q(1, 2), 7)):
        b = (1 - t) / (2 * (1 + 5 * t * t))
        require(1 / min(b, 1 - 2 * b) - 2 == target, "balanced example")

    signs = [(x, y, x * y) for x, y in product((-1, 1), repeat=2)]
    require(all(sum(col) == 0 for col in zip(*signs)), "centroid")
    for i, j in product(range(3), repeat=2):
        require(sum(v[i] * v[j] for v in signs) == 4 * int(i == j), "sign modes")
    # Root-of-unity averages as Laurent polynomials with integer exponents.
    for k in (1, 2):
        for power, target in enumerate((1, 0, Q(1, 2), 0, Q(3, 8))):
            terms = [
                Q(comb(power, j), 2**power)
                for j in range(power + 1)
                if k * (2 * j - power) % 5 == 0
            ]
            require(sum(terms) == target, "cyclic moments")
    require(all((i + j) % 5 for i in (-1, 1) for j in (-2, 2)), "cross modes")

    # Average (1-2ux+x^2)^(1-s/2) through order four.
    # Multiplying by s^2 clears denominators and leaves degree <= 4.
    for s in map(Q, range(3, 9)):
        r = 1 - s / 2
        for dim, kurtosis in [(3, Q(1)), (4, Q(3, 2))]:
            choose = [prod(r - i for i in range(k)) / factorial(k) for k in range(1, 5)]
            a, b, c, d = choose
            require(a + 4 * b / s == 0, "null curvature")
            fourth = 24 * (b + 12 * c / s + 16 * d * kurtosis / s**2)
            target = (
                -2 * (s - 2) * (s - 1) * (s + 4) / s
                if dim == 3
                else -3 * (s - 2) * (s + 4) * (s - 2) / (2 * s)
            )
            require(fourth == target < 0, "flat direction")
    return {
        "pyramid": "2Ht^2+3t-1",
        "disphenoid": "max(H,2/H-1)",
        "cyclic_simplex": "max(2H,2/H)",
        "corner": [1, 2],
        "fourth_moment_factors": [1, Q(3, 2)],
    }


def study():
    return {
        "pentagons": pentagons(),
        "equal_charge_limit": small_exponents(),
        "simplex": geometry(),
        "carries": carries(),
        "trifference": trifference(),
    }


if __name__ == "__main__":
    data = study()
    raw = (json.dumps(data, indent=2, sort_keys=True, default=str) + "\n").encode()
    path = Path(__file__).with_name("CERT.json")
    path.write_bytes(raw)
    print("PASS", path.name, hashlib.sha256(raw).hexdigest())
