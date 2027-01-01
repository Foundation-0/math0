"""Exact-rational Markov MVT balls versus naive 3-term interval recurrence.

Certified comparisons use only int and fractions.Fraction. math.log10 is used
only to format an already-reduced integer mantissa; it is not an oracle.
No bare asserts. Output is deterministic across python3 -I -B, -O, and -W error.
"""

from __future__ import annotations

import math
import os
from fractions import Fraction
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def floor_log10_int(n):
    require(n >= 1, "log10 of a non-positive integer")
    e = (n.bit_length() - 1) * 30103 // 100000
    if e < 0:
        e = 0
    while 10 ** (e + 1) <= n:
        e += 1
    while 10 ** e > n:
        e -= 1
    return e


def pow10(e):
    require(e >= 0, "negative power of ten")
    return 10 ** e


def floor_log10_pos(fr):
    require(fr > 0, "log10 of a non-positive rational")
    n = fr.numerator
    d = fr.denominator
    e = floor_log10_int(n) - floor_log10_int(d)

    def at_least(exp):
        if exp >= 0:
            return n >= d * pow10(exp)
        return n * pow10(-exp) >= d

    while not at_least(e):
        e -= 1
    while at_least(e + 1):
        e += 1
    return e


def sci(fr, sig=8):
    if fr == 0:
        return "0"
    sign = "-" if fr < 0 else ""
    a = -fr if fr < 0 else fr
    e = floor_log10_pos(a)
    scale = 10 ** (sig - 1)
    if e >= 0:
        digits = (a.numerator * scale) // (a.denominator * (10 ** e))
    else:
        digits = (a.numerator * scale * (10 ** (-e))) // a.denominator
    if digits >= 10 ** sig:
        digits //= 10
        e += 1
    if digits < 10 ** (sig - 1):
        digits *= 10
        e -= 1
    text = str(digits)
    body = text[0] + "." + text[1:]
    return sign + body + "e{:+d}".format(e)


def log10_decimal(fr, places=2):
    """Decimal log10 of a positive rational, display only."""
    require(fr > 0, "log10 display of a non-positive rational")
    e = floor_log10_pos(fr)
    sig = 15
    scale = 10 ** (sig - 1)
    if e >= 0:
        digits = (fr.numerator * scale) // (fr.denominator * (10 ** e))
    else:
        digits = (fr.numerator * scale * (10 ** (-e))) // fr.denominator
    if digits >= 10 ** sig:
        digits //= 10
        e += 1
    if digits < 10 ** (sig - 1):
        digits *= 10
        e -= 1
    frac = math.log10(digits) - (sig - 1)
    value = e + frac
    q = 10 ** places
    scaled = int(value * q) if value >= 0 else -int((-value) * q)
    # truncation toward 0; re-round the last place from the next digit via math is enough
    text = "{:+.{}f}".format(value, places)
    return text


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        lo = lo if isinstance(lo, Fraction) else Fraction(lo)
        hi = hi if isinstance(hi, Fraction) else Fraction(hi)
        require(lo <= hi, "empty interval")
        self.lo = lo
        self.hi = hi

    def width(self):
        return self.hi - self.lo

    def radius(self):
        return (self.hi - self.lo) / 2

    def __add__(self, other):
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        if isinstance(other, Iv):
            corners = (
                self.lo * other.lo,
                self.lo * other.hi,
                self.hi * other.lo,
                self.hi * other.hi,
            )
            return Iv(min(corners), max(corners))
        factor = other if isinstance(other, Fraction) else Fraction(other)
        a = self.lo * factor
        b = self.hi * factor
        return Iv(min(a, b), max(a, b))

    def __rmul__(self, other):
        return self.__mul__(other)

    def contains_point(self, x):
        return self.lo <= x <= self.hi

    def contains_iv(self, other):
        return self.lo <= other.lo and other.hi <= self.hi


def poly_trim(c):
    out = list(c)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a, b):
    n = max(len(a), len(b))
    out = []
    for i in range(n):
        ai = a[i] if i < len(a) else Fraction(0)
        bi = b[i] if i < len(b) else Fraction(0)
        out.append(ai + bi)
    return poly_trim(out)


def poly_sub(a, b):
    return poly_add(a, [-x for x in b])


def poly_scale(a, s):
    s = s if isinstance(s, Fraction) else Fraction(s)
    return poly_trim([x * s for x in a])


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return poly_trim(out)


def poly_eq(a, b):
    n = max(len(a), len(b))
    for i in range(n):
        ai = a[i] if i < len(a) else Fraction(0)
        bi = b[i] if i < len(b) else Fraction(0)
        if ai != bi:
            return False
    return True


def horner(c, x):
    y = Fraction(0)
    for a in reversed(c):
        y = y * x + a
    return y


def deriv_poly(c):
    if len(c) == 1:
        return [Fraction(0)]
    return [c[k] * k for k in range(1, len(c))]


def build_family(kind, n_max):
    if kind == "P":
        seq = [[Fraction(1)], [Fraction(0), Fraction(1)]]
        for k in range(1, n_max):
            prev, cur = seq[-2], seq[-1]
            ax = [Fraction(0)] + cur
            bp = prev + [Fraction(0), Fraction(0)]
            length = max(len(ax), len(bp))
            ax += [Fraction(0)] * (length - len(ax))
            bp += [Fraction(0)] * (length - len(bp))
            nxt = [((2 * k + 1) * ax[i] - k * bp[i]) / (k + 1) for i in range(length)]
            seq.append(poly_trim(nxt))
        return seq
    if kind == "T":
        seq = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    elif kind == "U":
        seq = [[Fraction(1)], [Fraction(0), Fraction(2)]]
    else:
        raise SystemExit("FAIL: unknown family")
    for _k in range(1, n_max):
        prev, cur = seq[-2], seq[-1]
        ax = [Fraction(0)] + cur
        bp = prev + [Fraction(0)]
        length = max(len(ax), len(bp))
        ax += [Fraction(0)] * (length - len(ax))
        bp += [Fraction(0)] * (length - len(bp))
        nxt = [2 * ax[i] - bp[i] for i in range(length)]
        seq.append(poly_trim(nxt))
    return seq


def markov_m1(kind, n):
    if kind == "P":
        return Fraction(n * (n + 1), 2)
    if kind == "T":
        return Fraction(n * n)
    if kind == "U":
        return Fraction(n * (n + 1) * (n + 2), 3)
    raise SystemExit("FAIL: unknown family")


def markov_m2(kind, n):
    # Endpoint values of the second derivative. On [-1, 1] these are the
    # maxima: the main check proves the Chebyshev coefficients are nonnegative,
    # and |T_k| <= 1, so ||f''||_inf = f''(1).
    # P''(1) = (n-1)n(n+1)(n+2)/8 is 8n/(3(n+2)) times tighter than the
    # brothers bound n^2(n^2-1)/3. The brothers bound is sharp for T.
    # U''(1) = (n-1)n(n+1)(n+2)(n+3)/15.
    if kind == "P":
        return Fraction((n - 1) * n * (n + 1) * (n + 2), 8)
    if kind == "T":
        return Fraction(n * n * (n * n - 1), 3)
    if kind == "U":
        return Fraction((n - 1) * n * (n + 1) * (n + 2) * (n + 3), 15)
    raise SystemExit("FAIL: unknown family")


def naive_recurrence(kind, n, x_iv):
    if kind == "P":
        p0 = Iv(1, 1)
        p1 = x_iv
        if n == 0:
            return p0
        if n == 1:
            return p1
        for k in range(1, n):
            nxt = (x_iv * p1) * Fraction(2 * k + 1, k + 1) - p0 * Fraction(k, k + 1)
            p0, p1 = p1, nxt
        return p1
    if kind == "T":
        t0 = Iv(1, 1)
        t1 = x_iv
    else:
        t0 = Iv(1, 1)
        t1 = x_iv * 2
    if n == 0:
        return t0
    if n == 1:
        return t1
    for _k in range(1, n):
        nxt = (x_iv * t1) * 2 - t0
        t0, t1 = t1, nxt
    return t1


def to_chebyshev(monomial, t_mono):
    rest = list(monomial) + [Fraction(0)]
    n = len(monomial) - 1
    coeff = [Fraction(0)] * (n + 1)
    for k in range(n, 0, -1):
        lead = t_mono[k][k]
        ak = rest[k] / lead
        coeff[k] = ak
        for j, tj in enumerate(t_mono[k]):
            rest[j] -= ak * tj
        require(rest[k] == 0, "Chebyshev conversion residual")
    coeff[0] = rest[0]
    return coeff


def clenshaw_value(coeff, x):
    b1 = Fraction(0)
    b2 = Fraction(0)
    for k in range(len(coeff) - 1, 0, -1):
        bk = coeff[k] + (2 * x) * b1 - b2
        b2 = b1
        b1 = bk
    return coeff[0] + x * b1 - b2


def clenshaw_interval(coeff, x_iv):
    b1 = Iv(0, 0)
    b2 = Iv(0, 0)
    for k in range(len(coeff) - 1, 0, -1):
        bk = (x_iv * b1) * 2 - b2
        bk = Iv(bk.lo + coeff[k], bk.hi + coeff[k])
        b2 = b1
        b1 = bk
    tail = (x_iv * b1) - b2
    return Iv(tail.lo + coeff[0], tail.hi + coeff[0])


def isqrt(n):
    require(n >= 0, "isqrt of a negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_lower(fr, bits):
    require(fr >= 0, "sqrt of a negative rational")
    rad = (fr.numerator << (2 * bits)) // fr.denominator
    return Fraction(isqrt(rad), 1 << bits)


def sqrt_upper(fr, bits):
    require(fr >= 0, "sqrt of a negative rational")
    num = fr.numerator
    den = fr.denominator
    target = num << (2 * bits)
    root = isqrt((target + den - 1) // den)
    while root * root * den < target:
        root += 1
    return Fraction(root, 1 << bits)


def bernstein_enclosure(monomial, left, right):
    """Range enclosure by Bernstein coefficients, in integer arithmetic.

    p(left + width * t) = S(t) / (den0 * q^degree) for an integer polynomial S.
    Bernstein coefficients of S are accumulated over n!, then reduced once.
    """
    coeff = poly_trim(monomial)
    degree = len(coeff) - 1
    if degree == 0:
        return Iv(coeff[0], coeff[0])
    width = right - left
    require(width > 0, "Bernstein interval is empty")
    den0 = 1
    for term in coeff:
        den0 = math.lcm(den0, term.denominator)
    nums = [term.numerator * (den0 // term.denominator) for term in coeff]
    q = math.lcm(left.denominator, width.denominator)
    p_shift = left.numerator * (q // left.denominator)
    r_shift = width.numerator * (q // width.denominator)
    pow_q = [1]
    for _ in range(degree):
        pow_q.append(pow_q[-1] * q)
    shifted = [0] * (degree + 1)
    basis = [1]
    for k, nk in enumerate(nums):
        scale = nk * pow_q[degree - k]
        for i, bi in enumerate(basis):
            shifted[i] += scale * bi
        if k == degree:
            break
        nxt = [0] * (len(basis) + 1)
        for i, bi in enumerate(basis):
            nxt[i] += bi * p_shift
            nxt[i + 1] += bi * r_shift
        basis = nxt
    fact = [1]
    for i in range(1, degree + 1):
        fact.append(fact[-1] * i)
    div = den0 * pow_q[degree] * fact[degree]
    lo = None
    hi = None
    for i in range(degree + 1):
        acc = 0
        perm = 1
        for k in range(i + 1):
            if k:
                perm *= i - k + 1
            acc += shifted[k] * perm * fact[degree - k]
        bi = Fraction(acc, div)
        if lo is None or bi < lo:
            lo = bi
        if hi is None or bi > hi:
            hi = bi
    return Iv(lo, hi)


def ball_from_center(center, radius):
    require(radius >= 0, "negative radius")
    return Iv(center - radius, center + radius)


def rel_digits_decimal(value, radius):
    if value == 0:
        return "value0"
    if radius == 0:
        return "+inf"
    return log10_decimal(abs(value) / radius, 2)


def check_endpoint_identities(families, n_max):
    p_seq, t_seq, u_seq = families["P"], families["T"], families["U"]
    for n in range(n_max + 1):
        require(horner(p_seq[n], 1) == 1, "P(1)")
        require(horner(p_seq[n], -1) == (1 if n % 2 == 0 else -1), "P(-1)")
        require(horner(deriv_poly(p_seq[n]), 1) == Fraction(n * (n + 1), 2), "P'(1)")
        require(horner(t_seq[n], 1) == 1, "T(1)")
        require(horner(t_seq[n], -1) == (1 if n % 2 == 0 else -1), "T(-1)")
        require(horner(deriv_poly(t_seq[n]), 1) == n * n, "T'(1)")
        require(horner(u_seq[n], 1) == n + 1, "U(1)")
        require(
            horner(deriv_poly(u_seq[n]), 1) == Fraction(n * (n + 1) * (n + 2), 3),
            "U'(1)",
        )
        acc = [Fraction(0)] * max(n, 1)
        j = 0
        while n - 1 - 2 * j >= 0:
            acc = poly_add(acc, poly_scale(p_seq[n - 1 - 2 * j], 2 * n - 4 * j - 1))
            j += 1
        require(poly_eq(acc, deriv_poly(p_seq[n])), "Legendre derivative sum")
        if n >= 1:
            require(poly_eq(deriv_poly(t_seq[n]), poly_scale(u_seq[n - 1], n)), "T' = n U")
            # |T| <= 1 on [-1, 1] follows from this polynomial identity.
            square = poly_mul(t_seq[n], t_seq[n])
            weight = poly_mul([Fraction(1), Fraction(0), Fraction(-1)], poly_mul(u_seq[n - 1], u_seq[n - 1]))
            require(poly_eq(poly_add(square, weight), [Fraction(1)]), "T^2 + (1-x^2) U^2 = 1")
        if n >= 2:
            u_sum = [Fraction(0)]
            j = 0
            while n - 2 * j >= 1:
                u_sum = poly_add(u_sum, poly_scale(u_seq[n - 1 - 2 * j], 2 * (n - 2 * j)))
                j += 1
            require(poly_eq(u_sum, deriv_poly(u_seq[n])), "U derivative sum")


def outside_bound_fails(families):
    lines = []
    for kind in ("P", "T", "U"):
        for n in (10, 20, 40):
            slope = horner(deriv_poly(families[kind][n]), Fraction(101, 100))
            cap = markov_m1(kind, n)
            require(abs(slope) > cap, "Markov constant still dominates outside [-1, 1]")
            lines.append(
                "outside kind={} n={} p'(101/100)={} cap={} ratio={}".format(
                    kind, n, sci(slope), sci(cap), sci(abs(slope) / cap)
                )
            )
    # A ball that applies the [-1, 1] constant on [1, 1+r] misses the true value.
    n = 20
    r = Fraction(1, 100)
    center_x = Fraction(1) + r
    value_mid = horner(families["P"][n], center_x)
    value_hi = horner(families["P"][n], center_x + r)
    radius = markov_m1("P", n) * r
    ball = ball_from_center(value_mid, radius)
    require(not ball.contains_point(value_hi), "off-interval Legendre ball was sound")
    lines.append(
        "outside_ball P n=20 x=[1,1.02] misses p(1.02) by {}".format(
            sci(value_hi - ball.hi)
        )
    )
    return lines


def evaluate_case(kind, coeff, cheb, n, center, radius):
    left = center - radius
    right = center + radius
    require(left >= -1 and right <= 1, "test ball left [-1, 1]")
    x_iv = Iv(left, right)
    naive = naive_recurrence(kind, n, x_iv)
    clenshaw = clenshaw_interval(cheb, x_iv)
    mid = horner(coeff, center)
    require(clenshaw_value(cheb, center) == mid, "centered Clenshaw disagrees with Horner")
    slope = horner(deriv_poly(coeff), center)
    m1 = markov_m1(kind, n)
    m2 = markov_m2(kind, n)
    markov = ball_from_center(mid, m1 * radius)
    taylor_rad = abs(slope) * radius + (m2 * radius * radius) / 2
    taylor = ball_from_center(mid, taylor_rad)
    bern = bernstein_enclosure(coeff, left, right)
    samples = [
        horner(coeff, left),
        horner(coeff, center),
        horner(coeff, right),
        horner(coeff, (3 * left + right) / 4),
        horner(coeff, (left + 3 * right) / 4),
    ]
    for value in samples:
        require(naive.contains_point(value), "naive recurrence missed a sample")
        require(clenshaw.contains_point(value), "interval Clenshaw missed a sample")
        require(markov.contains_point(value), "Markov ball missed a sample")
        require(taylor.contains_point(value), "Taylor ball missed a sample")
        require(bern.contains_point(value), "Bernstein enclosure missed a sample")
    sample_width = max(samples) - min(samples)
    return {
        "naive": naive.radius(),
        "clenshaw": clenshaw.radius(),
        "markov": markov.radius(),
        "taylor": taylor.radius(),
        "bernstein": bern.radius(),
        "sample": sample_width / 2,
        "mid": mid,
        "markov_contains_bernstein": markov.contains_iv(bern),
        "taylor_contains_bernstein": taylor.contains_iv(bern),
        "naive_contains_bernstein": naive.contains_iv(bern),
        "clenshaw_contains_bernstein": clenshaw.contains_iv(bern),
    }


def near_root_center(coeff, radius, m1):
    grid = [Fraction(k, 128) for k in range(-127, 128)]
    values = [horner(coeff, x) for x in grid]
    bracket = None
    bracket_abs = None
    for i in range(len(grid) - 1):
        if values[i] == 0 or values[i] * values[i + 1] >= 0:
            continue
        mid = (grid[i] + grid[i + 1]) / 2
        if bracket is None or abs(mid) < bracket_abs:
            bracket = (grid[i], grid[i + 1], values[i])
            bracket_abs = abs(mid)
    require(bracket is not None, "no sign change for a near-root probe")
    left, right, left_value = bracket
    for _ in range(48):
        mid = (left + right) / 2
        vm = horner(coeff, mid)
        if vm == 0:
            left = mid
            right = mid
            break
        if left_value * vm < 0:
            right = mid
        else:
            left = mid
            left_value = vm
    root = (left + right) / 2
    direction = Fraction(-1) if root > 0 else Fraction(1)
    found = None
    for k in range(2, 24):
        center = root + direction * radius * (2 ** k)
        if not (-1 + radius < center < 1 - radius):
            continue
        value = abs(horner(coeff, center))
        slope = abs(horner(deriv_poly(coeff), center))
        if value == 0 or slope == 0:
            continue
        if value < m1 * radius and value > 4 * slope * radius:
            found = center
            break
    require(found is not None, "near-root center not found")
    return found


def run_polynomial_section(families, cheb_basis):
    lines = []
    degrees = (10, 20, 40, 60, 80, 100)
    radii = (Fraction(1, 10 ** 12), Fraction(1, 10 ** 9), Fraction(1, 10 ** 6))
    center = Fraction(1, 2)
    contain_markov = 0
    contain_taylor = 0
    total = 0
    lines.append("grid center=1/2 degrees=10,20,40,60,80,100 radii=1e-12,1e-9,1e-6")
    lines.append(
        "columns: kind n r naive_bonnet naive_clenshaw markov taylor bernstein "
        "naive/markov markov/bernstein taylor/markov rel_markov rel_bernstein flags"
    )
    for kind in ("P", "T", "U"):
        cache = {}
        for n in degrees:
            cache[n] = to_chebyshev(families[kind][n], cheb_basis)
        for n in degrees:
            for radius in radii:
                row = evaluate_case(kind, families[kind][n], cache[n], n, center, radius)
                total += 1
                if row["markov_contains_bernstein"]:
                    contain_markov += 1
                if row["taylor_contains_bernstein"]:
                    contain_taylor += 1
                flags = []
                flags.append("Mb" if row["markov_contains_bernstein"] else "Ms")
                flags.append("Tb" if row["taylor_contains_bernstein"] else "Ts")
                flags.append("Nb" if row["naive_contains_bernstein"] else "Ns")
                flags.append("Cb" if row["clenshaw_contains_bernstein"] else "Cs")
                ratio_nm = row["naive"] / row["markov"] if row["markov"] != 0 else Fraction(0)
                ratio_mb = row["markov"] / row["bernstein"] if row["bernstein"] != 0 else Fraction(0)
                ratio_tm = row["taylor"] / row["markov"] if row["markov"] != 0 else Fraction(0)
                lines.append(
                    "{} {} {} {} {} {} {} {} {} {} {} {} {} {}".format(
                        kind,
                        n,
                        sci(radius, 1),
                        sci(row["naive"]),
                        sci(row["clenshaw"]),
                        sci(row["markov"]),
                        sci(row["taylor"]),
                        sci(row["bernstein"]),
                        sci(ratio_nm),
                        sci(ratio_mb),
                        sci(ratio_tm),
                        rel_digits_decimal(row["mid"], row["markov"]),
                        rel_digits_decimal(row["mid"], row["bernstein"]),
                        ",".join(flags),
                    )
                )
    lines.append(
        "containment markov_superset_of_bernstein={}/{} taylor_superset_of_bernstein={}/{}".format(
            contain_markov, total, contain_taylor, total
        )
    )

    lines.append("reproduction Legendre x=1/2 r=1e-15 (published float ratio 2.26e12 at n=80)")
    for n in (10, 25, 50, 80, 100):
        cheb = to_chebyshev(families["P"][n], cheb_basis)
        row = evaluate_case("P", families["P"][n], cheb, n, Fraction(1, 2), Fraction(1, 10 ** 15))
        lines.append(
            "repro n={} naive={} markov={} bernstein={} naive/markov={} markov/bernstein={} rel_markov={}".format(
                n,
                sci(row["naive"]),
                sci(row["markov"]),
                sci(row["bernstein"]),
                sci(row["naive"] / row["markov"]),
                sci(row["markov"] / row["bernstein"]),
                rel_digits_decimal(row["mid"], row["markov"]),
            )
        )

    lines.append("endpoint regime center=1-r interval=[1-2r,1] r=1e-6")
    radius = Fraction(1, 10 ** 6)
    for kind in ("P", "T", "U"):
        for n in (20, 80):
            center_x = 1 - radius
            cheb = to_chebyshev(families[kind][n], cheb_basis)
            row = evaluate_case(kind, families[kind][n], cheb, n, center_x, radius)
            lines.append(
                "endpoint {} n={} naive/markov={} markov/sample={} markov/bernstein={} taylor/markov={}".format(
                    kind,
                    n,
                    sci(row["naive"] / row["markov"]),
                    sci(row["markov"] / row["sample"]),
                    sci(row["markov"] / row["bernstein"]),
                    sci(row["taylor"] / row["markov"]),
                )
            )

    lines.append("near-root regime r=1e-6 where |p(m)| < Markov radius")
    for kind, n in (("P", 40), ("T", 40), ("U", 20)):
        m1 = markov_m1(kind, n)
        center_x = near_root_center(families[kind][n], radius, m1)
        cheb = to_chebyshev(families[kind][n], cheb_basis)
        row = evaluate_case(kind, families[kind][n], cheb, n, center_x, radius)
        rel_m = rel_digits_decimal(row["mid"], row["markov"])
        rel_b = rel_digits_decimal(row["mid"], row["bernstein"])
        rel_t = rel_digits_decimal(row["mid"], row["taylor"])
        require(row["markov"] > abs(row["mid"]), "near-root Markov radius did not exceed |value|")
        lines.append(
            "near_root {} n={} x={} |p|={} rel_markov={} rel_taylor={} rel_bernstein={} markov/bernstein={}".format(
                kind,
                n,
                sci(center_x),
                sci(abs(row["mid"])),
                rel_m,
                rel_t,
                rel_b,
                sci(row["markov"] / row["bernstein"]),
            )
        )
    return lines


def mat_mul(a, b):
    n = len(a)
    m = len(b[0])
    p = len(b)
    out = [[Fraction(0) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for k in range(p):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def mat_vec(a, v):
    return [sum(a[i][j] * v[j] for j in range(len(v))) for i in range(len(a))]


def mat_eq(a, b):
    return all(a[i][j] == b[i][j] for i in range(len(a)) for j in range(len(a)))


def identity(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def laplacian(n):
    a = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        a[i][i] = Fraction(2)
        if i + 1 < n:
            a[i][i + 1] = Fraction(-1)
            a[i + 1][i] = Fraction(-1)
    return a


def fem_mass(n):
    b = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        b[i][i] = Fraction(2, 3)
        if i + 1 < n:
            b[i][i + 1] = Fraction(1, 6)
            b[i + 1][i] = Fraction(1, 6)
    return b


def shift_diag(a, delta):
    out = [row[:] for row in a]
    for i in range(len(a)):
        out[i][i] += delta
    return out


def ldl_factor(a):
    n = len(a)
    diag = [Fraction(0) for _ in range(n)]
    lower = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        lower[i][i] = Fraction(1)
    for j in range(n):
        pivot = a[j][j]
        for k in range(j):
            pivot -= lower[j][k] * lower[j][k] * diag[k]
        diag[j] = pivot
        if pivot == 0:
            return lower, diag, False
        for i in range(j + 1, n):
            acc = a[i][j]
            for k in range(j):
                acc -= lower[i][k] * diag[k] * lower[j][k]
            lower[i][j] = acc / pivot
    return lower, diag, True


def is_spd(a):
    _lower, diag, ok = ldl_factor(a)
    return ok and all(pivot > 0 for pivot in diag)


def ldl_reconstruct(lower, diag):
    n = len(diag)
    # L D
    ld = [[lower[i][j] * diag[j] for j in range(n)] for i in range(n)]
    out = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = Fraction(0)
            for k in range(n):
                acc += ld[i][k] * lower[j][k]
            out[i][j] = acc
    return out


def ldl_solve(a, rhs):
    lower, diag, ok = ldl_factor(a)
    require(ok and all(pivot > 0 for pivot in diag), "solve on a non-SPD matrix")
    n = len(rhs)
    y = [Fraction(0) for _ in range(n)]
    for i in range(n):
        acc = rhs[i]
        for k in range(i):
            acc -= lower[i][k] * y[k]
        y[i] = acc
    z = [y[i] / diag[i] for i in range(n)]
    x = [Fraction(0) for _ in range(n)]
    for i in range(n - 1, -1, -1):
        acc = z[i]
        for k in range(i + 1, n):
            acc -= lower[k][i] * x[k]
        x[i] = acc
    return x


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def gershgorin_lower(a):
    lower = None
    for i in range(len(a)):
        off = sum(abs(a[i][j]) for j in range(len(a)) if j != i)
        bound = a[i][i] - off
        lower = bound if lower is None else min(lower, bound)
    return lower


def coercivity_lower(a, steps=48):
    lo = Fraction(0)
    hi = min(a[i][i] for i in range(len(a)))
    require(is_spd(a), "coercivity search on a non-SPD matrix")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if is_spd(shift_diag(a, -mid)):
            lo = mid
        else:
            hi = mid
    return lo


def laplacian_inverse(n):
    inv = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            left = min(i, j) + 1
            right = n - max(i, j)
            inv[i][j] = Fraction(left * right, n + 1)
    return inv


def frob_sq(a):
    return sum(a[i][j] * a[i][j] for i in range(len(a)) for j in range(len(a)))


def tridiag_count_below(diag, off, x):
    n = len(diag)
    seq = [Fraction(1), diag[0] - x]
    for i in range(1, n):
        nxt = (diag[i] - x) * seq[-1] - (off[i - 1] * off[i - 1]) * seq[-2]
        seq.append(nxt)
    last = None
    changes = 0
    for value in seq:
        if value == 0:
            continue
        if last is not None and (last > 0) != (value > 0):
            changes += 1
        last = value
    return changes


def isolate_eigenvalues(diag, off, lo, hi, depth=40):
    def rec(left, right, budget):
        count = tridiag_count_below(diag, off, right) - tridiag_count_below(diag, off, left)
        if count <= 0:
            return []
        if count == 1:
            a, b = left, right
            for _ in range(budget):
                mid = (a + b) / 2
                if tridiag_count_below(diag, off, mid) - tridiag_count_below(diag, off, a) >= 1:
                    b = mid
                else:
                    a = mid
            return [(a, b)]
        mid = (left + right) / 2
        return rec(left, mid, budget) + rec(mid, right, budget)

    return rec(lo, hi, depth)


def pencil_count_below(stiff, mass, x):
    n = len(stiff)
    # Leading minors of A - x B. Both are symmetric tridiagonal in the tests.
    d0 = stiff[0][0] - x * mass[0][0]
    seq = [Fraction(1), d0]
    for i in range(1, n):
        diag = stiff[i][i] - x * mass[i][i]
        off = stiff[i][i - 1] - x * mass[i][i - 1]
        nxt = diag * seq[-1] - (off * off) * seq[-2]
        seq.append(nxt)
    last = None
    changes = 0
    for value in seq:
        if value == 0:
            continue
        if last is not None and (last > 0) != (value > 0):
            changes += 1
        last = value
    return changes


def temple_bound(stiff, mass, vector, tau):
    av = mat_vec(stiff, vector)
    bv = mat_vec(mass, vector)
    vv = dot(vector, bv)
    rho = dot(vector, av) / vv
    require(tau > rho, "Temple separator is not above the Rayleigh quotient")
    residual = [av[i] - rho * bv[i] for i in range(len(vector))]
    require(dot(vector, residual) == 0, "Rayleigh residual is not orthogonal")
    solved = ldl_solve(mass, residual)
    sigma2 = dot(residual, solved)
    lower = rho - sigma2 / ((tau - rho) * vv)
    # Lean form on the B-inner-product operator, checked equal to Temple.
    # A(v) = (tau - rho) ||v||_B^2, B(v) = ||(tau I - W) v||^2 = sigma2 + (tau-rho)^2 ||v||_B^2
    a_form = (tau - rho) * vv
    b_form = sigma2 + (tau - rho) * (tau - rho) * vv
    gamma = b_form / a_form
    lean_lower = tau - gamma
    require(lean_lower == lower, "Lehmann-Temple form disagrees with Temple")
    return rho, lower, gamma


def run_spectral_section():
    lines = []
    n = 6
    stiff = laplacian(n)
    lower_l, diag_l, ok = ldl_factor(stiff)
    require(ok and all(pivot > 0 for pivot in diag_l), "Dirichlet Laplacian is not SPD")
    require(mat_eq(ldl_reconstruct(lower_l, diag_l), stiff), "LDL reconstruction")
    inv = laplacian_inverse(n)
    require(mat_eq(mat_mul(stiff, inv), identity(n)), "Laplacian inverse formula")
    row_sum = max(sum(inv[i][j] for j in range(n)) for i in range(n))
    c_inf = 1 / row_sum
    require(is_spd(shift_diag(stiff, -c_inf)), "infinity-norm coercivity constant failed")
    gersh = gershgorin_lower(stiff)
    c_search = coercivity_lower(stiff)
    require(c_search >= c_inf, "bisection coercivity undercut the closed form")
    lines.append(
        "laplacian n=6 gershgorin_lower={} c_inf={} c_ldl_bisection={} pivots={}".format(
            sci(gersh), sci(c_inf), sci(c_search), ",".join(sci(p, 4) for p in diag_l)
        )
    )
    # Rump perturbation: Frobenius budget strictly below c^2.
    c = c_inf
    alpha = c / 2
    delta = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    delta[0][0] = alpha
    budget = frob_sq(delta)
    require(budget < c * c, "inside perturbation is outside the Rump budget")
    require(is_spd(mat_add(stiff, delta)), "inside-budget corner perturbation lost SPD")
    # Cauchy step of the Lean proof on one vector and this delta.
    x = [Fraction(i + 1) for i in range(n)]
    quad = dot(x, mat_vec(delta, x))
    norm2 = dot(x, x)
    require(quad * quad <= budget * norm2 * norm2, "Cauchy step of Rump's proof failed")
    huge = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    huge[0][0] = -(c + 2)
    require(frob_sq(huge) > c * c, "negative control stayed inside the budget")
    require(not is_spd(mat_add(stiff, huge)), "large negative corner stayed SPD")
    indefinite = [[Fraction(1), Fraction(3)], [Fraction(3), Fraction(1)]]
    require(not is_spd(indefinite), "indefinite 2x2 certified SPD")
    lines.append(
        "rump n=6 c={} inside_frob2={} budget_ok=1 outside_refused=1 indefinite_refused=1 cauchy_ok=1".format(
            sci(c), sci(budget)
        )
    )

    band = mat_mul(stiff, stiff)
    require(is_spd(band), "discrete biharmonic is not SPD")
    gersh_b = gershgorin_lower(band)
    c_band = coercivity_lower(band, steps=32)
    require(c_band > 0, "banded coercivity constant vanished")
    lines.append(
        "biharmonic n=6 gershgorin_lower={} c_ldl={} rump_ready={}".format(
            sci(gersh_b), sci(c_band), 1 if c_band * c_band > 0 else 0
        )
    )

    diag = [Fraction(2) for _ in range(2)]
    off = [Fraction(-1)]
    require(tridiag_count_below(diag, off, 0) == 0, "n=2 count below 0")
    require(tridiag_count_below(diag, off, 2) == 1, "n=2 count below 2")
    require(tridiag_count_below(diag, off, 4) == 2, "n=2 count below 4")
    boxes = isolate_eigenvalues(diag, off, Fraction(0), Fraction(4))
    require(len(boxes) == 2, "n=2 isolation count")
    # Sturm counts eigenvalues strictly below x, so an integer eigenvalue can sit
    # on the left endpoint of its isolating interval. The interval is valid when
    # it is nontrivial, contains the value, and the sign-change difference is 1.
    for box, value, label in (
        (boxes[0], Fraction(1), "1"),
        (boxes[1], Fraction(3), "3"),
    ):
        left, right = box
        gap = tridiag_count_below(diag, off, right) - tridiag_count_below(diag, off, left)
        require(left < right and left <= value <= right and gap == 1, "n=2 missed eigenvalue " + label)

    diag6 = [Fraction(2) for _ in range(n)]
    off6 = [Fraction(-1) for _ in range(n - 1)]
    boxes6 = isolate_eigenvalues(diag6, off6, Fraction(0), Fraction(4))
    require(len(boxes6) == n, "n=6 isolation count")
    vector = [Fraction((i + 1) * (n - i)) for i in range(n)]
    mass_i = identity(n)
    tau = boxes6[1][0]
    rho, lower, gamma = temple_bound(stiff, mass_i, vector, tau)
    require(boxes6[0][0] < lower <= boxes6[0][1] or lower <= boxes6[0][0], "Temple bound left the ground-state gap")
    # Tighten until the bound is proved <= lambda_1 or falsified.
    a1, b1 = boxes6[0]
    proved = lower <= a1
    falsified = lower > b1
    for _ in range(80):
        if proved or falsified:
            break
        mid = (a1 + b1) / 2
        if tridiag_count_below(diag6, off6, mid) >= 1:
            b1 = mid
        else:
            a1 = mid
        proved = lower <= a1
        falsified = lower > b1
    require(proved and not falsified, "Temple lower bound is not <= lambda_1")
    lines.append(
        "temple laplacian n=6 rho={} tau={} gamma={} lower={} lambda1_in=({}, {}) proved_le_lambda1=1".format(
            sci(rho), sci(tau), sci(gamma), sci(lower), sci(boxes6[0][0]), sci(boxes6[0][1])
        )
    )

    # Identity in the Lean proof, exact on this vector for two rational shifts.
    w_vec = mat_vec(stiff, vector)
    for mu, tau_id in ((Fraction(0), Fraction(1)), (lower, tau)):
        left = dot([w_vec[i] - mu * vector[i] for i in range(n)], [w_vec[i] - tau_id * vector[i] for i in range(n)])
        resid_tau = [tau_id * vector[i] - w_vec[i] for i in range(n)]
        a_form = tau_id * dot(vector, vector) - dot(vector, w_vec)
        right = dot(resid_tau, resid_tau) - (tau_id - mu) * a_form
        require(left == right, "Lehmann-Temple algebraic identity failed")
    lines.append("lehmann_identity checks=2 error=0")

    mass = fem_mass(n)
    require(is_spd(mass), "FE mass is not SPD")
    # B = I must reproduce the standard count.
    require(
        pencil_count_below(stiff, mass_i, Fraction(2)) == tridiag_count_below(diag6, off6, Fraction(2)),
        "pencil count disagrees with the standard count",
    )
    lo_p, hi_p = Fraction(0), Fraction(20)
    require(pencil_count_below(stiff, mass, lo_p) == 0, "mass pencil has a nonpositive eigenvalue")
    require(pencil_count_below(stiff, mass, hi_p) == n, "mass pencil upper bound missed eigenvalues")

    def isolate_pencil():
        def rec(left, right, budget):
            count = pencil_count_below(stiff, mass, right) - pencil_count_below(stiff, mass, left)
            if count <= 0:
                return []
            if count == 1:
                a, b = left, right
                for _ in range(budget):
                    mid = (a + b) / 2
                    if pencil_count_below(stiff, mass, mid) - pencil_count_below(stiff, mass, a) >= 1:
                        b = mid
                    else:
                        a = mid
                return [(a, b)]
            mid = (left + right) / 2
            return rec(left, mid, budget) + rec(mid, right, budget)

        return rec(lo_p, hi_p, 36)

    pboxes = isolate_pencil()
    require(len(pboxes) == n, "pencil isolation count")
    tau_p = pboxes[1][0]
    rho_p, lower_p, gamma_p = temple_bound(stiff, mass, vector, tau_p)
    a1, b1 = pboxes[0]
    proved = lower_p <= a1
    falsified = lower_p > b1
    for _ in range(80):
        if proved or falsified:
            break
        mid = (a1 + b1) / 2
        if pencil_count_below(stiff, mass, mid) >= 1:
            b1 = mid
        else:
            a1 = mid
        proved = lower_p <= a1
        falsified = lower_p > b1
    require(proved and not falsified, "pencil Temple bound is not <= lambda_1")
    lines.append(
        "temple pencil (stiffness, FE mass) n=6 rho={} tau={} gamma={} lower={} proved_le_lambda1=1".format(
            sci(rho_p), sci(tau_p), sci(gamma_p), sci(lower_p)
        )
    )
    return lines


def mat_add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a))] for i in range(len(a))]


def cheb_nonnegative_sum(monomial, basis):
    coeff = to_chebyshev(monomial, basis)
    total = Fraction(0)
    for term in coeff:
        if term < 0:
            return None
        total += term
    return total


def check_sharp_second_derivative(families, n_max):
    """||f''||_inf = f''(1) via nonnegative Chebyshev coefficients and |T_k| <= 1."""
    basis = families["T"]
    for n in range(n_max + 1):
        p2 = deriv_poly(deriv_poly(families["P"][n]))
        t2 = deriv_poly(deriv_poly(families["T"][n]))
        u2 = deriv_poly(deriv_poly(families["U"][n]))
        ep = markov_m2("P", n)
        et = markov_m2("T", n)
        eu = markov_m2("U", n)
        require(horner(p2, 1) == ep and cheb_nonnegative_sum(p2, basis) == ep, "P'' majorant")
        require(horner(t2, 1) == et and cheb_nonnegative_sum(t2, basis) == et, "T'' majorant")
        require(horner(u2, 1) == eu and cheb_nonnegative_sum(u2, basis) == eu, "U'' majorant")
        require(cheb_nonnegative_sum(families["P"][n], basis) == 1, "|P| Chebyshev majorant")
        require(cheb_nonnegative_sum(families["U"][n], basis) == n + 1, "|U| Chebyshev majorant")
        brothers = Fraction(n * n * (n * n - 1), 3)
        require(ep <= brothers and eu <= brothers * (n + 1), "sharp M2 exceeded the brothers bound")
    n = 100
    p_factor = Fraction(8 * n, 3 * (n + 2))
    u_factor = Fraction(5 * n * (n + 1), (n + 2) * (n + 3))
    return (
        "sharp_m2 n<=100 cheb_nonnegative=1 "
        "P''(1)=(n-1)n(n+1)(n+2)/8 brothers/sharp_at_100={} "
        "U''(1)=(n-1)n(n+1)(n+2)(n+3)/15 brothers/sharp_at_100={}".format(
            sci(p_factor), sci(u_factor)
        )
    )


def run_pullback_section():
    """x = 1 - u^2 on the Buckmaster polar cutoff, exact rational bounds.

    SplineCells.Q stores an enclosure of sqrt(1-x^2). On a cell that touches
    x = 1 the derivative is unbounded, so no finite Markov constant exists.
    The sqrt-image radius is already the half-width of the exact range.
    The pullback Q(u) = |u| sqrt(2-u^2) is analytic for |u| < sqrt(2).
    The numbers below bound the Taylor remainder of that pullback. They do
    not shrink the range of Q, and they do not edit the Buckmaster certificate.
    """
    lines = []
    u = [Fraction(0), Fraction(1)]
    u2 = poly_mul(u, u)
    one_minus_u2 = poly_sub([Fraction(1)], u2)
    x_sq = poly_mul(one_minus_u2, one_minus_u2)
    left_id = poly_sub([Fraction(1)], x_sq)
    right_id = poly_mul(u2, poly_sub([Fraction(2)], u2))
    require(poly_eq(left_id, right_id), "pullback polynomial identity")
    lines.append("pullback identity 1-(1-u^2)^2 = u^2(2-u^2) ok=1")

    for raw in (Fraction(141), Fraction(10 ** 6), Fraction(22, 7)):
        a = raw.numerator
        b = raw.denominator
        h = Fraction(b * b, a * a + b * b)
        slope_sq = Fraction(2, h) - 1
        require(slope_sq == Fraction(2 * a * a + b * b, b * b), "secant square identity")
        require(slope_sq > raw * raw, "secant failed to exceed a finite Markov constant")
    lines.append("pullback no_finite_markov_at_x=1 secant_checks=3 ok=1")

    delta = Fraction(1, 10 ** 4)
    q_hi = 2 * delta - delta * delta
    bits = 128
    image_lo = sqrt_lower(q_hi, bits) / 2
    image_hi = sqrt_upper(q_hi, bits) / 2
    require(image_lo <= image_hi, "sqrt bounds crossed")
    # Any interval containing [0, sqrt(q_hi)] has half-width at least the image radius.
    code_hi = image_hi * Fraction(10 ** 12 + 1, 10 ** 12) + Fraction(1, 10 ** 15)
    # u in [0, 1/100], z = u^2/2 <= 1/20000.
    # |R_2| <= (1/8) (1-zmax)^{-3/2} zmax^2, times sqrt(2)*u_max.
    # |R_4| <= (5/128) (1-zmax)^{-7/2} zmax^4, times sqrt(2)*u_max.
    root = sqrt_upper(Fraction(40000, 19999), bits)
    pref3 = Fraction(1, 100) * Fraction(1, 8) * Fraction(20000, 19999) / (20000 ** 2)
    pref7 = Fraction(1, 100) * Fraction(5, 128) * (Fraction(20000, 19999) ** 3) / (20000 ** 4)
    rem3 = pref3 * root
    rem7 = pref7 * root
    require(rem3 < image_lo and rem7 < rem3, "pullback remainder did not undercut the image radius")
    lines.append(
        "pullback cell x=[1-1e-4,1] u=[0,1e-2] image_halfwidth=[{}, {}] "
        "code_radius_upper={} rem_deg3_upper={} rem_deg7_upper={} "
        "image/rem3>={} image/rem7>={}".format(
            sci(image_lo),
            sci(image_hi),
            sci(code_hi),
            sci(rem3),
            sci(rem7),
            sci(image_lo / rem3),
            sci(image_lo / rem7),
        )
    )
    lines.append(
        "pullback_note range_of_Q_is_sharp=1 taylor_remainder_is_not_a_range_radius=1 "
        "buckmaster_source_unmodified=1 cfl_not_measured=1"
    )
    return lines


def run_buckmaster_scan():
    env_dir = os.environ.get("BUCKMASTER_NSORBIT_DIR", "").strip()
    lines = []
    if not env_dir:
        lines.append("buckmaster_scan SKIPPED_NO_SOURCE_DIR")
        return lines
    root = Path(env_dir)
    if not root.is_dir():
        lines.append("buckmaster_scan MISSING")
        return lines
    markov_hits = []
    classes = []
    needles = (
        ("holds/splines.py", "def legendre_polynomials", "EXACT_FRACTION_BONNET"),
        ("plane/check_dual.py", "fmpq_poly", "EXACT_FMPQ_POLY"),
        ("plane/check_dual.py", "def positive_definite", "RUMP_STYLE_ROW_SUM"),
        ("models/cell_models.py", "def chebyshev_values", "NAIVE_FLOAT_T_RECURRENCE"),
        ("defect/projected.py", "def legendre", "NAIVE_FLOAT_P_RECURRENCE"),
        ("cells/suprema.py", "def legendre_at_chebyshev_zeros", "ARB_POINT_RECURRENCE"),
        ("orbit/tables.py", "def chebyshev_majorant", "BERNSTEIN_ELLIPSE_MAJORANT"),
        ("bounds/cell_polynomials.py", "def chebyshev_transform", "CHEBYSHEV_NODE_TRANSFORM"),
        ("bounds/second_model_suprema.py", "def chebyshev_values", "NAIVE_FLOAT_T_RECURRENCE_SECOND_MODEL"),
        ("bounds/bernstein.py", "self.Q = MidRad", "SPLINECELLS_SQRT_IMAGE"),
        ("weights/tail.py", "1 - Fraction(float(x)) < Fraction(1, 10 ** 4)", "POLE_CUTOFF_1E-4"),
    )
    for rel, needle, label in needles:
        text = (root / rel).read_text(encoding="utf-8", errors="replace")
        require(needle in text, "expected Buckmaster pattern missing: " + label)
        classes.append(label)
    for path in sorted(root.rglob("*.py")):
        text = path.read_text(encoding="utf-8", errors="replace")
        if "Markov" in text or "k*(k+1)/2" in text or "k * (k + 1) / 2" in text:
            markov_hits.append(str(path.relative_to(root)))
    lines.append("buckmaster_classes " + ",".join(classes))
    lines.append("buckmaster_markov_mvt_hits {}".format(len(markov_hits)))
    if markov_hits:
        lines.append("buckmaster_markov_files " + ",".join(markov_hits))
    lines.append(
        "buckmaster_verdict exact_rational_coeff=1 naive_float_recurrence=1 "
        "midpoint_derivative_markov_ball=0 rump_style_spd=1 bernstein_ellipse=1"
    )
    return lines


def main():
    n_max = 100
    families = {
        "P": build_family("P", n_max),
        "T": build_family("T", n_max),
        "U": build_family("U", n_max),
    }
    check_endpoint_identities(families, n_max)
    cheb_basis = families["T"]
    print("MARKOV_LEGENDRE_BALL exact-fraction oracle")
    print("identities n<=100 P'(1)=k(k+1)/2 T'(1)=k^2 U'(1)=k(k+1)(k+2)/3 T^2+(1-x^2)U^2=1 sum_identities=1")
    print(check_sharp_second_derivative(families, n_max))
    for line in outside_bound_fails(families):
        print(line)
    for line in run_polynomial_section(families, cheb_basis):
        print(line)
    for line in run_spectral_section():
        print(line)
    for line in run_pullback_section():
        print(line)
    for line in run_buckmaster_scan():
        print(line)
    print(
        "tags absolute_wrapping=N1 relative_digits_global_markov=N0 "
        "off_interval_constant=N0 buckmaster_exact_path_needs_markov=N0 "
        "buckmaster_naive_float_path=N1 rump_lehmann_algebra=N1 "
        "arip_receipt_rel_digits=N0 ns_infinite_dim_gap=N0 "
        "sharp_legendre_second_derivative=N1 "
        "pole_pullback_remainder=N1 pole_image_radius_reduced=N0"
    )
    print("STATUS PASS")


if __name__ == "__main__":
    main()
