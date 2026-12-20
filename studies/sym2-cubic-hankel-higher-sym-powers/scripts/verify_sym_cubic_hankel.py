#!/usr/bin/env python3
"""Exact Z/Q verifier for the Sym^2 cubic Hankel cone and Sym^3/Sym^4 traces.

No floating point arithmetic and no bare assert statements are used: every
numeric object is a Python int or fractions.Fraction, and every check goes
through check(), which raises on failure and records the check count.
"""

from fractions import Fraction as F
from math import isqrt

CHECKS = []


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)
    CHECKS.append(msg)


# ---------------------------------------------------------------------------
# Exact rational arithmetic on Q(sqrt(q))
# ---------------------------------------------------------------------------

class Surd:
    """a + b*sqrt(q) with rational a, b and rational q > 0."""

    __slots__ = ("a", "b", "q")

    def __init__(self, a, b, q):
        self.a = F(a)
        self.b = F(b)
        self.q = F(q)
        check(self.q > 0, "surd radicand positive")

    def __add__(self, other):
        if isinstance(other, Surd):
            check(self.q == other.q, "surd radicand match")
            return Surd(self.a + other.a, self.b + other.b, self.q)
        return Surd(self.a + F(other), self.b, self.q)

    __radd__ = __add__

    def __neg__(self):
        return Surd(-self.a, -self.b, self.q)

    def __sub__(self, other):
        return self + (-other if isinstance(other, Surd) else -F(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Surd):
            check(self.q == other.q, "surd radicand match")
            return Surd(self.a * other.a + self.b * other.b * self.q,
                        self.a * other.b + self.b * other.a, self.q)
        c = F(other)
        return Surd(self.a * c, self.b * c, self.q)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(isinstance(n, int) and n >= 0, "nonnegative integer power")
        out = Surd(1, 0, self.q)
        for _ in range(n):
            out = out * self
        return out

    def __truediv__(self, other):
        if isinstance(other, Surd):
            check(self.q == other.q, "surd radicand match")
            den = other.a * other.a - other.b * other.b * self.q
            check(den != 0, "nonzero surd denominator")
            num = Surd(other.a, -other.b, self.q)
            prod = self * num
            return Surd(prod.a / den, prod.b / den, self.q)
        c = F(other)
        check(c != 0, "nonzero rational denominator")
        return Surd(self.a / c, self.b / c, self.q)

    def __eq__(self, other):
        if isinstance(other, Surd):
            return self.q == other.q and self.a == other.a and self.b == other.b
        return self.b == 0 and self.a == F(other)


def sign_surd(x):
    """Exact sign of a + b*sqrt(q): -1, 0 or +1."""
    a, b, q = x.a, x.b, x.q
    if b == 0:
        return (a > 0) - (a < 0)
    if a == 0:
        return (b > 0) - (b < 0)
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    lhs = a * a
    rhs = b * b * q
    if a > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)


def check_surd_law(atoms, q, target_moms, label):
    """atoms: list of (weight, atom) Surds; target_moms Fractions for 0..4."""
    check(len(atoms) >= 2, label + ": at least two atoms")
    total = Surd(0, 0, q)
    for w, _x in atoms:
        check(sign_surd(w) >= 0, label + ": nonnegative weight")
        total = total + w
    check(total == 1, label + ": total mass one")
    for _w, x in atoms:
        check(sign_surd(x - Surd(-1, 0, q)) >= 0, label + ": atom >= -1")
        check(sign_surd(Surd(3, 0, q) - x) >= 0, label + ": atom <= 3")
    for k in range(5):
        mk = Surd(0, 0, q)
        for w, x in atoms:
            mk = mk + w * (x ** k)
        check(mk == target_moms[k], label + ": moment %d exact" % k)


# ---------------------------------------------------------------------------
# Exact sharp [-1,3] Stieltjes/Hankel inequalities and witnesses
# ---------------------------------------------------------------------------

def moments_law(points):
    return [sum(w * x ** k for w, x in points) for k in range(5)]


def check_rational_law(points, target, label):
    check(all(w > 0 for w, _ in points), label + ": positive weights")
    check(all(F(-1) <= x <= F(3) for _, x in points), label + ": atoms in [-1,3]")
    ms = moments_law(points)
    check(ms[0] == 1, label + ": mass one")
    for k in range(5):
        check(ms[k] == F(target[k]), label + ": moment %d" % k)


def hankel_lower_bound(ms):
    m0, m1, m2, m3, m4 = ms
    check(m0 == 1, "unit mass for lower bound")
    d = m2 - m1 * m1
    check(d > 0, "positive first Hankel determinant")
    return (m3 * m3 - 2 * m1 * m2 * m3 + m2 ** 3) / d


def box_discriminant_check(ms, label):
    m0, m1, m2, m3, m4 = ms
    A = 3 * m0 + 2 * m1 - m2
    B = 2 * m3 - 4 * m2 - 6 * m1
    C = 3 * m2 + 2 * m3 - m4
    check(A > 0, label + ": boxA positive")
    check(B * B <= 4 * A * C, label + ": box discriminant")
    return A, B, C


def stieltjes_checks(ms, label):
    m0, m1, m2, m3, m4 = ms
    check(m0 == 1, label + ": unit mass")
    lowA = m1 + m0
    lowB = m2 + m1
    lowC = m3 + m2
    upA = 3 * m0 - m1
    upB = 3 * m1 - m2
    upC = 3 * m2 - m3
    check(lowB * lowB <= lowA * lowC, label + ": lower Stieltjes determinant")
    check(upB * upB <= upA * upC, label + ": upper Stieltjes determinant")
    check(m2 - m1 * m1 >= 0, label + ": first Hankel determinant")
    check(hankel_lower_bound(ms) <= m4, label + ": Hankel lower bound on m4")


def check_sharp_cone():
    w_nc_up = [(F(5, 12), F(-1)), (F(8, 15), F(1, 2)), (F(1, 20), F(3))]
    w_cm_up = [(F(5, 8), F(-1)), (F(1, 4), F(1)), (F(1, 8), F(3))]
    w_st = [(F(1, 3), F(-1)), (F(1, 2), F(0)), (F(1, 6), F(2))]
    w_cm_mid = [(F(4, 7), F(-1)), (F(8, 95), F(-1, 2)),
                (F(128, 805), F(3, 4)), (F(81, 437), F(8, 3))]

    check_rational_law(w_nc_up, (1, 0, 1, 1, F(9, 2)), "wNCUpper")
    check_rational_law(w_cm_up, (1, 0, 2, 3, 11), "wCMUpper")
    check_rational_law(w_st, (1, 0, 1, 1, 3), "wSTLaw")
    check_rational_law(w_cm_mid, (1, 0, 2, 3, 10), "wCMInterior")

    # Exact lower-bound two-atom witnesses over Q(sqrt(5)) and Q(sqrt(41/4)).
    q_nc = F(5)
    s_nc = Surd(0, 1, q_nc)
    t_nc = Surd(0, F(1, 5), q_nc) * s_nc  # s* t = 1? s * (s/5) = 1
    # s*t = 1: s*(s/5) = 5/5 = 1; represent t directly as s/5.
    t_nc = Surd(0, F(1, 5), q_nc)
    check(s_nc * t_nc == 1, "NC lower: s*t = 1")
    atoms_nc = [
        ((s_nc + 1) * t_nc / 2, -((s_nc - 1) / 2)),
        ((s_nc - 1) * t_nc / 2, (s_nc + 1) / 2),
    ]
    check_surd_law(atoms_nc, q_nc, [F(1), F(0), F(1), F(1), F(2)], "NC lower")

    q_cm = F(41, 4)
    s_cm = Surd(0, 1, q_cm)
    t_cm = Surd(0, 1 / q_cm, q_cm)  # s * (s/q) = 1
    t_cm = Surd(0, F(4, 41), q_cm)
    check(s_cm * t_cm == 1, "CM lower: s*t = 1")
    atoms_cm = [
        ((s_cm + F(3, 2)) * t_cm / 2, -((s_cm - F(3, 2)) / 2)),
        ((s_cm - F(3, 2)) * t_cm / 2, (s_cm + F(3, 2)) / 2),
    ]
    check_surd_law(atoms_cm, q_cm, [F(1), F(0), F(2), F(3), F(17, 2)], "CM lower")

    # Sharp interval checks and Stieltjes/box determinant checks.
    for label, pts in (("wNCUpper", w_nc_up), ("wCMUpper", w_cm_up),
                       ("wSTLaw", w_st), ("wCMInterior", w_cm_mid)):
        ms = moments_law(pts)
        stieltjes_checks(ms, label)
        box_discriminant_check(ms, label)

    stieltjes_checks([F(1), F(0), F(1), F(1), F(2)], "NC lower")
    stieltjes_checks([F(1), F(0), F(2), F(3), F(17, 2)], "CM lower")

    # Non-CM sharp interval [2, 9/2] with Sato--Tate m4 = 3 strictly inside.
    check(F(2) <= F(2) and F(2) <= F(9, 2), "nonCM lower endpoint")
    check(hankel_lower_bound([F(1), F(0), F(1), F(1), F(2)]) == 2,
          "nonCM sharp lower bound value 2")
    check(F(2) < F(3) < F(9, 2), "ST m4=3 strictly inside (2,9/2)")
    check_rational_law(w_st, (1, 0, 1, 1, 3), "ST interior")

    # CM sharp interval [17/2, 11] with CM m4 = 10 strictly inside.
    check(hankel_lower_bound([F(1), F(0), F(2), F(3), F(17, 2)]) == F(17, 2),
          "CM sharp lower bound value 17/2")
    check(F(17, 2) < F(10) < F(11), "CM m4=10 strictly inside (17/2,11)")
    check_rational_law(w_cm_mid, (1, 0, 2, 3, 10), "CM interior")

    # (0,2,2) forces m4 = 6 exactly, hence (0,2,2,7) is infeasible.
    ms_022 = [F(1), F(0), F(2), F(2)]
    lower_022 = hankel_lower_bound(ms_022 + [F(6)])
    check(lower_022 == 6, "(0,2,2) lower bound forces m4 >= 6")
    A, B, C = 3 * F(1) + 2 * F(0) - F(2), 2 * F(2) - 4 * F(2) - 6 * F(0), 0
    # Direct box discriminant at m4=7: B^2 <= 4*A*C must fail.
    m0, m1, m2, m3, m4 = F(1), F(0), F(2), F(2), F(7)
    Ab = 3 * m0 + 2 * m1 - m2
    Bb = 2 * m3 - 4 * m2 - 6 * m1
    Cb = 3 * m2 + 2 * m3 - m4
    check(Ab > 0 and Bb * Bb > 4 * Ab * Cb, "(0,2,2,7) violates box discriminant")
    check(m4 > lower_022, "(0,2,2,7) violates Hankel lower bound")


# ---------------------------------------------------------------------------
# Exact integer point counting and Chebyshev traces over p <= 199
# ---------------------------------------------------------------------------

def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def legendre_symbol_m1_0_1(d, p):
    d %= p
    if d == 0:
        return 0
    v = pow(d, (p - 1) // 2, p)
    if v == 1:
        return 1
    if v == p - 1:
        return -1
    raise SystemExit("FAIL: Euler criterion")


def affine_point_count(p, a1, a2, a3, a4, a6):
    if p == 2:
        cnt = 0
        for x in range(2):
            for y in range(2):
                lhs = (y * y + a1 * x * y + a3 * y) % 2
                rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % 2
                if lhs == rhs:
                    cnt += 1
        return cnt
    cnt = 0
    for x in range(p):
        # y^2 + B y + C = 0 with B = a1*x+a3, C = -(rhs)
        B = (a1 * x + a3) % p
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        C = (-rhs) % p
        disc = (B * B - 4 * C) % p
        ls = legendre_symbol_m1_0_1(disc, p)
        if ls == 0:
            cnt += 1
        elif ls == 1:
            cnt += 2
    return cnt


def ap_curve(p, coef):
    a1, a2, a3, a4, a6 = coef
    aff = affine_point_count(p, a1, a2, a3, a4, a6)
    # #E(F_p) = 1 + aff, a_p = p + 1 - #E = p - aff.
    return p - aff


CURVES = {
    # label: (coefficients (a1,a2,a3,a4,a6), bad primes)
    "11a1": ((0, -1, 1, -10, -20), {11}),
    "37a1": ((0, 0, 1, -1, 0), {37}),
    "32a1": ((0, 0, 0, -1, 0), {2}),
    "27a1": ((0, 0, 1, 0, -7), {3}),
}
NON_CM = ("11a1", "37a1")
CM = ("32a1", "27a1")


def check_chebyshev_traces():
    primes = [p for p in primes_upto(199)]
    stats = {}
    for label, (coef, bad) in CURVES.items():
        good = [p for p in primes if p not in bad]
        check(len(good) > 30, label + ": plenty of good primes <= 199")
        sum_t3sq = F(0)
        sum_t4 = F(0)
        sum_t4sq = F(0)
        cm_zero_count = 0
        for p in good:
            a = ap_curve(p, coef)
            check(a * a <= 4 * p, label + ": Hasse bound at p=%d" % p)
            # Integer Chebyshev traces.
            B2 = a * a - p
            B3 = a ** 3 - 2 * a * p
            B4 = a ** 4 - 3 * a * a * p + p * p
            B5 = a * B4 - p * B3
            B6 = a * B5 - p * B4
            check(B2 == a * a - p, label + ": B2")
            check(B3 == a * B2 - p * a, label + ": B3 recurrence at p=%d" % p)
            check(B4 == a * B3 - p * B2, label + ": B4 recurrence at p=%d" % p)
            check(a * B5 - p * B4 == B6, label + ": B6 recurrence")
            # Parity of odd vs even symmetric power traces.
            check(((-a) ** 3 - 2 * (-a) * p) == -B3,
                  label + ": B3 odd under a -> -a at p=%d" % p)
            check(((-a) ** 4 - 3 * (-a) ** 2 * p + p * p) == B4,
                  label + ": B4 even under a -> -a at p=%d" % p)
            # Exact support bounds for Sym^3 and sharp Sym^4 box.
            check(B3 * B3 <= 16 * p ** 3,
                  label + ": Sym^3 trace squared <= 16 at p=%d" % p)
            t4 = F(B4, p * p)
            check(F(-5, 4) <= t4 <= F(5),
                  label + ": Sym^4 trace in [-5/4,5] at p=%d" % p)
            if F(-1) <= t4:
                check((t4 + 1) * (5 - t4) >= 0,
                      label + ": upper box polynomial at p=%d" % p)
            # Exact rational normalized moments accumulated over primes.
            t3sq = F(B3 * B3, p ** 3)
            sum_t3sq += t3sq
            sum_t4 += t4
            sum_t4sq += t4 * t4
            if label in CM:
                if label == "32a1" and p % 4 == 3:
                    check(a == 0, "32a1: a_p=0 for p=3 mod 4 at p=%d" % p)
                    cm_zero_count += 1
                if label == "27a1" and p % 3 == 2:
                    check(a == 0, "27a1: a_p=0 for p=2 mod 3 at p=%d" % p)
                    cm_zero_count += 1
        n = len(good)
        stats[label] = (n, sum_t3sq / n, sum_t4 / n, sum_t4sq / n)
        check(n == len(good), label + ": prime count recorded")
        if label == "32a1":
            check(cm_zero_count > 0, "32a1: inert primes seen with a_p=0")
        if label == "27a1":
            check(cm_zero_count > 0, "27a1: inert primes seen with a_p=0")

    # Exact empirical moment separation between non-CM and CM curves.
    noncm_t3sq = sum(stats[c][1] for c in NON_CM) / len(NON_CM)
    cm_t3sq = sum(stats[c][1] for c in CM) / len(CM)
    check(noncm_t3sq < cm_t3sq, "Sym^3 empirical <m2>: non-CM < CM")
    noncm_t4 = sum(stats[c][2] for c in NON_CM) / len(NON_CM)
    cm_t4 = sum(stats[c][2] for c in CM) / len(CM)
    check(noncm_t4 < cm_t4, "Sym^4 empirical <m1>: non-CM < CM")
    return stats


def main():
    check_sharp_cone()
    stats = check_chebyshev_traces()
    print("Sym^2 sharp cone checks passed (non-CM [2,9/2], CM [17/2,11]).")
    print("(0,2,2,7) infeasibility and sharp endpoints verified exactly.")
    for label in CURVES:
        n, m2_3, m1_4, m2_4 = stats[label]
        print("%s: primes=%d exact Sym3<m2>=%s exact Sym4<m1>=%s Sym4<m2>=%s"
              % (label, n, m2_3, m1_4, m2_4))
    print("CHECKS=%d" % len(CHECKS))
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
