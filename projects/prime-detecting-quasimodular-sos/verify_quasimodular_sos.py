#!/usr/bin/env python3
"""Exact Z/Q certification suite: prime-detecting quasimodular b_k(n),
counterexamples/repair for printed Cor 1.4, and rational SOS partitions
of unity on the unit ball and unit box. Pure stdlib: int, Fraction, gcd.
Zero floats, zero bare asserts, zero RNG."""
import json
import sys
from fractions import Fraction
from math import factorial, gcd
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = OUT_DIR / "QUASIMODULAR_SOS_CERT.json"

CHECKS = 0
FAILURES = []


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(label)


def sigma(r, n):
    """Exact integer sigma_r(n) = sum_{d|n} d^r."""
    total = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            total += d ** r
            if d * d != n:
                total += (n // d) ** r
        d += 1
    return total


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def b6(n):
    num = (n * n - n + 1) * sigma(1, n) - sigma(3, n)
    check(num % 6 == 0, "b6_exact_div n=%d" % n)
    return num // 6


def bk(n, k):
    """Even k >= 8: (-n^2 s_{k-7} + (n^2+1) s_{k-5} - s_{k-3}) / 24."""
    num = (-(n * n) * sigma(k - 7, n) + (n * n + 1) * sigma(k - 5, n)
           - sigma(k - 3, n))
    check(num % 24 == 0, "bk_exact_div k=%d n=%d" % (k, n))
    return num // 24


def bval(n, k):
    return b6(n) if k == 6 else bk(n, k)


def sigma_pow2_mod(r, e, m):
    """sigma_r(2^e) mod m as exact modular geometric sum (no division)."""
    total = 0
    term = 1
    step = pow(2, r, m)
    for _ in range(e + 1):
        total = (total + term) % m
        term = (term * step) % m
    return total


def ord_p(p, a=2):
    x, d = a % p, 1
    while x != 1:
        x = (x * a) % p
        d += 1
    return d


def b_mod(E, q, k, p):
    """b_k(2^E * q) mod p for odd q, via exact multiplicativity of sigma
    mod 24*p (gcd(2^E, q) = 1), dividing by 6 or 24 after a remainder-0 check."""
    m = 24 * p
    M = (pow(2, E, m) * (q % m)) % m
    if k == 6:
        s1 = sigma_pow2_mod(1, E, m) * (sigma(1, q) % m) % m
        s3 = sigma_pow2_mod(3, E, m) * (sigma(3, q) % m) % m
        num = ((M * M - M + 1) * s1 - s3) % m
        div = 6
    else:
        sa = sigma_pow2_mod(k - 7, E, m) * (sigma(k - 7, q) % m) % m
        sb = sigma_pow2_mod(k - 5, E, m) * (sigma(k - 5, q) % m) % m
        sc = sigma_pow2_mod(k - 3, E, m) * (sigma(k - 3, q) % m) % m
        num = (-(M * M) * sa + (M * M + 1) * sb - sc) % m
        div = 24
    check(num % div == 0, "mod_exact_div k=%d p=%d E=%d q=%d" % (k, p, E, q))
    return (num // div) % p


# ---------------- Pillar 1: prime-detecting quasimodular forms ----------------
KS = (6, 8, 10, 12, 14)
for n in range(2, 121):
    for k in KS:
        b = bval(n, k)
        check(b >= 0, "p1_nonneg k=%d n=%d" % (k, n))
        check((b == 0) == is_prime(n), "p1_prime_iff k=%d n=%d b=%d" % (k, n, b))

# Exact pairwise-divisor positivity decomposition (Lean-liftable):
# b6 numerator term f(d) = d*(n^2-n+1-d^2); f(1)+f(n)=0, proper divisors > 0.
# b8 numerator term f(d) = d*(d^2-1)*(n^2-d^2) >= 0, zero only at d in {1, n}.
for n in range(2, 121):
    if is_prime(n):
        continue
    tot6 = 0
    tot8 = 0
    for d in range(1, n + 1):
        if n % d == 0:
            f6 = (n * n - n + 1) * d - d ** 3
            check(f6 == d * (n * n - n + 1 - d * d), "p1_b6_term n=%d d=%d" % (n, d))
            tot6 += f6
            f8 = -(n * n) * d + (n * n + 1) * d ** 3 - d ** 5
            check(f8 == d * (d * d - 1) * (n * n - d * d), "p1_b8_term n=%d d=%d" % (n, d))
            check(f8 >= 0, "p1_b8_nonneg n=%d d=%d" % (n, d))
            tot8 += f8
    check(tot6 == 6 * b6(n) and tot6 > 0, "p1_b6_decomp n=%d" % n)
    check(tot8 == 24 * bk(n, 8) and tot8 > 0, "p1_b8_decomp n=%d" % n)

# ---------------- Pillar 2: counterexamples + repaired law ----------------
b6_144 = b6(144)
check(b6_144 == 792577 and b6_144 % 3 == 1, "p2_ce_p3 b6(144)=%d" % b6_144)

CE = {31: (150, {6: 0, 8: 17, 10: 28, 12: 17}),
      127: (882, {6: 0, 8: 0, 10: 122, 12: 10})}
for p, (E, expect) in CE.items():
    for k, want in expect.items():
        got = b_mod(E, 1, k, p)
        check(got == want, "p2_ce p=%d k=%d got=%d want=%d" % (p, k, got, want))

REPAIR_P = (3, 5, 7, 11, 13, 17, 19, 31, 127)
ODD_R = (1, 3, 5, 7, 9, 11)
for p in REPAIR_P:
    d = ord_p(p)
    for r in ODD_R:
        check(sigma_pow2_mod(r, d * p - 1, p) == 0,
              "p2_sigma_vanish p=%d r=%d" % (p, r))
        if p == 3:
            check(sigma_pow2_mod(r, d * p - 1, 9) == 0,
                  "p2_sigma_vanish_mod9 r=%d" % r)
for p in (3, 5, 7, 11, 13, 31, 127):
    d = ord_p(p)
    for k in (6, 8, 10, 12):
        for n in (0, 1, 2, 3, 5, 7):
            got = b_mod(d * p - 1, 2 * n + 1, k, p)
            check(got == 0, "p2_repair p=%d k=%d n=%d got=%d" % (p, k, n, got))

# ---------------- Pillar 3: rational SOS partitions of unity ----------------
def padd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v != 0}


def pscale(c, a):
    return {k: c * v for k, v in a.items()}


def psum(polys):
    out = {}
    for p in polys:
        out = padd(out, p)
    return out


def pmul(a, b):
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            out[ka + kb] = out.get(ka + kb, Fraction(0)) + va * vb
    return {k: v for k, v in out.items() if v != 0}


# Ball (Thm 3.7): u0 + (1-s) u1 == 1 in Q[s], r = 1..12 (telescoping).
for r in range(1, 13):
    u0 = {i: Fraction(1, r + 1) for i in range(r + 1)}
    u1 = {i: Fraction(r - i, r + 1) for i in range(r)}
    res = padd(u0, padd(u1, pscale(Fraction(-1), pmul({1: Fraction(1)}, u1))))
    check(res == {0: Fraction(1)}, "p3_ball_identity r=%d" % r)


def compositions(i, parts):
    if parts == 1:
        yield (i,)
        return
    for head in range(i + 1):
        for tail in compositions(i - head, parts - 1):
            yield (head,) + tail


def mvmul(a, b):
    """Product of multivariate polynomials stored as {exponent tuple: Fraction}."""
    out = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            key = tuple(x + y for x, y in zip(ka, kb))
            out[key] = out.get(key, Fraction(0)) + va * vb
    return {k: v for k, v in out.items() if v != 0}


def mvadd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v != 0}


# Multinomial expansion (x_1^2+...+x_n^2)^i == sum_{|alpha|=i} i!/alpha! (x^alpha)^2,
# checked by multiplying the sum out term by term. Each coefficient is the
# positive diagonal Gram entry i!/alpha! of the square (x^alpha)^2; the ball
# weight u0 has coefficient 1/(r+1) on s^i, so entry i!/((r+1) alpha!) >= 1/(r+1).
for n in (1, 2, 3):
    ssum = {tuple(2 if t == j else 0 for t in range(n)): Fraction(1)
            for j in range(n)}
    power = {tuple([0] * n): Fraction(1)}
    for i in range(6):
        if i > 0:
            power = mvmul(power, ssum)
        rhs = {}
        for alpha in compositions(i, n):
            mc = factorial(i)
            for a in alpha:
                mc //= factorial(a)
            rhs[tuple(2 * a for a in alpha)] = Fraction(mc)
        check(power == rhs, "p3_ball_expansion n=%d i=%d" % (n, i))
        check(all(v >= 1 for v in rhs.values()),
              "p3_ball_gram_diag n=%d i=%d" % (n, i))


# Box (Thm 3.8): 1D factor u0(t) + (1-t) u1(t) = 1 with t = z^2, where
# u0 = sum_i t^i/(r+1) and u1 = sum_i (r-i) t^i/(r+1) have nonnegative
# coefficients, so each is a sum of squares of monomials in z.
for n in (1, 2, 3):
    for r in (1, 2, 3):
        u0z = {i: Fraction(1, r + 1) for i in range(r + 1)}
        u1z = {i: Fraction(r - i, r + 1) for i in range(r)}
        check(all(v >= 0 for v in u0z.values())
              and all(v >= 0 for v in u1z.values()),
              "p3_box_sos_coeffs r=%d" % r)
        one_d = padd(u0z, pmul({0: Fraction(1), 1: Fraction(-1)}, u1z))
        check(one_d == {0: Fraction(1)}, "p3_box_1d r=%d" % r)
        # Tensor product over n coordinates in the variables t_1..t_n, expanded
        # by subsets S of coordinates that take the g_j u1(t_j) branch:
        #   prod_j (u0(t_j) + g_j u1(t_j)) = sum_S [prod_{j in S} u1(t_j)
        #       prod_{j not in S} u0(t_j)] prod_{j in S} g_j,   g_j = 1 - t_j.
        zero = tuple([0] * n)

        def unit(j, k):
            return tuple(k if t == j else 0 for t in range(n))

        u0v = [{unit(j, k): v for k, v in u0z.items()} for j in range(n)]
        u1v = [{unit(j, k): v for k, v in u1z.items()} for j in range(n)]
        gv = [{zero: Fraction(1), unit(j, 1): Fraction(-1)} for j in range(n)]
        total = {}
        max_g_degree = 0
        for mask in range(1 << n):
            term = {zero: Fraction(1)}
            sigma = {zero: Fraction(1)}
            for j in range(n):
                if mask >> j & 1:
                    term = mvmul(term, mvmul(gv[j], u1v[j]))
                    sigma = mvmul(sigma, u1v[j])
                else:
                    term = mvmul(term, u0v[j])
                    sigma = mvmul(sigma, u0v[j])
            # the multiplier of prod g_j (j in S) is a product of
            # nonnegative-coefficient polynomials in distinct t_j, so it is
            # a sum of squares
            check(all(v >= 0 for v in sigma.values()),
                  "p3_box_multiplier_sos n=%d r=%d S=%d" % (n, r, mask))
            max_g_degree = max(max_g_degree, bin(mask).count("1"))
            total = mvadd(total, term)
        check(total == {zero: Fraction(1)}, "p3_box_tensor n=%d r=%d" % (n, r))
        # Cross terms g_j g_k appear once n >= 2: this certificate is in the
        # preordering generated by g_1..g_n, not the quadratic module.
        check(max_g_degree == n, "p3_box_preordering n=%d r=%d" % (n, r))

# ---------------- cert ----------------
cert = {
    "suite": "QUASIMODULAR_SOS",
    "arithmetic": "exact Z/Q: int, fractions.Fraction, math.gcd (zero floats)",
    "pillars": ["prime-detecting b_k(n) n in [2,120], k in {6,8,10,12,14}",
                "exact pairwise-divisor positivity decomposition b6/b8",
                "Cor 1.4 counterexamples p=3,31,127 and repaired universal law",
                "Thm 3.7 ball SOS identity r=1..12 + multinomial expansion and Gram diagonal n<=3, r<=5",
                "Thm 3.8 box tensor partition of unity n<=3, r<=3, expanded by subsets (preordering terms)"],
    "checks_run": CHECKS,
    "failure_count": len(FAILURES),
    "failures": FAILURES,
    "all_checks_passed": len(FAILURES) == 0,
}
CERT_PATH.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n",
                     encoding="utf-8")
print("checks=%d failures=%d all_checks_passed=%s"
      % (CHECKS, len(FAILURES), cert["all_checks_passed"]))
if FAILURES:
    sys.exit(1)
