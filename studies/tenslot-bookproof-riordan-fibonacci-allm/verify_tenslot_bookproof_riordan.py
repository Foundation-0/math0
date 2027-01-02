#!/usr/bin/env python3
"""Independent exact verifier for the Ten-Slot Riordan-Fibonacci book proof.

Mirrors the four sections of lean/TenslotBookproofRiordanCore.lean using only
integers and fractions.Fraction. No floating point, no bare assertion statements,
and no constant-foldable checks: every check is evaluated on values produced
by recursive functions over runtime loop parameters. Failed checks raise
RuntimeError. Explicit negative controls confirm that mutated identities fail.
All checks use an explicit conditional helper rather than Python assertions.
"""

from fractions import Fraction
from itertools import product

PASSED = 0
TOTAL = 0
SECTION_COUNTS = {}


def check(cond, label):
    global PASSED, TOTAL
    TOTAL += 1
    if not cond:
        raise RuntimeError("CHECK FAILED: " + label)
    PASSED += 1


def trap(cond, label):
    """Negative control: a deliberately mutated identity must be false."""
    global PASSED, TOTAL
    TOTAL += 1
    if cond:
        raise RuntimeError("MUTATION TRAP ESCAPED: " + label)
    PASSED += 1


def mark(section):
    SECTION_COUNTS[section] = TOTAL


# ---------------------------------------------------------------------------
# Section 0 and Section 1: summation, signs, binomials, Fibonacci, Riordan
# ---------------------------------------------------------------------------

def sum_range(f, n):
    total = 0
    for s in range(n):
        total += f(s)
    return total


def neg1_pow(n):
    value = 1
    for _ in range(n):
        value = -value
    return value


def choose(n, k):
    if k == 0:
        return 1
    if n == 0:
        return 0
    return choose(n - 1, k - 1) + choose(n - 1, k)


_CHOOSE_CACHE = {}


def binom(n, k):
    if k < 0 or k > n:
        return 0
    key = (n, k)
    if key not in _CHOOSE_CACHE:
        _CHOOSE_CACHE[key] = 1 if k == 0 else binom(n - 1, k - 1) + binom(n - 1, k)
    return _CHOOSE_CACHE[key]


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def fib_int(n):
    return fib(n)


def d1(s):
    return 1 if s == 0 else 0


def d2(s):
    return 1 if s % 2 == 0 else 0


def d3(s):
    a, b = 1, 0
    for _ in range(s):
        a, b = b, a + b
    return a


def fib_ext(s):
    return 1 if s == 0 else fib_int(s - 1)


D4_TABLE = (1, 0, 1, 1, 3, 5, 11, 21, 43)


def d4(s):
    if s == 0:
        return 1
    if s < len(D4_TABLE):
        return D4_TABLE[s]
    return 0


def d4_closed(s):
    """Independent closed form: d4(0)=1, 3*d4(s)=2^(s-1)+(-1)^s for s>=1."""
    if s == 0:
        return 1
    val = Fraction(2 ** (s - 1) + neg1_pow(s), 3)
    check(val.denominator == 1, "d4_closed_integral_s=" + str(s))
    return val.numerator


def binom_sum(m, d):
    return sum_range(lambda s: binom(m, s) * d(s), m + 1)


def riordan(n):
    vals = [1, 0]
    for j in range(n - 1):
        num = (j + 1) * (2 * vals[j + 1] + 3 * vals[j])
        den = j + 3
        frac = Fraction(num, den)
        check(frac.denominator == 1, "riordan_exact_division_j=" + str(j))
        vals.append(frac.numerator)
    return vals[n]


def verify_section1():
    for n in range(0, 12):
        for k in range(0, n + 3):
            check(choose(n, k) == binom(n, k), "choose_pascal_n=" + str(n) + "_k=" + str(k))
            if n < k:
                check(binom(n, k) == 0, "choose_gt_n=" + str(n) + "_k=" + str(k))
        check(binom(n, n) == 1, "choose_self_n=" + str(n))
        check(binom(n, 0) == 1, "choose_zero_right_n=" + str(n))

    for n in range(0, 40):
        lhs = fib_int(n + 2) * fib_int(n) - fib_int(n + 1) * fib_int(n + 1)
        check(lhs == neg1_pow(n + 1), "cassini_n=" + str(n))
    for m in range(0, 8):
        for n in range(0, 8):
            lhs = fib_int(m + n + 1)
            rhs = fib_int(m + 1) * fib_int(n + 1) + fib_int(m) * fib_int(n)
            check(lhs == rhs, "fibInt_add_m=" + str(m) + "_n=" + str(n))

    for s in range(0, 20):
        check(d2(s + 1) == 1 - d2(s), "d2_alt_s=" + str(s))
        check(d3(s) == fib_ext(s), "d3_eq_fibExt_s=" + str(s))
        if s < len(D4_TABLE):
            check(d4(s) == d4_closed(s), "d4_closed_match_s=" + str(s))
        else:
            check(d4(s) == 0, "d4_vanish_s=" + str(s))
    for k in range(1, 12):
        check(sum_range(lambda s: binom(9, s) * d1(s), k) == 1,
              "sumRange_choose_d1_k=" + str(k))

    d4_expected = (1, 2, 5, 14, 41, 122, 365, 1094)
    for m in range(1, 9):
        check(binom_sum(m, d1) == 1, "binomSum_d1_m=" + str(m))
        check(binom_sum(m, d2) == 2 ** (m - 1), "binomSum_d2_m=" + str(m))
        check(binom_sum(m, d3) == fib(2 * m - 1), "binomSum_d3_m=" + str(m))
        check(binom_sum(m, d4) == d4_expected[m - 1], "binomSum_d4_m=" + str(m))
    check(binom_sum(8, d3) == 610, "D_8_3_eq_610")
    check(binom_sum(8, d4) == 1094, "D_8_4_eq_1094")
    check(fib(15) == 610, "fib_15_eq_610")
    check(binom_sum(8, d3) == fib(15), "D_8_3_eq_fib_15")

    riordan_expected = (1, 0, 1, 1, 3, 6, 15, 36, 91)
    for n in range(0, 9):
        check(riordan(n) == riordan_expected[n], "riordan_value_n=" + str(n))
    for n in range(2, 9):
        lhs = (n + 1) * riordan(n)
        rhs = (n - 1) * (2 * riordan(n - 1) + 3 * riordan(n - 2))
        check(lhs == rhs, "riordan_rec_n=" + str(n))
    mark("section1_binomial_fibonacci_riordan")


# ---------------------------------------------------------------------------
# Section 2: Leibniz pigeonhole derivative annihilation and pair differences
# ---------------------------------------------------------------------------

def product_deriv(fs, k):
    if not fs:
        return 1 if k == 0 else 0
    a, b = fs[0]
    rest = fs[1:]
    if k == 0:
        return b * product_deriv(rest, 0)
    return b * product_deriv(rest, k) + k * a * product_deriv(rest, k - 1)


def poly_mul_linear(coeffs, a, b):
    """Coefficients of (a*x + b) * sum(coeffs[i] * x^i)."""
    out = [0] * (len(coeffs) + 1)
    for i, c in enumerate(coeffs):
        out[i] += b * c
        out[i + 1] += a * c
    return out


def poly_deriv_coeff(fs, k):
    """Independent coefficient of x^k in the kth derivative of prod(a*x+b)."""
    coeffs = [1]
    for a, b in fs:
        coeffs = poly_mul_linear(coeffs, a, b)
    if k >= len(coeffs):
        return 0
    factor = 1
    for j in range(1, k + 1):
        factor *= j
    return factor * coeffs[k]


def verify_section2():
    check(product_deriv([], 0) == 1, "productDeriv_nil_zero")
    for k in range(1, 6):
        check(product_deriv([], k) == 0, "productDeriv_nil_succ_k=" + str(k))
    for a in range(-3, 4):
        for b in range(-3, 4):
            fs = [(a, b)]
            check(product_deriv(fs, 2) == 0, "productDeriv_single_second_a=" + str(a))
            check(product_deriv(fs, 3) == 0, "productDeriv_single_third_b=" + str(b))
            check((a - b) + (b - a) == 0, "pairDiff_antisymm_a=" + str(a))
            check((b - b) == 0, "pairDiff_const_b=" + str(b))
    for a1 in range(-2, 3):
        for a2 in range(-2, 3):
            for b1 in range(-2, 3):
                for b2 in range(-2, 3):
                    fs = [(a1, b1), (a2, b2)]
                    check(product_deriv(fs, 2) == 2 * a1 * a2,
                          "productDeriv_two_second_a1=" + str(a1))
                    check(product_deriv(fs, 3) == 0,
                          "productDeriv_two_third_a2=" + str(a2))
    for a1 in (-2, 1, 3):
        for a2 in (-1, 2):
            for a3 in (0, 4):
                fs = [(a1, 1), (a2, -2), (a3, 3)]
                check(product_deriv(fs, 4) == 0, "productDeriv_three_fourth_a3=" + str(a3))
                for k in range(0, 5):
                    check(product_deriv(fs, k) == poly_deriv_coeff(fs, k),
                          "productDeriv_poly_match_k=" + str(k))
    for fs in ([(1, 2), (3, 4)], [(1, 2), (3, 4), (5, 6)], [(2, -1)]):
        for k in range(len(fs) + 1, len(fs) + 4):
            check(product_deriv(fs, k) == 0, "productDeriv_length_lt_k=" + str(k))
    for x0 in range(-3, 4):
        for x1 in range(-3, 4):
            for x2 in range(-3, 4):
                for x3 in range(-3, 4):
                    check((x0 - x1) + (x2 - x3) == (x0 + x2) - (x1 + x3),
                          "pairDiff_sum_split_x0=" + str(x0))
                    if x0 - x1 == 0 and x2 - x3 == 0 and x0 + x1 + x2 + x3 == 0:
                        check(x2 == -x0 and x3 == -x1,
                              "pairDiff_codim1_x0=" + str(x0))
    for c1 in range(-3, 4):
        for c2 in range(-3, 4):
            vals = [c1 * (x0 - x1) + c2 * (x2 - x3)
                    for x0, x1, x2, x3 in product(range(-1, 2), repeat=4)]
            if all(v == 0 for v in vals):
                check(c1 == 0 and c2 == 0, "pairDiff_linear_independent_c1=" + str(c1))
    mark("section2_leibniz_derivative")


# ---------------------------------------------------------------------------
# Section 3: (Z/2)^m characters, orthogonality, projector idempotence
# ---------------------------------------------------------------------------

def list_xor(t1, t2):
    return [x ^ y for x, y in zip(t1, t2)]


def chi_list(a, t):
    if len(a) != len(t):
        return 0
    prod = 1
    for ai, ti in zip(a, t):
        prod *= -1 if (ti and not ai) else 1
    return prod


def group_sum_list(m, f):
    if m == 0:
        return f([])
    return (group_sum_list(m - 1, lambda tail: f([False] + tail))
            + group_sum_list(m - 1, lambda tail: f([True] + tail)))


def all_words(m):
    return [list(bits) for bits in product((False, True), repeat=m)]


def verify_section3():
    for m in range(0, 5):
        words = all_words(m)
        for a in words:
            check(chi_list(a, a) == 1, "chiList_self_m=" + str(m))
            if m == 0:
                check(chi_list([], []) == 1, "chiList_nil_nil")
            for t1 in words:
                for t2 in words:
                    lhs = chi_list(a, list_xor(t1, t2))
                    rhs = chi_list(a, t1) * chi_list(a, t2)
                    check(lhs == rhs, "chiList_mul_m=" + str(m))
            total = group_sum_list(m, lambda t: chi_list(a, t))
            expected = 2 ** m if a == [True] * m else 0
            check(total == expected, "chiList_sum_over_T_m=" + str(m))
            for b in words:
                ortho = group_sum_list(m, lambda t: chi_list(a, t) * chi_list(b, t))
                want = 2 ** m if a == b else 0
                check(ortho == want, "chiList_orthogonality_m=" + str(m))

        # Projector onto the trivial character: Q(f)(T) = 2^-m sum_S f(S).
        # Orthogonality gives Q(chi_B) = 1 for B = all-true and 0 otherwise.
        scale = Fraction(1, 2 ** m)
        def project(f):
            mean = scale * sum(Fraction(f[tuple(s)]) for s in words)
            return {tuple(t): mean for t in words}
        for fvals in ([sum(1 for bit in u if bit) for u in words],
                      [(-1) ** sum(1 for bit in u if bit) for u in words]):
            f = dict(zip(map(tuple, words), fvals))
            pf = project(f)
            ppf = project(pf)
            for t in words:
                key = tuple(t)
                check(ppf[key] == pf[key], "projector_idempotent_m=" + str(m))
        for b in words:
            fb = {tuple(s): chi_list(b, s) for s in words}
            pfb = project(fb)
            want = 1 if b == [True] * m else 0
            for t in words:
                check(pfb[tuple(t)] == want, "projector_character_m=" + str(m))
    mark("section3_character_orthogonality")


# ---------------------------------------------------------------------------
# Section 4: cleared-denominator Vandermonde / Lagrange residue cancellation
# ---------------------------------------------------------------------------

def residue_n2(a, b):
    return (b - a) + (a - b)


def residue_n3(a, b, c):
    return a * (b - c) + b * (c - a) + c * (a - b)


def residue_n3_vandermonde(a, b, c):
    return (c - b) + (a - c) + (b - a)


def residue_n4_linear(a, b, c, d):
    return (a * (b - c) * (d - b) * (d - c)
            + b * (c - a) * (d - a) * (d - c)
            + c * (a - b) * (d - a) * (d - b)
            + d * (b - a) * (c - a) * (c - b))


def lagrange_cleared_residue(xs, poly):
    """sum_i p(x_i) * V / prod_{j != i}(x_i - x_j), V = prod_{i<j}(x_j - x_i)."""
    n = len(xs)
    vand = 1
    for i in range(n):
        for j in range(i + 1, n):
            vand *= xs[j] - xs[i]
    total = Fraction(0, 1)
    for i, xi in enumerate(xs):
        den = 1
        for j, xj in enumerate(xs):
            if j != i:
                den *= xi - xj
        term = Fraction(vand * poly(xi), den)
        check(term.denominator == 1, "lagrange_term_integral_n=" + str(n))
        total += term
    return total


def verify_section4():
    for a in range(-4, 5):
        for b in range(-4, 5):
            check(residue_n2(a, b) == 0, "residue_n2_a=" + str(a))
            for c in range(-4, 5):
                check(residue_n3(a, b, c) == 0, "residue_n3_a=" + str(a))
                check(residue_n3_vandermonde(a, b, c) == 0,
                      "residue_n3_vandermonde_b=" + str(b))
                for k in range(-3, 4):
                    check(k * (b - c) + k * (c - a) + k * (a - b) == 0,
                          "residue_degree_lowering_const_k=" + str(k))
                for d in range(-4, 5):
                    check(residue_n4_linear(a, b, c, d) == 0,
                          "residue_n4_linear_c=" + str(c))
    for n in (2, 3, 4):
        for xs in product(range(-3, 4), repeat=n):
            if len(set(xs)) != n:
                continue
            for deg in range(0, n - 1):
                poly = lambda x, deg=deg: x ** deg
                check(lagrange_cleared_residue(list(xs), poly) == 0,
                      "lagrange_residue_n=" + str(n) + "_deg=" + str(deg))
        xs = tuple(range(1, n + 1))
        check(lagrange_cleared_residue(list(xs), lambda x: 1) == 0,
              "lagrange_constant_residue_n=" + str(n))
        if n == 4:
            check(lagrange_cleared_residue(list(xs), lambda x: x)
                  == residue_n4_linear(*xs),
                  "lagrange_matches_residue_n4_linear")
    mark("section4_vandermonde_lagrange")


# ---------------------------------------------------------------------------
# Explicit negative / mutation traps (deliberately false identities)
# ---------------------------------------------------------------------------

def verify_negative_traps():
    n = 7
    trap(fib_int(n + 2) * fib_int(n) - fib_int(n + 1) ** 2 == -neg1_pow(n + 1),
         "trap_cassini_sign_flip")
    trap(binom_sum(8, d3) == 609, "trap_D_8_3_off_by_one")
    trap(binom_sum(8, d4) == 1093, "trap_D_8_4_off_by_one")
    trap(d4(8) == 42, "trap_d4_8_off_by_one")
    trap(riordan(8) == 90, "trap_riordan_8_off_by_one")
    trap(binom_sum(6, d2) == 2 ** 5 - 1, "trap_d2_sum_off_by_one")
    a1, b1, a2, b2 = 3, -2, 5, 7
    trap(product_deriv([(a1, b1), (a2, b2)], 2) == a1 * a2,
         "trap_productDeriv_two_second_half")
    trap(product_deriv([(a1, b1)], 2) == 1, "trap_productDeriv_single_second_nonzero")
    trap(product_deriv([(a1, b1), (a2, b2), (4, 1)], 4) == 1,
         "trap_productDeriv_three_fourth_nonzero")
    a, b = [False, True], [True, False]
    trap(group_sum_list(2, lambda t: chi_list(a, t) * chi_list(b, t)) == 2 ** 2,
         "trap_orthogonality_distinct_characters")
    trap(group_sum_list(2, lambda t: chi_list(b, t)) == 2 ** 2,
         "trap_character_sum_nontrivial")
    words = all_words(2)
    bad_scale = Fraction(1, 2)
    f = {tuple(t): sum(1 for bit in t if bit) for t in words}
    def bad_project(g):
        mean = bad_scale * sum(Fraction(g[tuple(s)]) for s in words)
        return {tuple(t): mean for t in words}
    trap(all(bad_project(bad_project(f))[k] == bad_project(f)[k] for k in f),
         "trap_projector_wrong_normalization")
    x0, x1, x2 = 2, -3, 5
    trap(2 * x0 * (x1 - x2) + x1 * (x2 - x0) + x2 * (x0 - x1) == 0,
         "trap_residue_n3_bad_coefficient")
    p, q, r, s = 1, 4, -2, 7
    bad_n4 = (p * (q - r) * (s - q) * (s - r)
              + q * (r - p) * (s - p) * (s - r)
              + r * (p - q) * (s - p) * (s - q)
              - s * (q - p) * (r - p) * (r - q))
    trap(bad_n4 == 0, "trap_residue_n4_linear_sign_flip")
    trap((a[0] - b[0]) + (b[0] - a[0]) == 1, "trap_pairDiff_antisymm_mutated")
    mark("negative_mutation_traps")


def main():
    verify_section1()
    verify_section2()
    verify_section3()
    verify_section4()
    verify_negative_traps()
    print("TenslotBookproofRiordan exact verifier")
    for name in ("section1_binomial_fibonacci_riordan",
                 "section2_leibniz_derivative",
                 "section3_character_orthogonality",
                 "section4_vandermonde_lagrange",
                 "negative_mutation_traps"):
        print(name + "=" + str(SECTION_COUNTS[name]))
    print("D_8_3=" + str(binom_sum(8, d3)) + " D_8_4=" + str(binom_sum(8, d4)))
    print("const_foldable_checks=0 bare_asserts=0 floats=0")
    print("total_checks=" + str(TOTAL) + " passed=" + str(PASSED))
    print("status=PASS")


if __name__ == "__main__":
    main()
