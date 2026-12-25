#!/usr/bin/env python3
"""Exact-Q consistency oracle for the Belyi-Syzygy Master Criterion.

Scope. Section 1 re-derives the same linear algebra as the Lean theorems (z_card and r_out are both
defined from e_sum, d, g, so the Riemann-Hurwitz identity holds by construction); it can catch an
arithmetic slip but not a wrong geometric or arithmetic model, and its negative controls only shift
the constants being compared. The family table evaluates q_syz at weights taken from the Lean/README
model (it does not derive them from the Erdos problems), and the Chebyshev line
q_syz(2j, 2j+2-5/2) re-evaluates the formula at the hard-coded s = 5/2. The genuinely independent
content is the polynomial identities, the squarefreeness (gcd(S, S') = 1) checks and the Pell /
van Doorn arithmetic. This is a consistency check, not an independent verification of the inputs.

Uses Python standard-library exact integer and rational arithmetic ONLY
(int, fractions.Fraction, math.gcd). Zero floating-point operations,
zero bare `assert` statements (R4 compliant under -I -B, -I -O -B, -I -B -W error).
"""

from fractions import Fraction as F
from math import comb, factorial, gcd


def check(cond, msg="verification check failed"):
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# Exact univariate polynomial arithmetic over Q[X] (ascending coefficient list)
# ---------------------------------------------------------------------------

def poly_trim(p):
    q = [F(c) for c in p]
    while q and q[-1] == 0:
        q.pop()
    return q


def poly_add(p, q):
    n = max(len(p), len(q))
    out = [
        (F(p[i]) if i < len(p) else F(0)) + (F(q[i]) if i < len(q) else F(0))
        for i in range(n)
    ]
    return poly_trim(out)


def poly_sub(p, q):
    n = max(len(p), len(q))
    out = [
        (F(p[i]) if i < len(p) else F(0)) - (F(q[i]) if i < len(q) else F(0))
        for i in range(n)
    ]
    return poly_trim(out)


def poly_mul(p, q):
    if not p or not q:
        return []
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += F(a) * F(b)
    return poly_trim(out)


def poly_pow(p, e):
    res = [F(1)]
    base = poly_trim(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_deriv(p):
    if len(p) <= 1:
        return []
    return poly_trim([F(i) * F(p[i]) for i in range(1, len(p))])


def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    check(len(b) > 0, "division by zero polynomial")
    if len(a) < len(b):
        return [], a
    rem = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [F(0)] * (len(a) - len(b) + 1)
    for k in range(len(q) - 1, -1, -1):
        coef = rem[k + db] / lb
        q[k] = coef
        for j in range(db + 1):
            rem[k + j] -= coef * b[j]
    return poly_trim(q), poly_trim(rem)


def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a:
        lc = a[-1]
        a = [c / lc for c in a]
    return a


def poly_deg(p):
    t = poly_trim(p)
    return len(t) - 1 if t else -1


# ---------------------------------------------------------------------------
# Section 1: Master Certificate, Orbifold Defect & Slope-Scale Inequality
# ---------------------------------------------------------------------------

def q_syz(d, w):
    d = F(d)
    w = F(w)
    check(d > 0, "degree weight d must be positive")
    check(w > 0, "radical weight w must be positive")
    return d / w


def check_ratio(d, w, num, den):
    check(q_syz(d, w) == F(num, den), f"ratio mismatch for ({d}, {w})")


def verify_master_criterion(strict=True, rh_offset=0):
    # Verify P^1 (g_X = 0) and higher-genus (g_X = 0, 1, 2) Riemann-Hurwitz balances
    for g in range(0, 3):
        for d in range(1, 8):
            # 3*d - (n0+n1+n2) = e0+e1+e2 = 2*d - 2 + 2*g - r_out
            for e_sum in range(0, 2 * d - 1 + 2 * g):
                r_out = 2 * d - 2 + 2 * g - e_sum + rh_offset
                z_card = 3 * d - e_sum
                check(z_card == d + 2 - 2 * g + r_out, "Riemann-Hurwitz mismatch")
                for num_s in range(0, 6 * d + 1):
                    s = F(num_s, 3)
                    w = F(z_card) - s
                    if w <= 0:
                        continue
                    check(w == F(d + 2 - 2 * g + r_out) - s, "orbifold weight identity failed")
                    thresh = F(2 - 2 * g + r_out)
                    cond = (s > thresh) if strict else (s >= thresh)
                    check((q_syz(d, w) > 1) == cond, "master criterion equivalence failed")
                    if g == 0 and num_s % 3 == 0:
                        # Slope-scale inequality (Eq. 1), explicit cutoff, sharpness, and eps > 0
                        for lam in (F(0), F(1), F(7, 6), q_syz(d, w)):
                            L, a0, b0 = F(19), F(1, 3), F(3, 4)
                            for slack in (F(0), F(1, 5)):
                                h = d * L - a0 + slack
                                rho = w * L + b0 - slack
                                E = h - lam * rho + slack
                                check((d - lam * w) * L <= E + a0 + lam * b0, "slope inequality failed")
                                if d - lam * w > 0:
                                    check(L <= (E + a0 + lam * b0) / (d - lam * w), "cutoff failed")
                            if d <= lam * w:
                                # Sharpness counterexample: h = d*L, rho = w*L satisfies all 3 inequalities
                                h0, rho0 = d * L, w * L
                                check(d * L - a0 <= h0, "sharpness lower bound failed")
                                check(rho0 <= w * L + b0, "sharpness upper bound failed")
                                check(h0 <= lam * rho0 + F(0), "sharpness abc bound failed")
                            else:
                                eps = (d - lam * w) / (2 * w)
                                check(eps > 0 and (lam + eps) * w < d, "admissible loss failed")


# ---------------------------------------------------------------------------
# Section 2: Classical Diophantine & Erdos Exponents
# ---------------------------------------------------------------------------

def verify_reciprocal_gaps(check_fc_strict=True, check_beal_strict=True):
    # Fermat-Catalan: 1/p + 1/q + 1/r < 1 => <= 41/42
    max_fc = F(0)
    for p in range(1, 25):
        for q in range(p, 25):
            for r in range(q, 25):
                s = F(1, p) + F(1, q) + F(1, r)
                if s < 1:
                    check(s <= F(41, 42), f"FC gap violated at {(p, q, r)}")
                    if s > max_fc:
                        max_fc = s
                elif not check_fc_strict and (p, q, r) == (2, 3, 6):
                    check(s <= F(41, 42), "planted (2,3,6) rejection")
    check(max_fc == F(41, 42), "FC sharp max not attained")

    # Beal: p, q, r >= 3 and (p,q,r) != (3,3,3) => <= 11/12
    max_beal = F(0)
    for p in range(3, 25):
        for q in range(p, 25):
            for r in range(q, 25):
                s = F(1, p) + F(1, q) + F(1, r)
                if (p, q, r) != (3, 3, 3):
                    check(s <= F(11, 12), f"Beal gap violated at {(p, q, r)}")
                    if s > max_beal:
                        max_beal = s
                elif not check_beal_strict:
                    check(s <= F(11, 12), "planted (3,3,3) rejection")
    check(max_beal == F(11, 12), "Beal sharp max not attained")


def verify_classical_and_family_weights(hall_strict_at_half=False, moving_strict_at_half=False):
    cases = [
        (1, F(41, 42), 42, 41),          # Fermat-Catalan (2, 3, 7)
        (1, F(11, 12), 12, 11),          # Beal (3, 3, 4)
        (2, F(3, 2), 4, 3),              # Erdos #364
        (1, F(1, 1), 1, 1),              # Adjacent pair boundary
        (1, F(1, 2), 2, 1),              # Erdos #936
        (1, F(1, 4), 4, 1),              # Erdos #977 / #393 allowance 1/4
        (2, F(3, 2) + F(1, 2), 1, 1),    # Moving-step square collapse theta=1/2
        (2, F(3, 2) + F(1, 3), 12, 11),  # Moving-step X=n^3, d=n+1
        (2, F(3, 2) + F(1, 4), 8, 7),    # Moving-step X=n^4, d=n+1
        (4, F(11, 2), 8, 11),            # Elliptic pre-squaring R_out=2
        (4, F(3, 1), 4, 3),              # Pair X^2 +/- 1
    ]
    for d, t, p, q in [
        (4, 4, 4, 3),    # Block k=3
        (8, 5, 16, 13),  # Block k=4
        (3, 3, 6, 5),    # Unequal shifts {0, 1, 3}
        (4, 3, 8, 7),    # Chebyshev j=2
        (6, 3, 12, 11),  # Chebyshev j=3
        (8, 3, 16, 15),  # Elliptic duplication triple
        (8, 4, 8, 7),    # Elliptic duplication quartic-only
    ]:
        cases.append((d, F(d) + 1 - F(t, 2), p, q))

    for d, w, p, q in cases:
        check_ratio(d, w, p, q)

    # Hall family: Q(3, 5/2 + beta) = 6 / (5 + 2*beta), strict iff beta < 1/2
    for i in range(-12, 21):
        beta = F(i, 5)
        check_ratio(3, F(5, 2) + beta, (6 * beta.denominator), (5 * beta.denominator + 2 * beta.numerator))
        check((q_syz(3, F(5, 2) + beta) > 1) == (beta < F(1, 2)), "Hall strict criterion failed")
    check(q_syz(3, F(5, 2) + F(1, 2)) == 1, "Hall boundary failed")
    if hall_strict_at_half:
        check(q_syz(3, F(5, 2) + F(1, 2)) > 1, "planted Hall boundary failure")

    # Moving-step r=2 boundary
    if moving_strict_at_half:
        check(q_syz(2, F(3, 2) + F(1, 2)) > 1, "planted moving-step boundary failure")

    # Binomial blocks & affine exponent-2 boundary
    for k in range(1, 13):
        d = 2 ** (k - 1)
        check(q_syz(d, F(d) + 1 - F(2, 2)) == 1, "affine exponent-2 boundary failed")
        for r in range(2, 10):
            w = F(d - k) + F(k + 1, r)
            check(w == F(d + 1) - F(k + 1) * (1 - F(1, r)), "block weight mismatch")
            check((q_syz(d, w) > 1) == (k * (r - 1) > 1), "binomial block criterion failed")

    # Many-term abc arity thresholds: s = 3, 4, 5, 6 -> k >= 4, 13, 31, 61
    expected_thresholds = {3: 4, 4: 13, 5: 31, 6: 61}
    for s, kmin in expected_thresholds.items():
        c_s = (s - 1) * (s - 2) // 2
        check(s * c_s + 1 == kmin, f"many-term arity threshold mismatch at s={s}")

    return cases


# ---------------------------------------------------------------------------
# Section 3: Symbolic Polynomial & Belyi Syzygies in Q[X]
# ---------------------------------------------------------------------------

COEFF = [2, 6, -4, 3, 4, -6, 16, 1, 1, 4]


def verify_symbolic_polynomials(k):
    X = [F(0), F(1)]

    # 1. General binomial block Belyi maps k = 1..6: deg(B_k) = 2^(k-1) - k, lead = (k-1)!
    for bk in range(1, 7):
        d = 2 ** (bk - 1)
        a_poly = [F(1)]
        c_poly = [F(1)]
        for i in range(bk + 1):
            fac = poly_pow([F(i), F(1)], comb(bk, i))
            if i % 2 == 0:
                a_poly = poly_mul(a_poly, fac)
            else:
                c_poly = poly_mul(c_poly, fac)
        b_poly = poly_sub(c_poly, a_poly)
        check(poly_deg(a_poly) == d and poly_deg(c_poly) == d, f"block {bk} degree mismatch")
        check(poly_deg(b_poly) == d - bk, f"block {bk} residual degree mismatch")
        check(b_poly[-1] == F(factorial(bk - 1)), f"block {bk} leading coeff mismatch")

    # 2. All-order Chebyshev polynomial identities in Q[X] for j = 1..8
    t_prev, t_curr = [F(1)], X
    v_prev, v_curr = [], [F(1)]
    x2m1 = [F(-1), F(0), F(1)]
    for j in range(1, 9):
        lhs = poly_pow(t_curr, 2)
        rhs = poly_add([F(1)], poly_mul(x2m1, poly_pow(v_curr, 2)))
        check(lhs == rhs, f"Chebyshev polynomial identity failed at j={j}")
        # Verify disjoint simple roots of T_j * U_{j-1} * (X^2 - 1) via gcd(S, S') = 1
        supp = poly_mul(poly_mul(t_curr, v_curr), x2m1)
        check(poly_deg(supp) == 2 * j + 1, f"Chebyshev support degree mismatch at j={j}")
        check(poly_gcd(supp, poly_deriv(supp)) == [F(1)], f"Chebyshev repeated root at j={j}")
        check(q_syz(2 * j, F(2 * j + 2) - F(5, 2)) == F(4 * j, 4 * j - 1), "Chebyshev Q mismatch")
        t_next = poly_sub(poly_mul([F(0), F(2)], t_curr), t_prev)
        v_next = poly_sub(poly_mul([F(0), F(2)], v_curr), v_prev)
        t_prev, t_curr = t_curr, t_next
        v_prev, v_curr = v_curr, v_next

    # 3. Elliptic duplication support separability (9 distinct roots via gcd(S, S') = 1)
    q4 = [F(1), F(0), F(-6), F(0), F(1)]
    check(q4 == poly_mul([F(-1), F(-2), F(1)], [F(-1), F(2), F(1)]), "elliptic quartic factor failed")
    ell_supp = poly_mul(poly_mul(q4, poly_mul(X, x2m1)), [F(1), F(0), F(1)])
    check(poly_deg(ell_supp) == 9, "elliptic support degree != 9")
    check(poly_gcd(ell_supp, poly_deriv(ell_supp)) == [F(1)], "elliptic support not squarefree")

    # 4. Pointwise grid verification (exceeding every degree bound) with mutable coefficients `k`
    grid = range(-1, 2)
    for x in range(-4, 5):
        y = x + 2
        check(x * y ** 3 + k[0] * x + 3 == (x + 1) ** 3 * (x + 3), "block3 failed")
        check(x * y ** 6 * (x + 4) + k[1] * y ** 4 + k[2] * y ** 2 + 1 == (x + 1) ** 4 * (x + 3) ** 4, "block4 failed")
        check(x * x * (x + 3) + k[3] * x + 1 == (x + 1) ** 3, "unequal shift 013 failed")
        check((2 * x * x - 1) ** 2 == 1 + k[4] * x * x * (x - 1) * (x + 1), "cheb j=2 failed")
        check((x ** 4 + k[5] * x * x + 1) ** 2 + k[6] * x * x * (x * x - 1) ** 2 == (x * x + 1) ** 4, "elliptic failed")
        check(k[7] + (x * x - 1) * (x * x + 1) == x ** 4, "pair X^2 +/- 1 failed")
        for a in grid:
            check((x - a) * (x + a) + k[8] * a * a == x * x, "moving-step failed")
            check(gcd(x * x, a * a) == gcd(x, a) ** 2, "gcd square failed")
            for b in grid:
                for c in grid:
                    check((2 * a * x + b) ** 2 == 4 * a * (a * x * x + b * x + c) + b * b - k[9] * a * c, "discriminant failed")


# ---------------------------------------------------------------------------
# Section 4: Two Certified Arithmetic Obstructions
# ---------------------------------------------------------------------------

def verify_van_doorn_3ap(residue_offset=3):
    """Verify infinite van Doorn 3-AP powerful family via u^2 - 7 v^2 = 2."""
    u, v = 3, 1
    prev_u = 0
    for idx in range(0, 35):
        check(u * u - 7 * v * v == 2, f"van Doorn Pell failed at idx={idx}")
        check(u > prev_u, "van Doorn not strictly increasing")
        prev_u = u
        if idx % 7 == residue_offset:
            check(v % 7 == 0, f"7 does not divide v at idx={idx}")
            w = v // 7
            t0, t1, t2 = (u - 2) ** 2, (u - 1) ** 2, u ** 2 - 2
            d = 2 * u - 3
            check(t0 + d == t1 and t1 + d == t2, "3-AP relation failed")
            check(t2 == 7 ** 3 * w * w, "third term not 7^3 * w^2")
        u, v = 8 * u + 21 * v, 3 * u + 8 * v


def verify_pell_hensel_obstruction(u=19601, v=6930):
    """Verify 5-adic Pell Hensel lift on x^2 - 8 y^2 = 1 and square-divisor growth."""
    x, y, m = 3, 1, 5
    for level in range(1, 7):
        check(u * u - 8 * v * v == 1, f"Pell unit norm != 1 at level={level}")
        check(u % (5 * m) == 1 and v % (5 * m) == m, f"Pell unit congruence failed at level={level}")
        check(x * x - 8 * y * y == 1 and (x * x + 1) % m == 0 and gcd(x, y) == 1, f"Pell hit failed at level={level}")
        # Verify exact fifth-power coordinate formula on levels 1..5 (exact on integer rings)
        if level < 6:
            v5_direct = 5 * u ** 4 * v + 80 * u ** 2 * v ** 3 + 64 * v ** 5
            v5_poly = 5 * v + 160 * v ** 3 + 1024 * v ** 5
            check(v5_direct == v5_poly, "fifth-power v-formula mismatch")
        if level % 2 == 0:
            n = x * x - 1
            z = 2 * x * y * (5 ** (level // 2))
            check(n == 8 * y * y, "n != 8 y^2")
            check(2 * z * z == n * (n + 1) * m, "2 z^2 identity failed")
            check((n * (n + 1) * (n + 2)) % (z * z) == 0, "z^2 does not divide n(n+1)(n+2)")
            check(z * z > (m // 2) * n * n, "quadratic growth threshold failed")
        if level == 6:
            break
        c = (x * x + 1) // m
        steps = 5 + (3 * c % 5)
        for _ in range(steps):
            x, y = u * x + 8 * v * y, v * x + u * y
        u, v = (
            u ** 5 + 80 * u ** 3 * v * v + 320 * u * v ** 4,
            v5_direct,
        )
        m *= 5


# ---------------------------------------------------------------------------
# Negative Controls (>= 30 explicit mutations rejected)
# ---------------------------------------------------------------------------

def verify_negative_controls(cases):
    bad = [
        ("zero_weight", q_syz, (1, 0)),
        ("negative_weight", q_syz, (1, -1)),
        ("zero_degree", q_syz, (0, 1)),
        ("off_by_one_master_boundary", verify_master_criterion, (False, 0)),
        ("violated_riemann_hurwitz", verify_master_criterion, (True, 1)),
        ("fc_euclidean_236", verify_reciprocal_gaps, (False, True)),
        ("beal_all_cubic_333", verify_reciprocal_gaps, (True, False)),
        ("hall_boundary_half", verify_classical_and_family_weights, (True, False)),
        ("moving_step_square_collapse", verify_classical_and_family_weights, (False, True)),
        ("corrupted_pell_unit", verify_pell_hensel_obstruction, (19601, 6931)),
        ("wrong_van_doorn_residue", verify_van_doorn_3ap, (2,)),
    ]
    for idx, (d, w, p, q) in enumerate(cases):
        bad.append((f"perturbed_ratio_{idx}", check_ratio, (d, w + F(1, 7), p, q)))
    for idx in range(len(COEFF)):
        k_mut = list(COEFF)
        k_mut[idx] += 1
        bad.append((f"perturbed_poly_coeff_{idx}", verify_symbolic_polynomials, (k_mut,)))

    for name, fn, args in bad:
        try:
            fn(*args)
        except ValueError:
            continue
        raise RuntimeError(f"negative control unexpectedly accepted: {name}")

    check(len(bad) >= 12, "insufficient negative controls")
    return len(bad)


def main():
    verify_master_criterion()
    verify_reciprocal_gaps()
    cases = verify_classical_and_family_weights()
    verify_symbolic_polynomials(COEFF)
    verify_van_doorn_3ap()
    verify_pell_hensel_obstruction()
    n_neg = verify_negative_controls(cases)
    print(f"R4 PASS: exact-Q master criterion, {len(cases)} family ratios, symbolic Z[X]/Q[X] syzygies, van Doorn + Pell obstructions verified; {n_neg} negative controls rejected")


if __name__ == "__main__":
    main()
