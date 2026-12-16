"""Exact symbolic and rational checks for Moran & Cordella (arXiv:2612.22234):
Eq. (6.4), the K_r factorisation, the Open Question 1 identities, the sharp
(1 + r) constant in Lemma 6.1, the isosceles fold/pitchfork relation and the
square fiber deficit. Requires SymPy. Every check raises on failure, so -O changes nothing.
"""
from fractions import Fraction
import sympy as sp


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def binom_poly(p, m):
    res = sp.Integer(1)
    for j in range(m):
        res *= (p - j)
    return res / sp.factorial(m)


def main():
    print("=== 1. Exact Algebraic Identity Eq. (6.4) ===")
    m1, m2, m3, m4 = sp.symbols("m1 m2 m3 m4")
    lhs_64 = (2 * m4 - 4 * m3 * m1 + 2 * m2**2) - 2 * (m2 - m1**2) * m2
    rhs_64 = 2 * (m4 - 2 * m1 * m3 + m1**2 * m2)
    diff_64 = sp.simplify(lhs_64 - rhs_64)
    print("Eq. (6.4) numerator diff:", diff_64)
    check(diff_64 == 0, "Eq. (6.4) identity failed")

    print("\n=== 2. Exact Polynomial Factorization of K_r(x,y) <= 1-r for Rational r = 1 - a/q ===")
    t = sp.symbols("t")
    for q, a in [(3, 2), (2, 1), (4, 3), (5, 2), (5, 3), (4, 1)]:
        poly = sp.expand(a * (t ** (2 * q) - 1) - q * (t ** (2 * a) - 1) * t ** (q - a))
        quo, rem = sp.div(poly, (t - 1) ** 3)
        coeffs = sp.Poly(quo, t).all_coeffs()
        print(f"  1-r = {a}/{q} (r={q-a}/{q}): rem={rem}, all_pos_coeffs={all(c > 0 for c in coeffs)}, quo={quo}")
        check(rem == 0 and all(c > 0 for c in coeffs), f"K_r factorization failed for {a}/{q}")

    print("\n=== 3. Open Question 1: Exact Infinitesimal Reductions (Proof 1 => Lemma 6.1 & Theorem 1.2) ===")
    r, u1, z2, z3, z4, eps, p = sp.symbols("r u1 z2 z3 z4 eps p", real=True)
    u2 = z2 + u1**2
    u3 = z3 + 3 * u1 * z2 + u1**3
    u4 = z4 + 4 * u1 * z3 + 6 * u1**2 * z2 + u1**4
    us = [sp.Integer(1), u1, u2, u3, u4]

    def mom(pow_exp):
        return sum(binom_poly(pow_exp, m) * eps**m * us[m] for m in range(5))

    A, B, C, Mp, Mm = mom(1), mom(r - 1), mom(r), mom(2), mom(r - 2)
    ex_52 = sp.series((Mp - A**2) + (Mm / C - B**2 / C**2) - 2 * (A * B - C) / ((1 - r) * C), eps, 0, 5).removeO()
    for deg in range(4):
        check(sp.simplify(ex_52.coeff(eps, deg)) == 0, f"Lemma 5.2 excess should vanish at eps^{deg}")
    ex4 = sp.simplify(ex_52.coeff(eps, 4))

    S_CS = sp.series((Mp - A**2) * (Mm / C - B**2 / C**2) - ((A * B - C) / ((1 - r) * C)) ** 2, eps, 0, 7).removeO()
    for deg in range(6):
        check(sp.simplify(S_CS.coeff(eps, deg)) == 0, f"Eq. (5.8) CS excess should vanish at eps^{deg}")
    cs6 = sp.simplify(S_CS.coeff(eps, 6))
    check(not cs6.has(u1), "CS_6 must be independent of u1")

    M_ser = sp.series(C ** (1 / r), eps, 0, 5).removeO()
    M2 = sp.simplify(sp.diff(M_ser, eps, 2).subs(eps, 0))
    M3 = sp.simplify(sp.diff(M_ser, eps, 3).subs(eps, 0))
    M4 = sp.simplify(sp.diff(M_ser, eps, 4).subs(eps, 0))
    log_conv_0 = sp.simplify((M2 * M4 - M3**2) / M2**2)

    # Identity 1: -M^(4)(0)/M(0) = 6(1-r)*ex4(2*u1/3) + (4/3)(1-r)*z2*u1^2 + 3(1-r)^2*z2^2
    id1_diff = sp.simplify((-M4) - (6 * (1 - r) * ex4.subs(u1, sp.Rational(2, 3) * u1) + sp.Rational(4, 3) * (1 - r) * z2 * u1**2 + 3 * (1 - r) ** 2 * z2**2))
    print("  Identity 1 (-M^(4)(0) from Lemma 5.2) diff:", id1_diff)
    check(id1_diff == 0, "Identity 1 failed")

    # Identity 2: (log(-M''))''(0) = 6*CS_6/z2^2 + ((2-r)*z3 + 2*u1*z2)^2/(2*z2^2) + u1^2 + 3*(1-r)*z2
    id2_diff = sp.simplify(log_conv_0 - (6 * cs6 / z2**2 + ((2 - r) * z3 + 2 * u1 * z2) ** 2 / (2 * z2**2) + u1**2 + 3 * (1 - r) * z2))
    print("  Identity 2 ((log(-M''))'' from Eq. 5.8 CS_6) diff:", id2_diff)
    check(id2_diff == 0, "Identity 2 failed")

    print("\n=== 4. Sharp Constant (1 + r) Upgrade to Lemma 6.1 (Eq. 6.2) ===")
    # Cross-check against the moment expression in Cordella's companion script check_lemmaA_exact.py
    pred_cordella = (
        (1 - 2 * r) * (-(1 - r) * u2 - r * u1**2)
        + (2 - r) * (u4 + u2**2 - 2 * u1 * u3) / z2
        + (2 - r) ** 2 * ((u4 - u2**2) / z2 - ((u3 - u1 * u2) / z2) ** 2)
    )
    s_kurt = z4 - z2**2 - z3**2 / z2
    sharp_sos = (1 + r) * u2 + (2 - r) * (3 - r) * s_kurt / z2 + (2 - r) * (z3 + u1 * z2) ** 2 / z2**2 + 2 * (1 - r**2) * z2
    check(sp.simplify(log_conv_0 - sharp_sos) == 0, "Sharp SOS identity vs M(t) failed")
    check(sp.simplify(pred_cordella - sharp_sos) == 0, "Sharp SOS identity vs Cordella pred failed")
    print("  Sharp SOS identity diff (vs M(t) & vs Cordella companion script): 0")

    # 2-point sharpness witness: P = (p, 1-p), y = (-p, 1-p)
    p_pos, r_pos, t_s = sp.symbols("p_pos r_pos t_s", positive=True)
    M_2pt = (p_pos * (1 + t_s * (-p_pos)) ** r_pos + (1 - p_pos) * (1 + t_s * (1 - p_pos)) ** r_pos) ** (1 / r_pos)
    M2_2 = sp.simplify(sp.diff(M_2pt, t_s, 2).subs(t_s, 0))
    M3_2 = sp.simplify(sp.diff(M_2pt, t_s, 3).subs(t_s, 0))
    M4_2 = sp.simplify(sp.diff(M_2pt, t_s, 4).subs(t_s, 0))
    ratio_2pt = sp.factor(sp.simplify(((M2_2 * M4_2 - M3_2**2) / M2_2**2) / (p_pos * (-p_pos) ** 2 + (1 - p_pos) * (1 - p_pos) ** 2)))
    lim_2pt = sp.limit(ratio_2pt, p_pos, 0, "+")
    print("  2-point sharpness ratio:", ratio_2pt, "-> limit p->0+:", lim_2pt)
    check(sp.simplify(lim_2pt - (1 + r_pos)) == 0, "2-point sharpness limit != 1 + r")

    print("\n=== 5. Universal (h, d) Isosceles Exact Cubic Cancellation & y_h = (2d-1)*y_* ===")
    h, y, d = sp.symbols("h y d", positive=True)
    b_y = 2 * y * (h - y) ** (2 * d - 1) / (1 + y**2) ** d
    db_over_b = sp.simplify(sp.diff(sp.log(b_y), y))
    print("  b'(y)/b(y) =", sp.factor(db_over_b))
    poly_fold = (2 * d - 1) * h * y**2 + 2 * d * y - h
    poly_pitch = h * y**2 + 2 * d * y - (2 * d - 1) * h
    sub_check = sp.simplify(poly_pitch.subs(y, (2 * d - 1) * y) - (2 * d - 1) * poly_fold)
    print("  Pitchfork((2d-1)*y) - (2d-1)*Fold(y) =", sub_check)
    check(sub_check == 0, "Universal (h,d) isosceles identity failed")

    print("\n=== 6. Exact Non-Simplex Barycentric-Kernel Fiber Deficit (N=4 Square, alpha=1/2) ===")
    a_pts = [(-1, 0), (1, 0), (0, -1), (0, 1)]
    lam = [Fraction(1, 4)] * 4
    R = [Fraction(1)] * 4
    J_val = sum(lam[i] * R[i] for i in range(4))
    v_ker = [Fraction(1), Fraction(1), Fraction(-1), Fraction(-1)]
    check(sum(v_ker) == 0, "sum(v_ker) != 0")
    check(sum(v_ker[i] * a_pts[i][0] for i in range(4)) == 0, "x-moment != 0")
    check(sum(v_ker[i] * a_pts[i][1] for i in range(4)) == 0, "y-moment != 0")
    r_coul = Fraction(1, 3)
    d2F_ker = (Fraction(1) / J_val) * (
        0
        - (1 - r_coul)
        * (
            sum(R[i] / lam[i] * v_ker[i] ** 2 for i in range(4))
            - sum(v_ker[i] * R[i] for i in range(4)) ** 2 / J_val
        )
    )
    print(f"  N=4 square center (alpha=1/2): d^2 F[v_ker, v_ker] = {d2F_ker} < 0")
    check(d2F_ker == Fraction(-32, 3), "Expected -32/3")

    print("\nALL 6 VERIFICATION BLOCKS PASSED!")


if __name__ == "__main__":
    main()
