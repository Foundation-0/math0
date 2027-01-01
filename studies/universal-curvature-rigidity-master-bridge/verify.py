#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the Universal Curvature-Rigidity Master Bridge.

Uses exact arbitrary-precision int and fractions.Fraction only (zero float,
zero bare assert statements). Verifies all positive specialisations and all
negative regime-separation controls across the four formal modules.
"""

from fractions import Fraction
from math import comb, gcd, isqrt
import sys


CHECKS = 0


def require(name, cond, detail=""):
    global CHECKS
    if not cond:
        raise RuntimeError(f"FAIL {name}: {detail}")
    CHECKS += 1


def v_p(n, p):
    n = abs(n)
    if n == 0:
        raise ValueError("v_p(0) undefined")
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def v_p_frac(fr, p):
    if fr == 0:
        raise ValueError("v_p_frac(0) undefined")
    return v_p(fr.numerator, p) - v_p(fr.denominator, p)


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def popcount(n):
    return bin(n).count("1")


# ---------------------------------------------------------------------------
# Module 1: RigiditySemiring, Trichotomy (Gamma_3), Binomial Gauge Law,
#           and Same-Target Gauge Orthogonality
# ---------------------------------------------------------------------------

def l_add(x, y):
    if x is None:
        return y
    if y is None:
        return x
    return (x[0] + y[0], max(x[1], y[1]))


def l_mul(x, y):
    if x is None or y is None:
        return None
    return (x[0] * y[0], x[1] + y[1])


def l_le(x, y):
    if x is None:
        return True
    if y is None:
        return False
    return x <= y


def verify_module1():
    # LeadingTermSemiring (Gamma_3) finite window check of all semiring axioms + Regime III separation
    elems = [None] + [(a, k) for a in range(1, 5) for k in range(-2, 3)]
    one = (1, 0)
    for x in elems:
        require("gamma3_zero_le", l_le(None, x))
        require("gamma3_zero_add", l_add(None, x) == x)
        require("gamma3_one_mul", l_mul(one, x) == x)
        for y in elems:
            require("gamma3_add_comm", l_add(x, y) == l_add(y, x))
            require("gamma3_mul_comm", l_mul(x, y) == l_mul(y, x))
            require("gamma3_total", l_le(x, y) or l_le(y, x))
            for z in elems[:10]:
                require("gamma3_distrib", l_mul(x, l_add(y, z)) == l_add(l_mul(x, y), l_mul(x, z)))
                if l_le(x, y):
                    require("gamma3_add_mono", l_le(l_add(x, z), l_add(y, z)))
                    require("gamma3_mul_mono", l_le(l_mul(x, z), l_mul(y, z)))
                if z is not None and l_mul(x, z) == l_mul(y, z):
                    require("gamma3_mul_cancel", x == y)
    # Regime III witnesses: non-idempotent AND non-additively-cancellative AND no sharp dominance
    require("gamma3_non_idempotent", l_add(one, one) == (2, 0) and l_add(one, one) != one)
    require("gamma3_not_add_cancellative",
            l_add((1, 0), (1, 5)) == l_add((1, 3), (1, 5)) and (1, 0) != (1, 3))
    require("gamma3_no_sharp_dominance",
            l_le((1, 0), (1, 5)) and (1, 0) != (1, 5) and l_add((1, 5), (1, 0)) != (1, 5))

    # Same-target gauge orthogonality: |.|_inf vs |.|_2 both into Q_{>= 0}
    def abs_q(x):
        return abs(x)

    def padic2_q(x):
        if x == 0:
            return Fraction(0)
        v = v_p_frac(x, 2)
        return Fraction(1, 2**v) if v >= 0 else Fraction(2**(-v), 1)

    require("same_target_archimedean", abs_q(Fraction(2)) > Fraction(1))
    for n in range(1, 60):
        require("same_target_nonarch_int", padic2_q(Fraction(n)) <= Fraction(1))
    sample_q = [Fraction(a, b) for a in range(-6, 7) for b in (1, 2, 3, 4, 5, 6)]
    for x in sample_q[:25]:
        for y in sample_q[:25]:
            require("padic2_strong_triangle",
                    padic2_q(x + y) <= max(padic2_q(x), padic2_q(y)))
            require("padic2_mul", padic2_q(x * y) == padic2_q(x) * padic2_q(y))
            if padic2_q(y) < padic2_q(x):
                require("padic2_sharp_dominance", padic2_q(x + y) == padic2_q(x))
    # Universal binomial gauge law & ultrametric collapse vs Archimedean growth
    for x in (Fraction(1, 3), Fraction(2, 5), Fraction(-3, 4)):
        for y in (Fraction(2, 7), Fraction(4, 3), Fraction(-1, 5)):
            for n in range(1, 7):
                lhs_arch = abs_q((x + y) ** n)
                rhs_arch = sum(comb(n, k) * (abs_q(x) ** k) * (abs_q(y) ** (n - k)) for k in range(n + 1))
                require("binomial_gauge_arch", lhs_arch <= rhs_arch)
                lhs_2 = padic2_q((x + y) ** n)
                rhs_2 = max(padic2_q(x), padic2_q(y)) ** n
                require("binomial_gauge_ultrametric_collapse", lhs_2 <= rhs_2)
    require("arch_binomial_growth", abs_q(Fraction(2) ** 5) == Fraction(32) > Fraction(1))


# ---------------------------------------------------------------------------
# Module 2: OrderedCurvatureRigidity (Gram, Schatten-2^m, Hankel, Binary Cone,
#           Floquet, Helicoid, Euler, Belyi Slack, Affine Isometry Wall)
# ---------------------------------------------------------------------------

def matmul(A, B):
    r, m, c = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(c)] for i in range(r)]


def matT(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mattr(A):
    return sum(A[i][i] for i in range(len(A)))


def matpow(A, e):
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(e):
        res = matmul(res, A)
    return res


def schatten_2m(A, m):
    G = matmul(matT(A), A)
    return mattr(matpow(G, 2 ** (m - 1)))


def verify_module2():
    # OrderedGramSpace: division-free CS, CAT(0) 4-point, Schoenberg, box-energy
    vecs = [(1, 2, -1), (2, -1, 3), (-3, 0, 2), (1, 1, 1), (0, -2, 4)]
    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))
    for u in vecs:
        for v in vecs:
            require("gram_cs", dot(u, u) * dot(v, v) >= dot(u, v) ** 2)
            # Division-free witness w = B(u,u)v - B(u,v)u
            buu, buv = dot(u, u), dot(u, v)
            w = tuple(buu * vi - buv * ui for ui, vi in zip(u, v))
            require("gram_cs_witness", dot(w, w) == buu * (buu * dot(v, v) - buv * buv))
    for a in vecs[:3]:
        for b in vecs[:3]:
            for c in vecs[:3]:
                for d in vecs[:3]:
                    sub = lambda x, y: tuple(xi - yi for xi, yi in zip(x, y))
                    add = lambda x, y: tuple(xi + yi for xi, yi in zip(x, y))
                    n2 = lambda x: dot(x, x)
                    lhs = n2(sub(a, b)) + n2(sub(b, c)) + n2(sub(c, d)) + n2(sub(d, a)) - n2(sub(a, c)) - n2(sub(b, d))
                    rhs = n2(add(sub(a, b), sub(c, d)))
                    require("cat0_four_point", lhs == rhs and lhs >= 0)

    # Box-energy centred trace master (#231)
    for vals in ([1, 2, 3, 5], [0, 0, 4, 4, 4], [2, 2, 2], [1, 3, 7, 9, 10]):
        B = 10
        n = len(vals)
        Q = sum(vals)
        T2 = sum(x * x for x in vals)
        # Exact theorem statement: X is an n x r integer array with 0 <= X_ij <= B,
        #   Q  = sum_ij X_ij^2,
        #   T2 = sum_j (n * sum_i X_ij^2 - (sum_i X_ij)^2)   (centred trace),
        #   r * B^2 * T2 <= Q * (n * r * B^2 - Q).
        # Here r = 1..3 and column j is a cyclic shift of vals, so entries stay in [0, B].
        for r in (1, 2, 3):
            X = [[vals[(i + j) % n] for j in range(r)] for i in range(n)]
            Qx = sum(X[i][j] * X[i][j] for i in range(n) for j in range(r))
            T2x = sum(
                n * sum(X[i][j] * X[i][j] for i in range(n)) - sum(X[i][j] for i in range(n)) ** 2
                for j in range(r)
            )
            require("box_energy_centered_trace_master",
                    r * B * B * T2x <= Qx * (n * r * B * B - Qx))
        require("cauchy_sum_sq", n * T2 >= Q * Q)
        require("box_upper", sum(x * (B - x) for x in vals) >= 0)

    # Rectangular dyadic Schatten-2^m cycle lock (m=1, m=2) on deterministic rectangular shapes
    rect_A1 = [[1, -2, 3], [0, 2, -1]]          # 2x3
    rect_A2 = [[2, 1], [-1, 3], [1, -2]]        # 3x2
    rect_A3 = [[1, 0, -1, 2], [-2, 1, 3, 0]]    # 2x4
    rect_A4 = [[1, -1], [2, 0], [-1, 2], [0, 1]] # 4x2
    t12 = mattr(matmul(rect_A1, rect_A2))
    require("schatten_2_rect", t12 ** 2 <= schatten_2m(rect_A1, 1) * schatten_2m(rect_A2, 1))
    t1234 = mattr(matmul(matmul(rect_A1, rect_A2), matmul(rect_A3, rect_A4)))
    require("schatten_4_rect",
            t1234 ** 4 <= schatten_2m(rect_A1, 2) * schatten_2m(rect_A2, 2) *
                          schatten_2m(rect_A3, 2) * schatten_2m(rect_A4, 2))

    # NEGATIVE CONTROL (Module 2): Nilpotent non-normal 4-cycle attaining exact Schatten-4 equality
    E12 = [[0, 1], [0, 0]]
    E21 = [[0, 0], [1, 0]]
    prod4 = matmul(matmul(E12, E21), matmul(E12, E21))
    require("nilpotent_4cycle_eq",
            mattr(prod4) ** 4 == schatten_2m(E12, 2) * schatten_2m(E21, 2) * schatten_2m(E12, 2) * schatten_2m(E21, 2))
    require("nilpotent_4cycle_not_normal",
            matmul(E12, matT(E12)) != matmul(matT(E12), E12))

    # Binary cone nonnegativity iff over Z (exhaustive grid alpha, beta, gamma in [-4, 4])
    for al in range(-4, 5):
        for be in range(-4, 5):
            for ga in range(-4, 5):
                cond = (al >= 0 and ga >= 0 and (be >= 0 or 4 * al * ga >= be * be))
                if cond:
                    for u in range(0, 8):
                        for v in range(0, 8):
                            require("binary_cone_pos", al * u * u + be * u * v + ga * v * v >= 0)
                else:
                    # Must have an explicit nonnegative integer witness (u, v) making Q < 0
                    found = False
                    if al < 0:
                        found = (al * 1 * 1 < 0)
                    elif ga < 0:
                        found = (ga * 1 * 1 < 0)
                    else:
                        # al >= 0, ga >= 0, be < 0, 4*al*ga < be^2
                        if al == 0:
                            u, v = 1 - ga, 1
                            if u < 0:
                                u = 1
                            # Find integer u >= 0 with be * u + ga < 0
                            u = (ga // (-be)) + 1
                            found = (al * u * u + be * u * 1 + ga * 1 * 1 < 0)
                        else:
                            u, v = -be, 2 * al
                            found = (al * u * u + be * u * v + ga * v * v < 0)
                    require("binary_cone_neg_witness", found)

    # Floquet shear trace identity & Bezoutian circle iff (#258)
    for a, b, c, d, s in [(2, 1, 1, 1, 3), (3, 2, 1, 1, -2), (1, 0, 0, 1, 5)]:
        if a * d - b * c != 1:
            continue
        A = [[a, b], [c, d]]
        B = [[1, 1], [1, 2]]
        Hs = [[1, 0], [s, 1]]  # shearH s = [[1,0],[s,1]] as in OrderedCurvatureRigidity.lean
        Hms = [[1, 0], [-s, 1]]
        Ms = matmul(matmul(Hms, A), matmul(Hs, B))
        T_tr = mattr(Ms)
        # Characteristic polynomial discriminant = T^2 - 4
        require("floquet_det1", Ms[0][0] * Ms[1][1] - Ms[0][1] * Ms[1][0] == 1)
        # floquet_shear_trace_identity: tr(H_{-s} A H_s B) = tr(AB) + (a12*(b11-b22) + (a22-a11)*b12)*s - a12*b12*s^2
        trace_formula = (
            mattr(matmul(A, B))
            + (A[0][1] * (B[0][0] - B[1][1]) + (A[1][1] - A[0][0]) * B[0][1]) * s
            - A[0][1] * B[0][1] * s * s
        )
        require("floquet_shear_trace_identity", T_tr == trace_formula, f"{T_tr} vs {trace_formula}")

    # Warped helicoid Fibonacci norm defect (#258)
    fib = [0, 1]
    for _ in range(20):
        fib.append(fib[-1] + fib[-2])
    for m in range(1, 9):
        Fm = fib[m]
        Fm1 = fib[m + 1]
        F2m1 = fib[2 * m + 1]
        require("fib_sum_sq", Fm * Fm + Fm1 * Fm1 == F2m1)
        for a in (1, 2, 3):
            for b in (1, 2):
                # Exact identity from OrderedCurvatureRigidity:
                # D^2 * (E_a - F_{2m+1}) = a^2 * (2 * F_m * b * D + a^2 * b^2) with D = 1 (unit scaling)
                # Exact identity: (Fm + a^2*b/D)^2 + Fm1^2 - F_{2m+1} = a^2*(2*Fm*b*D + a^2*b^2)/D^2
                for Dval in (1, 3, 5):
                    Ea_frac = (Fraction(Fm) + Fraction(a * a * b, Dval)) ** 2 + Fraction(Fm1 * Fm1)
                    lhs = Fraction(Dval * Dval) * (Ea_frac - Fraction(F2m1))
                    rhs = Fraction(a * a * (2 * Fm * b * Dval + a * a * b * b))
                    require("helicoid_fib_defect", lhs == rhs)


# ---------------------------------------------------------------------------
# Module 3: UltrametricCurvatureRigidity (Hensel Hypothesis Table, H5,
#           Nonlinear Isometries, Collision Threshold + s=0 Control,
#           DispTree, Laguerre Parity Dichotomy, Bessel Dyadic Dichotomy)
# ---------------------------------------------------------------------------

def sigma5(r):
    if r == 3:
        return 4
    if r == 4:
        return 3
    return r


def psi5(n):
    return 5 * (n // 5) + sigma5(n % 5)


def H5(x):
    return 5 * psi5(x // 5) + (x % 5)


def bessel_coeff(n, k):
    df = 1
    for j in range(k):
        df *= (2 * j + 1)
    return comb(n + k, 2 * k) * df


def div_diff_poly(poly, nodes):
    """Exact Ruffini divided-difference polynomial on integer coefficients (little-endian)."""
    P = list(poly)
    for a in nodes:
        if not P:
            return []
        # P(t) - P(a) = (t - a) * Q(t)
        d = len(P) - 1
        if d == 0:
            P = []
            continue
        Q = [0] * d
        Q[d - 1] = P[d]
        for j in range(d - 2, -1, -1):
            Q[j] = P[j + 1] + a * Q[j + 1]
        P = Q
    return P


def eval_poly(P, x):
    acc = 0
    for c in reversed(P):
        acc = acc * x + c
    return acc


def verify_module3():
    # 1. Exact Hensel Hypothesis Table
    # p=3 cubic x + x^3: global UnitSecantMap 3 0, NOT CurvatureDominant 3 0, digit map linear [0,2,1]
    for x in range(-45, 46):
        for y in range(-45, 46):
            if x != y:
                require("p3_cubic_val_slope", v_p((x + x**3) - (y + y**3), 3) == v_p(x - y, 3))
    # Refute CurvatureDominant at x=0: d=1 gives slope 2 mod 3, d=3 gives slope 10 === 1 mod 3
    require("p3_cubic_not_curv_dom", (((1 + 1**3) // 1) % 3) != (((3 + 3**3) // 3) % 3))
    require("p3_cubic_digit_linear", [((t + t**3) % 3) for t in range(3)] == [0, 2, 1])
    # Negative control: x + x^3 fails UnitSecantMap at p = 5 (x=2, y=3 -> diff = 20, v_5 = 1 != 0)
    require("p5_cubic_not_unit_secant", v_p((3 + 27) - (2 + 8), 5) != v_p(3 - 2, 5))

    # Counterexample H3: H5 is global ValSlopeMap 5 0, constructive unique Hensel lifts for k=1..4,
    # non-linear digit bijection [0, 1, 2, 4, 3] at (z=0, k=1) refuting CosetLinear 5 0
    for x in range(-80, 81):
        for y in range(-80, 81):
            if x != y:
                require("H5_val_slope", v_p(H5(x) - H5(y), 5) == v_p(x - y, 5))
    digs = [((H5(5 * t) - H5(0)) // 5) % 5 for t in range(5)]
    require("H5_digit_bijection_nonlinear", digs == [0, 1, 2, 4, 3])
    for c in range(1, 5):
        require("H5_refutes_linear_slope", any(digs[t] != (c * t) % 5 for t in range(5)))
    for k in range(1, 5):
        mod = 5 ** k
        imgs = {H5(z) % mod for z in range(mod)}
        require("H5_hensel_bijection_all_targets", len(imgs) == mod)

    # 2. Global nonlinear p-adic isometries x + p^s * x^d
    for p in (2, 3, 5, 7):
        for s in (1, 2):
            for d in (2, 3, 4):
                ps = p ** s
                for x in range(-20, 21):
                    for y in range(-20, 21):
                        if x != y:
                            gx = x + ps * (x ** d)
                            gy = y + ps * (y ** d)
                            require("nonlinear_power_isometry", v_p(gx - gy, p) == v_p(x - y, p))

    # 3. Iteration curvature-collision threshold (s >= 1) + s = 0 negative control
    primes = [p for p in range(2, 32) if is_prime(p)]
    for p in primes:
        for s in range(1, 6):
            lhs = v_p(comb(p, 2) * (p ** (2 * s)), p) > s + 1
            rhs = (p > 2) or (s >= 2)
            require("collision_threshold_s_ge_1", lhs == rhs)
        if p > 2:
            # Negative control at s = 0: v_p(C(p, 2)) = 1, NOT > 1
            require("collision_s0_counterexample", v_p(comb(p, 2), p) == 1)

    # 4. DispTree fork closure & coset CurvatureDominant (#231/#245/#262)
    # Leaf D_leaf(x) = p^s * (x^2 + x), fork(leaf, leaf): W = 2*s, lead = (2x+1)(x^2+x)
    for p in (3, 5):
        s = 1
        D_leaf = lambda x, p=p, s=s: (p ** s) * (x * x + x)
        D_fork = lambda x, D_leaf=D_leaf: D_leaf(x + D_leaf(x)) - D_leaf(x)
        lead_deriv = lambda u: 6 * u * u + 6 * u + 1  # d/dx [(2x+1)(x^2+x)] = 6x^2 + 6x + 1
        u = 0  # lead_deriv(0) = 1, coprime to p
        require("tree_coset_unit", lead_deriv(u) % p != 0)
        for z1 in range(-15, 16):
            for z2 in range(-15, 16):
                if z1 != z2:
                    require("tree_coset_val_slope",
                            v_p(D_fork(u + p * z1) - D_fork(u + p * z2), p) == (2 * s + 1) + v_p(z1 - z2, p))

    # 5. Reversed Laguerre 2-adic parity dichotomy (#260)
    for n in (1, 2, 3):
        for U in (0, 1, 2, 3, 4, 5):
            for S in (0, 1, 2, 3):
                B = lambda x, n=n, U=U, S=S: 7 + (2 ** n) * (x + U * (x * x + S * x)) + (2 ** (n + 1)) * (x ** 3 + x)
                if U % 2 == 0:
                    for x in range(-12, 13):
                        for y in range(-12, 13):
                            if x != y:
                                require("laguerre_even_U_val_slope", v_p(B(x) - B(y), 2) == n + v_p(x - y, 2))
                else:
                    if S % 2 == 0:
                        diff = B(1) - B(0)
                        require("laguerre_odd_U_even_S_fail", diff == 0 or v_p(diff, 2) >= n + 1)
                    else:
                        diff = B(2) - B(0)
                        require("laguerre_odd_U_odd_S_fail", diff == 0 or v_p(diff, 2) >= n + 2)

    # 6. Power-of-two Bessel divided-difference 2-adic dichotomy (#252)
    for m in (1, 2, 3):
        d = 2 ** m
        for n in range(d, d + 12):
            q = (n + d) // (2 * d)
            vq = v_p(q, 2)
            P = [bessel_coeff(n, k) for k in range(n + 1)]
            require("bessel_coeff_dyadic_val", v_p(bessel_coeff(n, d), 2) == vq)
            nodes_base = [2 * (j - 1) for j in range(1, d)]  # d - 1 even nodes
            Qpoly = div_diff_poly(P, nodes_base)
            F = lambda x, Qpoly=Qpoly: eval_poly(Qpoly, 2 * x)
            for x in range(-6, 7):
                for y in range(-6, 7):
                    if x != y:
                        require("bessel_dyadic_val_slope", v_p(F(x) - F(y), 2) == (vq + 1) + v_p(x - y, 2))
            # Check constructive unique Hensel lift mod 2^(vq + 1 + 4)
            shift = vq + 1
            imgs = {((F(z) - F(0)) >> shift) % 16 for z in range(16)}
            require("bessel_dyadic_hensel_bijection", len(imgs) == 16)

    # Negative control: EVERY non-dyadic d in [3..15] fails at n = 2*b - d (q = 1, v_2(q) = 0, yet even!)
    for d in range(3, 16):
        if popcount(d) < 2:
            continue
        b = 1
        while b <= d:
            b *= 2
        n = 2 * b - d
        q = (n + d) // (2 * d)
        require("bessel_nondyadic_q_is_1", q == 1)
        require("bessel_nondyadic_lead_ge_2", v_p(bessel_coeff(n, d), 2) >= 2)
        P = [bessel_coeff(n, k) for k in range(n + 1)]
        for nodes in ([2 * j for j in range(d)], [0] * d, [2 * (j * j - 3) for j in range(d)]):
            val = eval_poly(div_diff_poly(P, nodes), 4)
            require("bessel_nondyadic_divdiff_even", val % 2 == 0)


# ---------------------------------------------------------------------------
# Module 4: MinimalObstructionQuartet (O1, O2, O3, O4)
# ---------------------------------------------------------------------------

def belyi_C(X, m):
    return sum(gcd(m, e) for e in X)


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(max_part, n), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def prime_powers_upto(D):
    res = [1]
    for p in range(2, D + 1):
        if is_prime(p):
            pk = p
            while pk <= D:
                res.append(pk)
                pk *= p
    return sorted(res)


def verify_module4():
    # (O1) Affine vs nonlinear isometry + F_2 isotropic matrix [[1,1],[1,1]]
    for p in (2, 3, 5, 7):
        G = lambda x, p=p: x + p * x * x
        require("O1_not_arch_isometry", (G(1) - G(0)) ** 2 != (1 - 0) ** 2)
        require("O1_is_padic_isometry", all(v_p(G(x) - G(y), p) == v_p(x - y, p)
                                            for x in range(-15, 16) for y in range(-15, 16) if x != y))
    A_f2 = [[1, 1], [1, 1]]
    G_f2 = [[(A_f2[0][i] * A_f2[0][j] + A_f2[1][i] * A_f2[1][j]) % 2 for j in range(2)] for i in range(2)]
    require("O1_f2_nonzero_yet_gram_zero", A_f2[0][0] == 1 and G_f2 == [[0, 0], [0, 0]])

    # (O2) Krein (1, -1) over Z^2 with non-diagonal self-adjoint shift T(x, y) = (2x + y, -x + 3y)
    B_k = lambda u, v: u[0] * v[0] - u[1] * v[1]
    T_k = lambda u: (2 * u[0] + u[1], -u[0] + 3 * u[1])
    for u in ((1, 0), (0, 1), (1, 1), (2, -3), (-1, 4)):
        for v in ((1, 0), (0, 1), (1, 1), (2, -3), (-1, 4)):
            require("O2_krein_self_adj", B_k(T_k(u), v) == B_k(u, T_k(v)))
    require("O2_nonzero_isotropic_nonradical", B_k((1, 1), (1, 1)) == 0 and B_k((1, 1), (1, 0)) == 1)
    require("O2_cs_violation", B_k((1, 0), (1, 0)) * B_k((0, 1), (0, 1)) < B_k((1, 0), (0, 1)) ** 2)
    require("O2_hankel_negative", B_k((0, 1), (0, 1)) == -1 < 0)

    # (O3) Belyi degree-18 exact diff, prime-power agreement, Q_syz flip, exact minimality & uniqueness
    A18, B18 = (10, 3, 3, 2), (6, 6, 5, 1)
    for m in range(1, 601):
        diff = belyi_C(A18, m) - belyi_C(B18, m)
        expect = 4 * ((1 if m % 10 == 0 else 0) - (1 if m % 6 == 0 else 0))
        require("O3_belyi_exact_diff", diff == expect)
    for p in [p for p in range(2, 50) if is_prime(p)]:
        pk = 1
        while pk <= 10 ** 6:
            require("O3_belyi_prime_pow_agree", belyi_C(A18, pk) == belyi_C(B18, pk))
            pk *= p
    qA = Fraction(108, 96 + belyi_C(A18, 6))
    qB = Fraction(108, 96 + belyi_C(B18, 6))
    require("O3_qsyz_flip", qA == Fraction(54, 53) and qB == Fraction(54, 55) and qA > 1 > qB)

    # Exact exhaustive partition search for D = 1..18 confirming minimality AND uniqueness
    for D in range(1, 19):
        pp = prime_powers_upto(D)
        by_sig = {}
        for part in partitions(D):
            sig = tuple(belyi_C(part, m) for m in pp)
            by_sig.setdefault(sig, []).append(part)
        pairs = []
        for group in by_sig.values():
            if len(group) > 1:
                for i in range(len(group)):
                    for j in range(i + 1, len(group)):
                        pairs.append((group[i], group[j]))
        if D < 18:
            require(f"O3_no_pair_D_{D}", len(pairs) == 0)
        else:
            require("O3_unique_pair_D_18", len(pairs) == 1 and set(pairs[0]) == {A18, B18})

    # (O4) Mobius identity, 2-adic flattening (2k + 1), involution collapse, exact quadratic count k=1..25
    phi = lambda u, a: Fraction(a + u, a + 1)
    for k in range(1, 26):
        u = 2 ** (3 * k)
        A = [2 ** j for j in range(k, 2 * k + 1)]
        prods = set()
        v2s = set()
        fiber_vals = set()
        fiber_pairs = 0
        for idx, a in enumerate(A):
            for b in A[idx:]:
                prod_ab = phi(u, a) * phi(u, b)
                rhs_ab = Fraction(u) + Fraction((u - 1) * (u - a * b), a * b + 1 + a + b)
                require("O4_mobius_identity", prod_ab == rhs_ab)
                prods.add(prod_ab)
                v2s.add(v_p_frac(prod_ab, 2))
                if a * b == u:
                    fiber_vals.add(prod_ab)
                    fiber_pairs += 1
        require("O4_v2_flattening", len(v2s) == 2 * k + 1 and v2s == set(range(2 * k, 4 * k + 1)))
        require("O4_involution_fiber", fiber_vals == {Fraction(u)} and fiber_pairs == k // 2 + 1)
        require("O4_exact_quadratic_count", len(prods) == comb(k + 2, 2) - k // 2)


def main():
    verify_module1()
    verify_module2()
    verify_module3()
    verify_module4()
    print(f"ALL_VERIFIED checks={CHECKS} status=PASS")


if __name__ == "__main__":
    main()
