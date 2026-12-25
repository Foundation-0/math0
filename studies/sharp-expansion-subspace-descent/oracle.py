#!/usr/bin/env python3
"""Independent exact-Q / exact-Q(i) verification oracle for all four Lean 4.36.0 modules.

Zero floats, zero bare asserts (all checks raise RuntimeError so -O cannot strip them).
Covers:
  1. SharpIteratedExpansion.lean    (geometric-mean volume, h(h-1)/(2(n+1)), max-budget obstruction, rational/PGL2 bivariate)
  2. StratifiedSubspaceDescent.lean (BB stratum exact parametrization, slope-2 bounds, diagonal/4567 margins)
  3. MobiusCrossRatioRigidity.lean  (Case-4 normal form, 4-point CR rigidity, 3-point pole recovery,
                                     involution & slope symmetry, 3 single-place obstructions)
  4. UnilateralMobiusCase4.lean     (reversed-Cartesian 2-curve Vieta s1*s2 = u*x1*x2, ordered-field 3-set grid
                                     & 5/4 & h-fold 3/2 - 2^-h, exact Q(i) cleared-denominator R^3 halfspaces
                                     & Sauer-Shelah Phi_3 <= 1 + r^3, bounded-rank sextic/quintic identities
                                     & u = -1 double full-size exceptional fiber sharpness control)
"""

from fractions import Fraction
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_CHECK_FAILED: {msg}")


def cross_ratio(a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> Fraction:
    return ((a - c) * (b - d)) / ((a - d) * (b - c))


def radical_int(n: int) -> int:
    n = abs(n)
    require(n > 0, "radical_int requires nonzero integer")
    rad = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            rad *= d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        rad *= n
    return rad


def phi_u(u: Fraction, x: Fraction) -> Fraction:
    return (x + u) / (x + 1)


def pow_set_q(elems: list[Fraction], exp: int) -> set[Fraction]:
    cur = {Fraction(1)}
    for _ in range(exp):
        cur = {p * q for p in cur for q in elems}
    return cur


# Exact Q(i) arithmetic using pairs (re, im) of Fractions (zero floats!)
def qi_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def qi_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def qi_normsq(a: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def qi_div(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    ns = qi_normsq(b)
    require(ns != 0, "Q(i) division by zero")
    num = qi_mul(a, qi_conj(b))
    return (num[0] / ns, num[1] / ns)


def check_module1_sharp_iterated() -> int:
    checks = 0
    for h in range(3, 31):
        for n in range(0, 11):
            old_exp = Fraction(h, 1) - Fraction((h - 1) ** 2, n + 1)
            new_exp = Fraction(h, 1) - Fraction(h * (h - 1), 2 * (n + 1))
            require(old_exp < new_exp, f"strict improvement failed at h={h}, n={n}")
            m = h - 1
            telescoped = Fraction(1, 1) + sum(
                Fraction(1, 1) - Fraction(1 + m + i, 3 * (n + 1))
                for i in range(1, m + 1)
            )
            require(telescoped == new_exp, f"telescoping identity mismatch at h={h}, n={n}")
            checks += 1

    for n in range(0, 11):
        old_exp = Fraction(2, 1) - Fraction(1, n + 1)
        new_exp = Fraction(2, 1) - Fraction(2 * 1, 2 * (n + 1))
        require(old_exp == new_exp, f"h=2 agreement failed at n={n}")
        checks += 1

    for denom in [3, 4, 5, 7, 10, 17, 100, 999]:
        eps = Fraction(1, denom)
        a = [Fraction(1), Fraction(2) - eps, Fraction(2) - eps]
        b = [Fraction(1), Fraction(2) - 2 * eps + eps * eps, Fraction(3) - 4 * eps + 2 * eps * eps]
        require(a[0] <= a[1] <= a[2], "a not monotone")
        require(b[0] <= b[1] <= b[2], "b not monotone")
        for i in (0, 1):
            for j in (0, 1):
                thresh = Fraction(1) - eps * max(a[i], b[j])
                ok = (a[i + 1] - a[i] >= thresh) or (b[j + 1] - b[j] >= thresh)
                require(ok, f"two-sequence condition failed at eps={eps}, i={i}, j={j}")
        require(max(a[2], b[2]) == b[2], "max(a2, b2) mismatch")
        require(max(a[2], b[2]) < Fraction(3) - 3 * eps, "obstruction strict inequality failed")
        checks += 1

    A = [Fraction(2**i) for i in range(1, 13)]
    prod_set = {x * y for x in A for y in A}
    require(len(prod_set) == 2 * len(A) - 1, "GP product set cardinality mismatch")
    alpha, beta, gamma, delta = Fraction(3), Fraction(5), Fraction(7), Fraction(11)
    require(alpha * delta - beta * gamma != 0, "Mobius determinant zero")
    biv_set = {
        y * a + (alpha * y + beta) / (gamma * y + delta)
        for a in A
        for y in A
        if gamma * y + delta != 0
    }
    require(len(biv_set) > 4 * len(prod_set), "Case-4 bivariate rational image failed to expand")
    checks += 1
    return checks


def check_module2_stratified_descent() -> int:
    checks = 0
    for k in range(1, 26):
        q = 2 ** k
        x = [(q - 1) ** 2, -(q ** 2), 2 * q, -1]
        require(sum(x) == 0, f"BB sum != 0 at k={k}")
        require(math.gcd(math.gcd(abs(x[0]), abs(x[1])), math.gcd(abs(x[2]), abs(x[3]))) == 1,
                f"BB not primitive at k={k}")
        u = Fraction(x[1], x[3])
        v = Fraction(x[2], x[3])
        require(v * v == 4 * u, f"BB curve equation failed at k={k}")
        t = Fraction(x[2], 2 * x[3])
        require(Fraction(x[0], x[3]) == -((t + 1) ** 2), "BB x0/x3 param mismatch")
        require(Fraction(x[1], x[3]) == t * t, "BB x1/x3 param mismatch")
        require(Fraction(x[2], x[3]) == 2 * t, "BB x2/x3 param mismatch")
        max_abs = max(abs(c) for c in x)
        rad_prod = radical_int(x[0] * x[1] * x[2] * x[3])
        require(max_abs == 2 ** (2 * k), f"BB max abs mismatch at k={k}")
        require(rad_prod <= 2 ** (k + 1), f"BB rad upper mismatch at k={k}")
        require(rad_prod * rad_prod <= 4 * max_abs, f"BB lower slope-2 bound failed at k={k}")
        checks += 1

    for r in range(1, 10):
        for s in range(1, 10):
            if math.gcd(r, s) != 1:
                continue
            x = [-((r + s) ** 2), r * r, 2 * r * s, s * s]
            require(sum(x) == 0, "general BB sum != 0")
            u = Fraction(x[1], x[3])
            v = Fraction(x[2], x[3])
            require(v * v == 4 * u, "general BB curve failed")
            max_x = max(abs(c) for c in x)
            max_p = max(abs(r), abs(s), abs(r + s))
            require(max_x <= 4 * max_p * max_p, "BB height_le_two_param violated")
            checks += 1

    for N, B, expected in [(5, 6, Fraction(1, 30)), (6, 4, Fraction(1, 12)), (8, 3, Fraction(1, 6))]:
        margin = Fraction(1) - Fraction(1, B) - Fraction(4, N)
        require(margin == expected and margin > 0, f"diagonal margin mismatch for N={N}")
        require(3 <= 2 ** (B - 1), f"room condition failed for B={B}")
        checks += 1
    mixed_margin = Fraction(1) - Fraction(1, 5) - (
        Fraction(1, 4) + Fraction(1, 5) + Fraction(1, 6) + Fraction(1, 7)
    )
    require(mixed_margin == Fraction(17, 420), "mixed (4,5,6,7) margin mismatch")
    checks += 1
    return checks


def check_module3_mobius_rigidity() -> int:
    checks = 0
    A = [Fraction(i) for i in range(1, 9)]
    for alpha, beta, gamma, delta in [
        (Fraction(2), Fraction(3), Fraction(5), Fraction(7)),
        (Fraction(3), Fraction(-5), Fraction(2), Fraction(11)),
        (Fraction(-4), Fraction(7), Fraction(3), Fraction(-13)),
    ]:
        require(alpha * delta - beta * gamma != 0, "degenerate test Mobius")
        pole = -delta / gamma
        X = [x for x in A if x != pole]
        u = (beta * gamma) / (alpha * delta)
        require(u != 0 and u != 1, "normal form u in {0,1}")
        S = [(gamma / delta) * x for x in X]
        Y = [(alpha * x + beta) / (gamma * x + delta) for x in X]
        Yu = [(x + u) / (x + 1) for x in S]
        for h in (1, 2, 3):
            require(len(pow_set_q(S, h)) == len(pow_set_q(X, h)), f"normal form S^{h} mismatch")
            require(len(pow_set_q(Yu, h)) == len(pow_set_q(Y, h)), f"normal form Yu^{h} mismatch")
            checks += 1

    for u, c, d in [
        (Fraction(2), Fraction(3), Fraction(5)),
        (Fraction(-3, 2), Fraction(7, 4), Fraction(11, 5)),
        (Fraction(5, 7), Fraction(-2, 3), Fraction(13, 2)),
    ]:
        bs = [Fraction(1), Fraction(2), Fraction(4), Fraction(7)]
        for b in bs:
            require(b != d, "test abscissa hits pole")
        zs = [c * (u * b - d) / (d - b) for b in bs]
        for b, z in zip(bs, zs):
            require(d * (z + c) == b * (z + u * c), "point not on Case-4 hyperbola")
        require(cross_ratio(zs[0], zs[1], zs[2], zs[3]) == cross_ratio(bs[0], bs[1], bs[2], bs[3]),
                "4-point cross-ratio rigidity failed")
        require(cross_ratio(bs[0], bs[1], bs[2], d) == (zs[0] - zs[2]) / (zs[1] - zs[2]),
                "3-point linear pole recovery failed")
        b0, z0 = bs[0], zs[0]
        a0 = z0 / c
        require((u / a0 + u) / (u / a0 + 1) == u / ((a0 + u) / (a0 + 1)), "involution failed")
        deriv_direct = (u - 1) * c * d / ((b0 - d) ** 2)
        def slope_fn(c_val: Fraction) -> Fraction:
            return -((z0 + c_val) * (z0 + u * c_val)) / ((1 - u) * b0 * c_val)
        require(deriv_direct == slope_fn(c), "exact derivative formula failed")
        c_ghost = (z0 * z0) / (u * c)
        require(slope_fn(c_ghost) == slope_fn(c), "ghost-branch slope invariance failed")
        checks += 1

    pts = [(a, c) for a in (0, 1) for c in (0, 1)]
    w_fibres: dict[int, list[tuple[int, int]]] = {}
    for p in pts:
        w_fibres.setdefault(p[0] + p[1], []).append(p)
    require(len(w_fibres[0]) == 1 and len(w_fibres[1]) == 2 and len(w_fibres[2]) == 1,
            "2x2 fibre sizes mismatch")
    L = Fraction(50)
    for g1 in [Fraction(-10), Fraction(0), Fraction(49), Fraction(50), Fraction(51), Fraction(100)]:
        bad_count = sum(
            1 for a, c in pts
            if abs((2 * L if c == 1 else Fraction(0)) - (Fraction(0) if a + c == 0 else (2 * L if a + c == 2 else g1))) >= L
        )
        require(Fraction(bad_count, 4) >= Fraction(1, 4), "2-branch single-predictor lower bound failed")
        checks += 1

    for k in range(2, 13):
        P = Fraction(2 ** k)
        u = Fraction(2 ** (3 * k))
        for a in [P, P + 1, P * P // 2, P * P - 1, P * P]:
            rel_err = abs(((a + u) / (a + 1) - u / a) / (u / a))
            slope_err = abs(((a + 1) * (a + u)) / ((u - 1) * a) - 1)
            require(rel_err <= Fraction(2, 2 ** k), f"monomial rel_err failed k={k}, a={a}")
            require(slope_err <= Fraction(5, 2 ** k), f"monomial slope_err failed k={k}, a={a}")
            checks += 1

    for N in range(2, 16):
        B = [Fraction(2 ** i) for i in range(1, N + 1)]
        for j in range(1, N + 1):
            center = Fraction(2 ** j)
            closed_cnt = sum(1 for x in B if abs(center - x) <= center)
            strict_cnt = sum(1 for x in B if abs(center - x) < Fraction(2 ** (j - 1)))
            require(closed_cnt >= j, f"exp quantile closed ball failed N={N}, j={j}")
            require(strict_cnt == 1, f"exp quantile strict ball failed N={N}, j={j}")
            checks += 1

    return checks


def check_module4_unilateral_case4() -> int:
    checks = 0
    # 1. Reversed-Cartesian 2-curve Vieta identity s1 * s2 = u * x1 * x2 & branch monotonicity
    for u in [Fraction(2), Fraction(-1), Fraction(7, 3), Fraction(-5, 4), Fraction(1, 5)]:
        for s, t in [(Fraction(3, 2), Fraction(5, 7)), (Fraction(-4, 3), Fraction(11, 2))]:
            xs = [Fraction(2), Fraction(5), Fraction(-3)]
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    x1, x2 = xs[i], xs[j]
                    if u * x1 + s == 0 or u * x2 + s == 0:
                        continue
                    y1 = t * (x1 + s) / (u * x1 + s)
                    y2 = t * (x2 + s) / (u * x2 + s)
                    if y1 == 0 or y2 == 0:
                        continue
                    require(y1 * (u * x1 + s) == t * (x1 + s), "point 1 not on curve")
                    require(y2 * (u * x2 + s) == t * (x2 + s), "point 2 not on curve")
                    # Exact difference formula
                    diff_rhs = t * s * (1 - u) * (x2 - x1) / ((u * x1 + s) * (u * x2 + s))
                    require(y2 - y1 == diff_rhs, "ordered branch difference formula failed")
                    # Quadratic & Vieta root s2 = u * x1 * x2 / s
                    A_q = y1 - y2
                    B_q = y1 * (u * x1 + x2) - y2 * (u * x2 + x1)
                    C_q = u * x1 * x2 * (y1 - y2)
                    require(A_q != 0, "y1 == y2 on distinct curve points")
                    require(A_q * s * s + B_q * s + C_q == 0, "s1 failed quadratic")
                    s2 = (u * x1 * x2) / s
                    require(A_q * s2 * s2 + B_q * s2 + C_q == 0, "s2 failed quadratic")
                    require(s * s2 == u * x1 * x2, "Vieta product failed")
                    if x1 + s2 != 0:
                        t2 = y1 * (u * x1 + s2) / (x1 + s2)
                        require(y2 * (u * x2 + s2) == t2 * (x2 + s2), "second curve incidence failed")
                    checks += 1

    # 2. Pillar 1: Exact 3-set ordered-grid inequality, 5/4 bound, and h-fold 3/2 - 2^-h bound on concrete sets
    test_sets = [
        (Fraction(2), [Fraction(2 ** i) for i in range(1, 13)]),
        (Fraction(2 ** 18), [Fraction(2 ** (6 + i)) for i in range(10)]),  # Monomial annulus!
        (Fraction(-1), [Fraction(2 ** i) for i in range(1, 10)] + [Fraction(-(2 ** i)) for i in range(1, 10)]),
        (Fraction(7, 3), [Fraction(i) for i in range(1, 15)]),
    ]
    for u, A in test_sets:
        Ap = [a for a in A if a not in (Fraction(0), Fraction(-1), -u)]
        n = len(Ap)
        Yp = [phi_u(u, a) for a in Ap]
        AA = pow_set_q(Ap, 2)
        YY = pow_set_q(Yp, 2)
        Q = len(AA) * len(YY)
        # Check exact integer inequality: 24^2 * Q^2 >= n^5 (i.e. Q >= (1/24) * n^(5/2))
        require(576 * Q * Q >= n ** 5, f"5/4 product bound failed for u={u}, n={n}")
        # Check h = 3 bound: 400^4 * (|A^3|*|Y^3|)^4 >= n^(11) (exponent 3 - 1/4 = 11/4)
        A3 = pow_set_q(Ap, 3)
        Y3 = pow_set_q(Yp, 3)
        P3 = len(A3) * len(Y3)
        require((400 ** 4) * (P3 ** 4) >= n ** 11, f"h=3 bootstrap failed for u={u}, n={n}")
        checks += 1

    # 3. Pillar 2: Exact Sauer-Shelah bound Phi_3(r) <= 1 + r^3 & exact Q(i) halfspace R^3 identity
    for r in range(1, 41):
        phi3 = math.comb(r, 0) + math.comb(r, 1) + math.comb(r, 2) + math.comb(r, 3)
        require(phi3 <= 1 + r ** 3, f"Sauer-Shelah Phi_3 failed at r={r}")
        checks += 1

    for u_qi, s_qi, t_qi, lam, tau in [
        ((Fraction(2), Fraction(3)), (Fraction(1), Fraction(-2)), (Fraction(-1), Fraction(4)), Fraction(3), Fraction(3, 2)),
        ((Fraction(-1, 2), Fraction(5, 3)), (Fraction(7, 4), Fraction(2, 5)), (Fraction(3, 2), Fraction(-1, 3)), Fraction(-2, 7), Fraction(-5, 4)),
    ]:
        def ell(z: tuple[Fraction, Fraction]) -> Fraction:
            return z[0] + lam * z[1]
        w1 = qi_mul(t_qi, qi_conj(s_qi))
        w2 = qi_mul(qi_mul(t_qi, s_qi), qi_conj(u_qi))
        w3 = qi_mul(u_qi, qi_conj(s_qi))
        i_unit = (Fraction(0), Fraction(1))
        mi_unit = (Fraction(0), Fraction(-1))
        a0 = ell(w1) + ell(w2) - 2 * tau * w3[0]
        a1 = ell(qi_mul(i_unit, w1)) + ell(qi_mul(mi_unit, w2)) + 2 * tau * w3[1]
        a2 = ell(qi_mul(t_qi, qi_conj(u_qi))) - tau * qi_normsq(u_qi)
        b0 = ell((t_qi[0] * qi_normsq(s_qi), t_qi[1] * qi_normsq(s_qi))) - tau * qi_normsq(s_qi)
        for z in [
            (Fraction(1, 2), Fraction(-6, 5)),
            (Fraction(-21, 10), Fraction(7, 10)),
            (Fraction(3), Fraction(4)),
            (Fraction(0), Fraction(1)),
        ]:
            denom_val = qi_add(qi_mul(u_qi, z), s_qi)
            ns = qi_normsq(denom_val)
            lhs_halfspace = a0 * z[0] + a1 * z[1] + a2 * qi_normsq(z) + b0
            cleared = ell(qi_mul(qi_mul(t_qi, qi_add(z, s_qi)), qi_conj(denom_val))) - tau * ns
            require(lhs_halfspace == cleared, "exact Q(i) R^3 halfspace identity failed")
            if ns != 0:
                fz = qi_div(qi_mul(t_qi, qi_add(z, s_qi)), denom_val)
                require((lhs_halfspace <= 0) == (ell(fz) <= tau), "cleared-denominator equivalence failed")
            checks += 1

    # 4. Pillar 3: Generic sextic, exceptional quintics, determinant, and u = -1 double-fiber sharpness control
    for u in [Fraction(2), Fraction(7, 3), Fraction(-5, 2)]:
        for a, b in [(Fraction(8), Fraction(9)), (Fraction(27, 8), Fraction(25, 4))]:
            t = phi_u(u, a) * phi_u(u, b)
            al, be, ga = Fraction(1) - t, u - t, u * u - t
            require(al * a * b + be * a + be * b + ga == 0, "4-term fiber eq failed")
            require(al * ga - be * be == -t * (u - 1) ** 2, "fiber determinant identity failed")
            if t not in (Fraction(0), Fraction(1), u, u * u):
                x, y = Fraction(2), Fraction(3)
                g1, g2 = a / (x ** 3), b / (y ** 2)
                Z = y * g2 * (al * g1 * x ** 3 + be)
                rhs = -g2 * (be * g1 * x ** 3 + ga) * (al * g1 * x ** 3 + be)
                require(Z * Z == rhs and Z != 0, "generic sextic identity failed")
            checks += 1
        # Exceptional t = 1 quintic (u != -1)
        a1 = Fraction(32)
        b1 = -(u + 1) - a1
        require(phi_u(u, a1) * phi_u(u, b1) == Fraction(1), "t=1 fiber identity failed")
        x1, y1 = Fraction(2), Fraction(3)
        g1, g2 = a1 / (x1 ** 5), b1 / (y1 ** 2)
        require((g2 * y1) ** 2 == -g2 * (g1 * x1 ** 5 + u + 1), "t=1 quintic identity failed")
        # Exceptional t = u^2 reciprocal quintic (u != -1)
        a2 = Fraction(32)
        b2 = -(u * a2) / ((u + 1) * a2 + u)
        require(phi_u(u, a2) * phi_u(u, b2) == u * u, "t=u^2 fiber identity failed")
        x2, y2 = Fraction(2), Fraction(3)
        g1, g2 = a2 / (x2 ** 5), b2 / (y2 ** 2)
        xinv, yinv = Fraction(1) / x2, Fraction(1) / y2
        require((u * yinv) ** 2 == -g2 * u * u * (Fraction(1) / g1) * (xinv ** 5) - g2 * u * (u + 1),
                "t=u^2 reciprocal quintic identity failed")
        checks += 1

    # Negative control at u = -1: AN = {+-2^i, +-2^(-i) : 1 <= i <= N} has BOTH t=1 and t=-1 fibers of size 4N
    for N in range(1, 8):
        pos = [Fraction(2 ** i) for i in range(1, N + 1)] + [Fraction(1, 2 ** i) for i in range(1, N + 1)]
        AN = pos + [-x for x in pos]
        require(len(AN) == 4 * N and Fraction(-1) not in AN and Fraction(1) not in AN,
                f"AN cardinality/exclusion failed at N={N}")
        fib1 = sum(1 for a in AN for b in AN if phi_u(Fraction(-1), a) * phi_u(Fraction(-1), b) == Fraction(1))
        fibm1 = sum(1 for a in AN for b in AN if phi_u(Fraction(-1), a) * phi_u(Fraction(-1), b) == Fraction(-1))
        require(fib1 == 4 * N and fibm1 == 4 * N, f"u=-1 double fiber failed at N={N}: {fib1}, {fibm1}")
        checks += 1

    return checks


def main() -> None:
    c1 = check_module1_sharp_iterated()
    c2 = check_module2_stratified_descent()
    c3 = check_module3_mobius_rigidity()
    c4 = check_module4_unilateral_case4()
    total = c1 + c2 + c3 + c4
    print(f"ORACLE_PASS module1={c1} module2={c2} module3={c3} module4={c4} total={total}")


if __name__ == "__main__":
    main()
