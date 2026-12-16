"""Exact rational checks for cyclic shielding and KMS duality.
on arXiv:2612.21477v1 (Tao's ISP exposition, Q[i] / Pure-Q Companions, and Fejer-Riesz KMS Duality).

Zero floats, zero bare asserts, 3x -I bit-identical deterministic JSON output.
"""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json


def require(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (low degree first)
# ---------------------------------------------------------------------------
def p_trim(a):
    out = list(a)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def p_add(a, b):
    n = max(len(a), len(b))
    return p_trim([(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)])


def p_sub(a, b):
    return p_add(a, [-c for c in b])


def p_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return p_trim(out)


def p_eval(a, x):
    acc = F(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def p_diff(a):
    if len(a) <= 1:
        return [F(0)]
    return p_trim([F(i) * a[i] for i in range(1, len(a))])


def p_rem(a, b):
    r = p_trim(a)
    b = p_trim(b)
    db = len(b) - 1
    lb = b[-1]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = len(r) - 1 - db
        fac = r[-1] / lb
        for i in range(db + 1):
            r[shift + i] -= fac * b[i]
        r = p_trim(r)
    return r


def cheb_T(k):
    if k == 0:
        return [F(1)]
    if k == 1:
        return [F(0), F(1)]
    p0, p1 = [F(1)], [F(0), F(1)]
    for _ in range(2, k + 1):
        p2 = p_sub([F(0)] + [F(2) * c for c in p1], p0)
        p0, p1 = p1, p2
    return p1


def cheb_U(k):
    if k == 0:
        return [F(1)]
    if k == 1:
        return [F(0), F(2)]
    p0, p1 = [F(1)], [F(0), F(2)]
    for _ in range(2, k + 1):
        p2 = p_sub([F(0)] + [F(2) * c for c in p1], p0)
        p0, p1 = p1, p2
    return p1


# ---------------------------------------------------------------------------
# Truncated power series arithmetic mod t^(N+1)
# ---------------------------------------------------------------------------
def ser_mul(a, b, N):
    out = [F(0)] * (N + 1)
    for i in range(min(len(a), N + 1)):
        if a[i] == 0:
            continue
        for j in range(min(len(b), N + 1 - i)):
            out[i + j] += a[i] * b[j]
    return out


def ser_inv(a, N):
    inv0 = F(1) / a[0]
    out = [inv0] + [F(0)] * N
    for k in range(1, N + 1):
        s = sum(a[j] * out[k - j] for j in range(1, min(len(a), k + 1)))
        out[k] = -s * inv0
    return out


def ser_pow(a, p, N):
    res = [F(1)] + [F(0)] * N
    base = a[:N + 1]
    while p > 0:
        if p & 1:
            res = ser_mul(res, base, N)
        base = ser_mul(base, base, N)
        p >>= 1
    return res


# ---------------------------------------------------------------------------
# 1. Exact Kac-Murdock-Szego Quadrinomial, Chebyshev, & Primal Weight Theorem
# ---------------------------------------------------------------------------
def verify_kms_theorem(cert):
    results = []
    for M in range(1, 7):
        # 1a. Verify exact Chebyshev rational map r(x), W(x) = 2(U_M(x)-1), A v = W v,
        #     exact V(z) quadrinomial identity, exact odd/sinh U(z) coefficients, and
        #     exact primal-weight polynomial identity modulo P_{M,t}(z) = 0!
        if M % 2 == 0:
            k = M // 2
            r_num, r_den = cheb_T(k + 1), cheb_T(k)
        else:
            k = (M - 1) // 2
            Uk1, Uk = cheb_U(k + 1), cheb_U(k)
            Ukm1 = [F(0)] if k == 0 else cheb_U(k - 1)
            r_num, r_den = p_sub(Uk1, Uk), p_sub(Uk, Ukm1)
        require(len(r_num) - 1 == 1 + M // 2, f"deg_x mismatch at M={M}")

        sample_u = F(2, 5)
        t = sample_u * (F(1) + sample_u**M) / (F(1) + sample_u**(M + 2))
        r = F(1) / t
        x = (sample_u + F(1) / sample_u) / F(2)
        W = F(2) * (sum(sample_u**(2 * j - M) for j in range(M + 1)) - F(1))

        require(p_eval(r_num, x) / p_eval(r_den, x) == r, f"Chebyshev r(x) mismatch M={M}")
        require(F(2) * (p_eval(cheb_U(M), x) - F(1)) == W, f"Chebyshev W(x) mismatch M={M}")

        # Exact Perron eigenvector A v = W v
        v = [sample_u**j + sample_u**(M - j) for j in range(M + 1)]
        A = [[F(0) if i == j else F(2) * (r**abs(i - j)) for j in range(M + 1)] for i in range(M + 1)]
        for i in range(M + 1):
            lhs = sum(A[i][j] * v[j] for j in range(M + 1))
            require(lhs == W * v[i], f"Perron A v != W v at M={M}, i={i}")

        # Exact V(z) quadrinomial identity:
        #   (1 - u z)(u - z) V(z) == (1 + u^{M+2}) * (t(1 + z^{M+2}) - z - z^{M+1})
        P_Mt = [t] + [F(-1)] + [F(0)] * (M - 1) + [F(-1), t] if M >= 1 else None
        if M == 1:
            P_Mt = [t, F(-1), F(-1), t]
        else:
            P_Mt = [F(0)] * (M + 3)
            P_Mt[0] = t
            P_Mt[1] = F(-1)
            P_Mt[M + 1] = F(-1)
            P_Mt[M + 2] = t
        fac_u = p_mul([F(1), -sample_u], [sample_u, F(-1)])
        lhs_V = p_mul(fac_u, v)
        rhs_V = [(F(1) + sample_u**(M + 2)) * c for c in P_Mt]
        require(lhs_V == rhs_V, f"Quadrinomial V(z) mismatch at M={M}")

        # Exact odd/sinh Caratheodory numerator U(z):
        #   u_k = 2 sum_{j>k} r^{j-k} v_j - 2 sum_{j<k} r^{k-j} v_j
        #       == [2(1+u^M)(1+u^{M+2}) / (u^M (1-u^2))] * (u^k - u^{M-k})
        CM = F(2) * (F(1) + sample_u**M) * (F(1) + sample_u**(M + 2)) / (sample_u**M * (F(1) - sample_u**2))
        uk_direct = []
        for k in range(M + 1):
            val = (F(2) * sum((r**(j - k)) * v[j] for j in range(k + 1, M + 1))
                   - F(2) * sum((r**(k - j)) * v[j] for j in range(k)))
            expected = CM * (sample_u**k - sample_u**(M - k))
            require(val == expected, f"Sinh U(z) coeff mismatch at M={M}, k={k}")
            uk_direct.append(val)

        # Exact closed-form primal weight identity modulo V(z) = 0 (zero floats!):
        #   w_j = -U(z_j) / (2 z_j V'(z_j))
        #       == (W + 2) * (t/u) * |z_j - u|^2 / ( (M+1)|z_j - t|^2 - (1 - t^2) )
        # On S^1, |z - a|^2 = -(z - a)(a z - 1) / z = (1 + a^2) - a(z + z^{-1}),
        # so multiplying numerator & denominator by z gives pure polynomials in z:
        #   z |z - u|^2 = -(z - u)(u z - 1) = (1 + u^2) z - u z^2 - u
        #   z |z - t|^2 = -(z - t)(t z - 1) = (1 + t^2) z - t z^2 - t
        # Check exact polynomial congruence mod V(z):
        #   -U(z) * ( (M+1)*z*|z-t|^2 - (1 - t^2)*z )
        #     == 2 * z * V'(z) * (W + 2) * (t/u) * z*|z-u|^2   (mod V(z))
        z_abs_u_sq = [-sample_u, F(1) + sample_u**2, -sample_u]
        z_abs_t_sq = [-t, F(1) + t**2, -t]
        denom_poly = p_sub([F(M + 1) * c for c in z_abs_t_sq], [F(0), F(1) - t**2])
        lhs_w = p_mul([-c for c in uk_direct], denom_poly)
        zVprime = [F(0)] + p_diff(v)
        scale_w = F(2) * (W + F(2)) * (t / sample_u)
        rhs_w = p_mul([scale_w * c for c in zVprime], z_abs_u_sq)
        rem_w = p_rem(p_sub(lhs_w, rhs_w), v)
        require(rem_w == [F(0)], f"Exact primal weight identity mod V(z) failed at M={M}: {rem_w}")

        # 1b. Exact power-series expansion of y_M(t) = t^M W*(M, eps) / 2 vs cert['series'][M-1]
        N = 12
        NN = N + M + 2
        u_ser = [F(0), F(1)] + [F(0)] * (NN - 1)
        for _ in range(NN):
            uM = ser_pow(u_ser, M, NN)
            uM2 = ser_pow(u_ser, M + 2, NN)
            num = [F(1) + uM2[0]] + uM2[1:]
            den = [F(1) + uM[0]] + uM[1:]
            rhs = ser_mul(num, ser_inv(den, NN), NN)
            u_ser = [F(0)] + rhs[:NN]
        uM = ser_pow(u_ser, M, NN)
        uM2 = ser_pow(u_ser, M + 2, NN)
        tu = ser_mul([F(1) + uM[0]] + uM[1:], ser_inv([F(1) + uM2[0]] + uM2[1:], NN), NN)
        tuM = ser_pow(tu, M, NN)
        u2 = ser_mul(u_ser, u_ser, NN)
        geom = [F(0)] * (NN + 1)
        cur = [F(1)] + [F(0)] * NN
        for _ in range(M + 1):
            for idx in range(NN + 1):
                geom[idx] += cur[idx]
            cur = ser_mul(cur, u2, NN)
        for idx in range(NN + 1):
            geom[idx] -= uM[idx]
        y_ser = ser_mul(tuM, geom, N)
        cert_ser = [F(c) for c in cert["series"][M - 1]]
        require(y_ser == cert_ser, f"KMS power series mismatch at M={M}")

        results.append({
            "M": M,
            "deg_x": len(r_num) - 1,
            "sample_u": str(sample_u),
            "sample_r": str(r),
            "sample_W": str(W),
            "primal_weight_mod_V_zero": True,
            "series_order12_exact_match": True,
        })
    return results


# ---------------------------------------------------------------------------
# 2. Exact Pure-Q Matrix Algebra in Mat_D(Q[T]/(T^d))
# ---------------------------------------------------------------------------
def poly_mul_mod(a, b, d):
    out = [F(0)] * d
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if i + j < d and y != 0:
                out[i + j] += x * y
    return out


def poly_add_d(a, b):
    return [x + y for x, y in zip(a, b)]


def mat_mul_poly(A, B, d):
    n = len(A)
    Z = [F(0)] * d
    C = [[Z[:] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if not any(aik):
                continue
            for j in range(n):
                bkj = B[k][j]
                if not any(bkj):
                    continue
                C[i][j] = poly_add_d(C[i][j], poly_mul_mod(aik, bkj, d))
    return C


def mat_pow_poly(A, e, d):
    n = len(A)
    Z = [F(0)] * d
    One = [F(1)] + [F(0)] * (d - 1)
    R = [[One[:] if i == j else Z[:] for j in range(n)] for i in range(n)]
    B = A
    while e > 0:
        if e & 1:
            R = mat_mul_poly(R, B, d)
        B = mat_mul_poly(B, B, d)
        e >>= 1
    return R


def exact_rank_Q(rows):
    M = [row[:] for row in rows]
    nr, nc = len(M), len(M[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = F(1) / M[rk][c]
        for r in range(rk + 1, nr):
            if M[r][c] != 0:
                fac = M[r][c] * inv
                for k in range(c, nc):
                    M[r][k] -= fac * M[rk][k]
        rk += 1
    return rk


def check_block_operator(Y, d, check_cyclicity=True):
    D = len(Y)
    YD = mat_pow_poly(Y, D, d)
    YDm1 = mat_pow_poly(Y, D - 1, d)
    Yd = mat_pow_poly(Y, d, d)
    nilp = all(all(c == 0 for c in YD[i][j]) for i in range(D) for j in range(D))
    minimal = any(any(c != 0 for c in YDm1[i][j]) for i in range(D) for j in range(D))
    prop_d = all(all(c == 0 for c in Yd[0][j]) for j in range(D))
    prop_e = all(all(c == 0 for c in Yd[i][D - 1]) for i in range(D))
    max_mid_coeff = max(
        abs(c)
        for i in range(D)
        for j in range(D)
        if not (i == j == 0) and not (i == j == D - 1)
        for c in Y[i][j]
    )
    rk = None
    if check_cyclicity:
        Z = [F(0)] * d
        v = [Z[:] for _ in range(D)]
        v[0][0] = F(1)
        cols = []
        for _ in range(D):
            for i in range(d):
                col = []
                for s in range(D):
                    col.extend([F(0)] * i + v[s][:d - i])
                cols.append(col)
            nv = [Z[:] for _ in range(D)]
            for r in range(D):
                for c in range(D):
                    if any(Y[r][c]) and any(v[c]):
                        nv[r] = poly_add_d(nv[r], poly_mul_mod(Y[r][c], v[c], d))
            v = nv
        rk = exact_rank_Q(cols)
    return {
        "d": d,
        "D": D,
        "Y_D_zero": nilp,
        "Y_Dm1_nonzero": minimal,
        "prop_d_Y_d_row0_zero": prop_d,
        "prop_e_Y_d_colLast_zero": prop_e,
        "max_mid_coeff": str(max_mid_coeff),
        "cyclic_rank": rk,
        "expected_rank": d * D,
    }


def verify_pure_Q_companions():
    def cTk(c, k, d):
        v = [F(0)] * d
        if k < d:
            v[k] = F(c)
        return v

    # 2a. Counterexample: naive skew 2x2 block + subdiagonal eps FAILS Y^D == 0
    d, eps = 4, F(1, 2)
    D = 10
    Z = [F(0)] * d
    Y_bad = [[Z[:] for _ in range(D)] for _ in range(D)]
    Y_bad[0][0] = cTk(-1, 1, d)
    Y_bad[D - 1][D - 1] = cTk(1, 1, d)
    for idx in range(4):
        r0 = 1 + 2 * idx
        Y_bad[r0][r0 + 1] = cTk(-eps, 1, d)
        Y_bad[r0 + 1][r0] = cTk(eps, 1, d)
    for i in range(D - 1):
        Y_bad[i + 1][i] = poly_add_d(Y_bad[i + 1][i], cTk(eps, 0, d))
    res_bad = check_block_operator(Y_bad, d, check_cyclicity=False)
    require(not res_bad["Y_D_zero"], "Naive skew block unexpectedly nilpotent")

    # 2b. Repaired 2x2 real companion blocks at d=4, q=2 (D=10, Pure Q)
    Y_10 = [[Z[:] for _ in range(10)] for _ in range(10)]
    Y_10[0][0] = cTk(-1, 1, 4)
    Y_10[9][9] = cTk(1, 1, 4)
    for idx in range(4):
        r0 = 1 + 2 * idx
        Y_10[r0][r0 + 1] = cTk(-F(1, 2), 2, 4)
        Y_10[r0 + 1][r0] = cTk(F(1, 2), 0, 4)
    for i in range(0, 9, 2):
        Y_10[i + 1][i] = poly_add_d(Y_10[i + 1][i], cTk(F(1, 2), 0, 4))
    res_10 = check_block_operator(Y_10, 4, check_cyclicity=True)
    require(res_10["Y_D_zero"] and res_10["Y_Dm1_nonzero"] and res_10["cyclic_rank"] == 40
            and res_10["prop_d_Y_d_row0_zero"] and res_10["prop_e_Y_d_colLast_zero"], "D=10 failed")

    # 2c. Exact D=6 at d=6, eps=1 (irrational 6th roots of unity -> pure Q trace +-1, det 1!)
    Z6 = [F(0)] * 6
    Y_6 = [[Z6[:] for _ in range(6)] for _ in range(6)]
    Y_6[0][0] = cTk(-1, 1, 6)
    Y_6[5][5] = cTk(1, 1, 6)
    for idx, tr in enumerate([F(1), F(-1)]):
        r0 = 1 + 2 * idx
        Y_6[r0][r0 + 1] = cTk(-F(1), 2, 6)
        Y_6[r0 + 1][r0] = cTk(F(1), 0, 6)
        Y_6[r0 + 1][r0 + 1] = cTk(tr, 1, 6)
    for i in range(0, 5, 2):
        Y_6[i + 1][i] = poly_add_d(Y_6[i + 1][i], cTk(F(1), 0, 6))
    res_6 = check_block_operator(Y_6, 6, check_cyclicity=True)
    require(res_6["Y_D_zero"] and res_6["Y_Dm1_nonzero"] and res_6["cyclic_rank"] == 36
            and res_6["prop_d_Y_d_row0_zero"] and res_6["prop_e_Y_d_colLast_zero"], "D=6 failed")

    # 2d. Absolute integer optimum D=38 at d=6, eps=1/2 in PURE Q via 9 quartic companions!
    xs = [F(-1, 18), F(-7, 18)] + [F(-2, 9)] * 7
    require(sum(xs) == F(-2) and sum(x * x for x in xs) == F(1, 2), "D=38 cosine moments wrong")
    Y_38 = [[Z6[:] for _ in range(38)] for _ in range(38)]
    Y_38[0][0] = cTk(-1, 1, 6)
    Y_38[37][37] = cTk(1, 1, 6)
    for idx, xk in enumerate(xs):
        r0 = 1 + 4 * idx
        Y_38[r0][r0 + 3] = cTk(-F(1, 2), 4, 6)
        Y_38[r0 + 1][r0] = cTk(F(1, 2), 0, 6)
        Y_38[r0 + 2][r0 + 1] = cTk(F(1, 2), 0, 6)
        Y_38[r0 + 2][r0 + 3] = cTk(F(2) * xk * F(1, 2), 2, 6)
        Y_38[r0 + 3][r0 + 2] = cTk(F(1, 2), 0, 6)
    for i in range(0, 37, 4):
        Y_38[i + 1][i] = poly_add_d(Y_38[i + 1][i], cTk(F(1, 2), 0, 6))
    res_38 = check_block_operator(Y_38, 6, check_cyclicity=True)
    require(res_38["Y_D_zero"] and res_38["Y_Dm1_nonzero"] and res_38["cyclic_rank"] == 228
            and res_38["prop_d_Y_d_row0_zero"] and res_38["prop_e_Y_d_colLast_zero"]
            and res_38["max_mid_coeff"] == "1/2", "D=38 quartic pure-Q failed")

    def check_quartic_power(mu):
        D = 4 * mu + 2
        a2, a4 = F(1, mu), F(mu + 1, 2 * mu**2)
        Y = [[Z6[:] for _ in range(D)] for _ in range(D)]
        Y[0][0] = cTk(-1, 1, 6)
        Y[D - 1][D - 1] = cTk(1, 1, 6)
        for idx in range(mu):
            r0 = 1 + 4 * idx
            Y[r0][r0 + 3] = cTk(-a4 * F(8), 4, 6)
            Y[r0 + 1][r0] = cTk(F(1, 2), 0, 6)
            Y[r0 + 2][r0 + 1] = cTk(F(1, 2), 0, 6)
            Y[r0 + 2][r0 + 3] = cTk(-a2 * F(2), 2, 6)
            Y[r0 + 3][r0 + 2] = cTk(F(1, 2), 0, 6)
        for i in range(0, D - 1, 4):
            Y[i + 1][i] = poly_add_d(Y[i + 1][i], cTk(F(1, 2), 0, 6))
        result = check_block_operator(Y, 6, check_cyclicity=True)
        require(result["Y_D_zero"] and result["Y_Dm1_nonzero"] and result["cyclic_rank"] == 6 * D
                and result["prop_d_Y_d_row0_zero"] and result["prop_e_Y_d_colLast_zero"]
                and result["max_mid_coeff"] == "1/2", "Unfactored companion failed")

        if mu == 10:
            norm_sq = (8 * a4)**2 + (2 * a2)**2
            require(norm_sq == F(146, 625) < F(1, 4), "D=42 norm bound")
            result["column_norm_squared"] = str(norm_sq)
        return result

    # At q=2 take four imaginary pairs and forty diagonal four-orbits.
    q = 2
    pairs, orbits = q**2, 2 * (q**4 + q**2)
    require(-2 * pairs * F(1, q**2) == -2 and
            (2 * pairs - orbits) * F(1, q**4) == -2, "Gaussian moments")
    require(2 + 2 * pairs + 4 * orbits == 170, "Gaussian count")

    return {
        "naive_skew_counterexample": res_bad,
        "d4_q2_D10_pure_Q": res_10,
        "d6_q1_D6_pure_Q": res_6,
        "d6_q2_D38_quartic_pure_Q": res_38,
        "d6_q2_D38_unfactored_g9_pure_Q": check_quartic_power(9),
        "d6_q2_D42_unfactored_g10_pure_Q": check_quartic_power(10),
    }


# ---------------------------------------------------------------------------
# 3. Exact Non-Normal Companion Strict Beat Past W*(M, eps) for M >= 4
# ---------------------------------------------------------------------------
def verify_nonnormal_beat(cert):
    grid = {(row["m"], row["q"]): row for row in cert["grid"]}
    rows = []

    def g_coeffs(M, mu):
        a = [F(1)]
        for k in range(1, M + 1):
            a.append(a[-1] * (F(1, mu) + F(k - 1)) / F(k))
        return a

    for M in range(1, 7):
        for q in (4, 10, 100):
            r = q * q
            lo = max(1, (r**M) // M)
            hi = 2 * (r**M) // M + 100

            def ok(mu):
                a = g_coeffs(M, mu)
                return sum((a[k] * (r**k))**2 for k in range(1, M + 1)) <= F(1)

            while not ok(hi):
                hi *= 2
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if ok(mid):
                    hi = mid
                else:
                    lo = mid
            mu_s = lo if ok(lo) else hi
            if (M, q) == (4, 4):
                # Largest eigenvalue of the squared periodic symbol, scaled by q^2.
                coeff = g_coeffs(M, mu_s)
                c = coeff[M] * r**M
                trace = 2 + 2*c + sum((coeff[k] * r**k)**2 for k in range(1, M+1))
                def characteristic(x):
                    return x*x - trace*x + (1+c)**2
                lower, upper = (q*F(499696, 10**6))**2, (q*F(499697, 10**6))**2
                require(characteristic(lower) < 0 < characteristic(upper), "symbol bracket")
            W_strict = 2 * M * mu_s
            W_floor = grid[(M, q)]["floor19"]
            strict_beat = (W_strict * (10**19) < W_floor)
            if M >= 4:
                require(strict_beat, f"Expected strict beat at M={M}, q={q}")
            else:
                require(not strict_beat, f"Unexpected strict beat at M={M}, q={q}")
            rows.append({
                "M": M,
                "q": q,
                "mu_strict": mu_s,
                "W_strict": W_strict,
                "W_star_floor19": W_floor,
                "strict_beat_below_W_star": strict_beat,
            })
    return rows


# ---------------------------------------------------------------------------
# 4. Exact Discrete Integrality Walls (M=1 Bauer Vertices + All-M Schur-Cohn)
# ---------------------------------------------------------------------------
def verify_integrality_walls():
    # 4a. Enumerate all vertices of [-1, 1]^n cap {sum y_j = 0} for n = 2..9
    #     Verify max sum y_j^2 == 2 * (n // 2) identically!
    bauer_checks = []
    for n in range(2, 10):
        max_sq = 0
        # A vertex has at least n-1 coordinates in {-1, +1}; the remaining coordinate is -sum(others) in [-1, 1]
        for k_pos in range(n):  # count of +1 among the n-1 fixed coords
            k_neg = (n - 1) - k_pos
            rem = -(k_pos - k_neg)
            if -1 <= rem <= 1:
                sq = k_pos + k_neg + rem * rem
                if sq > max_sq:
                    max_sq = sq
        require(max_sq == 2 * (n // 2), f"Bauer vertex bound mismatch at n={n}")
        bauer_checks.append({"n": n, "max_sum_y_sq": max_sq, "two_floor_n_div_2": 2 * (n // 2)})

    # 4b. Exact algebraic Schur-Cohn identity for Q(z) = 1 + z^2 + ... + z^{2M} - g z^{2M+1}
    #     Test over exact Q[i] sample gamma = 3/5 + 1/5 i (|gamma|^2 = 2/5 < 1):
    #     Verify Q(z) + gamma * Q^*(z) has coeff z^{2M+1} == 0, z^{2M} == 1, z^0 == 1 - |gamma|^2!
    gr, gi = F(3, 5), F(1, 5)
    g_abs2 = gr * gr + gi * gi
    schur_checks = []
    for M in range(1, 7):
        # Q coeffs (re, im) for degrees 0..2M+1
        Q = [(F(1) if k % 2 == 0 else F(0), F(0)) for k in range(2 * M + 1)] + [(-gr, -gi)]
        # Q*(z) = z^{2M+1} conj(Q(1/conj(z))) => coeff k is conj(Q[2M+1-k])
        Qstar = [(Q[2 * M + 1 - k][0], -Q[2 * M + 1 - k][1]) for k in range(2 * M + 2)]
        # TQ = Q + gamma * Qstar
        TQ = []
        for k in range(2 * M + 2):
            ar, ai = Qstar[k]
            pr, pi = gr * ar - gi * ai, gr * ai + gi * ar
            TQ.append((Q[k][0] + pr, Q[k][1] + pi))
        require(TQ[2 * M + 1] == (F(0), F(0)), f"Schur degree drop failed M={M}")
        require(TQ[2 * M] == (F(1), F(0)), f"Schur leading coeff != 1 M={M}")
        require(TQ[0] == (F(1) - g_abs2, F(0)), f"Schur constant term mismatch M={M}")
        schur_checks.append({
            "M": M,
            "TQ_deg_2M_plus_1_zero": True,
            "TQ_leading_coeff": "1",
            "TQ_constant_term": str(F(1) - g_abs2),
        })

    return {"bauer_M1_vertices": bauer_checks, "schur_cohn_2M_plus_1": schur_checks}


def main():
    base_dir = Path.cwd()
    cert_path = base_dir / "FEJER_RIESZ_ISP_CERT.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    out = {
        "schema": "isp_companion_unlocks_cert.v1",
        "kms_quadrinomial_chebyshev_and_primal_weights": verify_kms_theorem(cert),
        "pure_Q_companion_blocks": verify_pure_Q_companions(),
        "nonnormal_companion_strict_beat": verify_nonnormal_beat(cert),
        "discrete_integrality_walls": verify_integrality_walls(),
    }
    raw = (json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    digest = sha256(raw).hexdigest()
    out_path = base_dir / "ISP_COMPANION_UNLOCKS_CERT.json"
    out_path.write_bytes(raw)
    print(json.dumps({"pass": True, "sha256": digest, "cert_file": out_path.name}, sort_keys=True))


if __name__ == "__main__":
    main()
