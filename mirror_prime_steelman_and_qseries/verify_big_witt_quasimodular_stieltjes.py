#!/usr/bin/env python3
"""
Big-Witt, Quasimodular, False-Theta and Stieltjes-CF Unifier — Exact Pure-Stdlib Oracle
for lflowers01's 5 OEIS Lean 4 Portals (A161800, A355350, A377979, A289315, A278847).

Strictly exact int / Fraction arithmetic (zero floats, zero external packages,
zero bare asserts). Byte-identical across -I -B, -I -O -B, and -I -B -W error.
"""

from fractions import Fraction
import hashlib
import json
import math
import sys


class CheckLedger:
    def __init__(self):
        self.checks = []
        self.traps = []

    def check(self, name, cond, detail=""):
        ok = bool(cond)
        self.checks.append({"name": name, "ok": ok, "detail": detail})
        return ok

    def trap(self, name, detected_failure, detail=""):
        ok = bool(detected_failure)
        self.traps.append({"name": name, "ok": ok, "detail": detail})
        return ok


# ==============================================================================
# Core Exact Formal Power Series & Polynomial Ring Arithmetic (int / Fraction)
# ==============================================================================

def fps_mul(a, b, N):
    out = [Fraction(0)] * N
    la = min(len(a), N)
    lb = min(len(b), N)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, N - i)
        for j in range(lim):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


def fps_inv(a, N):
    if not a or a[0] == 0:
        raise ValueError("non-unit formal power series")
    out = [Fraction(0)] * N
    inv0 = Fraction(1) / a[0]
    out[0] = inv0
    la = min(len(a), N)
    for n in range(1, N):
        s = Fraction(0)
        lim = min(la, n + 1)
        for k in range(1, lim):
            ak = a[k]
            if ak != 0:
                s += ak * out[n - k]
        out[n] = -s * inv0
    return out


def fps_pow_int(a, e, N):
    if e < 0:
        a = fps_inv(a, N)
        e = -e
    res = [Fraction(0)] * N
    res[0] = Fraction(1)
    base = [a[i] if i < len(a) else Fraction(0) for i in range(N)]
    while e > 0:
        if e & 1:
            res = fps_mul(res, base, N)
        base = fps_mul(base, base, N)
        e >>= 1
    return res


def fps_log_deriv(f, N):
    fp = [Fraction(n) * f[n] for n in range(N)]
    return fps_mul(fp, fps_inv(f, N), N)


def fps_exp_from_c(c, N):
    E = [Fraction(0)] * N
    E[0] = Fraction(1)
    for n in range(1, N):
        s = Fraction(0)
        for k in range(1, n + 1):
            ck = c[k]
            if ck != 0:
                s += ck * E[n - k]
        E[n] = s / n
    return E


def fps_sub_qpow(f, m, N, sign=1):
    out = [Fraction(0)] * N
    for i in range(N):
        idx = i * m
        if idx >= N:
            break
        out[idx] = f[i] * (sign ** i)
    return out


def v_p(n, p):
    v = 0
    while n > 0 and n % p == 0:
        n //= p
        v += 1
    return v


def sigma_k_series(k, M):
    out = [Fraction(0)] * M
    for n in range(1, M):
        s = 0
        for d in range(1, n + 1):
            if n % d == 0:
                s += d ** k
        out[n] = Fraction(s)
    return out


def solve_linear_exact(basis, target, M_use):
    n_vars = len(basis)
    rows = [[basis[j][i] for j in range(n_vars)] + [target[i]] for i in range(M_use)]
    piv = 0
    for col in range(n_vars):
        r_idx = None
        for r in range(piv, len(rows)):
            if rows[r][col] != 0:
                r_idx = r
                break
        if r_idx is None:
            continue
        rows[piv], rows[r_idx] = rows[r_idx], rows[piv]
        div = rows[piv][col]
        rows[piv] = [v / div for v in rows[piv]]
        for r in range(len(rows)):
            if r != piv and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [rows[r][c] - fac * rows[piv][c] for c in range(n_vars + 1)]
        piv += 1
    sol = [rows[i][n_vars] for i in range(n_vars)]
    ok = all(
        sum(sol[j] * basis[j][i] for j in range(n_vars)) == target[i]
        for i in range(M_use)
    )
    return ok, sol


def is_prime(m):
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


# ==============================================================================
# MODULE 1: A161800 / A161804 — Universal Big-Witt Norm Product & Dual Towers
# ==============================================================================

def run_w1_big_witt_towers(L):
    N = 48

    def H_p(f, p):
        c = fps_log_deriv(f, N)
        ch = [Fraction(0)] * N
        for n in range(1, N):
            ch[n] = c[n] * (p ** (v_p(n, p) + 1))
        return fps_exp_from_c(ch, N)

    def Nm_m(f, m):
        c = fps_log_deriv(f, N)
        cn = [Fraction(0)] * N
        for n in range(m, N, m):
            cn[n] = m * c[n]
        return fps_exp_from_c(cn, N)

    # 1A. Universal Big-Witt Norm Product for arbitrary non-modular integer unit f
    f_arb = [Fraction(0)] * N
    f_arb[0] = Fraction(1)
    for i in range(1, N):
        f_arb[i] = Fraction(((i * i - 3 * i + 5) % 11) - 5)

    for p in (2, 3, 5):
        lhs = H_p(f_arb, p)
        rhs = fps_pow_int(f_arb, p, N)
        j = 1
        all_int_section = True
        while p ** j < N:
            nm = Nm_m(f_arb, p ** j)
            if not all(nm[n].denominator == 1 for n in range(N)):
                all_int_section = False
            if not all(nm[n] == 0 for n in range(N) if n % (p ** j) != 0):
                all_int_section = False
            rhs = fps_mul(rhs, fps_pow_int(nm, p - 1, N), N)
            j += 1
        L.check(
            f"W1_universal_norm_product_p{p}",
            lhs == rhs and all_int_section,
            f"H_{p}[f_arb] == f^p * prod Nm_{{p^j}}(f)^(p-1) to q^{N-1}",
        )

    # Verify k=2 p^2-section (9-section for p=3; 8-section at k=3 for p=2)
    nm3 = Nm_m(f_arb, 3)
    b3 = fps_mul(fps_pow_int(f_arb, 3, N), fps_pow_int(nm3, 2, N), N)
    g3_2 = fps_mul(H_p(f_arb, 3), fps_inv(b3, N), N)
    L.check(
        "W1_new_9section_p3_arbitrary_unit",
        all(g3_2[n].denominator == 1 for n in range(N))
        and all(g3_2[n] == 0 for n in range(N) if n % 9 != 0),
        "G_{3,2}(q^9) = H_3[f]/(f^3 Nm_3(f)^2) in 1 + q^9 Z[[q^9]]",
    )

    nm2 = Nm_m(f_arb, 2)
    nm4 = Nm_m(f_arb, 4)
    b2_3 = fps_mul(fps_pow_int(f_arb, 2, N), fps_mul(nm2, nm4, N), N)
    g2_3 = fps_mul(H_p(f_arb, 2), fps_inv(b2_3, N), N)
    L.check(
        "W1_new_8section_p2_arbitrary_unit",
        all(g2_3[n].denominator == 1 for n in range(N))
        and all(g2_3[n] == 0 for n in range(N) if n % 8 != 0),
        "G_{2,3}(q^8) = H_2[f]/(f^2 Nm_2(f) Nm_4(f)) in 1 + q^8 Z[[q^8]]",
    )

    # 1B. Standard Hecke-Witt Iterated Tower for psi(q), theta_3(q), and eta-prod(q)
    psi = [Fraction(0)] * N
    k = 0
    while k * (k + 1) // 2 < N:
        psi[k * (k + 1) // 2] = Fraction(1)
        k += 1

    theta3 = [Fraction(0)] * N
    theta3[0] = Fraction(1)
    k = 1
    while k * k < N:
        theta3[k * k] = Fraction(2)
        k += 1

    eta = [Fraction(0)] * N
    eta[0] = Fraction(1)
    for m in range(1, N):
        fac = [Fraction(0)] * N
        fac[0] = Fraction(1)
        fac[m] = Fraction(-1)
        eta = fps_mul(eta, fac, N)

    def hecke_tower(f, p):
        out = fps_pow_int(f, p, N)
        j = 1
        while p ** j < N:
            exp_j = (p * p - 1) * (p ** (j - 1))
            out = fps_mul(out, fps_pow_int(fps_sub_qpow(f, p ** j, N), exp_j, N), N)
            j += 1
        return out

    for name, f, primes in (
        ("eta", eta, (2, 3, 5)),
        ("psi", psi, (3, 5)),
        ("theta3", theta3, (3, 5)),
    ):
        for p in primes:
            L.check(
                f"W1_hecke_witt_tower_{name}_p{p}",
                H_p(f, p) == hecke_tower(f, p),
                f"H_{p}[{name}] == {name}^p * prod {name}(q^{{p^j}})^((p^2-1)p^(j-1))",
            )
            # Also verify exact Frobenius-Hecke identity Nm_p(f)(q^p) == f(q^p)^(p+1)/f(q^{p^2})
            nm_p = Nm_m(f, p)
            hecke_nm = fps_mul(
                fps_pow_int(fps_sub_qpow(f, p, N), p + 1, N),
                fps_pow_int(fps_sub_qpow(f, p * p, N), -1, N),
                N,
            )
            L.check(
                f"W1_frobenius_hecke_norm_{name}_p{p}",
                nm_p == hecke_nm,
                f"Nm_{p}({name})(q^{p}) == {name}(q^{p})^{p+1} / {name}(q^{p*p})",
            )

    # 1C. NEW p=2 Twisted Iterated psi-Tower for A161800 itself
    a161800 = H_p(psi, 2)
    # Check A161800 quadrasection vanishing a(4n+2)=a(4n+3)=0 AND Q_1 * theta_3 == Q_0 * Theta_2!
    a161800_ints = [int(x) for x in a161800[:16]]
    NQ = N // 4
    Q0 = [a161800[4 * n] for n in range(NQ)]
    Q1 = [a161800[4 * n + 1] for n in range(NQ)]
    Theta2 = [Fraction(0)] * NQ
    m = 0
    while m * (m + 1) < NQ:
        Theta2[m * (m + 1)] += Fraction(2)
        m += 1
    L.check(
        "W1_a161800_quadrasection_and_theta_ratio",
        all(a161800[n] == 0 for n in range(N) if n % 4 in (2, 3))
        and fps_mul(Q1, theta3[:NQ], NQ) == fps_mul(Q0, Theta2, NQ),
        f"a(4n+2)=a(4n+3)=0 and Q_1*theta_3==Q_0*Theta_2 to q^{NQ-1}; prefix={a161800_ints[:10]}",
    )

    # Verify Nm_2(psi)(q^2) = psi(q)*psi(-q) == psi(q^2)*psi(-q^2)^2 / psi(q^4)
    nm2_psi_direct = fps_mul(psi, fps_sub_qpow(psi, 1, N, -1), N)
    nm2_psi_twist = fps_mul(
        fps_sub_qpow(psi, 2, N, 1),
        fps_mul(
            fps_pow_int(fps_sub_qpow(psi, 2, N, -1), 2, N),
            fps_pow_int(fps_sub_qpow(psi, 4, N, 1), -1, N),
            N,
        ),
        N,
    )
    L.check(
        "W1_a161800_nm2_psi_twist_identity",
        nm2_psi_direct == nm2_psi_twist and Nm_m(psi, 2) == nm2_psi_direct,
        "psi(q)*psi(-q) == psi(q^2)*psi(-q^2)^2 / psi(q^4)",
    )

    # Full p=2 twisted psi-tower:
    # A161800(q) = psi(q)^2 * psi(q^2) * psi(-q^2)^2 * prod_{j>=2} psi(q^{2^j})^{2 - 2^{j-1}} psi(-q^{2^j})^{2^{j+1} - 2}
    tower_p2 = fps_pow_int(psi, 2, N)
    tower_p2 = fps_mul(tower_p2, fps_sub_qpow(psi, 2, N, 1), N)
    tower_p2 = fps_mul(tower_p2, fps_pow_int(fps_sub_qpow(psi, 2, N, -1), 2, N), N)
    j = 2
    while 2 ** j < N:
        tower_p2 = fps_mul(
            tower_p2,
            fps_pow_int(fps_sub_qpow(psi, 2 ** j, N, 1), 2 - (2 ** (j - 1)), N),
            N,
        )
        tower_p2 = fps_mul(
            tower_p2,
            fps_pow_int(fps_sub_qpow(psi, 2 ** j, N, -1), (2 ** (j + 1)) - 2, N),
            N,
        )
        j += 1
    L.check(
        "W1_a161800_p2_twisted_psi_tower",
        a161800 == tower_p2,
        f"exact A161800 p=2 psi(+-q^(2^j)) tower to q^{N-1}",
    )

    # 1D. Trap T1: Untwisted odd-p Hecke tower FAILS at p=2 for psi (2 | N)
    L.trap(
        "T1_a161800_untwisted_hecke_tower_fails_p2",
        H_p(psi, 2) != hecke_tower(psi, 2),
        "2 | level(psi) breaks untwisted T_2 Hecke tower",
    )

    # 1E. Trap T2: Dold 2-adic integrality criterion fails when c(1) mutated 4 -> 5
    c_psi = fps_log_deriv(psi, N)
    c_bad = [Fraction(0)] * N
    for n in range(1, N):
        v = v_p(n, 2)
        wt = 2 if v == 0 else (5 if v == 1 else 2 ** (v + 1))
        c_bad[n] = c_psi[n] * wt
    E_bad = fps_exp_from_c(c_bad, N)
    L.trap(
        "T2_dold_2adic_integrality_breaks_c1_eq_5",
        any(x.denominator != 1 for x in E_bad),
        f"first non-integral denom at c(1)=5: {[(i, str(x)) for i, x in enumerate(E_bad) if x.denominator != 1][:2]}",
    )

    return {"a161800_prefix": a161800_ints[:10]}


# ==============================================================================
# MODULE 2: A355350 / math0 A355360 — Jacobi-theta_1 Eisenstein & All-r Columns
# ==============================================================================

def run_w2_quasimodular_all_r(L):
    M = 20

    def S_j(j):
        res = [Fraction(0)] * M
        m = 0
        while m * (m + 1) // 2 < M:
            e = m * (m + 1) // 2
            cm = math.comb(m, j)
            cneg = ((-1) ** j) * math.comb(m + j, j)
            res[e] += ((-1) ** m) * (cm - cneg)
            m += 1
        return res

    S1 = S_j(1)
    P3 = fps_inv(S1, M)
    sig1 = sigma_k_series(1, M)
    sig3 = sigma_k_series(3, M)
    sig5 = sigma_k_series(5, M)
    sig7 = sigma_k_series(7, M)

    # 2A. Exact Jacobi-theta_1 logarithmic Eisenstein identity:
    # log(F(x, e^t) / (S1(x) * 2 sinh(t/2))) == -2 * sum_{r>=1} Sigma_{2r-1}(x) / (2r)! * t^{2r}
    C = []
    for r in range(5):
        arr = [Fraction(0)] * M
        m = 0
        while m * (m + 1) // 2 < M:
            e = m * (m + 1) // 2
            val = (
                Fraction(2 * ((-1) ** m))
                * (Fraction(2 * m + 1, 2) ** (2 * r + 1))
                / math.factorial(2 * r + 1)
            )
            arr[e] = val
            m += 1
        C.append(fps_mul(arr, P3, M))

    sinh_c = [Fraction(1, (4 ** r) * math.factorial(2 * r + 1)) for r in range(5)]
    Qt = [[Fraction(0)] * M for _ in range(5)]
    for r in range(5):
        acc = C[r][:]
        for k in range(1, r + 1):
            for i in range(M):
                acc[i] -= sinh_c[k] * Qt[r - k][i]
        Qt[r] = acc

    Log_t = [None] + [[Fraction(0)] * M for _ in range(4)]
    for r in range(1, 5):
        acc = [r * z for z in Qt[r]]
        for k in range(1, r):
            prod = fps_mul(Log_t[k], Qt[r - k], M)
            for i in range(M):
                acc[i] -= k * prod[i]
        Log_t[r] = [z / r for z in acc]

    sigs = {1: sig1, 3: sig3, 5: sig5, 7: sig7}
    for r in range(1, 5):
        expected = [Fraction(-2, math.factorial(2 * r)) * sigs[2 * r - 1][i] for i in range(M)]
        L.check(
            f"W2_jacobi_theta1_log_eisenstein_t{2*r}",
            Log_t[r] == expected,
            f"L_{2*r}(x) == (-2/{math.factorial(2*r)}) * Sigma_{2*r-1}(x) to x^{M-1}",
        )

    # Verify Ramanujan E_8 = E_4^2 => Sigma_7 == Sigma_3 + 120 * Sigma_3^2 (closure in Q[E_2, E_4, E_6])
    sig3_sq = fps_mul(sig3, sig3, M)
    L.check(
        "W2_ramanujan_E8_eq_E4sq_closure",
        all(sig7[i] == sig3[i] + 120 * sig3_sq[i] for i in range(M)),
        "Sigma_7 == Sigma_3 + 120 Sigma_3^2 (all Q_k^(r) live in Q[E_2, E_4, E_6])",
    )

    # 2B. Direct bivariate Lagrange Inversion vs Master Exponential Formula for k=1..7, r=-2..3
    S_all = [None] + [S_j(j) for j in range(1, 9)]

    def solve_Q_direct_bivariate(r, K_max):
        # Solve x y (1+U)^r = sum_{j>=1} S_j U^j for B_1..B_{K_max}, then Q_k = B_k / (x^k P_{3k})
        x_poly = [Fraction(0)] * M
        x_poly[1] = Fraction(1)
        B = [None] * (K_max + 1)
        for k in range(1, K_max + 1):
            lhs = [Fraction(0)] * M
            if k == 1:
                lhs = x_poly[:]
            else:
                U_pow = {0: {0: [Fraction(1)] + [Fraction(0)] * (M - 1)}}
                for m in range(1, k):
                    U_pow[m] = {}
                    for d in range(m, k):
                        acc = [Fraction(0)] * M
                        for a in range(1, d - m + 2):
                            if (d - a) in U_pow[m - 1]:
                                p = fps_mul(B[a], U_pow[m - 1][d - a], M)
                                for idx in range(M):
                                    acc[idx] += p[idx]
                        U_pow[m][d] = acc
                for m in range(1, k):
                    crm = Fraction(1)
                    for t in range(m):
                        crm *= (r - t)
                    crm /= math.factorial(m)
                    term = fps_mul(x_poly, U_pow[m][k - 1], M)
                    for idx in range(M):
                        lhs[idx] += crm * term[idx]
            nonlin = [Fraction(0)] * M
            if k >= 2:
                U_pow = {0: {0: [Fraction(1)] + [Fraction(0)] * (M - 1)}}
                for m in range(1, k + 1):
                    U_pow[m] = {}
                    for d in range(m, k + 1):
                        acc = [Fraction(0)] * M
                        for a in range(1, min(k - 1, d - m + 1) + 1):
                            if (d - a) in U_pow[m - 1]:
                                p = fps_mul(B[a], U_pow[m - 1][d - a], M)
                                for idx in range(M):
                                    acc[idx] += p[idx]
                        U_pow[m][d] = acc
                for j in range(2, k + 1):
                    term = fps_mul(S_all[j], U_pow[j][k], M)
                    for idx in range(M):
                        nonlin[idx] += term[idx]
            diff = [lhs[idx] - nonlin[idx] for idx in range(M)]
            B[k] = fps_mul(diff, P3, M)

        Q = {}
        for k in range(1, K_max + 1):
            Pk = fps_pow_int(P3, k, M)
            Bk_shift = B[k][k:] + [Fraction(0)] * k
            Q[k] = fps_mul(Bk_shift, fps_inv(Pk, M), M)[: M - k]
        return Q

    # Master formula: Q_k^(r)(x) = (1/k) * [t^{k-1}] e^{(kr + k/2 + 1)t} * (t/(2 sinh(t/2)))^k * exp(2k sum Sigma_{2m-1}/(2m)! t^{2m})
    def t_mul(A, B, D):
        res = [[Fraction(0)] * M for _ in range(D)]
        for i in range(D):
            for j in range(D - i):
                prod = fps_mul(A[i], B[j], M)
                for idx in range(M):
                    res[i + j][idx] += prod[idx]
        return res

    def t_exp(G, D):
        # G[0] = 0
        res = [[Fraction(0)] * M for _ in range(D)]
        res[0][0] = Fraction(1)
        for n in range(1, D):
            acc = [Fraction(0)] * M
            for j in range(1, n + 1):
                prod = fps_mul(G[j], res[n - j], M)
                for idx in range(M):
                    acc[idx] += j * prod[idx]
            res[n] = [z / n for z in acc]
        return res

    def Q_master(k, r, shift_delta=0):
        D = k
        # 1. scalar series in t: e^{(kr + k/2 + 1 + shift_delta) t} * (t / (2 sinh(t/2)))^k
        alpha = Fraction(2 * k * r + k + 2 + 2 * shift_delta, 2)
        exp_a = [alpha ** n / math.factorial(n) for n in range(D)]
        # 2 sinh(t/2)/t = sum_{j>=0} (1/4)^j / (2j+1)! t^{2j}
        s_den = [
            Fraction(1, (4 ** (n // 2)) * math.factorial(n + 1)) if n % 2 == 0 else Fraction(0)
            for n in range(D)
        ]
        # invert s_den as scalar series
        s_inv = [Fraction(0)] * D
        s_inv[0] = Fraction(1)
        for n in range(1, D):
            s_inv[n] = -sum(s_den[j] * s_inv[n - j] for j in range(1, n + 1))
        # raise s_inv to power k
        s_pow = [Fraction(0)] * D
        s_pow[0] = Fraction(1)
        for _ in range(k):
            nxt = [Fraction(0)] * D
            for i in range(D):
                for j in range(D - i):
                    nxt[i + j] += s_pow[i] * s_inv[j]
            s_pow = nxt
        # multiply exp_a * s_pow
        scalar_t = [Fraction(0)] * D
        for i in range(D):
            for j in range(D - i):
                scalar_t[i + j] += exp_a[i] * s_pow[j]

        # 2. Eisenstein exponential in t with coefficients in Q[[x]]
        G = [[Fraction(0)] * M for _ in range(D)]
        for m in range(1, (D // 2) + 1):
            deg_t = 2 * m
            if deg_t < D:
                fac = Fraction(2 * k, math.factorial(deg_t))
                G[deg_t] = [fac * sigs[2 * m - 1][idx] for idx in range(M)]
        E_t = t_exp(G, D)

        # 3. Extract (1/k) * [t^{k-1}] (scalar_t * E_t)
        out = [Fraction(0)] * M
        for i in range(D):
            c = scalar_t[i]
            if c == 0:
                continue
            row = E_t[k - 1 - i]
            for idx in range(M):
                out[idx] += c * row[idx]
        return [z / k for z in out]

    one = [Fraction(1)] + [Fraction(0)] * (M - 1)
    sig1_2 = fps_mul(sig1, sig1, M)
    sig1_3 = fps_mul(sig1_2, sig1, M)
    sig1_sig3 = fps_mul(sig1, sig3, M)
    basis_w4 = [one, sig1, sig1_2, sig3]
    basis_w6 = [one, sig1, sig1_2, sig3, sig1_3, sig1_sig3, sig5]

    all_master_ok = True
    all_fc_ok = True
    all_closed_formulas_ok = True
    q7_summary = {}

    for r in (-2, -1, 0, 1, 2, 3):
        Q_dir = solve_Q_direct_bivariate(r, 7)
        for k in range(1, 8):
            Qm = Q_master(k, r)[: M - k]
            if Qm != Q_dir[k]:
                all_master_ok = False
            # Fuss-Catalan weight-0 constant term: (1/k) * C((r+1)k, k-1)
            fc = Fraction(1)
            N_fc = (r + 1) * k
            for t in range(k - 1):
                fc *= (N_fc - t)
            fc /= math.factorial(k)
            if Q_dir[k][0] != fc:
                all_fc_ok = False

        # Explicit all-r closed formulas for k=3,4,5,6,7
        fc3 = Fraction((r + 1) * (3 * r + 2), 2)
        q3_exp = [fc3 * one[i] + sig1[i] for i in range(M - 3)]
        fc4 = Fraction((4 * r + 4) * (4 * r + 3) * (4 * r + 2), 24)
        q4_exp = [fc4 * one[i] + (4 * r + 3) * sig1[i] for i in range(M - 4)]
        fc5 = Fraction(
            (5 * r + 5) * (5 * r + 4) * (5 * r + 3) * (5 * r + 2), 120
        )
        c5_1 = Fraction(150 * r * r + 210 * r + 71, 12)
        q5_exp = [
            fc5 * one[i]
            + c5_1 * sig1[i]
            + Fraction(5, 2) * sig1_2[i]
            + Fraction(1, 12) * sig3[i]
            for i in range(M - 5)
        ]
        if Q_dir[3] != q3_exp or Q_dir[4] != q4_exp or Q_dir[5] != q5_exp:
            all_closed_formulas_ok = False

        ok6_w4, sol6 = solve_linear_exact(basis_w4, Q_dir[6], M - 6)
        ok7_w4, _ = solve_linear_exact(basis_w4, Q_dir[7], M - 7)
        ok7_w6, sol7 = solve_linear_exact(basis_w6, Q_dir[7], M - 7)
        L.check(
            f"W2_col6_w4_and_col7_w6_exact_r{r}",
            ok6_w4
            and (not ok7_w4)
            and ok7_w6
            and sol6[2] == Fraction(6 * (3 * r + 2))
            and sol6[3] == Fraction(3 * r + 2, 6)
            and sol7[4] == Fraction(49, 6)
            and sol7[5] == Fraction(7, 12)
            and sol7[6] == Fraction(1, 360),
            f"r={r}: Q6 top=({sol6[2]},{sol6[3]}), Q7 top=({sol7[4]},{sol7[5]},{sol7[6]})",
        )
        if r in (0, 1):
            q7_summary[f"r={r}"] = [str(s) for s in sol7]

    L.check(
        "W2_master_lagrange_formula_all_k1_7_r_m2_3",
        all_master_ok,
        "42 exact bivariate-vs-Eisenstein-exponential series matches",
    )
    L.check(
        "W2_fuss_catalan_weight0_all_k1_7_r_m2_3",
        all_fc_ok,
        "[x^0] Q_k^(r) == (1/k)*C((r+1)k, k-1) across all 42 (k,r) pairs",
    )
    L.check(
        "W2_explicit_all_r_closed_formulas_k3_4_5",
        all_closed_formulas_ok,
        "exact all-r formulas for Q_3^(r), Q_4^(r), Q_5^(r) incl. math0 A355360 (r=1)",
    )

    # Traps T3 & T4
    Q7_r0 = Q_master(7, 0)
    ok7_bad_w4, _ = solve_linear_exact(basis_w4, Q7_r0, M - 7)
    L.trap(
        "T3_a355350_Q7_fails_weight4_obstruction",
        not ok7_bad_w4,
        "Q_7^(0) strictly escapes weight <= 4 (explains Flowers F_7 det 1536)",
    )
    L.trap(
        "T4_a355350_master_formula_breaks_under_shift_mutation",
        Q_master(4, 1, shift_delta=-1)[:10] != Q_master(4, 1, shift_delta=0)[:10],
        "shifting e^{(kr+k/2+1)t} by -t breaks Q_4^(1)",
    )

    return {"Q7_weight6_basis_sols": q7_summary}


# ==============================================================================
# MODULE 3: A377979 — Dual Bisection, 2x2 Transfer & Companion Cutoff k=4
# ==============================================================================

def run_w3_false_theta_dual_bisection(L):
    D = 120

    def compute_R(a_step, eps, lim):
        res = [0] * lim
        invp = [0] * lim
        invp[0] = 1

        def div_1_plus_qk(arr, k):
            out = arr[:]
            for d in range(k, lim):
                out[d] -= out[d - k]
            return out

        m = 0
        for j in range(1, eps + 1):
            invp = div_1_plus_qk(invp, j)
            m += 1
        n = 0
        while a_step * n < lim:
            shift = a_step * n
            for d in range(lim - shift):
                res[d + shift] += invp[d]
            n += 1
            invp = div_1_plus_qk(invp, m + 1)
            invp = div_1_plus_qk(invp, m + 2)
            m += 2
        return res

    # Fine's pentagonal series G_0(X) = sum_{j>=0} X^{j(3j+1)/2} (1 - X^{2j+1})
    G0 = [0] * (2 * D)
    j = 0
    while j * (3 * j + 1) // 2 < 2 * D:
        e1 = j * (3 * j + 1) // 2
        e2 = e1 + 2 * j + 1
        G0[e1] += 1
        if e2 < 2 * D:
            G0[e2] -= 1
        j += 1

    Gs = [G0]
    for k in range(6):
        prev = Gs[-1]
        nxt = [0] * (2 * D)
        nxt[0] = 2
        s = 2 * k + 1
        for d in range(2 * D):
            nxt[d] -= prev[d]
            if d >= s:
                nxt[d] -= prev[d - s]
        Gs.append(nxt)

    # 3A. Universal 2x2 transfer matrix + 2nd-order companion recurrence
    transfer_ok = True
    rec2_ok = True
    R0_cache = {}
    R1_cache = {}
    for a in (1, 3, 5, 7, 9, 11):
        R0_cache[a] = compute_R(a, 0, D)
        R1_cache[a] = compute_R(a, 1, D)
    for a in (1, 3, 5, 7, 9):
        ok1 = all(
            (R1_cache[a + 2][d - 1] if d >= 1 else 0) == R0_cache[a][d] - R1_cache[a][d]
            for d in range(D)
        )
        ok2 = all(
            R0_cache[a + 2][d]
            == (2 if d == 0 else 0)
            - R0_cache[a][d]
            + (R1_cache[a][d - a] if d >= a else 0)
            for d in range(D)
        )
        if not (ok1 and ok2):
            transfer_ok = False
    for a in (1, 3, 5, 7):
        ok3 = all(
            (R1_cache[a + 4][d - 1] if d >= 1 else 0)
            == (2 if d == 0 else 0)
            - R1_cache[a + 2][d]
            - (R1_cache[a + 2][d - 1] if d >= 1 else 0)
            - R1_cache[a][d]
            + (R1_cache[a][d - a] if d >= a else 0)
            for d in range(D)
        )
        if not ok3:
            rec2_ok = False

    L.check("W3_universal_2x2_transfer_system", transfer_ok, "exact 2x2 transfer for a in {1,3,5,7,9}")
    L.check("W3_pure_2nd_order_companion_recurrence", rec2_ok, "exact 2nd-order R_{*,1} recurrence")

    # 3B. Dual Bisection Identity G_k(X) == R_{2k+1,0}(X^2) - X^{2k+1} R_{2k+1,1}(X^2)
    dual_ok = True
    for k in range(6):
        a = 2 * k + 1
        G_even = [Gs[k][2 * d] for d in range(D)]
        G_odd = [Gs[k][2 * d + 1] for d in range(D)]
        ok_e = G_even == R0_cache[a]
        ok_o = all(
            G_odd[d] == (-R1_cache[a][d - k] if d >= k else 0)
            for d in range(D)
        )
        if not (ok_e and ok_o):
            dual_ok = False
    L.check(
        "W3_dual_bisection_identity_k0_5",
        dual_ok,
        "G_k(X) == R_{2k+1,0}(X^2) - X^{2k+1} R_{2k+1,1}(X^2) for k=0..5",
    )

    # 3C. Global {-1, 0, 1} proof certificate for BOTH R_{2k+1,0} AND R_{2k+1,1} (0 <= k <= 3)
    # Check distinct subset sums of {1,3,...,2k-1} -> P_k has coeffs in {0,1} and deg(P_3)=9 < 10 pentagonal gap
    P_polys = [[1]]
    for k in range(1, 5):
        s = 2 * k - 1
        prev = P_polys[-1]
        nxt = [0] * (len(prev) + s)
        for i, c in enumerate(prev):
            nxt[i] += c
            nxt[i + s] += c
        P_polys.append(nxt)

    # Pentagonal exponents of G_0: e_{2j} = j(3j+1)/2, e_{2j+1} = j(3j+1)/2 + 2j + 1
    pent_exps = []
    for j in range(15):
        e_even = j * (3 * j + 1) // 2
        pent_exps.append(e_even)
        pent_exps.append(e_even + 2 * j + 1)
    min_same_sign_gap_from_e5 = min(
        pent_exps[r + 2] - pent_exps[r] for r in range(5, len(pent_exps) - 2)
    )
    deg_P3 = len(P_polys[3]) - 1
    all_k0_3_unit = all(
        all(abs(x) <= 1 for x in Gs[k][: 2 * D]) for k in range(4)
    )
    L.check(
        "W3_global_unit_dichotomy_both_eps0_and_eps1_k0_3",
        all(max(P_polys[k]) == 1 for k in range(4))
        and deg_P3 == 9
        and min_same_sign_gap_from_e5 == 10
        and deg_P3 < min_same_sign_gap_from_e5
        and all_k0_3_unit,
        "max(P_k)=1 (k<=3), deg(P_3)=9 < 10=min_gap(e_{r+2}-e_r, r>=5) => BOTH R_{2k+1,0} & R_{2k+1,1} in {-1,0,1} globally",
    )

    # 3D. Exact first collision 1+7=3+5=8 ([X^8] P_4 = 2) -> earliest non-unit failures
    first_r90 = next((d, R0_cache[9][d]) for d in range(D) if abs(R0_cache[9][d]) > 1)
    first_r91 = next((d, R1_cache[9][d]) for d in range(D) if abs(R1_cache[9][d]) > 1)
    L.check(
        "W3_exact_k4_collision_mechanism_d25_and_d67",
        P_polys[4][8] == 2
        and first_r91 == (25, 2)
        and first_r90 == (67, 2)
        and Gs[4][59] == -2
        and Gs[4][134] == 2
        and (51 in pent_exps and 126 in pent_exps),
        "[X^8]P_4=2 hits odd pent 51 (51+8=59 -> [q^25]R_{9,1}=2) and even pent 126 (126+8=134 -> [q^67]R_{9,0}=2)",
    )

    # Trap T5: k=4 breaks unit bound & even step a=2 breaks at [q^6]R_{2,0} = 2
    R20 = compute_R(2, 0, 30)
    L.trap(
        "T5_a377979_k4_and_even_step_a2_break_unit_bound",
        R1_cache[9][25] == 2 and R0_cache[9][67] == 2 and R20[6] == 2,
        "[q^25]R_{9,1}=2, [q^67]R_{9,0}=2, [q^6]R_{2,0}=2",
    )

    return {"first_r91": list(first_r91), "first_r90": list(first_r90)}


# ==============================================================================
# MODULE 4: A289315 — Cyclotomic Rational Collapse Mod Phi_m(q) & Hankel Jump
# ==============================================================================

def run_w4_cyclotomic_stieltjes(L):
    def poly_mod_phi(p, phi):
        deg = len(phi) - 1
        p = list(p)
        while len(p) >= len(phi):
            c0 = p.pop()
            if c0 != 0:
                off = len(p) - deg
                for i in range(deg):
                    p[off + i] -= c0 * phi[i]
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def test_sfrac_collapse(phi, m, a_poly, b_poly, c_poly, depth, T=12):
        def pmod(p):
            return poly_mod_phi(p, phi)

        def padd(u, v):
            ln = max(len(u), len(v))
            return pmod([
                (u[i] if i < len(u) else Fraction(0)) + (v[i] if i < len(v) else Fraction(0))
                for i in range(ln)
            ])

        def psub(u, v):
            ln = max(len(u), len(v))
            return pmod([
                (u[i] if i < len(u) else Fraction(0)) - (v[i] if i < len(v) else Fraction(0))
                for i in range(ln)
            ])

        def pmul(u, v):
            r = [Fraction(0)] * (len(u) + len(v) - 1)
            for i, x in enumerate(u):
                if x == 0:
                    continue
                for j, y in enumerate(v):
                    if y != 0:
                        r[i + j] += x * y
            return pmod(r)

        zero_R = [Fraction(0)]
        one_R = [Fraction(1)]
        q = pmod([Fraction(0), Fraction(1)])

        def qpow(k):
            r = one_R[:]
            for _ in range(k):
                r = pmul(r, q)
            return r

        def qint(n):
            r = zero_R[:]
            cur = one_R[:]
            for _ in range(n):
                r = padd(r, cur)
                cur = pmul(cur, q)
            return r

        def s_add(A, B):
            return [padd(A[i], B[i]) for i in range(T)]

        def s_mul(A, B):
            out = [zero_R[:] for _ in range(T)]
            for i in range(T):
                for j in range(T - i):
                    out[i + j] = padd(out[i + j], pmul(A[i], B[j]))
            return out

        def s_inv(A):
            out = [zero_R[:] for _ in range(T)]
            out[0] = one_R[:]
            for n in range(1, T):
                acc = zero_R[:]
                for k in range(1, n + 1):
                    acc = psub(acc, pmul(A[k], out[n - k]))
                out[n] = acc
            return out

        aR, bR, cR = pmod(a_poly), pmod(b_poly), pmod(c_poly)
        gf = [zero_R[:] for _ in range(T)]
        num_prod = one_R[:]
        basis = [zero_R[:] for _ in range(T)]
        basis[0] = one_R[:]
        for n in range(T):
            if n > 0:
                qi = qint(n)
                num_prod = pmul(num_prod, padd(aR, pmul(bR, qi)))
                shifted = [zero_R[:]] + basis[:-1]
                denom = [zero_R[:] for _ in range(T)]
                denom[0] = one_R[:]
                denom[1] = psub(zero_R, pmul(cR, qi))
                basis = s_mul(shifted, s_inv(denom))
            gf = s_add(gf, [pmul(num_prod, basis[d]) for d in range(T)])

        alphas = []
        for r in range(1, depth + 1):
            if r % 2 == 1:
                k = (r + 1) // 2
                alphas.append(pmul(qpow(k - 1), padd(aR, pmul(bR, qint(k)))))
            else:
                k = r // 2
                alphas.append(pmul(qint(k), padd(cR, pmul(bR, qpow(k)))))

        num, den = [one_R], [one_R]
        for al in reversed(alphas):
            al_t_num = [zero_R] + [pmul(al, x) for x in num]
            ln = max(len(den), len(al_t_num))
            new_den = [
                psub(
                    den[i] if i < len(den) else zero_R,
                    al_t_num[i] if i < len(al_t_num) else zero_R,
                )
                for i in range(ln)
            ]
            num, den = den, new_den

        num_s = [num[i] if i < len(num) else zero_R for i in range(T)]
        den_s = [den[i] if i < len(den) else zero_R for i in range(T)]
        rat_s = s_mul(num_s, s_inv(den_s))
        return gf == rat_s, num, den

    phis = (
        (2, [Fraction(1), Fraction(1)]),
        (3, [Fraction(1), Fraction(1), Fraction(1)]),
        (4, [Fraction(1), Fraction(0), Fraction(1)]),
        (5, [Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]),
        (6, [Fraction(1), Fraction(-1), Fraction(1)]),
    )

    # 4A. General 4-parameter collapse at depth 2m - 1 (a=2, b=3, c=5)
    for m, phi in phis:
        ok, num, den = test_sfrac_collapse(
            phi, m, [Fraction(2)], [Fraction(3)], [Fraction(5)], depth=2 * m - 1, T=12
        )
        L.check(
            f"W4_general_4param_collapse_Phi{m}",
            ok and len(num) - 1 == m - 1 and len(den) - 1 == m,
            f"depth 2m-1={2*m-1} exact rational deg=({len(num)-1},{len(den)-1}) mod Phi_{m}(q)",
        )

    # 4B. Fishburn (a=0, b=q-1, c=1-q) early collapse at depth 2m-2 with integer denominator (1-t)^m - (-t)^m!
    for m, phi in phis[:4]:
        ok_f, num_f, den_f = test_sfrac_collapse(
            phi,
            m,
            [Fraction(0)],
            [Fraction(-1), Fraction(1)],
            [Fraction(1), Fraction(-1)],
            depth=2 * m - 2,
            T=12,
        )
        exp_den = [[Fraction(((-1) ** j) * math.comb(m, j))] for j in range(m)]
        ok_ub, _, _ = test_sfrac_collapse(
            phi, m, [Fraction(0)], [Fraction(3)], [Fraction(1)], depth=2 * m - 2, T=12
        )
        L.check(
            f"W4_fishburn_integer_denom_and_fubini_Phi{m}",
            ok_f and den_f == exp_den and ok_ub,
            f"Fishburn Q_m(t)=(1-t)^m-(-t)^m exact integer denom & Fubini early collapse mod Phi_{m}(q)",
        )

    # 4C. Universal integer Fishburn recurrence mod Phi_m(B) across B in {2,3,4,5,7} (A005321, A289314, A289315)
    def fishburn_seq(B, N):
        res = [0] * N
        res[0] = 1
        basis = [0] * N
        basis[0] = 1
        num = 1
        for n in range(1, N):
            qi = (B ** n) - 1
            num *= qi
            nb = [0] + basis[:-1]
            for d in range(1, N):
                nb[d] -= qi * nb[d - 1]
            basis = nb
            for d in range(N):
                res[d] += num * basis[d]
        return res

    def eval_phi(m, B):
        if m == 2:
            return B + 1
        if m == 3:
            return B * B + B + 1
        if m == 4:
            return B * B + 1
        if m == 5:
            return B**4 + B**3 + B**2 + B + 1
        if m == 6:
            return B * B - B + 1
        raise ValueError(m)

    rec_ok = True
    seq_samples = {}
    for B in (2, 3, 4, 5, 7):
        F = fishburn_seq(B, 14)
        if B in (2, 3, 4):
            seq_samples[f"B={B}"] = F[:6]
        for m in (2, 3, 4, 5, 6):
            mod = eval_phi(m, B)
            for n in range(m, 14):
                val = sum(((-1) ** j) * math.comb(m, j) * F[n - j] for j in range(m))
                if val % mod != 0:
                    rec_ok = False
    L.check(
        "W4_universal_fishburn_congruence_recurrence_mod_Phi_m_B",
        rec_ok,
        "sum_{j=0}^{m-1} (-1)^j C(m,j) F_{n-j}(B) == 0 (mod Phi_m(B)) for B in {2,3,4,5,7}, m in {2..6}",
    )

    # 4D. Exact Hankel Phi_m-adic jump: Phi_m(B) nmid det H_m(B), Phi_m(B)^3 | det H_{m+1}(B)
    def exact_det_int(mat):
        # Bareiss exact integer determinant
        n = len(mat)
        M = [row[:] for row in mat]
        prev = 1
        for k in range(n - 1):
            if M[k][k] == 0:
                sw = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
                if sw is None:
                    return 0
                M[k], M[sw] = M[sw], M[k]
                # track sign via negating row
                M[k] = [-x for x in M[k]]
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    M[i][j] = (M[k][k] * M[i][j] - M[i][k] * M[k][j]) // prev
            prev = M[k][k]
        return M[n - 1][n - 1]

    hankel_ok = True
    for B, m in ((2, 3), (3, 4), (4, 4)):
        F = fishburn_seq(B, 2 * (m + 1))
        Hm = [[F[i + j] for j in range(m)] for i in range(m)]
        Hm1 = [[F[i + j] for j in range(m + 1)] for i in range(m + 1)]
        dm = exact_det_int(Hm)
        dm1 = exact_det_int(Hm1)
        mod = eval_phi(m, B)
        if (dm % mod == 0) or (dm1 % (mod ** 3) != 0):
            hankel_ok = False
    L.check(
        "W4_hankel_Phi_m_adic_cubic_jump",
        hankel_ok,
        "Phi_m(B) nmid det H_m(B) and Phi_m(B)^3 | det H_{m+1}(B) (incl. B=4, m=4, Phi_4(4)=17)",
    )

    # Traps T6 & T7
    F4 = fishburn_seq(4, 12)
    bad_mod_rem = sum(((-1) ** j) * math.comb(4, j) * F4[6 - j] for j in range(4)) % 19
    L.trap(
        "T6_fishburn_congruence_fails_non_cyclotomic_mod19",
        bad_mod_rem != 0,
        f"mod 19 != Phi_4(4)=17 gives nonzero remainder {bad_mod_rem}",
    )
    ok_early_bad, _, _ = test_sfrac_collapse(
        phis[2][1], 4, [Fraction(2)], [Fraction(3)], [Fraction(5)], depth=6, T=12
    )
    L.trap(
        "T7_nonzero_a_does_not_collapse_at_depth_2m_minus_2",
        not ok_early_bad,
        "a=2 requires depth 2m-1=7 (fails at depth 2m-2=6 mod Phi_4)",
    )

    return {"fishburn_samples": seq_samples}


# ==============================================================================
# MODULE 5: A278847 — Sharp Odd-Exponent Classification of per[i^s + d j^s]
# ==============================================================================

def run_w5_sharp_odd_permanent(L):
    def perm_pow_mod(s, d, n, mod):
        poly = [1]
        for j in range(1, n + 1):
            val = pow(j, s, mod)
            new_p = [0] * (len(poly) + 1)
            for k, c in enumerate(poly):
                new_p[k] = (new_p[k] + c) % mod
                new_p[k + 1] = (new_p[k + 1] + c * val) % mod
            poly = new_p
        fact = [1] * (n + 1)
        for k in range(1, n + 1):
            fact[k] = (fact[k - 1] * k) % mod
        tot = 0
        for k in range(n + 1):
            term = (fact[k] * fact[n - k]) % mod
            term = (term * pow(d, n - k, mod)) % mod
            term = (term * poly[k]) % mod
            term = (term * poly[n - k]) % mod
            tot = (tot + term) % mod
        return tot

    def prime_powers(m):
        res = []
        d = 2
        t = m
        while d * d <= t:
            if t % d == 0:
                a = 0
                while t % d == 0:
                    t //= d
                    a += 1
                res.append((d, a))
            d += 1
        if t > 1:
            res.append((t, 1))
        return res

    # 5A. Verify exact Legendre factorial-valuation threshold across all odd composites <= 135
    composites = [m for m in range(9, 136, 2) if not is_prime(m)]
    def min_vp_fact_pair(p, n):
        def vp_fact(x):
            s = 0
            pk = p
            while pk <= x:
                s += x // pk
                pk *= p
            return s
        return min(vp_fact(k) + vp_fact(n - k) for k in range(n + 1))

    shortfalls = []
    for m in composites:
        n = (m - 1) // 2
        for p, a in prime_powers(m):
            if min_vp_fact_pair(p, n) < a:
                shortfalls.append((m, p, a, m // (p ** a)))
    # Predicted shortfalls: ONLY (9,3,2,1), (25,5,2,1), and (3p, p, 1, 3) for prime p >= 5!
    pred_shortfalls = [(9, 3, 2, 1), (25, 5, 2, 1)] + [
        (3 * p, p, 1, 3) for p in range(5, 136 // 3 + 1) if is_prime(p)
    ]
    pred_shortfalls.sort()
    shortfalls.sort()
    L.check(
        "W5_legendre_factorial_shortfall_complete_set",
        shortfalls == pred_shortfalls,
        f"exact shortfall set count={len(shortfalls)} (only 9, 25, and 3p for prime p>=5)",
    )

    # 5B. Exact s=1 Two-Exception Theorem across ALL odd composites <= 135 + large prime squares 169
    s1_fails_d1 = [m for m in composites if perm_pow_mod(1, 1, (m - 1) // 2, m) != 0]
    s1_fails_d2 = [m for m in composites if perm_pow_mod(1, 2, (m - 1) // 2, m) != 0]
    s1_169 = perm_pow_mod(1, 1, 84, 169)
    L.check(
        "W5_s1_two_exception_theorem",
        s1_fails_d1 == [9, 25] and s1_fails_d2 == [9, 25] and s1_169 == 0,
        "for s=1, ONLY odd composites 9 and 25 fail (up to 135 + 169)",
    )

    # 5C. Exact d-divisibility rescue at m=9 (iff 3|d) and m=25 (iff 5|d)
    m9_zero_d = [d for d in range(9) if perm_pow_mod(1, d, 4, 9) == 0]
    m25_zero_d = [d for d in range(25) if perm_pow_mod(1, d, 12, 25) == 0]
    L.check(
        "W5_s1_m9_m25_exact_d_divisibility_law",
        m9_zero_d == [0, 3, 6] and m25_zero_d == [0, 5, 10, 15, 20],
        "s=1: 9|per iff 3|d; 25|per iff 5|d",
    )

    # 5D. Exact general odd-s failure characterization {9, 25} U {3p : p>=7 prime, gcd(s, p-1) >= 3}
    odd_summary = {}
    for s in (3, 5, 7):
        actual = [m for m in composites if perm_pow_mod(s, 1, (m - 1) // 2, m) != 0]
        predicted = sorted(
            [9, 25]
            + [
                3 * p
                for p in range(7, 136 // 3 + 1)
                if is_prime(p) and math.gcd(s, p - 1) >= 3
            ]
        )
        odd_summary[f"s={s}"] = actual
        L.check(
            f"W5_odd_exponent_exact_exception_law_s{s}",
            actual == predicted,
            f"s={s}: actual == predicted == {actual}",
        )

    # 5E. Even-exponent universality (s in {2, 4, 6}: zero composite exceptions)
    even_ok = all(
        perm_pow_mod(s, d, (m - 1) // 2, m) == 0
        for s in (2, 4, 6)
        for d in (1, 2)
        for m in composites[:12]
    )
    L.check("W5_even_exponent_universality_s2_4_6", even_ok, "0 exceptions for even s in {2,4,6}")

    # Trap T8: s=3 fails at m=21 (gcd(3,6)=3), s=1 fails at m=9 & 25, prime m=7 fails at s=2, d=1
    L.trap(
        "T8_a278847_odd_exceptions_and_prime_nondivisibility",
        perm_pow_mod(3, 1, 10, 21) != 0
        and perm_pow_mod(1, 1, 4, 9) != 0
        and perm_pow_mod(1, 1, 12, 25) != 0
        and perm_pow_mod(2, 1, 3, 7) != 0,
        "odd s=3 fails m=21; s=1 fails m=9,25; prime m=7 fails s=2,d=1",
    )

    return {"odd_s_exceptions_le_135": odd_summary}


def main():
    L = CheckLedger()
    s1 = run_w1_big_witt_towers(L)
    s2 = run_w2_quasimodular_all_r(L)
    s3 = run_w3_false_theta_dual_bisection(L)
    s4 = run_w4_cyclotomic_stieltjes(L)
    s5 = run_w5_sharp_odd_permanent(L)

    n_checks = len(L.checks)
    n_checks_pass = sum(1 for c in L.checks if c["ok"])
    n_traps = len(L.traps)
    n_traps_pass = sum(1 for t in L.traps if t["ok"])

    payload = {
        "schema": "big_witt_quasimodular_stieltjes_unifier_v1",
        "checks_passed": n_checks_pass,
        "checks_total": n_checks,
        "traps_passed": n_traps_pass,
        "traps_total": n_traps,
        "failed_checks": [c for c in L.checks if not c["ok"]],
        "failed_traps": [t for t in L.traps if not t["ok"]],
        "summaries": {
            "W1": s1,
            "W2": s2,
            "W3": s3,
            "W4": s4,
            "W5": s5,
        },
        "check_names": [c["name"] for c in L.checks],
        "trap_names": [t["name"] for t in L.traps],
    }
    raw_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()[:12]
    out = {
        "status": "PASS" if (n_checks_pass == n_checks and n_traps_pass == n_traps) else "FAIL",
        "checks": f"{n_checks_pass}/{n_checks}",
        "traps": f"{n_traps_pass}/{n_traps}",
        "payload_sha256_12": payload_sha,
        "failed_checks": payload["failed_checks"],
        "failed_traps": payload["failed_traps"],
        "summaries": payload["summaries"],
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    return 0 if out["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
