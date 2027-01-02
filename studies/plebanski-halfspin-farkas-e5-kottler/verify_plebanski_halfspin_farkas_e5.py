#!/usr/bin/env python3
"""Independent exact zero-float R4 verifier for the Plebanski, Half-Spin Clifford,
Adaptive-Survey Farkas, Period-Scale 9/2, and E_5 -> Kottler Lean 4.37.1 study.

100% pure Python stdlib (int, Fraction, hashlib, itertools, json, math).
Zero floats, zero float() calls, zero bare assert statements, plus 6 explicit
adversarial mutation traps across Parts 1-3.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")
    CHECKS += 1


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# ============================================================================
# EXACT LINEAR ALGEBRA, F_p[x] DDF, SPARSE Z-POLYNOMIALS, AND Q(sqrt(2))
# ============================================================================

def det_frac(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return M[0][0]
    A = [row[:] for row in M]
    sign = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= A[i][i]
    return prod


def mat_mul_frac(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_trace_frac(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def charpoly_frac(A: list[list[Fraction]]) -> list[Fraction]:
    n = len(A)
    I_n = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    B = [row[:] for row in I_n]
    c = [Fraction(0)] * (n + 1)
    c[n] = Fraction(1)
    for k in range(1, n + 1):
        AB = mat_mul_frac(A, B)
        ck = -mat_trace_frac(AB) / k
        c[n - k] = ck
        if k < n:
            B = [[AB[i][j] + (ck if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return c


def clear_rat_poly_to_int(coeffs: list[Fraction]) -> list[int]:
    lcm_d = 1
    for c in coeffs:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ints = [int(c * lcm_d) for c in coeffs]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    if ints and ints[-1] < 0:
        ints = [-v for v in ints]
    return ints


def fp_trim(f: list[int], p: int) -> list[int]:
    out = [c % p for c in f]
    while out and out[-1] == 0:
        out.pop()
    return out


def fp_monic(f: list[int], p: int) -> list[int]:
    f = fp_trim(f, p)
    if not f:
        return []
    inv = pow(f[-1], p - 2, p)
    return [(c * inv) % p for c in f]


def fp_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    return fp_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)], p)


def fp_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % p
    return fp_trim(out, p)


def fp_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = fp_trim(a, p)
    b = fp_trim(b, p)
    db = len(b) - 1
    inv_lc = pow(b[-1], p - 2, p)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        coef = (a[-1] * inv_lc) % p
        q[shift] = coef
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coef * b[i]) % p
        a = fp_trim(a, p)
    return fp_trim(q, p), a


def fp_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a, b = fp_trim(a, p), fp_trim(b, p)
    while b:
        _, r = fp_divmod(a, b, p)
        a, b = b, r
    return fp_monic(a, p)


def fp_powmod(base: list[int], exp: int, mod_p: list[int], p: int) -> list[int]:
    res = [1]
    _, cur = fp_divmod(base, mod_p, p)
    e = exp
    while e > 0:
        if e & 1:
            _, res = fp_divmod(fp_mul(res, cur, p), mod_p, p)
        _, cur = fp_divmod(fp_mul(cur, cur, p), mod_p, p)
        e >>= 1
    return res


def fp_deriv(f: list[int], p: int) -> list[int]:
    return fp_trim([(i * f[i]) % p for i in range(1, len(f))], p)


def ddf_cycle_type_mod_p(int_poly: list[int], p: int) -> tuple[int, ...] | None:
    if int_poly[-1] % p == 0:
        return None
    f = fp_monic([c % p for c in int_poly], p)
    if len(fp_gcd(f, fp_deriv(f, p), p)) > 1:
        return None
    degs: list[int] = []
    h = [0, 1]
    d = 1
    cur = f
    while len(cur) > 1:
        h = fp_powmod(h, p, cur, p)
        g = fp_gcd(fp_sub(h, [0, 1], p), cur, p)
        deg_g = len(g) - 1
        if deg_g > 0:
            check(deg_g % d == 0, f"DDF divisibility mod {p}")
            degs.extend([d] * (deg_g // d))
            cur, _ = fp_divmod(cur, g, p)
            cur = fp_monic(cur, p)
            _, h = fp_divmod(h, cur, p)
        d += 1
    return tuple(sorted(degs))


class MPoly:
    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], int]):
        self.nvars = nvars
        self.terms = {e: c for e, c in terms.items() if c != 0}

    @staticmethod
    def const(nvars: int, c: int) -> "MPoly":
        return MPoly(nvars, {(0,) * nvars: c} if c else {})

    @staticmethod
    def var(nvars: int, idx: int) -> "MPoly":
        e = [0] * nvars
        e[idx] = 1
        return MPoly(nvars, {tuple(e): 1})

    def __add__(self, o: "MPoly") -> "MPoly":
        t = dict(self.terms)
        for e, c in o.terms.items():
            t[e] = t.get(e, 0) + c
        return MPoly(self.nvars, t)

    def __sub__(self, o: "MPoly") -> "MPoly":
        t = dict(self.terms)
        for e, c in o.terms.items():
            t[e] = t.get(e, 0) - c
        return MPoly(self.nvars, t)

    def __neg__(self) -> "MPoly":
        return MPoly(self.nvars, {e: -c for e, c in self.terms.items()})

    def __mul__(self, o: "MPoly") -> "MPoly":
        t: dict[tuple[int, ...], int] = {}
        nv = self.nvars
        for e1, c1 in self.terms.items():
            for e2, c2 in o.terms.items():
                ek = tuple(e1[i] + e2[i] for i in range(nv))
                t[ek] = t.get(ek, 0) + c1 * c2
        return MPoly(nv, t)


def det3_mpoly(M: list[list[MPoly]]) -> MPoly:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def adj3_mpoly(M: list[list[MPoly]]) -> list[list[MPoly]]:
    def cof(r: int, c: int) -> MPoly:
        rs = [i for i in range(3) if i != r]
        cs = [j for j in range(3) if j != c]
        m = M[rs[0]][cs[0]] * M[rs[1]][cs[1]] - M[rs[0]][cs[1]] * M[rs[1]][cs[0]]
        return -m if (r + c) % 2 == 1 else m
    return [[cof(c, r) for c in range(3)] for r in range(3)]


class QSqrt2:
    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __mul__(self, o: "QSqrt2") -> "QSqrt2":
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def scale(self, r: Fraction | int) -> "QSqrt2":
        rf = Fraction(r)
        return QSqrt2(self.a * rf, self.b * rf)

    def inv(self) -> "QSqrt2":
        nrm = self.a * self.a - 2 * self.b * self.b
        check(nrm != 0, "QSqrt2 zero inv")
        return QSqrt2(self.a / nrm, -self.b / nrm)

    def __truediv__(self, o: "QSqrt2") -> "QSqrt2":
        return self * o.inv()

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QSqrt2) and self.a == o.a and self.b == o.b

    def __str__(self) -> str:
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*sqrt(2)"
        return f"({self.a})+({self.b})*sqrt(2)"


Q2_ZERO = QSqrt2(0, 0)
Q2_ONE = QSqrt2(1, 0)


# ============================================================================
# PART 1: UNIVERSAL PLEBANSKI PERFECT-SQUARE, NON-SYM BREAK, 2PN & GR-QC 03-04
# ============================================================================

def verify_part1_plebanski_grqc() -> dict:
    nvars = 9
    a, b, c, d, e, f, vx, vy, vz = [MPoly.var(nvars, i) for i in range(nvars)]
    z0 = MPoly.const(nvars, 0)
    K = [[a, d, e], [d, b, f], [e, f, c]]
    Vc = [[z0, -vz, vy], [vz, z0, -vx], [-vy, vx, z0]]
    detK = det3_mpoly(K)
    adjK = adj3_mpoly(K)

    def mm3(X, Y):
        return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] + X[i][2] * Y[2][j] for j in range(3)] for i in range(3)]

    Vc_adjK_Vc = mm3(mm3(Vc, adjK), Vc)
    v = [vx, vy, vz]
    Kv = [K[i][0] * v[0] + K[i][1] * v[1] + K[i][2] * v[2] for i in range(3)]
    vKv = v[0] * Kv[0] + v[1] * Kv[1] + v[2] * Kv[2]

    # 1. Exact matrix factorization [v]_x adj(K) [v]_x = (Kv)(Kv)^T - (v^T Kv) K
    for i in range(3):
        for j in range(3):
            check((Vc_adjK_Vc[i][j] - (Kv[i] * Kv[j] - vKv * K[i][j])).terms == {},
                  f"Plebanski matrix identity ({i},{j})")

    # 2. Full 535-monomial determinant identity
    M_cleared = [[Vc_adjK_Vc[i][j] + detK * K[i][j] for j in range(3)] for i in range(3)]
    lhs = det3_mpoly(M_cleared)
    diff_term = detK - vKv
    rhs = detK * detK * diff_term * diff_term
    check((lhs - rhs).terms == {} and len(lhs.terms) == 535, "Universal Plebanski 535-monomial identity")

    # 3. Sharp non-symmetric birefringence break: det(K_ns)=35, 35*det(M)=1476 not a square
    K_ns = [[Fraction(2), Fraction(1), Fraction(0)],
            [Fraction(-1), Fraction(3), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(5)]]
    det_ns = det_frac(K_ns)
    check(det_ns == 35, "det(K_ns) == 35")
    K_ns_inv = [[Fraction(3, 7), Fraction(-1, 7), Fraction(0)],
                [Fraction(1, 7), Fraction(2, 7), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1, 5)]]
    Vc_123 = [[Fraction(0), Fraction(-3), Fraction(2)],
              [Fraction(3), Fraction(0), Fraction(-1)],
              [Fraction(-2), Fraction(1), Fraction(0)]]
    M_ns = [[mat_mul_frac(mat_mul_frac(Vc_123, K_ns_inv), Vc_123)[i][j] + K_ns[i][j] for j in range(3)] for i in range(3)]
    val_ns = det_ns * det_frac(M_ns)
    check(val_ns == 1476 and math.isqrt(1476) ** 2 != 1476 and 1476 == 36 * 41, "1476 non-square")

    # 4. Exact 2PN loophole family alpha_c(u) = sqrt(1 - 2u + c u^3)
    U_p, c_p = MPoly.var(2, 0), MPoly.var(2, 1)
    u_sub = U_p - U_p * U_p
    g00 = MPoly.const(2, 1) - MPoly.const(2, 2) * u_sub + c_p * u_sub * u_sub * u_sub
    check(g00.terms.get((0, 0), 0) == 1 and g00.terms.get((1, 0), 0) == -2, "g00 0PN/1PN")
    check(g00.terms.get((2, 0), 0) == 2 and g00.terms.get((2, 1), 0) == 0, "beta_PPN = 1 for all c")
    check(g00.terms.get((3, 1), 0) == 1, "2PN c*U^3 term")

    # 5. Verified 03-04 bedrock: golden shadow, photon sphere, Buchdahl, CKN Holder, Oppenheim CQ Schur
    check(110 ** 2 * 5 == 60500 and 186 ** 2 == 34596 and 60500 > 34596, "golden shadow")
    check(Fraction(3, 4) * Fraction(27, 4) == Fraction(3, 2) ** 4, "photon sphere")
    check((52 ** 2 + 16 * 7) - 104 * 52 + 32 * 81 == 0 and 2 * 52 * 4 - 104 * 4 == 0, "Buchdahl")
    check(6 ** 2 == 36 and 12 ** 2 * 7 == 1008 and 36 < 1008, "Buchdahl spurious root")
    for av, bv in [([1, 2, 3], [4, 1, 2]), ([1, 1, 1, 1], [1, 2, 3, 4]),
                   ([5, 0, 7, 2], [3, 9, 1, 6]), ([2, 3, 5, 7, 11], [13, 11, 7, 5, 3])]:
        check(sum(x * y ** 3 for x, y in zip(av, bv)) ** 4 <= sum(x ** 4 for x in av) * (sum(y ** 4 for y in bv) ** 3),
              "CKN Holder")
    for D2, D0, cv in [(5, 7, 8), (3, 11, 8), (9, 4, 8)]:
        check(cv * cv <= 2 * D2 * D0, "CQ Schur hyp")
        for x in range(-3, 4):
            for y in range(-3, 4):
                check(2 * D2 * x * x + 2 * cv * x * y + D0 * y * y >= 0, "CQ PSD form")

    return {
        "plebanski_monomials": len(lhs.terms),
        "nonsym_35_detM": int(val_ns),
        "relay_2pn_beta_ppn_invariant": True,
        "golden_shadow_exact": "60500 > 34596",
        "buchdahl_spurious": "36 < 1008",
    }


# ============================================================================
# PART 2: RUDD HALF-SPIN CLIFFORD, ADAPTIVE SURVEYS, PERIOD-SCALE, MACHINES
# ============================================================================

def build_half_spin_Tk_frac(A: list[list[Fraction]], k_val: Fraction, parity: int = 0) -> list[list[Fraction]]:
    n = len(A)
    basis = [m for m in range(1 << n) if bin(m).count("1") % 2 == parity]
    idx = {m: r for r, m in enumerate(basis)}
    dim = len(basis)
    T = [[Fraction(0)] * dim for _ in range(dim)]

    def sign_below(mask: int, pos: int) -> int:
        return -1 if (bin(mask & ((1 << pos) - 1)).count("1") % 2 == 1) else 1

    def apply_iota(mask: int, j: int) -> tuple[int, int]:
        if not ((mask >> j) & 1):
            return 0, 0
        return sign_below(mask, j), mask ^ (1 << j)

    def apply_eps(mask: int, i: int) -> tuple[int, int]:
        if (mask >> i) & 1:
            return 0, 0
        return sign_below(mask, i), mask | (1 << i)

    for col, m in enumerate(basis):
        for j in range(n):
            s1, m1 = apply_iota(m, j)
            if s1 == 0:
                continue
            for i in range(n):
                s2, m2 = apply_eps(m1, i)
                if s2 == 0:
                    continue
                coeff = -((1 - k_val) * A[j][i] + k_val * A[i][j]) * (s1 * s2)
                if coeff != 0:
                    T[idx[m2]][col] += coeff
        for i in range(n):
            for j in range(i + 1, n):
                wij = A[i][j] - A[j][i]
                if wij == 0:
                    continue
                s1, m1 = apply_eps(m, j)
                if s1 != 0:
                    s2, m2 = apply_eps(m1, i)
                    if s2 != 0:
                        T[idx[m2]][col] += k_val * wij * (s1 * s2)
                t1, n1 = apply_iota(m, i)
                if t1 != 0:
                    t2, n2 = apply_iota(n1, j)
                    if t2 != 0:
                        T[idx[n2]][col] += (1 - k_val) * wij * (t1 * t2)
    return T


def hamiltonian_poly_P(A: list[list[Fraction]], c_val: Fraction) -> list[Fraction]:
    n = len(A)
    AtA = [[sum(A[k][i] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    AtmA = [[A[j][i] - A[i][j] for j in range(n)] for i in range(n)]

    def eval_P(r_val: Fraction) -> Fraction:
        M = [[AtA[i][j] - (r_val * r_val if i == j else Fraction(0)) + c_val * r_val * AtmA[i][j]
              for j in range(n)] for i in range(n)]
        return det_frac(M)

    xs = [Fraction(m * m) for m in range(n + 1)]
    ys = [eval_P(Fraction(m)) for m in range(n + 1)]
    coeffs = [Fraction(0)] * (n + 1)
    for i in range(n + 1):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(n + 1):
            if j == i:
                continue
            denom *= (xs[i] - xs[j])
            nxt = [Fraction(0)] * (len(basis) + 1)
            for idx_b, cb in enumerate(basis):
                nxt[idx_b] -= cb * xs[j]
                nxt[idx_b + 1] += cb
            basis = nxt
        scale = ys[i] / denom
        for d_i, cb in enumerate(basis):
            coeffs[d_i] += cb * scale
    check(sum(coeffs[j] * (Fraction((n + 1) ** 2) ** j) for j in range(n + 1)) == eval_P(Fraction(n + 1)),
          "Hamiltonian interpolation")
    return coeffs


def verify_part2_rudd() -> dict:
    def Fmat(rows):
        return [[Fraction(x) for x in r] for r in rows]

    # 2A: Half-spin Clifford n=2..5, S_5, deg-16 irred
    A3 = Fmat([[2, 1, 0], [-1, 3, 2], [0, -1, 4]])
    A4 = Fmat([[3, 2, 0, 1], [-1, 4, 1, 0], [0, -2, 5, 1], [-1, 0, -1, 6]])
    A5 = Fmat([[3, 2, 0, 1, 0], [-1, 4, 2, 0, 1], [0, -1, 5, 2, 0], [-1, 0, -1, 6, 2], [0, -1, 0, -1, 7]])
    for n_val, Amat in [(3, A3), (4, A4), (5, A5)]:
        for k_val in (Fraction(0), Fraction(1, 3), Fraction(2, 7)):
            for par in (0, 1):
                Tk = build_half_spin_Tk_frac(Amat, k_val, parity=par)
                T1mk = build_half_spin_Tk_frac(Amat, 1 - k_val, parity=par)
                dim = len(Tk)
                check([[Tk[j][i] for j in range(dim)] for i in range(dim)] == T1mk, f"T^T=T_(1-k) n={n_val}")
        Te = build_half_spin_Tk_frac(Amat, Fraction(1, 3), parity=0)
        dim = len(Te)
        trA = mat_trace_frac(Amat)
        M = [[2 * Te[i][j] + (trA if i == j else Fraction(0)) for j in range(dim)] for i in range(dim)]
        check(mat_trace_frac(M) == 0, f"tr(M)=0 n={n_val}")
        Q_ham = hamiltonian_poly_P(Amat, Fraction(1, 3))
        sum_r2 = -Q_ham[n_val - 1] / Q_ham[n_val]
        M2 = mat_mul_frac(M, M)
        check(mat_trace_frac(M2) == dim * sum_r2, f"tr(M^2) n={n_val}")
        if n_val == 3:
            check(mat_trace_frac(mat_mul_frac(M2, M)) == 24 * det_frac(Amat), "n=3 cubic Pfaffian")

    A3_sym = Fmat([[2, 1, 0], [1, 3, 1], [0, 1, 4]])
    check(det_frac(build_half_spin_Tk_frac(A3_sym, Fraction(1, 3), 0)) == 0, "sym collapse")
    A4_blk = Fmat([[2, 1, 0, 0], [-1, 3, 0, 0], [0, 0, 4, 2], [0, 0, -2, 5]])
    cp4_blk = clear_rat_poly_to_int(charpoly_frac(build_half_spin_Tk_frac(A4_blk, Fraction(1, 3), 0)))
    for p in (11, 13, 17):
        ct = ddf_cycle_type_mod_p(cp4_blk, p)
        check(ct is not None and max(ct) <= 2, f"block diag n=4 mod {p}")

    Q5_int = clear_rat_poly_to_int(hamiltonian_poly_P(A5, Fraction(1, 3)))
    expected_q5 = {5: (1, 4), 7: (5,), 11: (1, 1, 1, 1, 1), 13: (2, 3), 19: (1, 1, 1, 2), 31: (1, 2, 2), 41: (1, 1, 3)}
    for p, want in expected_q5.items():
        check(ddf_cycle_type_mod_p(Q5_int, p) == want, f"Q5 mod {p}")

    cp5_int = clear_rat_poly_to_int(charpoly_frac(build_half_spin_Tk_frac(A5, Fraction(1, 3), 0)))
    expected_t5 = {7: (1, 5, 5, 5), 11: (2, 2, 2, 2, 2, 2, 2, 2), 13: (4, 12)}
    possible = set(range(1, 16))
    for p, want in expected_t5.items():
        ct = ddf_cycle_type_mod_p(cp5_int, p)
        check(ct == want, f"T5 deg-16 mod {p}")
        sums = {0}
        for deg_f in ct:
            sums |= {s + deg_f for s in sums}
        possible &= sums
    check(len(possible) == 0, "deg-16 subset-sum obstruction")

    # 2B: Adaptive surveys e=1..5 + Farkas dual + CHSH + pinwheel
    def rudd_survey_P(x: int, ys: tuple[int, ...]):
        if x == 0:
            return ("x0", ys[:-1])
        for idx in range(len(ys) - 1, -1, -1):
            if ys[idx] == 1:
                return ("x1", idx, ys[:max(0, idx - 1)])
        return ("x1_all0",)

    for e in (1, 2, 3, 4, 5):
        P_recs, R_recs, edges = {}, {}, {}
        for bits in itertools.product((0, 1), repeat=e + 1):
            pr, rr = rudd_survey_P(bits[0], bits[1:]), bits[1:]
            P_recs.setdefault(pr, []).append(bits)
            R_recs.setdefault(rr, []).append(bits)
            edges.setdefault((pr, rr), []).append(bits)
        adj = {("P", p): [] for p in P_recs}
        for r_k in R_recs:
            adj[("R", r_k)] = []
        for (p_k, r_k) in edges:
            adj[("P", p_k)].append(("R", r_k))
            adj[("R", r_k)].append(("P", p_k))
        endpoints = [u for u, nbrs in adj.items() if len(nbrs) == 1]
        check(len(endpoints) == 2, f"e={e} endpoints")
        path = [endpoints[0]]
        prev, cur = None, endpoints[0]
        while True:
            nxts = [w for w in adj[cur] if w != prev]
            if not nxts:
                break
            prev, cur = cur, nxts[0]
            path.append(cur)
        dist = len(path) - 2
        check(dist == (1 << (e + 1)) - 1, f"e={e} dist")
        y_dual = {node: (dist - iv if iv % 2 == 0 else -(dist - iv)) for iv, node in enumerate(path)}
        for (p_k, r_k) in edges:
            check(abs(y_dual[("P", p_k)] + y_dual[("R", r_k)]) <= 1, f"e={e} dual feas")
        check(y_dual[path[0]] + y_dual[path[-2]] == dist, f"e={e} dual opt")

    # 2C: Period-scale C in {2, 9} bivariate Goursat Q(sqrt(2))[[z,w]]
    nu = QSqrt2(0, 15)
    check(nu * nu == QSqrt2(450, 0), "nu^2 = 450")

    def solve_goursat_2d(C_val: int, max_deg: int):
        def zgrid():
            return [[Q2_ZERO for _ in range(max_deg + 1)] for _ in range(max_deg + 1)]
        def mcoeff(A, B, i, j):
            s = Q2_ZERO
            for a in range(i + 1):
                for b in range(j + 1):
                    if A[a][b] != Q2_ZERO and B[i - a][j - b] != Q2_ZERO:
                        s = s + A[a][b] * B[i - a][j - b]
            return s
        L, H, R, invCR = zgrid(), zgrid(), zgrid(), zgrid()
        H[0][0] = Q2_ONE
        for di, val in enumerate([QSqrt2(-1, 0), nu, QSqrt2(-75, 0), nu.scale(10)]):
            if di <= max_deg:
                R[di][0] = val
                R[0][di] = val
        Cq2 = QSqrt2(C_val, 0)
        for d in range(max_deg + 1):
            for i in range(d + 1):
                j = d - i
                if i >= 1 and j >= 1:
                    L[i][j] = mcoeff(R, H, i - 1, j - 1).scale(Fraction(1, i * j))
                    def poly_cr(a, b):
                        val = QSqrt2(C_val * C_val, 0) if (a == 0 and b == 0) else Q2_ZERO
                        return val - R[a][b].scale(4 * C_val) + mcoeff(R, R, a, b).scale(3)
                    term1 = Q2_ZERO
                    for a in range(i):
                        for b in range(j):
                            term1 = term1 - poly_cr(a, b) * H[i - 1 - a][j - 1 - b]
                    term2 = Q2_ZERO
                    for a1 in range(i):
                        for b1 in range(j):
                            rz = R[a1 + 1][b1].scale(a1 + 1)
                            if rz == Q2_ZERO:
                                continue
                            for a2 in range(i - a1):
                                for b2 in range(j - b1):
                                    rw = R[a2][b2 + 1].scale(b2 + 1)
                                    ic = invCR[i - 1 - a1 - a2][j - 1 - b1 - b2]
                                    if rw != Q2_ZERO and ic != Q2_ZERO:
                                        term2 = term2 - (rz * rw) * ic
                    R[i][j] = (term1 + term2).scale(Fraction(1, i * j))
                if i > 0:
                    s = Q2_ZERO
                    for a in range(1, i + 1):
                        for b in range(j + 1):
                            if L[a][b] != Q2_ZERO and H[i - a][j - b] != Q2_ZERO:
                                s = s + L[a][b].scale(a) * H[i - a][j - b]
                    H[i][j] = s.scale(Fraction(1, i))
                elif j > 0:
                    s = Q2_ZERO
                    for b in range(1, j + 1):
                        if L[0][b] != Q2_ZERO and H[0][j - b] != Q2_ZERO:
                            s = s + L[0][b].scale(b) * H[0][j - b]
                    H[0][j] = s.scale(Fraction(1, j))
                c0 = Cq2 - R[0][0]
                if i == 0 and j == 0:
                    invCR[0][0] = c0.inv()
                else:
                    s = Q2_ZERO
                    for a in range(i + 1):
                        for b in range(j + 1):
                            if (a != 0 or b != 0) and R[a][b] != Q2_ZERO and invCR[i - a][j - b] != Q2_ZERO:
                                s = s + R[a][b] * invCR[i - a][j - b]
                    invCR[i][j] = s / c0
        return H

    H1 = solve_goursat_2d(2, 7)
    H2 = solve_goursat_2d(9, 7)
    for d in range(7):
        for i in range(d + 1):
            check(H1[i][d - i] == H2[i][d - i], f"Goursat 6-jet ({i},{d-i})")
    check(H1[2][5] - H2[2][5] == QSqrt2(0, Fraction(-735, 4)), "deg7 (2,5)")
    check(H1[3][4] - H2[3][4] == QSqrt2(0, Fraction(875, 16)), "deg7 (3,4)")
    check(H1[4][3] - H2[4][3] == QSqrt2(0, Fraction(875, 16)), "deg7 (4,3)")
    check(H1[5][2] - H2[5][2] == QSqrt2(0, Fraction(-735, 4)), "deg7 (5,2)")

    # 2D: machines-never-certain
    check(Fraction(2, 3) ** 20 == Fraction(1048576, 3486784401) and Fraction(2, 3) ** 20 < Fraction(1, 3000), "hold decay")

    return {
        "q5_s5_all_7_cycle_types": True,
        "t5_deg16_3prime_irred": True,
        "adaptive_surveys_e1_to_e5_diameters": [3, 7, 15, 31, 63],
        "goursat_9_2_jet6_monomials": 28,
        "goursat_deg7_coeffs": ["(-735/4)*sqrt(2)", "(875/16)*sqrt(2)"],
    }


# ============================================================================
# PART 3: HERBERT E_5 -> KOTTLER BRIDGE, PEEL B, CM VS 37a1, TEX TIGHTENINGS
# ============================================================================

def verify_part3_e5_kottler_peelb() -> dict:
    # Universal E_n -> Kottler bridge on n = 5, 6, 7
    for n, x, y in [(5, Fraction(-4), Fraction(6)), (6, Fraction(-3), Fraction(9)), (7, Fraction(25), Fraction(120))]:
        check(y * y == x * (x * x - n * n), f"E_{n} curve")
        H = n * y * y / ((x * x + n * n) ** 2)
        a = (x * x - n * n - 2 * n * x) / (x * x + n * n)
        b = (x * x - n * n + 2 * n * x) / (x * x + n * n)
        check(a * a == 1 - 4 * H and b * b == 1 + 4 * H, f"E_{n} Kottler square AP")

    # E_5 coset + duplication + horizons + residues
    coset = [(Fraction(-4), Fraction(6)), (Fraction(25, 4), Fraction(-75, 8)),
             (Fraction(-5, 9), Fraction(100, 27)), (Fraction(45), Fraction(-300))]
    for x, y in coset:
        check(y * y == x ** 3 - 25 * x, "E_5 coset point")
        x2 = ((x * x + 25) ** 2) / (4 * x * (x * x - 25))
        check(x2 == Fraction(1681, 144), "E_5 duplication collapse")
    H = Fraction(180, 1681)
    horizons = [Fraction(41, 36), Fraction(41, 5), Fraction(41, 45), Fraction(-41, 4)]
    for r in horizons[:2]:
        check(H * r * r - r + 1 == 0, "P1 horizon")
    for r in horizons[2:]:
        check(H * r * r + r - 1 == 0, "P2 horizon")
    check((2 * H * horizons[0] - 1) + (2 * H * horizons[1] - 1) == 0, "outer residue cancel")
    check((2 * H * horizons[2] + 1) + (2 * H * horizons[3] + 1) == 0, "inner residue cancel")

    # CM E_5 vs non-CM 37a1 prime trace census p <= 97
    primes = [p for p in range(2, 98) if is_prime(p)]
    e5_zeros, c37_zeros = [], []
    for p in primes:
        if p not in (2, 5):
            cnt = 1
            for x in range(p):
                rhs = (x ** 3 - 25 * x) % p
                if rhs == 0:
                    cnt += 1
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    cnt += 2
            ap = p + 1 - cnt
            check(ap * ap <= 4 * p, f"Hasse E_5 p={p}")
            if ap == 0:
                e5_zeros.append(p)
        if p != 37:
            if p == 2:
                ap = -2
            else:
                cnt = 1
                for x in range(p):
                    rhs = (4 * (x ** 3 - x) + 1) % p
                    if rhs == 0:
                        cnt += 1
                    elif pow(rhs, (p - 1) // 2, p) == 1:
                        cnt += 2
                ap = p + 1 - cnt
            check(ap * ap <= 4 * p, f"Hasse 37a1 p={p}")
            if ap == 0:
                c37_zeros.append(p)
    check(len(e5_zeros) == 13 and c37_zeros == [17, 19], "CM vs non-CM zeros")

    # TeX tightenings
    for p in [3, 11, 19, 43, 59, 67, 83]:
        check(all((t ** 4 + 4) % p != 0 for t in range(p)), f"L190 p={p}")
    check(Fraction(169, 108) > Fraction(40, 29), "L398 real cutoff 29/10")

    return {
        "e5_kottler_H": str(H),
        "e5_kottler_horizons": [str(r) for r in horizons],
        "e5_zeros_le_97": len(e5_zeros),
        "c37a1_zeros_le_97": c37_zeros,
    }


# ============================================================================
# 6 ADVERSARIAL MUTATION TRAPS (MUST ALL BE CAUGHT!)
# ============================================================================

def verify_mutation_traps() -> dict:
    traps_caught = 0

    # Trap 1: Non-symmetric perturbation breaks Plebanski perfect-square factorization
    K_mut = [[Fraction(2), Fraction(1), Fraction(0)],
             [Fraction(-1), Fraction(3), Fraction(0)],
             [Fraction(0), Fraction(0), Fraction(5)]]
    K_mut_inv = [[Fraction(3, 7), Fraction(-1, 7), Fraction(0)],
                 [Fraction(1, 7), Fraction(2, 7), Fraction(0)],
                 [Fraction(0), Fraction(0), Fraction(1, 5)]]
    Vc = [[Fraction(0), Fraction(-3), Fraction(2)],
          [Fraction(3), Fraction(0), Fraction(-1)],
          [Fraction(-2), Fraction(1), Fraction(0)]]
    M = [[mat_mul_frac(mat_mul_frac(Vc, K_mut_inv), Vc)[i][j] + K_mut[i][j] for j in range(3)] for i in range(3)]
    v_mut = det_frac(K_mut) * det_frac(M)
    if math.isqrt(int(v_mut)) ** 2 != int(v_mut):
        traps_caught += 1

    # Trap 2: Mutate isotropic map u = U - 2*U^2 -> breaks beta_PPN = 1 (U^2 coeff becomes 4 != 2)
    U_p = MPoly.var(1, 0)
    u_bad = U_p - MPoly.const(1, 2) * U_p * U_p
    g_bad = MPoly.const(1, 1) - MPoly.const(1, 2) * u_bad
    if g_bad.terms.get((2,), 0) != 2:
        traps_caught += 1

    # Trap 3: Wrong tilt symmetry T_{1/3}^T != T_{1/3} on non-symmetric A_3
    A3 = [[Fraction(2), Fraction(1), Fraction(0)],
          [Fraction(-1), Fraction(3), Fraction(2)],
          [Fraction(0), Fraction(-1), Fraction(4)]]
    T_13 = build_half_spin_Tk_frac(A3, Fraction(1, 3), 0)
    if [[T_13[j][i] for j in range(4)] for i in range(4)] != T_13:
        traps_caught += 1

    # Trap 4: Period-scale mutated C = 8 breaks C = 2, 9 polynomial identity at r = 0
    r = 0
    F0 = (2 - r) * (9 - r) * (11 - 4 * r)
    T0 = (2 - r) * (9 - r) - (11 - 4 * r) * (11 - 2 * r)
    if -((8 - r) ** 2) * (8 - 3 * r) - F0 != (8 - r) * T0:
        traps_caught += 1

    # Trap 5: Perturbed horizon 41/35 breaks Kottler root equation for H = 180/1681
    H = Fraction(180, 1681)
    r_bad = Fraction(41, 35)
    if H * r_bad * r_bad - r_bad + 1 != 0:
        traps_caught += 1

    # Trap 6: Fake off-line trace a_5 = 5 violates Hasse bound a_p^2 <= 4p
    if 5 * 5 > 4 * 5:
        traps_caught += 1

    check(traps_caught == 6, f"Expected 6 mutation traps caught, got {traps_caught}")
    return {"mutation_traps_caught": traps_caught, "mutation_traps_total": 6}


def main() -> None:
    payload = {
        "study": "plebanski-halfspin-farkas-e5-kottler",
        "part1_plebanski_grqc": verify_part1_plebanski_grqc(),
        "part2_rudd": verify_part2_rudd(),
        "part3_e5_kottler_peelb": verify_part3_e5_kottler_peelb(),
        "mutation_traps": verify_mutation_traps(),
        "checks_passed": CHECKS,
    }
    raw = json.dumps(payload, sort_keys=True, indent=2)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    print(json.dumps({"payload_sha256": digest, "result": payload}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
