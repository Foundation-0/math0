#!/usr/bin/env python3
"""Standalone exact Python verifier for the Sym^5(176c2) l=29 Selmer/Sha
dimension forcing ledger and qutrit AME(4,3) leakage barriers.

Properties:
  - Python 3 standard library only (fractions.Fraction and int; no floats).
  - Zero bare assert statements (safe under -I -B, -I -O -B, and -I -B -W error).
  - Outward-rounded rational interval arithmetic for log and pi bounds.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import comb
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# 1. Outward-rounded exact Fraction interval arithmetic
# ============================================================================
GRID = 10**28


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def ceil_frac(x: Fraction) -> int:
    return -((-x.numerator) // x.denominator)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction | int, hi: Fraction | int | None = None) -> None:
        a = Fraction(lo)
        b = a if hi is None else Fraction(hi)
        require(a <= b, f"invalid interval [{a}, {b}]")
        self.lo = Fraction(floor_frac(a * GRID), GRID)
        self.hi = Fraction(ceil_frac(b * GRID), GRID)

    @staticmethod
    def wrap(x: Interval | Fraction | int) -> Interval:
        return x if isinstance(x, Interval) else Interval(x)

    def __neg__(self) -> Interval:
        return Interval(-self.hi, -self.lo)

    def __add__(self, other: Interval | Fraction | int) -> Interval:
        o = Interval.wrap(other)
        return Interval(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __sub__(self, other: Interval | Fraction | int) -> Interval:
        o = Interval.wrap(other)
        return Interval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: Interval | Fraction | int) -> Interval:
        o = Interval.wrap(other)
        return Interval(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, other: Interval | Fraction | int) -> Interval:
        o = Interval.wrap(other)
        prods = (
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        )
        return Interval(min(prods), max(prods))

    __rmul__ = __mul__

    def __truediv__(self, other: Interval | Fraction | int) -> Interval:
        o = Interval.wrap(other)
        require(o.lo > 0 or o.hi < 0, "division by interval containing zero")
        return self * Interval(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)

    def __rtruediv__(self, other: Interval | Fraction | int) -> Interval:
        return Interval.wrap(other) / self

    def millionths(self) -> list[int]:
        return [floor_frac(self.lo * 10**6), ceil_frac(self.hi * 10**6)]


def atanh_interval(u: Fraction, terms: int = 40) -> Interval:
    require(Fraction(0) <= u <= Fraction(1, 3), "atanh arg out of [0, 1/3]")
    s = Fraction(0)
    p = u
    u2 = u * u
    for k in range(terms):
        s += p / (2 * k + 1)
        p *= u2
    rem = p / ((2 * terms + 1) * (Fraction(1) - u2))
    return Interval(s, s + rem)


def atan_interval(u: Fraction, terms: int = 40) -> Interval:
    require(Fraction(0) <= u <= Fraction(1, 5), "atan arg out of [0, 1/5]")
    s = Fraction(0)
    p = u
    u2 = u * u
    for k in range(terms):
        if k % 2 == 0:
            s += p / (2 * k + 1)
        else:
            s -= p / (2 * k + 1)
        p *= u2
    rem = p / (2 * terms + 1)
    return Interval(s - rem, s + rem)


LN2 = Interval(2) * atanh_interval(Fraction(1, 3), terms=45)
PI_IV = Interval(16) * atan_interval(Fraction(1, 5), terms=45) - Interval(4) * atan_interval(Fraction(1, 239), terms=15)


def ln_exact(x: Fraction | int) -> Interval:
    q = Fraction(x)
    require(q > 0, "ln of non-positive")
    k = q.numerator.bit_length() - q.denominator.bit_length()
    m = q * (Fraction(2) ** (-k))
    while m < 1:
        m *= 2
        k -= 1
    while m >= 2:
        m /= 2
        k += 1
    require(Fraction(1) <= m < Fraction(2), "mantissa reduction failed")
    u = (m - 1) / (m + 1)
    return Interval(k) * LN2 + Interval(2) * atanh_interval(u, terms=45)


# ============================================================================
# 2. Exact F_p and Q linear algebra helpers
# ============================================================================
def rank_mod_p(matrix: list[list[int]], p: int) -> int:
    if not matrix or not matrix[0]:
        return 0
    rows = [[v % p for v in r] for r in matrix]
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        for j in range(c, ncols):
            rows[r][j] = (rows[r][j] * inv) % p
        for i in range(r + 1, len(rows)):
            fac = rows[i][c]
            if fac:
                for j in range(c, ncols):
                    rows[i][j] = (rows[i][j] - fac * rows[r][j]) % p
        r += 1
    return r


def rank_fraction(rows: list[list[Fraction]]) -> int:
    if not rows or not rows[0]:
        return 0
    mat = [list(r) for r in rows]
    ncols = len(mat[0])
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        piv_val = mat[r][c]
        for j in range(c, ncols):
            mat[r][j] /= piv_val
        for i in range(r + 1, len(mat)):
            fac = mat[i][c]
            if fac != 0:
                for j in range(c, ncols):
                    mat[i][j] -= fac * mat[r][j]
        r += 1
    return r


# ============================================================================
# 3. Verification A: Qutrit AME(4,3) exact 8/27 minimax and >127/500 barrier
# ============================================================================
def verify_qutrit_ame_and_edges() -> dict:
    choi = [(x, y, (x + y) % 3, (x - y) % 3) for x in range(3) for y in range(3)]
    require(len(choi) == 9, "AME(4,3) Choi must have 9 terms")
    for a in range(4):
        for b in range(a + 1, 4):
            proj = {(t[a], t[b]) for t in choi}
            require(len(proj) == 9, f"pair ({a},{b}) not bijective")

    f_vec = (1, 1, -2)
    exponents: list[list[int]] = []
    for x in range(3):
        row = []
        for y in range(3):
            u = (x + y) % 3
            v = (x - y) % 3
            val = f_vec[y] + f_vec[(u - 1) % 3] + f_vec[(1 - v) % 3]
            expected = 3 * f_vec[y] if x == 1 else 0
            require(val == expected, f"diagonal phase mismatch at x={x}, y={y}")
            row.append(val)
        exponents.append(row)

    endpoints = [sorted({e % 9 for e in row}) for row in exponents]
    require(endpoints == [[0], [3], [0]], f"bad diagonal endpoints {endpoints}")

    hist: dict[int, int] = {}
    for row in exponents:
        for e1 in row:
            for e2 in row:
                d = e1 - e2
                hist[d] = hist.get(d, 0) + 1
    require(hist == {0: 23, 9: 2, -9: 2}, f"unexpected Laurent histogram {hist}")
    peak_diag = Fraction(1) - Fraction(hist[0] - hist[9] - hist[-9], 27)
    require(peak_diag == Fraction(8, 27), f"diagonal peak {peak_diag} != 8/27")

    min_diag_lower = Fraction(1) - Fraction(1 + 9 + 9, 27)
    require(min_diag_lower == Fraction(8, 27), "SU(3) lower bound mismatch")

    even_perms = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    odd_perms = [(0, 2, 1), (2, 1, 0), (1, 0, 2)]
    for ep in even_perms:
        for op in odd_perms:
            overlap = sum(1 for i in range(3) if ep[i] == op[i])
            require(overlap == 1, f"even/odd overlap != 1 for {ep}, {op}")

    zero_sum = [(a, b, -a - b) for a in range(-3, 4) for b in range(-3, 4)]
    for grp in (even_perms, odd_perms):
        for u in zero_sum:
            nu = sum(x * x for x in u)
            for v in [(1, -1, 0), (0, 1, -1), (2, -1, -1), (3, -2, -1)]:
                nv = sum(x * x for x in v)
                lhs = 2 * sum(sum(u[i] * v[s[i]] for i in range(3)) ** 2 for s in grp)
                require(lhs == 3 * nu * nv, "cyclic frame identity failed")

    p_bar = Fraction(1, 5)
    H = Fraction(581, 1000)
    k_coeff = Fraction(42, 100)
    D = Fraction(303, 400)
    r = Fraction(8, 3)
    A = Fraction(339, 500)

    simplex_rhs = Fraction(3) * p_bar * (Fraction(2) + Fraction(1) / (Fraction(1) - Fraction(3) * p_bar)) / Fraction(8)
    require(simplex_rhs == Fraction(27, 80) and simplex_rhs < H * H, "simplex H bound failed")
    require((H + (H / 3) ** 3) ** 2 < Fraction(2) * k_coeff * k_coeff, "cubic multiplier k bound failed")

    prod_sqrt = Fraction(8, 125)
    require((p_bar * (Fraction(1) - p_bar)) ** 3 == prod_sqrt * prod_sqrt, "8/125 identity failed")
    d2_bound = (Fraction(1) - p_bar) ** 3 + p_bar ** 3 + Fraction(2) * k_coeff * prod_sqrt
    require(d2_bound < D * D, f"scalar cap D failed: {d2_bound} vs {D*D}")

    A_sq_exact = (Fraction(1) - r ** (-3)) ** 2 * (Fraction(1) - p_bar) ** 3
    require(A_sq_exact < A * A, "A upper bound failed")
    B_sq = (r ** (-4)) * (Fraction(1) - p_bar + r * r * p_bar) ** 3
    require(B_sq == Fraction(125, 576), f"B^2 = {B_sq} != 125/576")

    mono_ceil = A / (Fraction(1) - r ** (-2))
    require(mono_ceil == Fraction(5424, 6875), f"mono_ceil = {mono_ceil}")
    require(A < D < mono_ceil, "monotonicity window failed")

    lower_exact = Fraction(1) - D * D - B_sq + r * r * (D - A) ** 2
    require(lower_exact == Fraction(9148459, 36000000), f"exact lower bound {lower_exact} mismatch")
    require(Fraction(1, 4) < Fraction(127, 500) < lower_exact < Fraction(8, 27), "chain inequality failed")

    eta_ref = Fraction(1, 42)
    require((21 * eta_ref) ** 2 == Fraction(1, 4) < Fraction(127, 500), "polar threshold check failed")

    def projective_lie_dim(q: int, code_words: list[dict[tuple[int, ...], int]]) -> int:
        n = len(next(iter(code_words[0])))
        k = len(code_words)
        norms = [sum(v * v for v in w.values()) for w in code_words]
        states = [()]
        for _ in range(n):
            states = [s + (d,) for s in states for d in range(q)]
        st_idx = {s: idx for idx, s in enumerate(states)}
        dim_h = len(states)

        def act_unit(site: int, a: int, b: int) -> tuple[list[Fraction], list[Fraction]]:
            off: list[Fraction] = []
            diag: list[Fraction] = []
            for w in code_words:
                img: dict[tuple[int, ...], Fraction] = {}
                for s, c in w.items():
                    if s[site] == b:
                        ns = s[:site] + (a,) + s[site + 1 :]
                        img[ns] = img.get(ns, Fraction(0)) + Fraction(c)
                proj_coeffs: list[Fraction] = []
                for rw, rn in zip(code_words, norms):
                    ip = sum(Fraction(rv) * img.get(rs, Fraction(0)) for rs, rv in rw.items())
                    coeff = ip / Fraction(rn)
                    proj_coeffs.append(coeff)
                    for rs, rv in rw.items():
                        img[rs] = img.get(rs, Fraction(0)) - coeff * Fraction(rv)
                diag.extend(proj_coeffs)
                vec = [Fraction(0)] * dim_h
                for rs, rv in img.items():
                    if rv != 0:
                        vec[st_idx[rs]] = rv
                off.extend(vec)
            d0 = diag[0]
            for m in range(k):
                diag[m * (k + 1)] -= d0
            return off, diag

        cross_rows: list[list[Fraction]] = []
        aug_rows: list[list[Fraction]] = []
        for site in range(n):
            for a in range(q):
                for b in range(q):
                    o1, d1 = act_unit(site, a, b)
                    o2, _ = act_unit(site, b, a)
                    cross_rows.append(o1 + o2)
                    aug_rows.append(o1 + o2 + d1)
        return rank_fraction(aug_rows) - rank_fraction(cross_rows)

    ame_words = [{(y, (x + y) % 3, (x - y) % 3): 1 for y in range(3)} for x in range(3)]
    four_bits = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]
    code_specs = {
        "two_free_qubits": (2, [{(a, b): 1} for a in (0, 1) for b in (0, 1)], 6),
        "two_qubit_subcode": (2, [{(0, 0): 1, (1, 1): 2}, {(0, 1): 1, (1, 0): 3}], 0),
        "four_free_qubits": (2, [{s: 1} for s in four_bits], 12),
        "four_rep_pairs": (2, [{(a, a, b, b): 1} for a in (0, 1) for b in (0, 1)], 2),
        "four_422": (
            2,
            [{s: 1, tuple(1 - bit for bit in s): 1} for s in four_bits if s[0] == 0 and sum(s) % 2 == 0],
            0,
        ),
        "AME_4_3": (3, ame_words, 0),
    }
    lie_dims: dict[str, int] = {}
    for name, (q, words, exp) in code_specs.items():
        got = projective_lie_dim(q, words)
        require(got == exp, f"Lie dim mismatch for {name}: got {got}, expected {exp}")
        lie_dims[name] = got

    return {
        "diagonal_minimax": str(peak_diag),
        "unrestricted_lower_exact": str(lower_exact),
        "strict_chain": "1/4 < 127/500 < 9148459/36000000 < 8/27",
        "projective_lie_dims": lie_dims,
    }


# ============================================================================
# 4. Verification B: Local duality (58, 0) model and F_29 tail decomposition
# ============================================================================
def verify_local_duality_and_tail() -> dict:
    p = 29
    basis = [[1 if i == j else 0 for j in range(10)] for i in range(10)]
    e = basis[:5]
    f = basis[5:]

    def sym_pair(x: list[int], y: list[int]) -> int:
        return sum(x[i] * y[i + 5] + x[i + 5] * y[i] for i in range(5)) % p

    def is_lagrangian(rows: list[list[int]]) -> bool:
        if rank_mod_p(rows, p) != 5:
            return False
        for u in rows:
            for v in rows:
                if sym_pair(u, v) != 0:
                    return False
        return True

    def lincomb(a: int, x: list[int], b: int, y: list[int]) -> list[int]:
        return [(a * xi + b * yi) % p for xi, yi in zip(x, y)]

    def inter_dim(xs: list[list[int]], ys: list[list[int]]) -> int:
        return rank_mod_p(xs, p) + rank_mod_p(ys, p) - rank_mod_p(xs + ys, p)

    L = e
    J = [e[0], e[3], lincomb(1, e[1], 1, e[4])]
    X = [f[0], e[1], e[2], f[3], f[4]]
    require(is_lagrangian(L), "L not Lagrangian")
    require(is_lagrangian(X), "X not Lagrangian")
    require(inter_dim(X, J) == 0, "X cap J != 0")
    require(inter_dim(X, L[:3]) == 2, "quintic loc rank != 2")
    require(inter_dim(X, L[3:]) == 0, "cubic loc rank != 0")

    for t in range(p):
        d1 = lincomb(1, lincomb(1, f[1], -1, f[4]), -t, e[2])
        d2 = lincomb(1, f[2], t, e[1])
        D_t = J + [d1, d2]
        require(is_lagrangian(D_t), f"D_{t} not Lagrangian")
        require(inter_dim(L, D_t) == 3, f"dim(L cap D_{t}) != 3")
        require(inter_dim(X, D_t) == 0, f"dim(X cap D_{t}) != 0")

    cX5 = Fraction(comb(4, 2), comb(5, 3))
    cY5 = Fraction(-comb(4, 3), comb(5, 3))
    cX3 = Fraction(comb(3, 2), comb(3, 2))
    cY3 = Fraction(comb(3, 2), comb(3, 2))
    require((cX5, cY5) == (Fraction(3, 5), Fraction(-2, 5)), "Sym^5 polarization mismatch")
    require((cX3, cY3) == (Fraction(1), Fraction(1)), "Sym^3 polarization mismatch")

    require(pow(2, (p - 1) // 2, p) == p - 1, "2 must be nonsquare mod 29")

    def fq_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return ((a[0] * b[0] + 2 * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def fq_pow(a: tuple[int, int], n: int) -> tuple[int, int]:
        res = (1, 0)
        for _ in range(n):
            res = fq_mul(res, a)
        return res

    norm1 = [(a, b) for a in range(p) for b in range(p) if (a * a - 2 * b * b) % p == 1]
    require(len(norm1) == 30, f"expected 30 norm-1 roots, got {len(norm1)}")

    mults: dict[int, int] = {}
    for idx in range(1, 31):
        s0, s1 = 0, 0
        for z in norm1:
            zp = fq_pow(z, idx)
            w = ((2 * z[0] - 2) ** 2) % p
            s0 = (s0 + zp[0] * w) % p
            s1 = (s1 + zp[1] * w) % p
        require(s1 == 0, f"non-prime-field sum at slot {idx}")
        if s0 != 0:
            mults[idx] = s0
    require(mults == {1: 25, 2: 1, 28: 1, 29: 25, 30: 6}, f"unexpected multipliers {mults}")

    inv5 = pow(5, p - 2, p)
    counts = {"zero": 0, "quintic_only": 0, "cubic_only": 0, "both": 0}
    for u in range(p):
        for v in range(p):
            a29 = (mults[29] * u) % p
            a30 = (mults[30] * v) % p
            q_comp = ((a30 - a29) * inv5) % p
            c_comp = ((3 * a29 + 2 * a30) * inv5) % p
            require((-2 * q_comp + c_comp - a29) % p == 0, "a29 reconstruction mismatch")
            require((3 * q_comp + c_comp - a30) % p == 0, "a30 reconstruction mismatch")
            require((q_comp == 0) == ((2 * u + 3 * v) % p == 0), "quintic zero criterion mismatch")
            require((c_comp == 0) == ((u - v) % p == 0), "cubic zero criterion mismatch")
            key = ("zero", "quintic_only", "cubic_only", "both")[(q_comp != 0) + 2 * (c_comp != 0)]
            counts[key] += 1
    require(counts == {"zero": 1, "quintic_only": 28, "cubic_only": 28, "both": 784}, f"tail counts {counts}")

    return {
        "skew_graphs_checked": p,
        "duality_model": {"n5": 58, "n3": 0, "dim_P": 56, "c": 0, "h": 0, "v": 0},
        "R_multipliers": mults,
        "tail_counts": counts,
    }


# ============================================================================
# 5. Verification C: Conditional Selmer / Sha arithmetic ledger and 3-isogeny
# ============================================================================
def verify_selmer_sha_ledger() -> dict:
    l_iv = ln_exact(150800)
    u_iv = ln_exact(150900)
    ln3 = ln_exact(3)
    ln5 = ln_exact(5)
    ln7 = ln_exact(7)
    ln11 = ln_exact(11)
    ln29 = ln_exact(29)
    ln378 = ln_exact(Fraction(378, 100))

    sqrt2_lo = Fraction(707, 500)
    require(sqrt2_lo * sqrt2_lo < Fraction(2), "sqrt(2) lower bound invalid")

    rho_c = Fraction(15, 100)
    rho_r = Fraction(3, 100)
    c_prime = ln11 / Interval(12) + Interval(Fraction(45, 192)) * LN2 + ln29 / Interval(900)
    C0_prime = ln11 / Interval(12) + LN2 + ln29 / Interval(30)

    M1 = (
        c_prime
        - Interval(Fraction(14, 15)) * Interval(3 * rho_c * rho_c) / (Interval(4) * l_iv)
        + (PI_IV * PI_IV / Interval(12) - PI_IV * Interval(rho_r) / Interval(2 * sqrt2_lo)) / (Interval(5) * u_iv)
    )
    D1 = (
        C0_prime
        + Interval(Fraction(1, 3) + Fraction(1, 1000) + Fraction(1, 4))
        - ln_exact(rho_c)
        + ln5 / Interval(15)
    ) / M1

    require(M1.lo > Fraction(377, 1000), f"M1/420 lo {M1.lo} <= 0.377")
    require(D1.hi < Fraction(96, 10), f"D1 hi {D1.hi} >= 9.6")
    require((l_iv / PI_IV).lo > Fraction(378, 100), "l/pi <= 3.78")

    old_ceilings = {
        0: Fraction(67340705, 10**6),
        2: Fraction(65871524, 10**6),
        4: Fraction(65574044, 10**6),
        6: Fraction(65870161, 10**6),
        8: Fraction(66844829, 10**6),
        10: Fraction(68229379, 10**6),
    }
    shift = Interval(42) * ln3 + Interval(6) * ln378 + Interval(Fraction(3, 5))
    new_ceilings: dict[int, list[int]] = {}
    for m, xm in old_ceilings.items():
        d = 3 * m
        J_d = Interval(0) if d == 0 else Interval(d) * ln_exact(Fraction(377, 763)) + ln_exact(Fraction(473, 960))
        rhs = Interval(xm) - (shift + J_d) / ln29
        new_ceilings[m] = rhs.millionths()
        if m <= 8:
            require(rhs.hi < Fraction(56), f"m={m} ceiling {rhs.hi} not < 56")
        else:
            require(rhs.hi < Fraction(59), f"m=10 ceiling {rhs.hi} not < 59")

    slack = (Interval(old_ceilings[10]) - Interval(58)) * ln29 - shift
    J_30 = Interval(30) * ln_exact(Fraction(377, 763)) + ln_exact(Fraction(473, 960))
    residual = slack - J_30
    require(residual.hi < Fraction(1584, 1000) < ln7.lo, f"residual {residual.millionths()} not < 1.584 < ln7")

    for ell, exp_ord in ((2, 3), (3, 6), (5, 6)):
        ord_ell = min(k for k in range(1, 7) if pow(ell, k, 7) == 1)
        require(ord_ell == exp_ord, f"ord_7({ell}) = {ord_ell} != {exp_ord}")
    require((Interval(3) * LN2).lo > residual.hi, "ln(8) not > residual")

    t_min = Interval(30) - slack / ln3
    require(t_min.lo > Fraction(484548, 10000), f"t_min lo {t_min.lo} <= 48.4548")
    forced_pairs = [(t, 144 - 2 * t) for t in range(0, 61, 6) if Fraction(t) >= t_min.lo]
    require(forced_pairs == [(54, 36), (60, 24)], f"forced 3-isogeny pairs {forced_pairs} != [(54,36),(60,24)]")

    for t, sha3_dim in forced_pairs:
        sel_phi = t + sha3_dim
        sel_hat = 60 - t
        require(sel_phi - sel_hat == 84, "Cassels 3-isogeny ratio != 84")

    checked_tuples = 0
    for m in (0, 2, 4, 6, 8, 10):
        for rK in (0, 2, 4, 6, 8, 10):
            for j in range(0, min(rK, m) + 1):
                for a in range(0, 9):
                    for k in range(0, min(a, m - j) + 1):
                        for b in range(a - k, a - k + 7):
                            if (b - k) % 2 != 0:
                                continue
                            u = rK + a
                            e = m + rK - 2 * j + b - k
                            require(e >= 0, "e < 0")
                            require(e % 2 == 0, "e not even")
                            require(e >= abs(u - m), "e < |u - m|")
                            if e == 0:
                                require(j == rK and b == 0 and k == m - rK and a == k and u == m, "e=0 rigidity failed")
                            if u != m:
                                require(e >= 2, "u != m failed to force e >= 2")
                            checked_tuples += 1
    require(checked_tuples > 10000, "too few tuples checked")

    return {
        "M1_over_420_millionths": M1.millionths(),
        "D1_millionths": D1.millionths(),
        "new_ceilings_millionths": new_ceilings,
        "residual_log_cost_millionths": residual.millionths(),
        "ln7_millionths": ln7.millionths(),
        "t_lower_millionths": t_min.millionths(),
        "forced_t_and_sha3_dim": forced_pairs,
        "selmer7_tuples_checked": checked_tuples,
    }


def main() -> int:
    report = {
        "status": "PASS",
        "zero_bare_asserts": True,
        "qutrit_ame_edges": verify_qutrit_ame_and_edges(),
        "local_duality_f29": verify_local_duality_and_tail(),
        "selmer_sha_ledger": verify_selmer_sha_ledger(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
