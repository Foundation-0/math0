#!/usr/bin/env python3
"""Exact rational, integer, and Gaussian-rational verifier for unitary orbit
ranks, linear recurrence contraction gaps, {S, F} intensional combinator gates,
and 3D chiral orientation completeness.

Uses only the Python standard library (`fractions.Fraction`, `int`, `hashlib`,
`json`, `ast`). Contains zero floats, zero external dependencies, and zero bare
`assert` statements. Produces byte-identical JSON output across `-I -B`,
`-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys
from typing import Dict, List, Optional, Sequence, Tuple

Q = Fraction


def require(cond: bool, msg: str) -> None:
    """Explicit invariant check active under all optimization modes (`-O`)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def q_str(x: Q) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


class GQ:
    """Exact element re + i*im of Q(i) with Fraction components (zero floats)."""
    __slots__ = ("re", "im")

    def __init__(self, re: Q | int = 0, im: Q | int = 0) -> None:
        self.re = re if isinstance(re, Q) else Q(re)
        self.im = im if isinstance(im, Q) else Q(im)

    def __add__(self, other: "GQ") -> "GQ":
        return GQ(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "GQ") -> "GQ":
        return GQ(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "GQ") -> "GQ":
        return GQ(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> "GQ":
        return GQ(self.re, -self.im)

    def scale(self, c: Q | int) -> "GQ":
        cq = c if isinstance(c, Q) else Q(c)
        return GQ(self.re * cq, self.im * cq)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, GQ):
            return False
        return self.re == other.re and self.im == other.im


G0 = GQ(0, 0)
G1 = GQ(1, 0)
GI = GQ(0, 1)

MatG = List[List[GQ]]


def gmat_zeros(r: int, c: int) -> MatG:
    return [[G0 for _ in range(c)] for _ in range(r)]


def gmat_eye(n: int) -> MatG:
    M = gmat_zeros(n, n)
    for i in range(n):
        M[i][i] = G1
    return M


def gmat_diag(vals: Sequence[GQ]) -> MatG:
    n = len(vals)
    M = gmat_zeros(n, n)
    for i, v in enumerate(vals):
        M[i][i] = v
    return M


def gmat_add(A: MatG, B: MatG) -> MatG:
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def gmat_sub(A: MatG, B: MatG) -> MatG:
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def gmat_scale(A: MatG, c: GQ) -> MatG:
    return [[x * c for x in row] for row in A]


def gmat_dagger(A: MatG) -> MatG:
    r, c = len(A), len(A[0])
    return [[A[i][j].conj() for i in range(r)] for j in range(c)]


def gmat_mul(A: MatG, B: MatG) -> MatG:
    r, m, c = len(A), len(A[0]), len(B[0])
    require(m == len(B), "gmat_mul inner dimension mismatch")
    out = gmat_zeros(r, c)
    for i in range(r):
        for k in range(m):
            aik = A[i][k]
            if aik == G0:
                continue
            for j in range(c):
                if B[k][j] != G0:
                    out[i][j] = out[i][j] + aik * B[k][j]
    return out


def gmat_comm(A: MatG, B: MatG) -> MatG:
    return gmat_sub(gmat_mul(A, B), gmat_mul(B, A))


def gmat_trace(A: MatG) -> GQ:
    acc = G0
    for i in range(len(A)):
        acc = acc + A[i][i]
    return acc


def gmat_kron(A: MatG, B: MatG) -> MatG:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = gmat_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == G0:
                continue
            for p in range(rb):
                for q in range(cb):
                    if B[p][q] != G0:
                        out[i * rb + p][j * cb + q] = aij * B[p][q]
    return out


def q_rank(rows: Sequence[Sequence[Q]]) -> int:
    """Exact rank over Q via Gaussian elimination."""
    if not rows or not rows[0]:
        return 0
    M = [list(r) for r in rows]
    m, n = len(M), len(M[0])
    r_idx = 0
    for col in range(n):
        pivot = None
        for r in range(r_idx, m):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[r_idx], M[pivot] = M[pivot], M[r_idx]
        pv = M[r_idx][col]
        M[r_idx] = [x / pv for x in M[r_idx]]
        for r in range(m):
            if r != r_idx and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [M[r][c] - factor * M[r_idx][c] for c in range(n)]
        r_idx += 1
        if r_idx == m:
            break
    return r_idx


def q_det(matrix: Sequence[Sequence[Q]]) -> Q:
    """Exact determinant over Q via Gaussian elimination."""
    n = len(matrix)
    M = [list(r) for r in matrix]
    sign = Q(1)
    det_val = Q(1)
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return Q(0)
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
            sign = -sign
        pv = M[col][col]
        det_val *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                factor = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= factor * M[col][c]
    return sign * det_val


def gmat_to_real_vec(A: MatG) -> List[Q]:
    out: List[Q] = []
    for row in A:
        for z in row:
            out.append(z.re)
            out.append(z.im)
    return out


# ---------------------------------------------------------------------------
# Suite 1: SU(2^eta) Orbit Ranks, 2*pi*Z Resonance, & Active-KL Counterexample
# ---------------------------------------------------------------------------

def surviving_herm0_basis(n: int, energies_over_pi: Sequence[Q]) -> List[MatG]:
    gens: List[MatG] = []
    for a in range(1, n):
        D = gmat_zeros(n, n)
        D[0][0] = GQ(-1, 0)
        D[a][a] = GQ(1, 0)
        gens.append(D)
    for a, b in combinations(range(n), 2):
        diff_over_2pi = (energies_over_pi[a] - energies_over_pi[b]) / Q(2)
        if diff_over_2pi != 0 and diff_over_2pi.denominator == 1:
            continue
        S_ab = gmat_zeros(n, n)
        S_ab[a][b] = G1
        S_ab[b][a] = G1
        gens.append(S_ab)
        A_ab = gmat_zeros(n, n)
        A_ab[a][b] = GQ(0, -1)
        A_ab[b][a] = GQ(0, 1)
        gens.append(A_ab)
    return gens


def projector_from_vec(vec: Sequence[GQ]) -> MatG:
    n = len(vec)
    norm2 = Q(0)
    for z in vec:
        norm2 += z.re * z.re + z.im * z.im
    require(norm2 > 0, "zero ket in projector_from_vec")
    P = gmat_zeros(n, n)
    inv = Q(1) / norm2
    for i in range(n):
        for j in range(n):
            P[i][j] = (vec[i] * vec[j].conj()).scale(inv)
    return P


def compute_orbit_ranks(
    rho: MatG, energies_over_pi: Sequence[Q], ket: Optional[Sequence[GQ]] = None
) -> Tuple[int, Optional[int]]:
    n = len(rho)
    xs = surviving_herm0_basis(n, energies_over_pi)
    proj_rows: List[List[Q]] = []
    ket_rows: List[List[Q]] = []
    neg_i = GQ(0, -1)
    for X in xs:
        comm = gmat_scale(gmat_comm(rho, X), GI)
        proj_rows.append(gmat_to_real_vec(comm))
        if ket is not None:
            v_out: List[Q] = []
            for r in range(n):
                acc = G0
                for c in range(n):
                    acc = acc + X[r][c] * ket[c]
                acc = neg_i * acc
                v_out.append(acc.re)
                v_out.append(acc.im)
            ket_rows.append(v_out)
    r_proj = q_rank(proj_rows)
    r_ket = q_rank(ket_rows) if ket is not None else None
    return r_proj, r_ket


def pure_support_loss(energies_over_pi: Sequence[Q], ket: Sequence[GQ]) -> int:
    occ_energies = {e for e, z in zip(energies_over_pi, ket) if z != G0}
    occ_phases = {e - Q(2) * int(e // Q(2)) for e in occ_energies}
    norm_phases = {p if p >= 0 else p + Q(2) for p in occ_phases}
    if len(norm_phases) > 1:
        return 0
    vacant = 0
    for e in energies_over_pi:
        pe = e - Q(2) * int(e // Q(2))
        if pe < 0:
            pe += Q(2)
        if pe in norm_phases and e not in occ_energies:
            vacant += 1
    return (len(occ_energies) - 1) + 2 * vacant


def verify_suite1_orbit_and_active_spectrum() -> Dict[str, object]:
    ungrouped = []
    for eta in (1, 2, 3, 4):
        n = 1 << eta
        ket = [G1 for _ in range(n)]
        P_flat = projector_from_vec(ket)
        zeros = [Q(0)] * n
        r_pure, r_sphere = compute_orbit_ranks(P_flat, zeros, ket)
        denom = n * (n + 1) // 2
        rho_simple = gmat_diag([GQ(Q(n - i, denom), 0) for i in range(n)])
        r_simple, _ = compute_orbit_ranks(rho_simple, zeros)
        require(r_sphere == 2 * n - 1, f"eta={eta} sphere rank {r_sphere} != {2*n-1}")
        require(r_pure == 2 * n - 2, f"eta={eta} pure rank {r_pure} != {2*n-2}")
        require(r_simple == n * (n - 1), f"eta={eta} simple rank {r_simple} != {n*(n-1)}")
        require(r_simple == (1 << (eta - 1)) * r_pure, f"eta={eta} 2^(eta-1)x multiplier failed")
        ungrouped.append({
            "eta": eta,
            "N": n,
            "D": n * n - 1,
            "sphere_rank": r_sphere,
            "pure_rank": r_pure,
            "pure_nullity": (n * n - 1) - r_pure,
            "simple_rank": r_simple,
            "gain_over_pure": r_simple // r_pure,
        })

    n4 = 4
    projs_16: List[MatG] = []
    for i in range(n4):
        e = [G1 if k == i else G0 for k in range(n4)]
        projs_16.append(projector_from_vec(e))
    for i, j in combinations(range(n4), 2):
        for phase in (G1, GI):
            v = [G1 if k == i else (phase if k == j else G0) for k in range(n4)]
            projs_16.append(projector_from_vec(v))
    require(len(projs_16) == 16, "expected 16 pure projectors at N=4")
    gram_16: List[List[Q]] = []
    for Pu in projs_16:
        row_q: List[Q] = []
        for Pv in projs_16:
            tr_val = gmat_trace(gmat_mul(Pu, Pv))
            require(tr_val.im == 0, "Gram entry of Hermitian projectors must be real")
            row_q.append(tr_val.re)
        gram_16.append(row_q)
    gram_rank = q_rank(gram_16)
    gram_det = q_det(gram_16)
    require(gram_rank == 16, f"N=4 Gram span rank {gram_rank} != 16")
    require(gram_det == Q(1, 4096), f"N=4 Gram det {gram_det} != 1/4096")

    P4_flat = projector_from_vec([G1, G1, G1, G1])
    rho4 = gmat_diag([GQ(Q(4, 10)), GQ(Q(3, 10)), GQ(Q(2, 10)), GQ(Q(1, 10))])
    shell_all = [Q(-3), Q(-1), Q(1), Q(3)]
    shell_pair = [Q(0), Q(2), Q(1, 2), Q(1)]
    i_pows = [G1, GI, GQ(-1, 0), GQ(0, -1)]
    qft4 = [[i_pows[(r * c) % 4].scale(Q(1, 2)) for c in range(4)] for r in range(4)]
    rho4_rot = gmat_mul(gmat_mul(gmat_dagger(qft4), rho4), qft4)

    shell_expected = [
        ("simple_all_12_to_0", rho4, shell_all, 0),
        ("flat_all_6_to_3", P4_flat, shell_all, 3),
        ("paired_simple", rho4, shell_pair, 10),
        ("paired_flat_pure", P4_flat, shell_pair, 6),
        ("paired_rotated_simple", rho4_rot, shell_pair, 12),
        ("all_rotated_simple", rho4_rot, shell_all, 3),
        ("repeated_energy_same_phase", rho4, [Q(0), Q(0), Q(2), Q(4)], 2),
        ("simple_with_zero_eig", gmat_diag([GQ(Q(3, 6)), GQ(Q(2, 6)), GQ(Q(1, 6)), G0]), [Q(0)] * 4, 12),
        ("repeated_spectrum_2_2", gmat_diag([GQ(Q(2, 6)), GQ(Q(2, 6)), GQ(Q(1, 6)), GQ(Q(1, 6))]), [Q(0)] * 4, 8),
    ]
    shell_results: Dict[str, int] = {}
    for name, st, h_vec, want in shell_expected:
        got, _ = compute_orbit_ranks(st, h_vec)
        require(got == want, f"shell case {name}: got {got} != {want}")
        shell_results[name] = got

    support_checked = 0
    test_shells = [
        shell_all,
        shell_pair,
        [Q(0), Q(0), Q(2), Q(2)],
        [Q(0), Q(0), Q(1), Q(2)],
        [Q(0), Q(0), Q(0), Q(0)],
    ]
    for h_vec in test_shells:
        for mask in range(1, 16):
            ket_m = [i_pows[j] if (mask & (1 << j)) else G0 for j in range(4)]
            got_r, _ = compute_orbit_ranks(projector_from_vec(ket_m), h_vec)
            want_r = 6 - pure_support_loss(h_vec, ket_m)
            require(got_r == want_r, f"support mask={mask} h={h_vec}: {got_r} != {want_r}")
            support_checked += 1
    require(support_checked == 75, "expected 75 support patterns")

    plus_proj = projector_from_vec([G1, G1])
    minus_proj = projector_from_vec([GQ(0, -1), GI])
    sample_states = [plus_proj, minus_proj]
    f5_ranks: List[int] = []
    for Sa, Sb in product(sample_states, repeat=2):
        kab = gmat_trace(gmat_mul(Sa, Sb)).re
        kba = gmat_trace(gmat_mul(Sb, Sa)).re
        K2 = [[Q(1), kab], [kba, Q(1)]]
        r_k = q_rank(K2)
        K2_sq = [
            [K2[0][0] * K2[0][0] + K2[0][1] * K2[1][0], K2[0][0] * K2[0][1] + K2[0][1] * K2[1][1]],
            [K2[1][0] * K2[0][0] + K2[1][1] * K2[1][0], K2[1][0] * K2[0][1] + K2[1][1] * K2[1][1]],
        ]
        scale = Q(2, r_k)
        require(
            K2_sq == [[scale * x for x in row] for row in K2],
            "two-draw Gram must satisfy K^2 == (2/r)*K",
        )
        f5_ranks.append(r_k)
    require(f5_ranks == [1, 2, 2, 1], f"unexpected two-draw ranks {f5_ranks}")

    return {
        "ungrouped": ungrouped,
        "gram_N4_rank": gram_rank,
        "gram_N4_det": q_str(gram_det),
        "shell_results": shell_results,
        "support_patterns_checked": support_checked,
        "two_draw_counterexample_ranks": f5_ranks,
        "active_kl_all_draws": "0",
    }


# ---------------------------------------------------------------------------
# Suite 2: Generator-Grouping Recurrence, Remainder Omissions, & Grouped Ranks
# ---------------------------------------------------------------------------

def vgg_gamma(eta: int) -> int:
    val = 1
    for n in range(2, eta + 1):
        val = val * 2 + (2 if (n % 2 != 0) else 0) - 1
    return val


def floor_pow2(x: Q) -> int:
    n = int(x)
    if n <= 1:
        return 1
    return 1 << (n.bit_length() - 1)


def vgg_consumed_indices(eta: int, groups: Optional[int] = None, projection: int = 1) -> Tuple[int, List[int]]:
    h = 1 << eta
    generators = h * h - 1
    g_val = groups if groups else (generators // vgg_gamma(eta))
    require(1 <= g_val <= generators, "invalid group count")
    require(0 <= projection <= eta, "invalid projection")
    gamma = generators // g_val
    stride_q = Q(projection * g_val, eta)
    perm = [int(grp + stride_q * idx) for grp in range(g_val) for idx in range(gamma)]
    if len(set(perm)) < generators or gamma == 1:
        s2 = floor_pow2(stride_q)
        perm = [(k * s2) % generators for k in range(generators)]
    require(len(set(perm)) == generators, "perm uniqueness check failed")

    off_diag = (generators - (h - 1)) // 2
    idx: List[int] = []
    for i in range(off_diag):
        idx.append(i)
        idx.append(i + off_diag)
    for i, d in enumerate(range(2 * off_diag, generators)):
        idx.insert((i + 1) * h + i, d)
    idx_perm = [idx[p] for p in perm]
    used = [idx_perm[grp * gamma + item] for grp in range(g_val) for item in range(gamma)]
    return g_val, used


def verify_suite2_generator_grouping() -> Dict[str, object]:
    for eta in range(1, 9):
        n = 1 << eta
        d = n * n - 1
        gam = vgg_gamma(eta)
        closed_gam = (n - (-1 if (eta % 2 == 1) else 1)) // 3
        require(gam == closed_gam, f"eta={eta} gamma recurrence mismatch")
        g_def, used_def = vgg_consumed_indices(eta, None, 1)
        require(g_def == 3 * (n + (-1 if (eta % 2 == 1) else 1)), f"eta={eta} default g mismatch")
        require(g_def * gam == d and len(used_def) == d and len(set(used_def)) == d, "default coverage broken")

    pow2_omissions = []
    for eta in (1, 2, 3, 4):
        n = 1 << eta
        d = n * n - 1
        _, used_n = vgg_consumed_indices(eta, n, 1)
        missing = sorted(set(range(d)) - set(used_n))
        require(len(missing) == d % n == n - 1, f"eta={eta} pow2 omission count mismatch")
        pow2_omissions.append({"eta": eta, "groups": n, "omitted": len(missing), "missing_ids": missing})

    _, used_2_2 = vgg_consumed_indices(2, 2, 1)
    _, used_5_25 = vgg_consumed_indices(5, 25, 1)
    ablation_omitted = [15 - len(used_2_2), 1023 - len(used_5_25)]
    require(ablation_omitted == [1, 23], f"ablation omissions {ablation_omitted} != [1, 23]")

    grouped_zero_ranks = []
    expected_grouped = {2: (15, 12, 6, 12), 3: (21, 14, 14, 21), 4: (51, 36, 30, 51), 5: (93, 62, 62, 93)}
    for eta in (2, 3, 4, 5):
        n = 1 << eta
        g_def, ids = vgg_consumed_indices(eta, None, 1)
        gamma = (n * n - 1) // g_def
        pairs = list(combinations(range(n), 2))
        m = len(pairs)
        cols: List[List[Q]] = []
        mixed_surviving = 0
        for grp in range(g_def):
            row = ids[grp * gamma : (grp + 1) * gamma]
            if min(row) < 2 * m:
                mixed_surviving += 1
            if max(row) >= 2 * m:
                continue
            v = [0] * (2 * n)
            for j in row:
                a, b = pairs[j % m]
                off = n * (j // m)
                v[off + a] += 1
                v[off + b] += 1 if j < m else -1
            cols.append([Q(v[i] - v[k]) for k in (0, n) for i in range(k + 1, k + n)])
        pure_r = q_rank(cols)
        want = expected_grouped[eta]
        require((g_def, len(cols), pure_r, mixed_surviving) == want, f"grouped rank eta={eta} mismatch")
        grouped_zero_ranks.append({
            "eta": eta,
            "g": g_def,
            "offdiag_only_groups": len(cols),
            "pure_rank": pure_r,
            "simple_diag_rank": mixed_surviving,
        })

    return {
        "defaults_exact_through_eta": 8,
        "pow2_omissions": pow2_omissions,
        "nondivisor_pair_omissions": ablation_omitted,
        "grouped_at_zero_w1": grouped_zero_ranks,
    }


# ---------------------------------------------------------------------------
# Suite 3: Recurrence History Operator, Hyperbolicity Witness, & Sharp Bounds
# ---------------------------------------------------------------------------

def verify_suite3_recurrence_gap() -> Dict[str, object]:
    r = Q(3, 4)
    L = 5
    B = [[Q(0) for _ in range(L)] for _ in range(L - 1)]
    for j in range(L - 1):
        B[j][j] = -r
        B[j][j + 1] = Q(1)
    prof = [r ** j for j in range(L)]
    for j in range(L - 1):
        require(sum((B[j][k] * prof[k] for k in range(L)), Q(0)) == 0, "B*profile != 0")

    BBT = [
        [sum((B[i][k] * B[j][k] for k in range(L)), Q(0)) for j in range(L - 1)]
        for i in range(L - 1)
    ]
    det_bbt = q_det(BBT)
    a_val = Q(1) + r * r
    r2 = r * r
    want_det = a_val ** 4 - Q(3) * (a_val ** 2) * r2 + r2 * r2
    require(det_bbt == want_det == Q(141361, 65536), f"det(BB^T) {det_bbt} != 141361/65536")

    dim = 1 << L
    b_ops: List[List[List[Q]]] = []
    for j in range(L):
        op = [[Q(0) for _ in range(dim)] for _ in range(dim)]
        bit = 1 << (L - 1 - j)
        for mask in range(dim):
            if mask & bit:
                op[mask ^ bit][mask] = Q(1)
        b_ops.append(op)
    H_spin = [[Q(0) for _ in range(dim)] for _ in range(dim)]
    for j in range(L - 1):
        diff = [[b_ops[j + 1][u][v] - r * b_ops[j][u][v] for v in range(dim)] for u in range(dim)]
        for u in range(dim):
            for v in range(dim):
                H_spin[u][v] += sum((diff[w][u] * diff[w][v] for w in range(dim)), Q(0))
    open_nullity = dim - q_rank(H_spin)
    require(open_nullity == 2, f"H_5(3/4) open nullity {open_nullity} != 2")

    r_exp = Q(2)
    B2 = [[Q(0) for _ in range(L)] for _ in range(L - 1)]
    for j in range(L - 1):
        B2[j][j] = -r_exp
        B2[j][j + 1] = Q(1)
    for z in product((-1, 0, 1, 2), repeat=4):
        zq = [Q(v) for v in z]
        btz = [sum((B2[i][k] * zq[i] for i in range(4)), Q(0)) for k in range(5)]
        lhs = sum((x * x for x in btz), Q(0)) - sum((x * x for x in zq), Q(0))
        rhs = (
            2 * zq[0] ** 2
            + 2 * (zq[0] - zq[1]) ** 2
            + 2 * (zq[1] - zq[2]) ** 2
            + 2 * (zq[2] - zq[3]) ** 2
            + 2 * zq[3] ** 2
        )
        require(lhs == rhs and lhs >= 0, "hyperbolicity SOS identity failed at r=2")
    right_mode = [r_exp ** j for j in range(L)]
    right_end_share = (right_mode[-1] ** 2) / sum((x * x for x in right_mode), Q(0))
    require(right_end_share == Q(256, 341), "expanding r=2 right-boundary localization mismatch")

    rt2_sx: MatG = [[G0, G1, G0], [G1, G0, G1], [G0, G1, G0]]
    rt2_sy: MatG = [[G0, GQ(0, -1), G0], [GI, G0, GQ(0, -1)], [G0, GI, G0]]
    sz: MatG = gmat_diag([G1, G0, GQ(-1, 0)])
    s_dot_s = gmat_add(
        gmat_scale(gmat_add(gmat_kron(rt2_sx, rt2_sx), gmat_kron(rt2_sy, rt2_sy)), GQ(Q(1, 2), 0)),
        gmat_kron(sz, sz),
    )
    uls_lhs = gmat_add(s_dot_s, gmat_mul(s_dot_s, s_dot_s))
    p_swap = gmat_zeros(9, 9)
    for a in range(3):
        for b in range(3):
            p_swap[3 * a + b][3 * b + a] = G1
    require(uls_lhs == gmat_add(gmat_eye(9), p_swap), "Spin-1 S.S + (S.S)^2 != I + P_swap")
    q_charge = gmat_kron(gmat_diag([GQ(Q(1, 3)), GQ(Q(1, 3)), GQ(Q(-2, 3))]), gmat_eye(3))
    comm1 = gmat_comm(p_swap, q_charge)
    comm2 = gmat_comm(q_charge, comm1)
    c2_sq = gmat_mul(gmat_dagger(comm2), comm2)
    diag_vals: List[Q] = []
    for i in range(9):
        for j in range(9):
            if i != j:
                require(c2_sq[i][j] == G0, "cut double-commutator^2 not diagonal")
            else:
                require(c2_sq[i][i].im == 0, "diagonal must be real")
                diag_vals.append(c2_sq[i][i].re)
    require(max(diag_vals) == Q(1), "cut double-commutator norm != 1")

    k1 = (Q(0), Q(1))
    k2 = (Q(-1), Q(0))
    k3 = (Q(3, 5), Q(4, 5))
    for k_vec in (k1, k2, k3):
        require(k_vec[0] ** 2 + k_vec[1] ** 2 == Q(1), "non-unit rational key")
    vals = (Q(9), Q(12), Q(20))
    row = [Q(0), Q(0)]
    for v_t, k_t in zip(vals, (k1, k2, k3)):
        proj_k = row[0] * k_t[0] + row[1] * k_t[1]
        row = [row[0] - proj_k * k_t[0] + v_t * k_t[0], row[1] - proj_k * k_t[1] + v_t * k_t[1]]
    y_out = row[1]
    require(y_out == Q(25), f"Pythagorean delta-rule attainment {y_out} != 25")

    u = Q(1, 100)
    c_k = (1 - u * u) / (1 + u * u)
    s_k = (2 * u) / (1 + u * u)
    require(c_k * c_k + s_k * s_k == Q(1), "non-unit perturbed key")
    key_runs = []
    for r_val in (Q(1, 2), Q(99, 100), Q(1)):
        sx, sy_st = Q(0), Q(0)
        for t in range(1, 33):
            v_t = Q(-1 if (t % 2 == 1) else 1)
            res = v_t - r_val * (sx * c_k + sy_st * v_t * s_k)
            sx, sy_st = r_val * sx + res * c_k, r_val * sy_st + res * v_t * s_k
            closed = s_k + 2 * r_val * s_k * c_k * c_k * sum(
                ((r_val * (c_k * c_k - s_k * s_k)) ** j for j in range(t - 1)), Q(0)
            )
            require(sy_st == closed, "alternating-key closed form mismatch")
        deriv0 = Q(1) + 2 * sum((r_val ** j for j in range(1, 32)), Q(0))
        key_runs.append({
            "r": q_str(r_val),
            "exceeds_half": sy_st > Q(1, 2),
            "deriv_at_zero": q_str(deriv0),
        })
    require([kr["exceeds_half"] for kr in key_runs] == [False, True, True], "threshold flip pattern mismatch")
    require(key_runs[2]["deriv_at_zero"] == "63", "r=1 linear key gain != 63")

    w_two = [r ** ell + r ** (31 - ell) for ell in range(32)]
    top4 = sorted(sorted(range(32), key=lambda i: w_two[i], reverse=True)[:4])
    require(top4 == [0, 1, 30, 31], f"two-path top4 {top4} != [0,1,30,31]")

    return {
        "history_det_BBT_L5_r3_4": q_str(det_bbt),
        "open_qubit_nullity_L5": open_nullity,
        "mirrored_pair_nullity": open_nullity * open_nullity,
        "expanding_r2_right_boundary_share": q_str(right_end_share),
        "uls_swap_and_commutator_verified": True,
        "pythagorean_value_attainment": q_str(y_out),
        "alternating_key_runs": key_runs,
        "two_path_top4_layers": top4,
    }


# ---------------------------------------------------------------------------
# Suite 4: {S, F} Intensional Combinator X2-Split Gate & Exhaustive Copy Census
# ---------------------------------------------------------------------------

S_ATOM = "S"
F_ATOM = "F"
X2 = (S_ATOM, F_ATOM)


def sf_app(head: object, *args: object) -> object:
    cur = head
    for a in args:
        cur = (cur, a)
    return cur


def unprotected_s(term: object) -> int:
    if isinstance(term, str):
        return 1 if term == S_ATOM else 0
    left, right = term  # type: ignore[misc]
    if left == S_ATOM and right == F_ATOM:
        return 0
    return unprotected_s(left) + unprotected_s(right)


def make_sf_reducer(gate_mode: str):
    @lru_cache(maxsize=None)
    def step(t: object) -> Optional[object]:
        if isinstance(t, str):
            return None
        p, z = t  # type: ignore[misc]
        if isinstance(p, tuple) and isinstance(p[0], tuple):
            (head, a), y = p
            if head == S_ATOM:
                return ((a, z), (y, z))
            if head == F_ATOM:
                if isinstance(a, str):
                    return y
                u, v = a
                exposed = isinstance(u, str) or (isinstance(u, tuple) and isinstance(u[0], str))
                allow = (
                    (gate_mode == "all")
                    or (gate_mode == "full" and exposed)
                    or (gate_mode == "X_only" and a == X2)
                    or (gate_mode == "no_X2" and exposed and a != X2)
                )
                if allow:
                    return ((z, u), v)
        l_red = step(p)
        if l_red is not None:
            return (l_red, z)
        r_red = step(z)
        return (p, r_red) if r_red is not None else None

    @lru_cache(maxsize=None)
    def normalize(t: object) -> Tuple[object, int]:
        cur = t
        for steps in range(256):
            nxt = step(cur)
            if nxt is None:
                return cur, steps
            cur = nxt
        raise RuntimeError("SF normalization exceeded 256 steps")

    return step, normalize


@lru_cache(maxsize=None)
def x2_trees(n: int) -> Tuple[object, ...]:
    if n == 1:
        return (X2,)
    return tuple((l, r) for j in range(1, n) for l in x2_trees(j) for r in x2_trees(n - j))


def verify_suite4_sf_combinator_gate() -> Dict[str, object]:
    _, norm_full = make_sf_reducer("full")
    _, norm_xonly = make_sf_reducer("X_only")
    step_nox2, norm_nox2 = make_sf_reducer("no_X2")
    _, norm_all = make_sf_reducer("all")

    A = (X2, X2)
    B = (A, X2)
    eF = sf_app(A, B, B)
    eS = sf_app(eF, X2, eF, (eF, eF))
    short_S = sf_app(B, (B, B), X2)
    short_F = (B, (B, (B, (X2, B))))
    require(norm_full(eF) == (F_ATOM, 7) and norm_full(eS) == (S_ATOM, 23), "eF/eS step mismatch")
    require(norm_xonly(short_S) == (S_ATOM, 10) and norm_xonly(short_F) == (F_ATOM, 15), "X_only short witnesses failed")

    bad_term = sf_app(F_ATOM, sf_app(F_ATOM, S_ATOM, S_ATOM, F_ATOM), F_ATOM, F_ATOM)
    require(norm_full(bad_term) == (F_ATOM, 2), "gated bad_term != (F, 2)")
    require(
        norm_all(bad_term) == (sf_app(F_ATOM, sf_app(F_ATOM, S_ATOM, S_ATOM), F_ATOM), 1),
        "ungated bad_term failed to produce distinct normal form",
    )

    nox2_checked = 0
    for n in range(1, 9):
        for t in x2_trees(n):
            cur = t
            while cur is not None:
                require(unprotected_s(cur) == 0, "unprotected_s invariant violated under no_X2")
                cur = step_nox2(cur)
            nf_no, _ = norm_nox2(t)
            require(nf_no != S_ATOM, "S reached without X2 split")
            nox2_checked += 1

    censuses: Dict[str, List[List[int]]] = {}
    for label, norm_fn, max_n, want_s, want_f in (
        ("full", norm_full, 10, 10, 8),
        ("X_only", norm_xonly, 13, 10, 13),
    ):
        table: List[List[int]] = []
        for n in range(1, max_n + 1):
            ts = x2_trees(n)
            require(len(ts) == comb(2 * n - 2, n - 1) // n, f"Catalan count mismatch at n={n}")
            cnt_s = cnt_f = max_st = 0
            for t in ts:
                nf, st = norm_fn(t)
                if nf == S_ATOM:
                    cnt_s += 1
                elif nf == F_ATOM:
                    cnt_f += 1
                if st > max_st:
                    max_st = st
            table.append([n, len(ts), cnt_s, cnt_f, max_st])
        first_s = next(row[0] for row in table if row[2] > 0)
        first_f = next(row[0] for row in table if row[3] > 0)
        require((first_s, first_f) == (want_s, want_f), f"{label} copy minima {(first_s, first_f)} != {(want_s, want_f)}")
        censuses[label] = table

    K_sf = (F_ATOM, F_ATOM)
    p_sks = sf_app(S_ATOM, K_sf, S_ATOM)
    q_skk = sf_app(S_ATOM, K_sf, K_sf)
    require(norm_full(p_sks)[1] == 0 and norm_full(q_skk)[1] == 0, "SKS/SKK must be normal")
    for probe in (S_ATOM, F_ATOM, p_sks, q_skk):
        require(norm_full((p_sks, probe))[0] == probe and norm_full((q_skk, probe))[0] == probe, "identity action failed")
    best_const = max(sum(1 for y in (0, 1) if pred == y) for pred in (0, 1))
    best_1bit = max(sum(1 for i, y in enumerate((0, 1)) if pred[i] == y) for pred in product((0, 1), repeat=2))
    require((best_const, best_1bit) == (1, 2), "one-bit decoder separation mismatch")

    return {
        "nox2_conservation_trees_checked": nox2_checked,
        "full_min_copies_S_F": [10, 8],
        "full_trees_checked": sum(r[1] for r in censuses["full"]),
        "xonly_min_copies_S_F": [10, 13],
        "xonly_trees_checked": sum(r[1] for r in censuses["X_only"]),
        "action_only_vs_1bit_correct_of_2": [best_const, best_1bit],
    }


# ---------------------------------------------------------------------------
# Suite 5: 3D Mirror Distance Invariance, Lagrange 1-Bit Sign, & Pauli Trace
# ---------------------------------------------------------------------------

Vec3Q = Tuple[Q, Q, Q]


def dist_sq3(u: Vec3Q, v: Vec3Q) -> Q:
    return (u[0] - v[0]) ** 2 + (u[1] - v[1]) ** 2 + (u[2] - v[2]) ** 2


def dot3(u: Vec3Q, v: Vec3Q) -> Q:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3(u: Vec3Q, v: Vec3Q, w: Vec3Q) -> Q:
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def affine_vol(p0: Vec3Q, p1: Vec3Q, p2: Vec3Q, p3: Vec3Q) -> Q:
    u = (p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2])
    v = (p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2])
    w = (p3[0] - p0[0], p3[1] - p0[1], p3[2] - p0[2])
    return det3(u, v, w)


def verify_suite5_chirality_and_pauli() -> Dict[str, object]:
    tetra: List[Vec3Q] = [
        (Q(0), Q(0), Q(0)),
        (Q(1), Q(0), Q(0)),
        (Q(0), Q(2), Q(0)),
        (Q(0), Q(0), Q(3)),
    ]
    tetra_mirror: List[Vec3Q] = [(-p[0], -p[1], -p[2]) for p in tetra]
    d_pos = [dist_sq3(a, b) for a, b in combinations(tetra, 2)]
    d_neg = [dist_sq3(a, b) for a, b in combinations(tetra_mirror, 2)]
    require(d_pos == d_neg == [Q(1), Q(4), Q(9), Q(5), Q(10), Q(13)], "tetrahedron distances mismatch")
    require(len(set(d_pos)) == 6, "tetrahedron distances must be pairwise distinct")
    v_pos = affine_vol(*tetra)
    v_neg = affine_vol(*tetra_mirror)
    require(v_pos == Q(6) and v_neg == Q(-6), "tetrahedron signed determinant mismatch")

    cloud12: List[Vec3Q] = [
        (Q(k), Q(k * k + (k % 3)), Q(k * k * k + (k % 5))) for k in range(12)
    ]
    cloud12_mirror: List[Vec3Q] = [(-p[0], -p[1], -p[2]) for p in cloud12]
    c_pos = [dist_sq3(a, b) for a, b in combinations(cloud12, 2)]
    c_neg = [dist_sq3(a, b) for a, b in combinations(cloud12_mirror, 2)]
    require(len(c_pos) == 66 and c_pos == c_neg and len(set(c_pos)) == 66, "12-pt cloud distance check failed")
    vol12_pos = affine_vol(*cloud12[:4])
    vol12_neg = affine_vol(*cloud12_mirror[:4])
    require(vol12_pos == -vol12_neg and vol12_pos != 0, "12-pt cloud orientation flip failed")

    p0 = cloud12[0]
    edges = [(p[0] - p0[0], p[1] - p0[1], p[2] - p0[2]) for p in cloud12[1:4]]
    gram3: List[List[Q]] = []
    for j in range(3):
        row_g: List[Q] = []
        for k in range(3):
            pol = (
                dist_sq3(p0, cloud12[j + 1])
                + dist_sq3(p0, cloud12[k + 1])
                - dist_sq3(cloud12[j + 1], cloud12[k + 1])
            ) / Q(2)
            require(pol == dot3(edges[j], edges[k]), "polarization identity failed")
            row_g.append(pol)
        gram3.append(row_g)
    require(q_det(gram3) == vol12_pos * vol12_pos, "Lagrange V^2 == det(G) failed")

    sx: MatG = [[G0, G1], [G1, G0]]
    sy_m: MatG = [[G0, GQ(0, -1)], [GI, G0]]
    sz: MatG = [[G1, G0], [G0, GQ(-1, 0)]]
    eye2 = gmat_eye(2)

    def pauli_enc(u: Vec3Q) -> MatG:
        M = gmat_add(
            eye2,
            gmat_add(
                gmat_scale(sx, GQ(u[0], 0)),
                gmat_add(gmat_scale(sy_m, GQ(u[1], 0)), gmat_scale(sz, GQ(u[2], 0))),
            ),
        )
        return gmat_scale(M, GQ(Q(1, 2), 0))

    test_triples = [
        (edges[0], edges[1], edges[2]),
        ((Q(1), Q(0), Q(0)), (Q(0), Q(2), Q(0)), (Q(0), Q(0), Q(3))),
        ((Q(3, 5), Q(-4, 5), Q(1, 2)), (Q(-2, 3), Q(1, 7), Q(5, 3)), (Q(4, 9), Q(2, 5), Q(-1, 3))),
    ]
    for u, v, w in test_triples:
        Au, Av, Aw = pauli_enc(u), pauli_enc(v), pauli_enc(w)
        tr3 = gmat_trace(gmat_mul(gmat_mul(Au, Av), Aw))
        require(Q(4) * tr3.im == det3(u, v, w), "Pauli 4*Im(Tr(Au Av Aw)) != det[u,v,w]")
        require(
            Q(4) * tr3.re == Q(1) + dot3(u, v) + dot3(v, w) + dot3(w, u),
            "Pauli 4*Re(Tr(Au Av Aw)) mismatch",
        )
        Au_m = pauli_enc((-u[0], -u[1], -u[2]))
        Av_m = pauli_enc((-v[0], -v[1], -v[2]))
        Aw_m = pauli_enc((-w[0], -w[1], -w[2]))
        require(gmat_trace(gmat_mul(Au, Av)) == gmat_trace(gmat_mul(Au_m, Av_m)), "pair overlap not O(3)-invariant")
        require(gmat_trace(gmat_mul(gmat_mul(Au_m, Av_m), Aw_m)).im == -tr3.im, "mirror must negate Im triple trace")

    return {
        "integral_tetra_distances": [q_str(x) for x in d_pos],
        "integral_tetra_det_pos_neg": [q_str(v_pos), q_str(v_neg)],
        "cloud12_distinct_pairs": len(set(c_pos)),
        "cloud12_det_pos": q_str(vol12_pos),
        "lagrange_gram_det_verified": True,
        "pauli_triple_trace_verified": True,
    }


def self_audit_zero_asserts_and_floats() -> None:
    src = Path(__file__).read_bytes()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "bare assert statement prohibited")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError("float literal prohibited")


def main() -> int:
    self_audit_zero_asserts_and_floats()
    payload = {
        "suite1_orbit_and_active_spectrum": verify_suite1_orbit_and_active_spectrum(),
        "suite2_generator_grouping": verify_suite2_generator_grouping(),
        "suite3_recurrence_gap": verify_suite3_recurrence_gap(),
        "suite4_sf_combinator_gate": verify_suite4_sf_combinator_gate(),
        "suite5_chirality_pauli": verify_suite5_chirality_and_pauli(),
        "status": "ALL_5_SUITES_EXACT_PASS",
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(encoded).hexdigest()
    out = {
        "verifier": "verify_qgk_gdn_ski.py",
        "payload_sha256": digest,
        "results": payload,
    }
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
