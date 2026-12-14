"""Primary zero-float exact Z-SNF homological torsion audit for 2BGA qLDPC codes.

Uses arbitrary-precision Python int and fractions.Fraction ONLY (zero floats,
zero bare asserts, zero third-party packages).

Capabilities:
1. Sparse Markowitz unit-pivot peeling + exact dense integer Smith Normal Form
   (SNF) for boundary operators d_1: Z^{2L} -> Z^L and d_2: Z^L -> Z^{2L}.
2. Exact Universal Coefficient Theorem (UCT) Betti jump Delta k = k_{F2} - k_Q,
   Augmentation-Torsion theorem check (gcd(|S_A|, |S_B|) | s_max when k_Q = 0),
   abelian unimodular symmetry check (Tor(H_0) == Tor(H_1)), and non-abelian
   torsion-asymmetry double separation (D_12 witnesses vs NA_F21_42_4_asym).
3. Matched random/null 2BGA ensembles (girth >= 6, stratified by weight 6 vs 8
   and logical dimension k_{F2} >= 8) with 100% exact combinatorial Mann-Whitney U
   p-values (integer DP over all C(N, n_1) subsets), independent seeded
   permutation checks, and exact Holm-Bonferroni adjustment in Q.
4. Structural verification of the PFL77 mother pairing-complex homology
   H_1(K; Z) ~= Z^2 (+) Z_23^2 (arXiv:2612.10466 Eq. 23-24).
"""

from __future__ import annotations

from fractions import Fraction
from math import comb, gcd
import random

from qldpc_specs import (
    CATALOG_2BGA,
    TORSION_ASYM_WITNESSES,
    CodeSpec,
    build_chain_z,
    build_group,
    build_pfl77_pairing_witness,
)


class AuditError(RuntimeError):
    """Raised when an exact homological or statistical invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AuditError(msg)


# =============================================================================
# 1. Pure-Integer Formatting & Exact Arithmetic Utilities
# =============================================================================

def format_fraction_dec(fr: Fraction, digits: int = 6) -> str:
    """Pure-integer fixed-point decimal formatting of a Fraction (zero floats)."""
    sign = "-" if fr < 0 else ""
    a = abs(fr.numerator)
    b = fr.denominator
    scale = 10 ** digits
    scaled, rem = divmod(a * scale, b)
    if 2 * rem >= b:
        scaled += 1
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def factorize_int(n: int) -> dict[int, int]:
    require(n > 0, "factorize_int expects positive integer")
    out: dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d = 3 if d == 2 else d + 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def has_odd_prime_factor(vals: list[int]) -> bool:
    for v in vals:
        x = v
        while x > 0 and (x & 1) == 0:
            x >>= 1
        if x > 1:
            return True
    return False


def odd_primes_of(vals: list[int]) -> list[int]:
    ps: set[int] = set()
    for v in vals:
        for p in factorize_int(v):
            if p > 2:
                ps.add(p)
    return sorted(ps)


def prime_power_elementary_divisors(inv_factors: list[int]) -> list[int]:
    """Canonical sorted list of prime-power elementary divisors from SNF factors."""
    ed: list[int] = []
    for s in inv_factors:
        if s > 1:
            for p, e in factorize_int(s).items():
                ed.append(p ** e)
    ed.sort()
    return ed


# =============================================================================
# 2. Exact Integer Smith Normal Form (Sparse Unit Peeling + Dense SNF)
# =============================================================================

def div_round_int(a: int, b: int) -> int:
    """Exact nearest integer to a / b (b != 0), pure int."""
    require(b != 0, "division by zero")
    if b < 0:
        a = -a
        b = -b
    q, r = divmod(a, b)
    if 2 * r > b:
        q += 1
    return q


def snf_dense_exact(core: list[list[int]]) -> list[int]:
    """Exact integer Smith Normal Form on a dense integer matrix (m <= n preferred)."""
    if not core or not core[0]:
        return []
    A = [list(row) for row in core]
    m = len(A)
    n = len(A[0])
    diag: list[int] = []
    k = 0
    while k < m and k < n:
        best = None
        best_val = None
        for i in range(k, m):
            row = A[i]
            for j in range(k, n):
                v = row[j]
                if v != 0:
                    av = abs(v)
                    if best_val is None or av < best_val:
                        best_val = av
                        best = (i, j)
                        if av == 1:
                            break
            if best_val == 1:
                break
        if best is None:
            break
        pi, pj = best
        if pi != k:
            A[k], A[pi] = A[pi], A[k]
        if pj != k:
            for i in range(k, m):
                A[i][k], A[i][pj] = A[i][pj], A[i][k]
        if A[k][k] < 0:
            for j in range(k, n):
                A[k][j] = -A[k][j]

        while True:
            piv = A[k][k]
            col_clean = True
            for i in range(k + 1, m):
                v = A[i][k]
                if v != 0:
                    q = div_round_int(v, piv)
                    for j in range(k, n):
                        A[i][j] -= q * A[k][j]
                    if A[i][k] != 0:
                        col_clean = False
                        A[k], A[i] = A[i], A[k]
                        if A[k][k] < 0:
                            for j in range(k, n):
                                A[k][j] = -A[k][j]
                        break
            if not col_clean:
                continue

            row_clean = True
            for j in range(k + 1, n):
                v = A[k][j]
                if v != 0:
                    q = div_round_int(v, piv)
                    for i in range(k, m):
                        A[i][j] -= q * A[i][k]
                    if A[k][j] != 0:
                        row_clean = False
                        for i in range(k, m):
                            A[i][k], A[i][j] = A[i][j], A[i][k]
                        if A[k][k] < 0:
                            for j2 in range(k, n):
                                A[k][j2] = -A[k][j2]
                        break
            if not row_clean:
                continue

            piv = A[k][k]
            bad = None
            for i in range(k + 1, m):
                row = A[i]
                for j in range(k + 1, n):
                    if row[j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is None:
                break
            bi, _ = bad
            for j in range(k, n):
                A[k][j] += A[bi][j]

        diag.append(abs(A[k][k]))
        k += 1

    # Verify divisibility chain s_1 | s_2 | ... | s_r
    for idx in range(len(diag) - 1):
        require(diag[idx + 1] % diag[idx] == 0, "SNF divisibility invariant violated")
    return diag


def snf_exact(mat: list[list[int]]) -> list[int]:
    """Compute exact non-zero Smith invariant factors s_1 | s_2 | ... | s_r
    via sparse Markowitz +-1 unit peeling followed by dense exact SNF.
    """
    m = len(mat)
    n = len(mat[0])
    if m > n:
        A = [[mat[i][j] for i in range(m)] for j in range(n)]
        m, n = n, m
    else:
        A = [list(row) for row in mat]

    rows: list[dict[int, int]] = [{j: v for j, v in enumerate(A[i]) if v != 0} for i in range(m)]
    cols: list[set[int]] = [set() for _ in range(n)]
    for i, rd in enumerate(rows):
        for j in rd:
            cols[j].add(i)
    active_rows = set(range(m))
    active_cols = set(range(n))
    unit_cnt = 0

    def set_val(i: int, j: int, v: int) -> None:
        if v == 0:
            if j in rows[i]:
                del rows[i][j]
                cols[j].discard(i)
        else:
            rows[i][j] = v
            cols[j].add(i)

    while True:
        best = None
        best_score = None
        for i in active_rows:
            rd = rows[i]
            if not rd:
                continue
            dr = len(rd)
            for j, v in rd.items():
                if v == 1 or v == -1:
                    sc = (dr - 1) * (len(cols[j]) - 1)
                    if best_score is None or sc < best_score:
                        best_score = sc
                        best = (i, j)
                        if sc == 0:
                            break
            if best_score == 0:
                break
        if best is None:
            break
        pi, pj = best
        piv = rows[pi][pj]
        row_items = [(j, v) for j, v in rows[pi].items() if j != pj]
        for i in list(cols[pj]):
            if i == pi:
                continue
            factor = -rows[i][pj] * piv
            set_val(i, pj, 0)
            for j, rv in row_items:
                set_val(i, j, rows[i].get(j, 0) + factor * rv)
        for j in list(rows[pi].keys()):
            set_val(pi, j, 0)
        active_rows.remove(pi)
        active_cols.remove(pj)
        unit_cnt += 1

    rl = sorted(i for i in active_rows if rows[i])
    cl = sorted(j for j in active_cols if cols[j])
    core = [[rows[i].get(j, 0) for j in cl] for i in rl]
    rest = snf_dense_exact(core)
    return [1] * unit_cnt + rest


# =============================================================================
# 3. Exact Binary CSS Utilities (Girth, GF(2) Rank, Small-Code Exact Distance)
# =============================================================================

def verify_chain_identity_z(d1: list[list[int]], d2: list[list[int]]) -> None:
    """Verify d1 @ d2 == 0 identically over Z."""
    m1 = len(d1)
    n2 = len(d2[0])
    for i in range(m1):
        nz = [(k, v) for k, v in enumerate(d1[i]) if v != 0]
        for j in range(n2):
            s = sum(v * d2[k][j] for k, v in nz)
            require(s == 0, f"chain identity d1*d2 != 0 at ({i},{j}) = {s}")


def build_2bga_bitmasks(
    G: dict[str, object], sa: tuple[int, ...], sb: tuple[int, ...]
) -> tuple[list[int], list[int]]:
    L = int(G["L"])
    mul: list[list[int]] = G["mul"]  # type: ignore[assignment]
    inv: list[int] = G["inv"]  # type: ignore[assignment]
    hx = [0] * L
    hz = [0] * L
    for x in range(L):
        for a in sa:
            y = mul[inv[a]][x]
            hx[x] ^= 1 << y
            hz[y] ^= 1 << (L + x)
        for b in sb:
            y = mul[x][inv[b]]
            hx[x] ^= 1 << (L + y)
            hz[y] ^= 1 << x
    return hx, hz


def gf2_rank_masks(rows_mask: list[int], n: int) -> int:
    mat = list(rows_mask)
    m = len(mat)
    r = 0
    for c in range(n):
        if r >= m:
            break
        bit = 1 << c
        piv = -1
        for i in range(r, m):
            if mat[i] & bit:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(r + 1, m):
            if mat[i] & bit:
                mat[i] ^= pr
        r += 1
    return r


def has_4cycle_masks(H: list[int]) -> bool:
    m = len(H)
    for i in range(m):
        ri = H[i]
        for j in range(i + 1, m):
            if (ri & H[j]).bit_count() >= 2:
                return True
    return False


def exact_css_distance_small(H_chk: list[int], H_stab: list[int], n: int, max_wt: int = 8) -> int:
    """Exact minimum logical weight for small codes (n <= 64)."""
    def rref(H: list[int]) -> tuple[list[int], list[int]]:
        mat = list(H)
        pcols: list[int] = []
        r = 0
        for c in range(n):
            if r >= len(mat):
                break
            bit = 1 << c
            piv = -1
            for i in range(r, len(mat)):
                if mat[i] & bit:
                    piv = i
                    break
            if piv < 0:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            pr = mat[r]
            for i in range(len(mat)):
                if i != r and (mat[i] & bit):
                    mat[i] ^= pr
            pcols.append(c)
            r += 1
        return pcols, mat[:r]

    p_st, r_st = rref(H_stab)

    def in_rs(v: int) -> bool:
        x = v
        for pc, row in zip(p_st, r_st):
            if (x >> pc) & 1:
                x ^= row
        return x == 0

    col_mask = [0] * n
    max_cw = 0
    for c in range(n):
        cm = 0
        for r, row in enumerate(H_chk):
            if (row >> c) & 1:
                cm |= 1 << r
        col_mask[c] = cm
        cw = cm.bit_count()
        if cw > max_cw:
            max_cw = cw

    for t in range(1, max_wt + 1):
        found = [False]

        def dfs(start: int, rem: int, synd: int, vec: int) -> None:
            if found[0]:
                return
            if rem == 0:
                if synd == 0 and not in_rs(vec):
                    found[0] = True
                return
            if synd.bit_count() > rem * max_cw:
                return
            for c in range(start, n - rem + 1):
                dfs(c + 1, rem - 1, synd ^ col_mask[c], vec | (1 << c))
                if found[0]:
                    return

        dfs(0, t, 0, 0)
        if found[0]:
            return t
    raise AuditError(f"no logical operator found up to weight {max_wt}")


# =============================================================================
# 4. Exact Combinatorial Mann-Whitney U, Permutation & Holm-Bonferroni (in Q)
# =============================================================================

def exact_mann_whitney_u(x_vals: list[Fraction], y_vals: list[Fraction]) -> dict[str, object]:
    """100% exact combinatorial Mann-Whitney U test with ties via integer DP.

    Returns exact U (as Fraction), exact one-sided p (P(U >= U_obs)), and exact
    two-sided p (P(|U - E[U]| >= |U_obs - E[U]|)) over all C(n1+n2, n1)
    allocations — zero normal approximation, zero floats.
    """
    n1 = len(x_vals)
    n2 = len(y_vals)
    N = n1 + n2
    require(n1 > 0 and n2 > 0, "Mann-Whitney requires non-empty groups")

    # Assign exact integer twice mid-ranks r2 in [2, 2*N]
    pooled = sorted(x_vals + y_vals)
    r2_map: dict[Fraction, int] = {}
    idx = 0
    while idx < N:
        j = idx
        while j < N and pooled[j] == pooled[idx]:
            j += 1
        # 1-based positions are (idx + 1) .. j => twice mid-rank = (idx + 1) + j
        r2_map[pooled[idx]] = (idx + 1) + j
        idx = j

    r2_all = [r2_map[v] for v in pooled]
    t_obs = sum(r2_map[v] for v in x_vals)
    two_u_obs = t_obs - n1 * (n1 + 1)
    u_obs = Fraction(two_u_obs, 2)

    # Exact integer subset-sum DP: dp[k][s] = # subsets of size k with sum(r2) == s
    dp: list[dict[int, int]] = [{} for _ in range(n1 + 1)]
    dp[0][0] = 1
    for r2 in r2_all:
        for k in range(min(n1, N), 0, -1):
            prev = dp[k - 1]
            if not prev:
                continue
            cur = dp[k]
            for s, cnt in prev.items():
                ns = s + r2
                cur[ns] = cur.get(ns, 0) + cnt

    total_subsets = comb(N, n1)
    dist = dp[n1]
    require(sum(dist.values()) == total_subsets, "DP total subset count mismatch")

    # Exact integer mean of T(S) is n1 * (N + 1)
    t_mean = n1 * (N + 1)
    obs_dev = abs(t_obs - t_mean)
    ge_cnt = sum(cnt for s, cnt in dist.items() if s >= t_obs)
    le_cnt = sum(cnt for s, cnt in dist.items() if s <= t_obs)
    two_sided_cnt = sum(cnt for s, cnt in dist.items() if abs(s - t_mean) >= obs_dev)

    p_ge = Fraction(ge_cnt, total_subsets)
    p_le = Fraction(le_cnt, total_subsets)
    p_two = Fraction(two_sided_cnt, total_subsets)
    return {
        "n1": n1,
        "n2": n2,
        "u_obs": u_obs,
        "p_one_sided_ge": p_ge,
        "p_one_sided_le": p_le,
        "p_two_sided": p_two,
        "total_subsets": total_subsets,
    }


def seeded_permutation_diff_means(
    x_vals: list[Fraction], y_vals: list[Fraction], n_perm: int = 2000, seed: int = 20261214
) -> Fraction:
    """Deterministic two-sided Monte Carlo permutation p-value (exact Fraction)."""
    n1 = len(x_vals)
    n2 = len(y_vals)
    pooled = list(x_vals) + list(y_vals)
    total_sum = sum(pooled, Fraction(0))
    # Compare |n2 * sum(X) - n1 * sum(Y)| = |(n1+n2) * sum(X) - n1 * total_sum|
    N = n1 + n2
    obs_stat = abs(N * sum(x_vals, Fraction(0)) - n1 * total_sum)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pooled)
        sx = sum(pooled[:n1], Fraction(0))
        if abs(N * sx - n1 * total_sum) >= obs_stat:
            ge += 1
    return Fraction(ge + 1, n_perm + 1)


def holm_bonferroni_exact(p_values: list[Fraction]) -> list[Fraction]:
    """Exact step-down Holm-Bonferroni adjustment in Q."""
    m = len(p_values)
    order = sorted(range(m), key=lambda i: (p_values[i], i))
    adj = [Fraction(0)] * m
    running_max = Fraction(0)
    for rank_idx, orig_idx in enumerate(order):
        cand = p_values[orig_idx] * Fraction(m - rank_idx)
        if cand > running_max:
            running_max = cand
        adj[orig_idx] = Fraction(1) if running_max > Fraction(1) else running_max
    return adj


# =============================================================================
# 5. Main Audit Pipeline (33 Codes + Witnesses + Matched Nulls + PFL77)
# =============================================================================

def audit_single_code(spec: CodeSpec, verify_small_dist: bool = False) -> dict[str, object]:
    G = build_group(spec.family, spec.params)
    L = int(G["L"])
    require(2 * L == spec.n, f"{spec.name}: n mismatch")
    d1, d2 = build_chain_z(G, spec.sa, spec.sb)
    verify_chain_identity_z(d1, d2)

    s1 = snf_exact(d1)
    s2 = snf_exact(d2)
    r1_q = len(s1)
    r2_q = len(s2)
    k_q = 2 * L - r1_q - r2_q
    b0 = L - r1_q
    b2 = L - r2_q
    require(k_q == b0 + b2, f"{spec.name}: Euler characteristic k_Q != b0 + b2")

    hx, hz = build_2bga_bitmasks(G, spec.sa, spec.sb)
    r1_2 = gf2_rank_masks(hx, 2 * L)
    r2_2 = gf2_rank_masks(hz, 2 * L)
    k_2 = 2 * L - r1_2 - r2_2
    require(k_2 == spec.k_f2, f"{spec.name}: k_f2 mismatch ({k_2} != {spec.k_f2})")

    tor0 = [x for x in s1 if x > 1]
    tor1 = [x for x in s2 if x > 1]
    rk2_tor0 = sum(1 for x in tor0 if x % 2 == 0)
    rk2_tor1 = sum(1 for x in tor1 if x % 2 == 0)
    delta_k = k_2 - k_q
    require(
        delta_k == rk2_tor0 + rk2_tor1,
        f"{spec.name}: UCT mod-2 mismatch ({delta_k} != {rk2_tor0} + {rk2_tor1})",
    )

    # Check Augmentation-Torsion theorem: when b0 == 0 (equivalently k_Q == 0 here),
    # gcd(|S_A|, |S_B|) must divide the largest invariant factor of d_1 (and d_2).
    aug_g = gcd(len(spec.sa), len(spec.sb))
    aug_divides_h0 = (b0 > 0) or (aug_g == 1) or (len(tor0) > 0 and tor0[-1] % aug_g == 0)
    require(aug_divides_h0, f"{spec.name}: Augmentation-Torsion theorem violated")

    # Check Abelian unimodular symmetry theorem: abelian G => SNF(d1) == SNF(d2).
    is_ab = bool(G["is_abelian"])
    if is_ab:
        require(s1 == s2, f"{spec.name}: abelian symmetry SNF(d1) == SNF(d2) violated")

    if verify_small_dist:
        dx_obs = exact_css_distance_small(hz, hx, 2 * L, max_wt=max(spec.d_x, spec.d_z) + 2)
        dz_obs = exact_css_distance_small(hx, hz, 2 * L, max_wt=max(spec.d_x, spec.d_z) + 2)
        require(dx_obs == spec.d_x and dz_obs == spec.d_z, f"{spec.name}: exact distance mismatch")

    return {
        "name": spec.name,
        "group": spec.group_label,
        "family": spec.family,
        "params": list(spec.params),
        "sa": list(spec.sa),
        "sb": list(spec.sb),
        "is_abelian": is_ab,
        "n": spec.n,
        "weight": spec.weight,
        "girth": spec.girth,
        "k_f2": k_2,
        "k_q": k_q,
        "delta_k": delta_k,
        "delta_k_frac": Fraction(delta_k, k_2),
        "d_x": spec.d_x,
        "d_z": spec.d_z,
        "fom": spec.fom,
        "tier": spec.tier,
        "snf_d1": s1,
        "snf_d2": s2,
        "tor_h0": tor0,
        "tor_h1": tor1,
        "ed_h0": prime_power_elementary_divisors(s1),
        "ed_h1": prime_power_elementary_divisors(s2),
        "same_torsion": (tor0 == tor1),
        "has_2_torsion": (delta_k > 0),
        "has_odd_torsion": has_odd_prime_factor(tor0 + tor1),
        "odd_primes": odd_primes_of(tor0 + tor1),
        "aug_gcd": aug_g,
    }


def sample_matched_null_ensemble(
    groups_cfg: list[tuple[str, str, tuple[int, int, int]]],
    w_side: int,
    per_group: int,
    min_k2: int,
    seed: int,
) -> list[dict[str, object]]:
    """Generate deterministic matched random 2BGA null codes (girth >= 6, k_f2 >= min_k2)."""
    rng = random.Random(seed)
    records: list[dict[str, object]] = []
    for gname, fam, params in groups_cfg:
        G = build_group(fam, params)
        L = int(G["L"])
        got = 0
        tries = 0
        while got < per_group and tries < 25000:
            tries += 1
            sa = (0,) + tuple(sorted(rng.sample(range(1, L), w_side - 1)))
            sb = (0,) + tuple(sorted(rng.sample(range(1, L), w_side - 1)))
            hx, hz = build_2bga_bitmasks(G, sa, sb)
            if has_4cycle_masks(hx) or has_4cycle_masks(hz):
                continue
            k2 = 2 * L - gf2_rank_masks(hx, 2 * L) - gf2_rank_masks(hz, 2 * L)
            if k2 < min_k2:
                continue
            d1, d2 = build_chain_z(G, sa, sb)
            s1 = snf_exact(d1)
            s2 = snf_exact(d2)
            k_q = 2 * L - len(s1) - len(s2)
            dk = k2 - k_q
            tor0 = [x for x in s1 if x > 1]
            tor1 = [x for x in s2 if x > 1]
            # Verify UCT mod-2 on every null code too!
            rk2_0 = sum(1 for x in tor0 if x % 2 == 0)
            rk2_1 = sum(1 for x in tor1 if x % 2 == 0)
            require(dk == rk2_0 + rk2_1, f"null UCT mismatch on {gname}")
            # Verify Augmentation-Torsion when k_q == 0!
            if k_q == 0 and w_side > 1:
                require(len(tor0) > 0 and tor0[-1] % w_side == 0, f"null aug theorem violated on {gname}")
            records.append(
                {
                    "group": gname,
                    "k_f2": k2,
                    "k_q": k_q,
                    "delta_k": dk,
                    "delta_k_frac": Fraction(dk, k2),
                    "has_2_torsion": dk > 0,
                    "has_odd_torsion": has_odd_prime_factor(tor0 + tor1),
                    "same_torsion": tor0 == tor1,
                }
            )
            got += 1
        require(got == per_group, f"failed to sample {per_group} nulls for {gname} (got {got})")
    return records


def run_z_snf_torsion_audit() -> dict[str, object]:
    """Run full primary Z-SNF audit across all 33 catalog codes, 3 non-abelian D_12
    separation witnesses, 3 matched random null strata, and PFL77 pairing witness.
    """
    catalog_results = [audit_single_code(sp, verify_small_dist=(sp.n <= 42)) for sp in CATALOG_2BGA]
    sep_results = [audit_single_code(sp, verify_small_dist=True) for sp in TORSION_ASYM_WITNESSES]

    # Confirm exact double separation between X-Z distance asymmetry and Z-torsion asymmetry:
    f21 = next(r for r in catalog_results if r["name"] == "NA_F21_42_4_asym")
    require(f21["d_x"] == 3 and f21["d_z"] == 4 and f21["same_torsion"] is True, "F21 witness check failed")
    for w in sep_results:
        require(w["d_x"] == w["d_z"] and w["same_torsion"] is False, f"{w['name']} separation failed")

    # Matched random null ensembles (3 stratified controls):
    # (A) Weight-6, girth >= 6, k_f2 > 0 (unconditioned on k)
    w6_groups = [
        ("Z_12xZ_6", "BB", (12, 6, 0)),
        ("Z_60", "CYCLIC", (60, 0, 0)),
        ("Z_15_rt4_Z_6", "SEMIDIRECT", (15, 6, 4)),
        ("Z_3xZ_4xZ_6", "TRIV", (3, 4, 6)),
    ]
    null_w6_kpos = sample_matched_null_ensemble(w6_groups, w_side=3, per_group=15, min_k2=2, seed=20261214)
    # (B) Weight-6, girth >= 6, k_f2 >= 8 (controlling for logical dimension!)
    null_w6_kge8 = sample_matched_null_ensemble(w6_groups, w_side=3, per_group=15, min_k2=8, seed=20261215)
    # (C) Weight-8, girth >= 6, k_f2 > 0 (verifying 100% augmentation-forced 2-torsion confounder!)
    w8_groups = [
        ("Z_12xZ_6", "BB", (12, 6, 0)),
        ("Z_60", "CYCLIC", (60, 0, 0)),
        ("Z_15_rt4_Z_6", "SEMIDIRECT", (15, 6, 4)),
    ]
    null_w8_kpos = sample_matched_null_ensemble(w8_groups, w_side=4, per_group=15, min_k2=2, seed=20261216)

    # Partition catalog into key scientific comparisons:
    cat_high = [r for r in catalog_results if r["fom"] > Fraction(12)]        # 16 codes
    cat_low = [r for r in catalog_results if r["fom"] <= Fraction(12)]        # 17 codes
    w6_frontier = [r for r in catalog_results if r["weight"] == 6 and r["fom"] >= Fraction(12)]  # 7 codes
    w8_high = [r for r in catalog_results if r["weight"] == 8 and r["fom"] > Fraction(12)]       # 11 codes

    # Pre-registered hypothesis battery (6 exact tests -> exact Holm-Bonferroni adjustment):
    # H1: Catalog high (fom > 12, n=16) vs low (fom <= 12, n=17) on Delta k
    # H2: Catalog high (fom > 12, n=16) vs low (fom <= 12, n=17) on odd-prime torsion indicator
    # H3: Weight-6 frontier (fom >= 12, n=7) vs matched w=6 girth>=6 k>0 nulls (N=60) on Delta k
    # H4: Weight-6 frontier (fom >= 12, n=7) vs matched w=6 girth>=6 k>=8 nulls (N=60) on Delta k (k-controlled!)
    # H5: Weight-6 frontier (fom >= 12, n=7) vs matched w=6 girth>=6 k>=8 nulls (N=60) on Delta k / k_f2 (fraction)
    # H6: Weight-8 high (fom > 12, n=11) vs matched w=8 girth>=6 k>0 nulls (N=45) on 2-torsion presence 1[Delta k > 0]
    def f_dk(recs: list[dict[str, object]]) -> list[Fraction]:
        return [Fraction(int(r["delta_k"])) for r in recs]

    def f_frac(recs: list[dict[str, object]]) -> list[Fraction]:
        return [r["delta_k_frac"] for r in recs]  # type: ignore[misc]

    def f_bin2(recs: list[dict[str, object]]) -> list[Fraction]:
        return [Fraction(1 if r["has_2_torsion"] else 0) for r in recs]

    def f_odd(recs: list[dict[str, object]]) -> list[Fraction]:
        return [Fraction(1 if r["has_odd_torsion"] else 0) for r in recs]

    hyp_defs = [
        ("H1_cat_high_vs_low_delta_k", f_dk(cat_high), f_dk(cat_low)),
        ("H2_cat_high_vs_low_odd_torsion", f_odd(cat_high), f_odd(cat_low)),
        ("H3_w6_frontier_vs_null_kpos_delta_k", f_dk(w6_frontier), f_dk(null_w6_kpos)),
        ("H4_w6_frontier_vs_null_kge8_delta_k", f_dk(w6_frontier), f_dk(null_w6_kge8)),
        ("H5_w6_frontier_vs_null_kge8_dk_ratio", f_frac(w6_frontier), f_frac(null_w6_kge8)),
        ("H6_w8_high_vs_null_kpos_has_2tor", f_bin2(w8_high), f_bin2(null_w8_kpos)),
    ]

    mw_rows: list[dict[str, object]] = []
    raw_p_two: list[Fraction] = []
    perm_p_two: list[Fraction] = []
    for idx, (label, xs, ys) in enumerate(hyp_defs):
        mw = exact_mann_whitney_u(xs, ys)
        p_perm = seeded_permutation_diff_means(xs, ys, n_perm=2000, seed=20261220 + idx)
        raw_p_two.append(mw["p_two_sided"])  # type: ignore[arg-type]
        perm_p_two.append(p_perm)
        mw_rows.append(
            {
                "id": label,
                "n1": len(xs),
                "n2": len(ys),
                "mean_1": sum(xs, Fraction(0)) / Fraction(len(xs)),
                "mean_2": sum(ys, Fraction(0)) / Fraction(len(ys)),
                "u_obs": mw["u_obs"],
                "p_mw_two_sided": mw["p_two_sided"],
                "p_perm_two_sided": p_perm,
            }
        )

    holm_mw = holm_bonferroni_exact(raw_p_two)
    holm_perm = holm_bonferroni_exact(perm_p_two)
    for i, row in enumerate(mw_rows):
        row["p_mw_holm"] = holm_mw[i]
        row["p_perm_holm"] = holm_perm[i]

    # PFL77 mother pairing-complex witness (arXiv:2612.10466 Eq. 23-24):
    pfl_mat = build_pfl77_pairing_witness()
    pfl_snf = snf_exact(pfl_mat)
    pfl_units = sum(1 for x in pfl_snf if x == 1)
    pfl_tor = [x for x in pfl_snf if x > 1]
    pfl_free_rank = len(pfl_mat[0]) - len(pfl_snf)
    require(
        pfl_units == 206 and pfl_tor == [23, 23] and pfl_free_rank == 2,
        f"PFL77 SNF mismatch: units={pfl_units}, tor={pfl_tor}, free={pfl_free_rank}",
    )

    return {
        "catalog": catalog_results,
        "separation_witnesses": sep_results,
        "null_summaries": {
            "w6_kpos": {
                "N": len(null_w6_kpos),
                "has_2_torsion_count": sum(1 for r in null_w6_kpos if r["has_2_torsion"]),
                "has_odd_torsion_count": sum(1 for r in null_w6_kpos if r["has_odd_torsion"]),
                "mean_k2": sum((Fraction(int(r["k_f2"])) for r in null_w6_kpos), Fraction(0)) / Fraction(len(null_w6_kpos)),
                "mean_dk": sum((Fraction(int(r["delta_k"])) for r in null_w6_kpos), Fraction(0)) / Fraction(len(null_w6_kpos)),
            },
            "w6_kge8": {
                "N": len(null_w6_kge8),
                "has_2_torsion_count": sum(1 for r in null_w6_kge8 if r["has_2_torsion"]),
                "has_odd_torsion_count": sum(1 for r in null_w6_kge8 if r["has_odd_torsion"]),
                "mean_k2": sum((Fraction(int(r["k_f2"])) for r in null_w6_kge8), Fraction(0)) / Fraction(len(null_w6_kge8)),
                "mean_dk": sum((Fraction(int(r["delta_k"])) for r in null_w6_kge8), Fraction(0)) / Fraction(len(null_w6_kge8)),
                "kq_gt_8_count": sum(1 for r in null_w6_kge8 if int(r["k_q"]) > 8),
            },
            "w8_kpos": {
                "N": len(null_w8_kpos),
                "has_2_torsion_count": sum(1 for r in null_w8_kpos if r["has_2_torsion"]),
                "has_odd_torsion_count": sum(1 for r in null_w8_kpos if r["has_odd_torsion"]),
                "mean_k2": sum((Fraction(int(r["k_f2"])) for r in null_w8_kpos), Fraction(0)) / Fraction(len(null_w8_kpos)),
                "mean_dk": sum((Fraction(int(r["delta_k"])) for r in null_w8_kpos), Fraction(0)) / Fraction(len(null_w8_kpos)),
            },
        },
        "hypothesis_tests": mw_rows,
        "pfl77_witness": {
            "rows": len(pfl_mat),
            "cols": len(pfl_mat[0]),
            "unit_factors": pfl_units,
            "torsion_factors": pfl_tor,
            "free_rank": pfl_free_rank,
            "hom_dim_coprime": pfl_free_rank,
            "hom_dim_mod23": pfl_free_rank + len(pfl_tor),
        },
    }
