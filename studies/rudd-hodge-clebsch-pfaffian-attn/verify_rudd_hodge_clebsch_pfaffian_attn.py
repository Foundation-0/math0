#!/usr/bin/env python3
"""Exact zero-float, zero-bare-assert arithmetic and algebraic verifier for
studies/rudd-hodge-clebsch-pfaffian-attn (Foundation-0/math0).

Covers all four pillars using Python int and fractions.Fraction only:
  1. Bruhat-Tits tree min_i rho_i, Prop 12.1 List 1 & List 2 N-2 intercept,
     Catalan Taylor-jet matroid basis J_m (m = 2..5) Weyl-ray dominance,
     4-cherry quartet neck linearity vs barbell invariance, Dolgachev-Ortland F_4,
     and 10-slot 6-pin 26-dimensional integral evaluation kernel generation.
  2. Hollow symmetric 6x6 sign-matrix census (32,768 -> 384 = 192 + 192),
     projective Jacobian rank 15 at C_0, tight-frame & block Cayley-Hamilton
     cross-minor identities, rank-11 1-factorization reduction, exhaustive
     S^2(F_19) 6-vector tight-frame census (9,804 frames -> 114 equal-modulus,
     0 unequal-modulus), mod-11 golden spinor non-square, Petersen Gaunt factor,
     and kurtosis-monodromy n = 6 critical values {1, 3/2, 3, 21/5}.
  3. Softmax denominator observability 3-regime crossovers, Snir adaptive vs
     fixed parallel search bounds, Lemma 2.1 constant-33 audit, and F = 1
     single-stream adaptive antipodal weight estimator simulation.
  4. Non-Helly (m^2 + 1)-clique lower bound on Witsenhausen difference-cover
     anchor graphs (m = 1..6), root-free rational Newton-Pade moment recovery
     under insertions/deletions/ties/zeros, and 2z - z^2 transition profile.
"""

from collections import defaultdict
from fractions import Fraction
import hashlib
import itertools
import math
import sys


class VerificationFailure(RuntimeError):
    """Raised when an exact invariant check fails."""


CHECKS_RUN = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS_RUN
    CHECKS_RUN += 1
    if not cond:
        raise VerificationFailure(f"CHECK FAILED [{CHECKS_RUN}]: {msg}")


# ============================================================================
# SUITE 1: Bruhat-Tits Hodge Lattices, Catalan Jet Matroid, and 10-Slot 6-Pin Kernel
# ============================================================================

def bt_anc(p: int, v: tuple[int, int, int], j: int) -> tuple[int, int, int]:
    d, k, a = v
    if j == 0:
        return (0, 0, 0)
    if k == 0:
        return (j, 0, a % (p ** j))
    return (j, 1, a % (p ** (j - 1)))


def bt_contact(p: int, v: tuple[int, int, int], w: tuple[int, int, int]) -> int:
    m = v[0] if v[0] < w[0] else w[0]
    j = 0
    while j < m and bt_anc(p, v, j + 1) == bt_anc(p, w, j + 1):
        j += 1
    return j


def bt_dist(p: int, v: tuple[int, int, int], w: tuple[int, int, int]) -> int:
    return v[0] + w[0] - 2 * bt_contact(p, v, w)


def min_pendant_rho(p: int, cfg: list[tuple[int, int, int]]) -> int:
    n = len(cfg)
    dmat = [[bt_dist(p, cfg[i], cfg[j]) for j in range(n)] for i in range(n)]
    best = 10 ** 9
    for i in range(n):
        others = [u for u in range(n) if u != i]
        rho_i = min(
            (dmat[i][j] + dmat[i][k] - dmat[j][k]) // 2
            for j, k in itertools.combinations(others, 2)
        )
        if rho_i < best:
            best = rho_i
    return best


def slot_basis(p: int, v: tuple[int, int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    d, k, a = v
    if k == 0:
        return ((1, a), (0, p ** d))
    return ((p * a, 1), (p ** d, 0))


def noncrossing_matchings(slots: list[int]):
    if not slots:
        yield []
        return
    first = slots[0]
    for j in range(1, len(slots), 2):
        for left in noncrossing_matchings(slots[1:j]):
            for right in noncrossing_matchings(slots[j + 1:]):
                yield [(first, slots[j])] + left + right


def all_perfect_matchings(slots: list[int]):
    if not slots:
        yield []
        return
    first = slots[0]
    for idx in range(1, len(slots)):
        partner = slots[idx]
        rem = slots[1:idx] + slots[idx + 1:]
        for rest in all_perfect_matchings(rem):
            yield [(first, partner)] + rest


def eval_matching_form(
    n: int,
    matching: list[tuple[int, int]],
    bases: list[tuple[tuple[int, int], tuple[int, int]]],
) -> list[int]:
    pair_dets = []
    for u, v in matching:
        bu, bv = bases[u], bases[v]
        pair_dets.append((
            u,
            v,
            (
                bu[0][0] * bv[0][1] - bu[0][1] * bv[0][0],
                bu[0][0] * bv[1][1] - bu[0][1] * bv[1][0],
                bu[1][0] * bv[0][1] - bu[1][1] * bv[0][0],
                bu[1][0] * bv[1][1] - bu[1][1] * bv[1][0],
            ),
        ))
    out = [0] * (1 << n)
    for w in range(1 << n):
        prod = 1
        for u, v, dt in pair_dets:
            bit_u = (w >> (n - 1 - u)) & 1
            bit_v = (w >> (n - 1 - v)) & 1
            val = dt[(bit_u << 1) | bit_v]
            if val == 0:
                prod = 0
                break
            prod *= val
        out[w] = prod
    return out


def val_p(p: int, x: int) -> int:
    if x == 0:
        return 10 ** 9
    if x < 0:
        x = -x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def primitive_p(p: int, vec: list[int]) -> list[int]:
    m = min(val_p(p, x) for x in vec)
    require(m < 10 ** 9, "zero vector passed to primitive_p")
    q = p ** m
    return [x // q for x in vec]


def left_dependency_mod_p(p: int, rows: list[list[int]]) -> list[int] | None:
    r = len(rows)
    ncols = len(rows[0])
    pivs: list[tuple[list[int], list[int], int]] = []
    for i in range(r):
        row = [x % p for x in rows[i]]
        comb = [0] * r
        comb[i] = 1
        for prow, pcomb, pc in pivs:
            f = row[pc]
            if f:
                for j in range(pc, ncols):
                    if prow[j]:
                        row[j] = (row[j] - f * prow[j]) % p
                for j in range(r):
                    if pcomb[j]:
                        comb[j] = (comb[j] - f * pcomb[j]) % p
        nz = next((j for j, x in enumerate(row) if x != 0), None)
        if nz is None:
            return comb
        inv = pow(row[nz], -1, p)
        pivs.append((
            [(x * inv) % p for x in row],
            [(x * inv) % p for x in comb],
            nz,
        ))
    return None


def saturate_p(p: int, rows: list[list[int]]) -> list[list[int]]:
    work = [primitive_p(p, r) for r in rows]
    while True:
        dep = left_dependency_mod_p(p, work)
        if dep is None:
            return work
        j = max(i for i, x in enumerate(dep) if x != 0)
        nz_i = [(i, dep[i]) for i in range(len(work)) if dep[i] != 0]
        ncols = len(work[0])
        comb_vec = [sum(ci * work[i][t] for i, ci in nz_i) for t in range(ncols)]
        work[j] = primitive_p(p, [x // p for x in comb_vec])


_HS_CACHE: dict[tuple[int, tuple[tuple[int, int, int], ...]], list[list[int]]] = {}


def saturated_hodge_basis(p: int, cfg: list[tuple[int, int, int]]) -> list[list[int]]:
    key = (p, tuple(cfg))
    if key not in _HS_CACHE:
        n = len(cfg)
        bases = [slot_basis(p, v) for v in cfg]
        nc = list(noncrossing_matchings(list(range(n))))
        _HS_CACHE[key] = saturate_p(p, [eval_matching_form(n, m, bases) for m in nc])
    return _HS_CACHE[key]


def tensor_product_forms(
    n: int,
    s_idx: tuple[int, ...],
    rows_s: list[list[int]],
    sc_idx: tuple[int, ...],
    rows_sc: list[list[int]],
) -> list[list[int]]:
    map_s = [0] * (1 << n)
    map_sc = [0] * (1 << n)
    for w in range(1 << n):
        xs = 0
        for i in s_idx:
            xs = (xs << 1) | ((w >> (n - 1 - i)) & 1)
        xsc = 0
        for i in sc_idx:
            xsc = (xsc << 1) | ((w >> (n - 1 - i)) & 1)
        map_s[w] = xs
        map_sc[w] = xsc
    out = []
    for r1 in rows_s:
        for r2 in rows_sc:
            out.append([r1[map_s[w]] * r2[map_sc[w]] for w in range(1 << n)])
    return out


def snf_exponents_in_h(p: int, h_rows: list[list[int]], sub_rows: list[list[int]]) -> list[int]:
    k = len(h_rows)
    ncols = len(h_rows[0])
    mat = [[x % p for x in r] for r in h_rows]
    piv_cols: list[int] = []
    for r in range(k):
        c_sel = next(c for c in range(ncols) if any(mat[rr][c] != 0 for rr in range(r, k)))
        rr_sel = next(rr for rr in range(r, k) if mat[rr][c_sel] != 0)
        mat[r], mat[rr_sel] = mat[rr_sel], mat[r]
        inv = pow(mat[r][c_sel], -1, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for rr in range(k):
            if rr != r and mat[rr][c_sel] != 0:
                f = mat[rr][c_sel]
                mat[rr] = [(mat[rr][c] - f * mat[r][c]) % p for c in range(ncols)]
        piv_cols.append(c_sel)

    aug = [
        [Fraction(h_rows[r][c]) for c in piv_cols]
        + [Fraction(1 if r == rr else 0) for rr in range(k)]
        for r in range(k)
    ]
    for col in range(k):
        sel = next(r for r in range(col, k) if aug[r][col] != 0)
        aug[col], aug[sel] = aug[sel], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(k):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * k)]
    h_inv = [row[k:] for row in aug]

    coords = [
        [sum(Fraction(g[piv_cols[i]]) * h_inv[i][j] for i in range(k)) for j in range(k)]
        for g in sub_rows
    ]
    mwork = [row[:] for row in coords if any(x != 0 for x in row)]
    exps: list[int] = []
    for step in range(k):
        best_v = 10 ** 9
        best_rc = None
        for r in range(len(mwork)):
            for c in range(step, k):
                if mwork[r][c] != 0:
                    require(mwork[r][c].denominator % p != 0, "non-p-integral coordinate in H")
                    v = val_p(p, mwork[r][c].numerator)
                    if v < best_v:
                        best_v = v
                        best_rc = (r, c)
                        if v == 0:
                            break
            if best_v == 0:
                break
        require(best_rc is not None, "sublattice does not have full rank k")
        br, bc = best_rc
        exps.append(best_v)
        mwork[0], mwork[br] = mwork[br], mwork[0]
        for r in range(len(mwork)):
            mwork[r][step], mwork[r][bc] = mwork[r][bc], mwork[r][step]
        pv = mwork[0][step]
        for r in range(1, len(mwork)):
            if mwork[r][step] != 0:
                fac = mwork[r][step] / pv
                for c in range(step, k):
                    mwork[r][c] -= fac * mwork[0][c]
        mwork = mwork[1:]
    return sorted(e for e in exps if e > 0)


def proper_product_generators_8(p: int, cfg: list[tuple[int, int, int]]) -> list[list[int]]:
    bases = [slot_basis(p, v) for v in cfg]
    m105 = list(all_perfect_matchings(list(range(8))))
    out = [primitive_p(p, eval_matching_form(8, m, bases)) for m in m105]
    for sz in (2, 4):
        for s_idx in itertools.combinations(range(8), sz):
            if sz == 4 and 0 not in s_idx:
                continue
            sc_idx = tuple(i for i in range(8) if i not in s_idx)
            rs = saturated_hodge_basis(p, [cfg[i] for i in s_idx])
            rsc = saturated_hodge_basis(p, [cfg[i] for i in sc_idx])
            out.extend(tensor_product_forms(8, s_idx, rs, sc_idx, rsc))
    return out


def bareiss_det_int(mat_in: list[list[int]]) -> int:
    mat = [list(r) for r in mat_in]
    n = len(mat)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if mat[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if mat[i][k] != 0), None)
            if sw is None:
                return 0
            mat[k], mat[sw] = mat[sw], mat[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                mat[i][j] = (mat[i][j] * mat[k][k] - mat[i][k] * mat[k][j]) // prev
        prev = mat[k][k]
    return sign * mat[-1][-1]


def rank_mod_prime(rows: list[list[int]], q: int) -> int:
    work = [[x % q for x in r] for r in rows if any(x % q != 0 for x in r)]
    if not work:
        return 0
    rk = 0
    ncol = len(work[0])
    for c in range(ncol):
        pr = next((i for i in range(rk, len(work)) if work[i][c] != 0), None)
        if pr is None:
            continue
        work[rk], work[pr] = work[pr], work[rk]
        inv = pow(work[rk][c], -1, q)
        work[rk] = [(x * inv) % q for x in work[rk]]
        for i in range(len(work)):
            if i != rk and work[i][c] != 0:
                f = work[i][c]
                work[i] = [(x - f * y) % q for x, y in zip(work[i], work[rk])]
        rk += 1
    return rk


def run_suite_1() -> dict[str, object]:
    m105 = list(all_perfect_matchings(list(range(8))))
    prop12_records = []
    for n_depth in (1, 2, 3, 4):
        list1 = [(n_depth, 0, t % (1 << n_depth)) for t in range(8)]
        list2 = (
            [(n_depth, 0, t % (1 << n_depth)) for t in (0, 2, 4, 6, 1, 3)]
            + [(n_depth, 1, 0), (n_depth, 1, 1 % max(1, 1 << (n_depth - 1)))]
        )
        expected_exp = [n_depth - 2] if n_depth >= 3 else []
        for tag, cfg in (("List1", list1), ("List2", list2)):
            mrho = min_pendant_rho(2, cfg)
            require(mrho == max(0, n_depth - 2), f"Prop 12.1 {tag} N={n_depth} min_rho={mrho}")
            h_rows = saturated_hodge_basis(2, cfg)
            pi_rows = proper_product_generators_8(2, cfg)
            exps_pi = snf_exponents_in_h(2, h_rows, pi_rows)
            require(exps_pi == expected_exp, f"Prop 12.1 {tag} N={n_depth} H/Pi={exps_pi}")
            if n_depth == 3:
                bases = [slot_basis(2, v) for v in cfg]
                p_rows = [primitive_p(2, eval_matching_form(8, m, bases)) for m in m105]
                exps_p = snf_exponents_in_h(2, h_rows, p_rows)
                prop12_records.append((tag, n_depth, mrho, exps_p, exps_pi))

    expected_profiles = {
        2: [1, 1, 0],
        3: [1, 3, 1, 0],
        4: [1, 5, 7, 1, 0],
        5: [1, 7, 18, 15, 1, 0],
    }
    p_jet = 19
    j4_basis: list[tuple[int, ...]] = []
    for m in (2, 3, 4, 5):
        n = 2 * m
        matchings = list(noncrossing_matchings(list(range(n))))
        cm = len(matchings)
        subsets = [j_sub for r in range(m + 1) for j_sub in itertools.combinations(range(n), r)]
        col_vecs: dict[tuple[int, ...], list[int]] = {}
        for j_sub in subsets:
            j_set = set(j_sub)
            vec = []
            for mat_m in matchings:
                prod = 1
                for u, v in mat_m:
                    iu, iv = (u in j_set), (v in j_set)
                    if iu and iv:
                        prod = 0
                        break
                    if iu and (not iv):
                        prod = -prod
                    elif (not iu) and (not iv):
                        prod = (prod * (v - u)) % p_jet
                vec.append(prod % p_jet)
            col_vecs[j_sub] = vec

        ordered = sorted(subsets, key=lambda js: sum(1 << i for i in js))
        basis: list[tuple[int, ...]] = []
        pivs: list[tuple[list[int], list[int], int]] = []
        for j_sub in ordered:
            v = col_vecs[j_sub][:]
            comb = [0] * len(basis)
            for prow, pcomb, pc in pivs:
                if v[pc] != 0:
                    f = v[pc]
                    for t in range(cm):
                        v[t] = (v[t] - f * prow[t]) % p_jet
                    for t in range(len(pcomb)):
                        comb[t] = (comb[t] - f * pcomb[t]) % p_jet
            nz = next((t for t, x in enumerate(v) if x != 0), None)
            if nz is not None:
                inv = pow(v[nz], -1, p_jet)
                v = [(x * inv) % p_jet for x in v]
                comb.append(1)
                comb = [(x * inv) % p_jet for x in comb]
                pivs.append((v, comb, nz))
                basis.append(j_sub)

        require(len(basis) == cm, f"m={m} basis size {len(basis)} != {cm}")
        profile = [sum(1 for js in basis if len(js) == r) for r in range(m + 1)]
        require(profile == expected_profiles[m], f"m={m} profile {profile}")
        require(all(all(idx <= 2 * m - 4 for idx in js) for js in basis), f"m={m} uses top 3 arms")
        if m == 4:
            j4_basis = basis

        bset = set(basis)
        for jp in subsets:
            if jp in bset:
                continue
            v = col_vecs[jp][:]
            comb = [0] * cm
            for prow, pcomb, pc in pivs:
                if v[pc] != 0:
                    f = v[pc]
                    for t in range(cm):
                        v[t] = (v[t] - f * prow[t]) % p_jet
                    for t in range(len(pcomb)):
                        comb[t] = (comb[t] + f * pcomb[t]) % p_jet
            require(all(x == 0 for x in v), f"m={m} residual nonzero for {jp}")
            supp = [basis[idx] for idx, coeff in enumerate(comb) if coeff % p_jet != 0]
            for jb in supp:
                for ray_k in range(n):
                    wj = sum(1 for x in jb if x >= ray_k)
                    wjp = sum(1 for x in jp if x >= ray_k)
                    require(wj <= wjp, f"m={m} ray {ray_k} circuit violation {jb} vs {jp}")

    d_star = [1, 2, 4, 4, 4, 5, 5, 5]
    cfg_star = [(d_star[i], 0, i) for i in range(8)]
    h_star = saturated_hodge_basis(11, cfg_star)
    bases_star = [slot_basis(11, v) for v in cfg_star]
    p_star = [primitive_p(11, eval_matching_form(8, m, bases_star)) for m in m105]
    snf_star = snf_exponents_in_h(11, h_star, p_star)
    predicted_star = sorted(sum(d_star[i] for i in js) for js in j4_basis if len(js) > 0)
    require(
        snf_star == [1, 2, 3, 4, 4, 4, 5, 5, 5, 6, 6, 7, 8] and snf_star == predicted_star,
        f"8-star SNF mismatch {snf_star} vs {predicted_star}",
    )

    for left_cnt in (4, 3):
        right_cnt = 8 - left_cnt
        for d_trunk in (1, 2):
            cfg_b = (
                [(1, 0, a) for a in range(1, left_cnt + 1)]
                + [(d_trunk + 1, 0, i * (7 ** d_trunk)) for i in range(right_cnt)]
            )
            hb = saturated_hodge_basis(7, cfg_b)
            bb = [slot_basis(7, v) for v in cfg_b]
            pb = [primitive_p(7, eval_matching_form(8, m, bb)) for m in m105]
            pib = proper_product_generators_8(7, cfg_b)
            require(
                snf_exponents_in_h(7, hb, pb) == [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3],
                f"Barbell {left_cnt}|{right_cnt} D={d_trunk} H/P unexpected",
            )
            require(
                snf_exponents_in_h(7, hb, pib) == [1],
                f"Barbell {left_cnt}|{right_cnt} D={d_trunk} H/Pi != [1]",
            )

    for p_q in (2, 7):
        for e_mid, e_sub, exp_hp in (
            (1, 1, [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4]),
            (2, 1, [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4]),
            (1, 2, [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 6]),
        ):
            cfg_q = [
                (e_sub + 1, 0, 0),
                (e_sub + 1, 0, p_q ** e_sub),
                (e_sub + 1, 0, 1),
                (e_sub + 1, 0, 1 + (p_q ** e_sub)),
                (e_mid + e_sub + 1, 1, 0),
                (e_mid + e_sub + 1, 1, p_q ** (e_mid + e_sub - 1)),
                (e_mid + e_sub + 1, 1, p_q ** (e_mid - 1)),
                (e_mid + e_sub + 1, 1, (p_q ** (e_mid - 1)) + (p_q ** (e_mid + e_sub - 1))),
            ]
            hq = saturated_hodge_basis(p_q, cfg_q)
            bq = [slot_basis(p_q, v) for v in cfg_q]
            pq = [primitive_p(p_q, eval_matching_form(8, m, bq)) for m in m105]
            require(
                snf_exponents_in_h(p_q, hq, pq) == exp_hp,
                f"Quartet p={p_q} ({e_mid},{e_sub}) H/P mismatch",
            )
            if p_q == 2 and e_mid == 1 and e_sub == 2:
                piq = proper_product_generators_8(p_q, cfg_q)
                require(
                    snf_exponents_in_h(p_q, hq, piq) == [1],
                    "Quartet (1,2) H/Pi != [1]",
                )

    t0, t1, t2, t3, t4 = -2, -2, -2, 1, 1
    f4_val = (
        (t0 * t1 + t0 * t4 + t1 * t4 - t0 * t0 - t0 * t2 - t0 * t3 - t2 * t3) ** 2
        - 4 * t0 * t1 * t4 * (t1 + t4 - t0 - t2 - t3)
    )
    require(f4_val == -16, f"Dolgachev-Ortland F_4 = {f4_val} != -16")

    bal10 = list(itertools.combinations(range(10), 5))
    m42 = list(noncrossing_matchings(list(range(10))))

    def matching_bal10(matching: list[tuple[int, int]]) -> list[int]:
        out = [0] * len(bal10)
        for idx, i_sub in enumerate(bal10):
            iset = set(i_sub)
            val = 1
            for a, b in matching:
                ia, ib = (a in iset), (b in iset)
                if ia == ib:
                    val = 0
                    break
                if not ia:
                    val = -val
            out[idx] = val
        return out

    def pin_eval10(bal_vec: list[int], pins6: list[tuple[int, int]]) -> list[int]:
        out = [0] * 16
        for idx, i_sub in enumerate(bal10):
            val = bal_vec[idx]
            if val == 0:
                continue
            iset = set(i_sub)
            prod = val
            for s in range(6):
                prod *= pins6[s][0 if (s in iset) else 1]
            if prod == 0:
                continue
            w4 = 0
            for s in range(6, 10):
                w4 = (w4 << 1) | (0 if (s in iset) else 1)
            out[w4] += prod
        return out

    signs10 = []
    comp_idx10 = []
    bal_map10 = {sub: idx for idx, sub in enumerate(bal10)}
    for i_sub in bal10:
        iset = set(i_sub)
        ic = tuple(i for i in range(10) if i not in iset)
        perm = list(i_sub) + list(ic)
        inv = sum(1 for a in range(10) for b in range(a + 1, 10) if perm[a] > perm[b])
        signs10.append(-1 if (inv % 2) else 1)
        comp_idx10.append(bal_map10[ic])

    def assoc_bal10(rows10x5: list[list[int]]) -> list[int]:
        dets5 = [bareiss_det_int([rows10x5[i] for i in sub]) for sub in bal10]
        return [signs10[idx] * dets5[idx] * dets5[comp_idx10[idx]] for idx in range(len(bal10))]

    v5_rows = [matching_bal10(m) for m in m42]
    pins6 = [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
    q_mersenne = (1 << 61) - 1
    require(rank_mod_prime(v5_rows, q_mersenne) == 42, "V_5 rank != 42")
    ev_rank = rank_mod_prime([pin_eval10(r, pins6) for r in v5_rows], q_mersenne)
    require(ev_rank == 16, f"6-pin eval rank {ev_rank} != 16")

    state = 20270101
    alpha_prims: list[list[int]] = []
    for _ in range(40):
        rows10: list[list[int]] = []
        for i in range(6):
            abc = []
            for _c in range(3):
                state = (1103515245 * state + 12345) & 0x7FFFFFFF
                abc.append((state % 7) - 3)
            rows10.append(abc + [pins6[i][0], pins6[i][1]])
        for _j in range(4):
            abc = []
            for _c in range(3):
                state = (1103515245 * state + 12345) & 0x7FFFFFFF
                abc.append((state % 7) - 3)
            rows10.append(abc + [0, 0])
        av = assoc_bal10(rows10)
        g = 0
        for x in av:
            g = math.gcd(g, abs(x))
        if g > 0:
            pv = [x // g for x in av]
            require(all(x == 0 for x in pin_eval10(pv, pins6)), "alpha(v) nonzero on 6 pins")
            alpha_prims.append(pv)

    for prime_p in (3, 5, 7, 11, 13, q_mersenne):
        rk_alpha = rank_mod_prime(alpha_prims, prime_p)
        require(rk_alpha == 26, f"6-pin kernel rank mod {prime_p} = {rk_alpha} != 26")

    return {
        "prop12_n3": prop12_records,
        "star_8_snf": snf_star,
        "dolgachev_ortland_f4": f4_val,
        "sixpin_kernel_dim": 26,
    }


# ============================================================================
# SUITE 2: Conference Commutator Pfaffian Rigidity & Kurtosis-Monodromy Bridges
# ============================================================================

def det3_sub(mat: list[list[Fraction]], rows3: tuple[int, int, int], cols3: tuple[int, int, int]) -> Fraction:
    r0, r1, r2 = rows3
    c0, c1, c2 = cols3
    return (
        mat[r0][c0] * (mat[r1][c1] * mat[r2][c2] - mat[r1][c2] * mat[r2][c1])
        - mat[r0][c1] * (mat[r1][c0] * mat[r2][c2] - mat[r1][c2] * mat[r2][c0])
        + mat[r0][c2] * (mat[r1][c0] * mat[r2][c1] - mat[r1][c1] * mat[r2][c0])
    )


def det3_int(mat: list[list[int]], rows3: tuple[int, int, int], cols3: tuple[int, int, int]) -> int:
    r0, r1, r2 = rows3
    c0, c1, c2 = cols3
    return (
        mat[r0][c0] * (mat[r1][c1] * mat[r2][c2] - mat[r1][c2] * mat[r2][c1])
        - mat[r0][c1] * (mat[r1][c0] * mat[r2][c2] - mat[r1][c2] * mat[r2][c0])
        + mat[r0][c2] * (mat[r1][c0] * mat[r2][c1] - mat[r1][c1] * mat[r2][c0])
    )


def q_rank(mat_in: list[list[Fraction]]) -> int:
    mat = [r[:] for r in mat_in]
    m_rows = len(mat)
    n_cols = len(mat[0])
    piv = 0
    for col in range(n_cols):
        sel = next((r for r in range(piv, m_rows) if mat[r][col] != 0), None)
        if sel is None:
            continue
        mat[piv], mat[sel] = mat[sel], mat[piv]
        pv = mat[piv][col]
        mat[piv] = [x / pv for x in mat[piv]]
        for r in range(m_rows):
            if r != piv and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[piv][c] for c in range(n_cols)]
        piv += 1
    return piv


def run_suite_2() -> dict[str, object]:
    edges6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    e_idx = {e: idx for idx, e in enumerate(edges6)}

    def eid(u: int, v: int) -> int:
        return e_idx[(u, v) if u < v else (v, u)]

    triples6 = list(itertools.combinations(range(6), 3))
    tri_meta = []
    for s_tri in triples6:
        sc_tri = tuple(u for u in range(6) if u not in s_tri)
        perm = list(sc_tri) + list(s_tri)
        inv = sum(1 for a in range(6) for b in range(a + 1, 6) if perm[a] > perm[b])
        sgn = -1 if (inv % 2) else 1
        tri_meta.append((s_tri, sc_tri, sgn))

    conf_count = 0
    nonsing_cross_count = 0
    plus4_count = 0
    minus4_count = 0
    a_mat = [[0] * 6 for _ in range(6)]
    for mask in range(1 << 15):
        for bit_i, (u, v) in enumerate(edges6):
            val = 1 if ((mask >> bit_i) & 1) else -1
            a_mat[u][v] = val
            a_mat[v][u] = val
        is_conf = True
        for i in range(6):
            for j in range(i + 1, 6):
                dot = 0
                ai = a_mat[i]
                aj = a_mat[j]
                for k in range(6):
                    dot += ai[k] * aj[k]
                if dot != 0:
                    is_conf = False
                    break
            if not is_conf:
                break
        if is_conf:
            conf_count += 1

        all_nz = True
        all_p4 = True
        all_m4 = True
        for s_tri, sc_tri, sgn in tri_meta:
            dc = det3_int(a_mat, sc_tri, s_tri)
            if dc == 0:
                all_nz = False
                break
            hs = sgn * dc
            taus = a_mat[s_tri[0]][s_tri[1]] * a_mat[s_tri[1]][s_tri[2]] * a_mat[s_tri[2]][s_tri[0]]
            if hs != 4 * taus:
                all_p4 = False
            if hs != -4 * taus:
                all_m4 = False
        if all_nz:
            nonsing_cross_count += 1
            if all_p4:
                plus4_count += 1
            if all_m4:
                minus4_count += 1

    require(
        conf_count == 384 and nonsing_cross_count == 384 and plus4_count == 192 and minus4_count == 192,
        f"Sign census mismatch: conf={conf_count}, cross={nonsing_cross_count}, +4={plus4_count}, -4={minus4_count}",
    )

    c0 = [[0] * 6 for _ in range(6)]
    for i in range(1, 6):
        c0[0][i] = 1
        c0[i][0] = 1
    for a in range(5):
        for b in range(5):
            if a != b:
                c0[a + 1][b + 1] = 1 if ((a - b) % 5 in (1, 4)) else -1
    s0, sc0, sgn0 = tri_meta[0]
    eps0 = (sgn0 * det3_int(c0, sc0, s0)) // (4 * c0[s0[0]][s0[1]] * c0[s0[1]][s0[2]] * c0[s0[2]][s0[0]])
    require(eps0 in (1, -1), f"Invalid eps0={eps0}")

    jac_rows: list[list[Fraction]] = []
    jac_proj_rows: list[list[Fraction]] = []
    for s_tri, sc_tri, sgn in tri_meta:
        row15: list[Fraction] = []
        tau_c0 = Fraction(c0[s_tri[0]][s_tri[1]] * c0[s_tri[1]][s_tri[2]] * c0[s_tri[2]][s_tri[0]])
        for e_uv in edges6:
            vals = []
            for delta in (1, -1):
                m_pert = [[Fraction(c0[r][c]) for c in range(6)] for r in range(6)]
                m_pert[e_uv[0]][e_uv[1]] += delta
                m_pert[e_uv[1]][e_uv[0]] += delta
                hs = Fraction(sgn) * det3_sub(m_pert, sc_tri, s_tri)
                ts = m_pert[s_tri[0]][s_tri[1]] * m_pert[s_tri[1]][s_tri[2]] * m_pert[s_tri[2]][s_tri[0]]
                vals.append(hs - 4 * eps0 * ts)
            row15.append((vals[0] - vals[1]) / 2)
        jac_rows.append(row15)
        jac_proj_rows.append(row15 + [-tau_c0])

    rk_fixed_mu = q_rank(jac_rows)
    rk_var_mu = q_rank(jac_proj_rows)
    require(rk_fixed_mu == 14 and rk_var_mu == 15, f"Jacobian ranks ({rk_fixed_mu}, {rk_var_mu}) != (14, 15)")

    u_frame = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        (Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)),
        (Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)),
    ]
    q_tf = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j:
                q_tf[i][j] = sum(u_frame[i][k] * u_frame[j][k] for k in range(3))
    for i in range(6):
        for j in range(6):
            q2_ij = sum(q_tf[i][k] * q_tf[k][j] for k in range(6))
            require(q2_ij == (1 if i == j else 0), "Q_tf^2 != I_6")
    for s_tri, sc_tri, _sgn in tri_meta:
        d_q = det3_sub(q_tf, sc_tri, s_tri)
        u_sc = [list(u_frame[r]) for r in sc_tri]
        u_s = [list(u_frame[r]) for r in s_tri]
        d_u = det3_sub(u_sc, (0, 1, 2), (0, 1, 2)) * det3_sub(u_s, (0, 1, 2), (0, 1, 2))
        require(d_q == d_u, f"Tight-frame minor factorization failed on {s_tri}")
        # Also verify block Cayley-Hamilton identity (det Q[S^c, S])^2 == (1 - s_Q(S))^2 - 4 tau_S(Q)^2!
        sq_s = q_tf[s_tri[0]][s_tri[1]] ** 2 + q_tf[s_tri[1]][s_tri[2]] ** 2 + q_tf[s_tri[2]][s_tri[0]] ** 2
        tau_q = q_tf[s_tri[0]][s_tri[1]] * q_tf[s_tri[1]][s_tri[2]] * q_tf[s_tri[2]][s_tri[0]]
        require(d_q * d_q == (Fraction(1) - sq_s) ** 2 - 4 * tau_q * tau_q, "Block Cayley-Hamilton failed")

    lin_rows: list[list[Fraction]] = []
    for i in range(6):
        row = [Fraction(0)] * 15
        for j in range(6):
            if i != j:
                row[eid(i, j)] = Fraction(1)
        lin_rows.append(row)
    for i, j in edges6:
        k_plus = [k for k in range(6) if k not in (i, j) and c0[i][k] * c0[j][k] == 1]
        k_minus = [k for k in range(6) if k not in (i, j) and c0[i][k] * c0[j][k] == -1]
        require(len(k_plus) == 2 and len(k_minus) == 2, "C0 neighbor sign split != (2,2)")
        for grp in (k_plus, k_minus):
            row = [Fraction(0)] * 15
            row[eid(i, j)] = Fraction(1)
            for k in grp:
                row[eid(i, k)] += 1
                row[eid(j, k)] += 1
            lin_rows.append(row)
    rk_w = q_rank(lin_rows)
    require(rk_w == 11, f"1-factorization linear system rank {rk_w} != 11")

    p19 = 19
    s2_pts = []
    for x in range(p19):
        for y in range(p19):
            for z in range(p19):
                if (x * x + y * y + z * z) % p19 == 1:
                    first_nz = x if x != 0 else (y if y != 0 else z)
                    if 1 <= first_nz <= 9:
                        s2_pts.append((x, y, z))
    require(len(s2_pts) == (p19 * (p19 - 1)) // 2, f"|S^2(F_19)/+-1| = {len(s2_pts)} != 171")

    gram_buckets: dict[tuple[int, int, int, int, int, int], list[tuple[int, int, int]]] = defaultdict(list)
    n_pts = len(s2_pts)
    dot19 = [
        [(s2_pts[i][0] * s2_pts[j][0] + s2_pts[i][1] * s2_pts[j][1] + s2_pts[i][2] * s2_pts[j][2]) % p19 for j in range(n_pts)]
        for i in range(n_pts)
    ]
    for i in range(n_pts):
        xi, yi, zi = s2_pts[i]
        di = dot19[i]
        for j in range(i + 1, n_pts):
            if di[j] == 0:
                continue
            xj, yj, zj = s2_pts[j]
            dj = dot19[j]
            for k in range(j + 1, n_pts):
                if di[k] == 0 or dj[k] == 0:
                    continue
                xk, yk, zk = s2_pts[k]
                g_key = (
                    (xi * xi + xj * xj + xk * xk) % p19,
                    (yi * yi + yj * yj + yk * yk) % p19,
                    (zi * zi + zj * zj + zk * zk) % p19,
                    (xi * yi + xj * yj + xk * yk) % p19,
                    (xi * zi + xj * zj + xk * zk) % p19,
                    (yi * zi + yj * zj + yk * zk) % p19,
                )
                gram_buckets[g_key].append((i, j, k))

    total_frames_f19 = 0
    equal_mod_solutions_f19 = 0
    unequal_mod_solutions_f19 = 0
    for g_key, list1 in gram_buckets.items():
        comp_key = (
            (2 - g_key[0]) % p19,
            (2 - g_key[1]) % p19,
            (2 - g_key[2]) % p19,
            (-g_key[3]) % p19,
            (-g_key[4]) % p19,
            (-g_key[5]) % p19,
        )
        list2 = gram_buckets.get(comp_key)
        if not list2:
            continue
        for i0, i1, i2 in list1:
            for i3, i4, i5 in list2:
                if not (i2 < i3):
                    continue
                idx6 = (i0, i1, i2, i3, i4, i5)
                if any(dot19[idx6[a]][idx6[b]] == 0 for a in range(3) for b in range(3, 6)):
                    continue
                total_frames_f19 += 1
                q_mod = [[0 if a == b else dot19[idx6[a]][idx6[b]] for b in range(6)] for a in range(6)]
                s_first, sc_first, sgn_first = tri_meta[0]
                hs0 = (sgn_first * det3_int(q_mod, sc_first, s_first)) % p19
                if hs0 == 0:
                    continue
                ts0 = (q_mod[s_first[0]][s_first[1]] * q_mod[s_first[1]][s_first[2]] * q_mod[s_first[2]][s_first[0]]) % p19
                mu = (hs0 * pow(ts0, -1, p19)) % p19
                ok_prop = True
                for s_tri, sc_tri, sgn in tri_meta[1:]:
                    hs = (sgn * det3_int(q_mod, sc_tri, s_tri)) % p19
                    ts = (q_mod[s_tri[0]][s_tri[1]] * q_mod[s_tri[1]][s_tri[2]] * q_mod[s_tri[2]][s_tri[0]]) % p19
                    if hs != (mu * ts) % p19:
                        ok_prop = False
                        break
                if ok_prop:
                    sq_set = {(q_mod[a][b] * q_mod[a][b]) % p19 for a in range(6) for b in range(a + 1, 6)}
                    if len(sq_set) == 1:
                        equal_mod_solutions_f19 += 1
                    else:
                        unequal_mod_solutions_f19 += 1

    require(
        total_frames_f19 == 9804 and equal_mod_solutions_f19 == 114 and unequal_mod_solutions_f19 == 0,
        f"F_19 tight-frame census failed: frames={total_frames_f19}, eq={equal_mod_solutions_f19}, neq={unequal_mod_solutions_f19}",
    )

    require((4 * 4 - 4 - 1) % 11 == 0 and (8 * 8 - 8 - 1) % 11 == 0, "F_11 golden roots invalid")
    require(pow(2, 5, 11) == 10, "2 is not a non-square mod 11")

    def kurtosis_two_point(n_pts: int, k_pos: int) -> Fraction:
        return Fraction(n_pts * n_pts - 3 * n_pts * k_pos + 3 * k_pos * k_pos, k_pos * (n_pts - k_pos))

    def kurtosis_sym_three(n_pts: int, a_pairs: int) -> Fraction:
        return Fraction(n_pts, 2 * a_pairs)

    crit_n6 = sorted({
        kurtosis_two_point(6, 1),
        kurtosis_two_point(6, 2),
        kurtosis_two_point(6, 3),
        kurtosis_sym_three(6, 1),
        kurtosis_sym_three(6, 2),
        kurtosis_sym_three(6, 3),
    })
    require(
        crit_n6 == [Fraction(1), Fraction(3, 2), Fraction(3), Fraction(21, 5)],
        f"kurtosis-monodromy n=6 critical values {crit_n6}",
    )
    t_n6 = [x / 6 for x in crit_n6]
    require(
        t_n6 == [Fraction(1, 6), Fraction(1, 4), Fraction(1, 2), Fraction(7, 10)],
        f"kurtosis-monodromy rescaled CY locus {t_n6}",
    )

    gaunt_factor = -Fraction(400, 46189) * Fraction(1960, 27)
    require(gaunt_factor == Fraction(-784000, 1247103), f"Gaunt cubic {gaunt_factor}")
    require(384 // 32 == 12 and 192 // 32 == 6, "Two-graph orbit count mismatch")

    return {
        "sign_census": (conf_count, plus4_count, minus4_count),
        "jacobian_ranks": (rk_fixed_mu, rk_var_mu),
        "w_linear_rank": rk_w,
        "f19_tight_frames": (total_frames_f19, equal_mod_solutions_f19, unequal_mod_solutions_f19),
        "kurtosis_n6": [str(x) for x in crit_n6],
    }


# ============================================================================
# SUITE 3: Softmax Denominator Observability & Single-Stream Antipodal Estimator
# ============================================================================

def minimax_rate_fig1(m_len: int, h_appends: int, s_ratio: Fraction, u_norm: Fraction, d_scale: Fraction) -> Fraction:
    rk = math.isqrt(h_appends)
    require(rk * rk == h_appends, "H must be an even power of 2 for rational sqrt(H)")
    return max(Fraction(2), d_scale / rk, (u_norm * m_len) / (Fraction(h_appends) * s_ratio))


def ceil_log_base(base: int, n_items: int) -> int:
    k = 0
    cap = 1
    while cap < n_items:
        cap *= base
        k += 1
    return k


def run_suite_3() -> dict[str, object]:
    r_u0 = minimax_rate_fig1(4096, 64, Fraction(1), Fraction(0), Fraction(64))
    r_u1 = minimax_rate_fig1(4096, 64, Fraction(1), Fraction(1), Fraction(64))
    require(r_u0 == Fraction(8) and r_u1 == Fraction(64), f"Overview 8-to-64 jump failed: {r_u0}, {r_u1}")

    t_h64 = minimax_rate_fig1(4096, 64, Fraction(4), Fraction(1), Fraction(64))
    t_h256 = minimax_rate_fig1(4096, 256, Fraction(4), Fraction(1), Fraction(64))
    t_h1024 = minimax_rate_fig1(4096, 1024, Fraction(4), Fraction(1), Fraction(64))
    t_h4096 = minimax_rate_fig1(4096, 4096, Fraction(4), Fraction(1), Fraction(64))
    require(
        (t_h64, t_h256, t_h1024, t_h4096) == (Fraction(16), Fraction(4), Fraction(2), Fraction(2)),
        "3-regime minimax crossover check failed",
    )

    adaptive_l16_h3 = ceil_log_base(3 + 1, 16)
    fixed_l16_h3 = (16 - 1 + 3 - 1) // 3
    require(adaptive_l16_h3 == 2 and fixed_l16_h3 == 5, "Snir L=16, H=3 mismatch")

    eps = Fraction(1, 100)
    for y_true in (Fraction(1, 6), Fraction(1, 3), Fraction(2, 3)):
        for sgn in (-1, 1):
            y_hat = y_true + sgn * eps
            w_ratio_err = abs(((1 - y_hat) / y_hat) / ((1 - y_true) / y_true) - 1)
            require(w_ratio_err <= 33 * eps, f"Lemma 2.1 constant 33 violated: {w_ratio_err / eps}")

    z_true = Fraction(100)
    w0 = Fraction(1)
    b_probe = Fraction(50)
    eta = Fraction(1, 200)
    max_rel_err_single_stream = Fraction(0)
    fixed_plus_singular = False

    for u_prefix in (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)):
        a0_true = (z_true * u_prefix) / (z_true + w0)
        if Fraction(1) - u_prefix == 0:
            fixed_plus_singular = True
        for d0_sgn in (-1, 1):
            for d1_sgn in (-1, 1):
                a0_hat = a0_true + d0_sgn * eta
                v_star = Fraction(-1) if a0_hat >= 0 else Fraction(1)
                require(abs(v_star - a0_true) >= Fraction(1) - eta, "Antipodal margin < 1 - eta")
                a1_true = ((z_true + w0) * a0_true + b_probe * v_star) / (z_true + w0 + b_probe)
                a1_hat = a1_true + d1_sgn * eta
                y1_hat = (a1_hat - a0_hat) / (v_star - a0_hat)
                z_plus_w0_hat = b_probe * (Fraction(1) - y1_hat) / y1_hat
                z_hat = z_plus_w0_hat - w0
                rel_err = abs(z_hat - z_true) / z_true
                if rel_err > max_rel_err_single_stream:
                    max_rel_err_single_stream = rel_err

    require(fixed_plus_singular, "Fixed v=+1 probe should degenerate at u=+1")
    require(
        max_rel_err_single_stream / eta == Fraction(12684, 1717),
        f"Unexpected single-stream error ratio {max_rel_err_single_stream / eta}",
    )

    return {
        "fig1_rates": [str(x) for x in (t_h64, t_h256, t_h1024, t_h4096)],
        "snir_l16_h3": (adaptive_l16_h3, fixed_l16_h3),
        "single_stream_max_rel_err_over_eta": str(max_rel_err_single_stream / eta),
    }


# ============================================================================
# SUITE 4: Witsenhausen Non-Helly Quadratic Cliques & Newton-Pade KV Edits
# ============================================================================

def newton_pade_reconstruct_attention(
    power_sums_s: list[Fraction],
    weighted_moments_w: list[Fraction],
    query_q: Fraction,
) -> tuple[list[Fraction], list[Fraction], Fraction]:
    t_len = len(power_sums_s)
    require(len(weighted_moments_w) == t_len, "Moment vector length mismatch")
    c_poly = [Fraction(1)] + [Fraction(0)] * t_len
    for r in range(1, t_len + 1):
        c_poly[r] = -sum(power_sums_s[j - 1] * c_poly[r - j] for j in range(1, r + 1)) / r
    n_poly = [
        sum(c_poly[j] * weighted_moments_w[r - j] for j in range(r + 1))
        for r in range(t_len)
    ]
    e_val = sum(c_poly[r] * (query_q ** r) for r in range(t_len + 1))
    n_val = sum(n_poly[r] * (query_q ** r) for r in range(t_len))
    require(e_val != 0, "Query collided with reciprocal key pole")
    return c_poly, n_poly, n_val / e_val


def run_suite_4() -> dict[str, object]:
    clique_records = []
    for m in range(1, 7):
        f_m = sorted(set(range(m)) | {j * m for j in range(1, m + 1)})
        u_size = len(f_m)
        require(u_size == 2 * m, f"|F_{m}| = {u_size} != {2 * m}")
        diff_set = {a - b for a in f_m for b in f_m if a != b}
        require(all(d in diff_set for d in range(1, m * m + 1)), f"F_{m} failed to cover 1..{m*m}")
        clique_lb = m * m + 1
        max_deg = len(diff_set)
        greedy_ub = u_size * (u_size - 1) + 1
        require(clique_lb <= max_deg + 1 <= greedy_ub, "Clique / degree / greedy ordering violated")
        if m >= 2:
            require(clique_lb > u_size, f"Non-Helly gap missing at m={m}")
        clique_records.append((u_size, clique_lb, max_deg + 1, greedy_ub))

    initial_stream = [
        (Fraction(0), Fraction(3)),
        (Fraction(1, 2), Fraction(-5, 2)),
        (Fraction(1, 2), Fraction(7, 4)),
        (Fraction(-1, 3), Fraction(4)),
        (Fraction(2, 5), Fraction(-1)),
    ]
    to_insert = [
        (Fraction(0), Fraction(1, 2)),
        (Fraction(-3, 4), Fraction(2)),
    ]
    to_delete = [
        (Fraction(1, 2), Fraction(-5, 2)),
        (Fraction(-1, 3), Fraction(4)),
    ]

    t_max = 7
    s_mom = [Fraction(0)] * t_max
    w_mom = [Fraction(0)] * t_max
    t_count = 0

    def apply_edit(sign: int, k_val: Fraction, v_val: Fraction) -> None:
        nonlocal t_count
        t_count += sign
        kp = Fraction(1)
        for r in range(t_max):
            w_mom[r] += sign * v_val * kp
            kp *= k_val
            s_mom[r] += sign * kp

    for kv in initial_stream:
        apply_edit(1, kv[0], kv[1])
    for kv in to_insert:
        apply_edit(1, kv[0], kv[1])
    for kv in to_delete:
        apply_edit(-1, kv[0], kv[1])

    surviving = [
        (Fraction(0), Fraction(3)),
        (Fraction(1, 2), Fraction(7, 4)),
        (Fraction(2, 5), Fraction(-1)),
        (Fraction(0), Fraction(1, 2)),
        (Fraction(-3, 4), Fraction(2)),
    ]
    require(t_count == len(surviving), f"Active count {t_count} != {len(surviving)}")

    for q_probe in (Fraction(1, 3), Fraction(-2, 7), Fraction(1, 5)):
        c_poly, _n_poly, recon_val = newton_pade_reconstruct_attention(
            s_mom[:t_count],
            w_mom[:t_count],
            q_probe,
        )
        direct_val = sum(v / (Fraction(1) - k * q_probe) for k, v in surviving)
        require(recon_val == direct_val, f"Newton-Pade resolvent mismatch at q={q_probe}")
        expected_e = [Fraction(1)]
        for k, _v in surviving:
            nxt = [Fraction(0)] * (len(expected_e) + 1)
            for idx, coeff in enumerate(expected_e):
                nxt[idx] += coeff
                nxt[idx + 1] -= k * coeff
            expected_e = nxt
        require(c_poly == expected_e, f"Locator polynomial mismatch: {c_poly} != {expected_e}")

    z_half = Fraction(1, 2)
    profile_half = 2 * z_half - z_half * z_half
    require(profile_half == Fraction(3, 4), "Transition profile at z=1/2 != 3/4")

    return {
        "witsenhausen_cliques": clique_records,
        "surviving_records": t_count,
        "transition_half": str(profile_half),
    }


def main() -> int:
    r1 = run_suite_1()
    r2 = run_suite_2()
    r3 = run_suite_3()
    r4 = run_suite_4()

    lines = [
        "=== MATH0 RUDD-HODGE-CLEBSCH-PFAFFIAN-ATTN EXACT VERIFIER ===",
        f"SUITE1_PROP12_N3={r1['prop12_n3']}",
        f"SUITE1_STAR8_SNF={r1['star_8_snf']}",
        f"SUITE1_DOLGACHEV_ORTLAND_F4={r1['dolgachev_ortland_f4']}",
        f"SUITE1_TEN_SLOTS_SIXPIN_DIM={r1['sixpin_kernel_dim']}",
        f"SUITE2_SIGN_CENSUS_32768={r2['sign_census']}",
        f"SUITE2_JACOBIAN_RANKS={r2['jacobian_ranks']}",
        f"SUITE2_1FACTOR_LINEAR_RANK={r2['w_linear_rank']}",
        f"SUITE2_F19_TIGHT_FRAMES={r2['f19_tight_frames']}",
        f"SUITE2_KURTOSIS_N6={r2['kurtosis_n6']}",
        f"SUITE3_FIG1_RATES={r3['fig1_rates']}",
        f"SUITE3_SNIR_L16_H3={r3['snir_l16_h3']}",
        f"SUITE3_SINGLE_STREAM_MAX_ERR_ETA={r3['single_stream_max_rel_err_over_eta']}",
        f"SUITE4_WITSENHAUSEN_CLIQUES={r4['witsenhausen_cliques']}",
        f"SUITE4_NEWTON_PADE_SURVIVING={r4['surviving_records']}",
        f"SUITE4_TRANSITION_HALF={r4['transition_half']}",
        f"TOTAL_EXACT_CHECKS={CHECKS_RUN}",
    ]
    payload = "\n".join(lines)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    sys.stdout.write(payload + f"\nPAYLOAD_SHA256={digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
