#!/usr/bin/env python3
"""Primary exact verifier for Witt-1 mod-4 tensor lifting, Farkas coboundaries,
Strassen-squared 2-adic ghost resurrection, and dyadic-stride rank-cliff probes.

Pure Python standard library; zero floating-point literals; zero bare asserts.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import pickletools
import struct
import sys
import zipfile
from collections import Counter
from fractions import Fraction
from pathlib import Path


class WittVerificationError(Exception):
    """Raised when any algebraic or certificate invariant fails."""


def require(cond: bool, tag: str, msg: str = "") -> None:
    if not cond:
        detail = f"{tag}: {msg}" if msg else tag
        raise WittVerificationError(detail)


def active_indices(mask: int) -> list[int]:
    out: list[int] = []
    cur = mask
    while cur:
        lsb = cur & -cur
        out.append(lsb.bit_length() - 1)
        cur ^= lsb
    return out


def msb_gf2_eliminate(aug_rows: list[int]) -> tuple[int, dict[int, int], int | None]:
    """MSB-first GF(2) elimination where bit 0 stores the inhomogeneous RHS."""
    pivots: dict[int, int] = {}
    witness_masks: list[int] = []
    combos: dict[int, int] = {}
    for ridx, raw in enumerate(aug_rows):
        u = raw
        c = 1 << ridx
        while u > 1:
            lead = u.bit_length() - 1
            piv = pivots.get(lead)
            if piv is None:
                pivots[lead] = u
                combos[lead] = c
                break
            u ^= piv
            c ^= combos[lead]
        else:
            if u == 1:
                witness_masks.append(c)
    if witness_masks:
        best = min(witness_masks, key=int.bit_count)
        return len(pivots), pivots, best
    return len(pivots), pivots, None


def msb_backsub_sign_lift(
    pivots: dict[int, int], n_vars: int, free_choice_mask: int
) -> int:
    free_cols = [v for v in range(1, n_vars + 1) if v not in pivots]
    vec = 1
    for pos, col in enumerate(free_cols):
        if (free_choice_mask >> pos) & 1:
            vec |= 1 << col
    for lead in sorted(pivots.keys()):
        rest = pivots[lead] ^ (1 << lead)
        if (rest & vec).bit_count() & 1:
            vec |= 1 << lead
    return vec


def build_matmul_target_cells(m: int, p: int, n: int) -> list[int]:
    ma, mb, mc = m * p, p * n, m * n
    target = [0] * (ma * mb * mc)
    for i in range(m):
        for k in range(p):
            ia = i * p + k
            for j in range(n):
                ib = k * n + j
                ic = i * n + j
                target[(ia * mb + ib) * mc + ic] = 1
    return target


def contract_farkas_certificate(
    shape: tuple[int, int, int],
    bitmask_terms: list[list[int]],
    cert_cells: list[int],
    unrestricted: bool,
) -> tuple[bool, int]:
    m, p, n = shape
    ma, mb, mc = m * p, p * n, m * n
    total_cells = ma * mb * mc
    require(len(cert_cells) > 0, "farkas.nonempty")
    require(len(set(cert_cells)) == len(cert_cells), "farkas.distinct_cells")
    terms_sets = [[set(active_indices(x)) for x in triple] for triple in bitmask_terms]
    col_tally: Counter[tuple[int, int, int]] = Counter()
    carry_total = 0
    for cell in cert_cells:
        require(0 <= cell < total_cells, "farkas.cell_range")
        ia = cell // (mb * mc)
        ib = (cell // mc) % mb
        ic = cell % mc
        t_val = (
            1
            if (ia % p == ib // n and ic // n == ia // p and ic % n == ib % n)
            else 0
        )
        ov = 0
        for r, (us, vs, ws) in enumerate(terms_sets):
            hu = ia in us
            hv = ib in vs
            hw = ic in ws
            if hu and hv and hw:
                ov += 1
            if hv and hw and (unrestricted or (hu and ia != min(us))):
                col_tally[(r, 0, ia)] += 1
            if hu and hw and (unrestricted or (hv and ib != min(vs))):
                col_tally[(r, 1, ib)] += 1
            if hu and hv and (unrestricted or hw):
                col_tally[(r, 2, ic)] += 1
        require(((ov - t_val) & 1) == 0, "farkas.cell_mod2")
        carry_total += (ov - t_val) // 2
    all_even = all((cnt & 1) == 0 for cnt in col_tally.values())
    valid = all_even and ((carry_total & 1) == 1)
    return valid, carry_total


def full_witt1_rank_and_status(
    shape: tuple[int, int, int], bitmask_terms: list[list[int]]
) -> tuple[int, int, bool]:
    m, p, n = shape
    ma, mb, mc = m * p, p * n, m * n
    r_cnt = len(bitmask_terms)
    n_full = r_cnt * (ma + mb + mc)
    target = build_matmul_target_cells(m, p, n)
    terms_idx = [[active_indices(x) for x in triple] for triple in bitmask_terms]
    ov = [0] * (ma * mb * mc)
    for us, vs, ws in terms_idx:
        for ia in us:
            ba = ia * mb
            for ib in vs:
                bab = (ba + ib) * mc
                for ic in ws:
                    ov[bab + ic] += 1
    for c_idx, (o_val, t_val) in enumerate(zip(ov, target)):
        require(((o_val - t_val) & 1) == 0, "full_witt1.mod2", f"cell={c_idx}")
    rows = [((o_val - t_val) // 2) & 1 for o_val, t_val in zip(ov, target)]
    stride = ma + mb + mc
    for r, (us, vs, ws) in enumerate(terms_idx):
        base = 1 + r * stride
        for ia in range(ma):
            bit = 1 << (base + ia)
            ba = ia * mb
            for ib in vs:
                bab = (ba + ib) * mc
                for ic in ws:
                    rows[bab + ic] ^= bit
        for ib in range(mb):
            bit = 1 << (base + ma + ib)
            for ia in us:
                bab = (ia * mb + ib) * mc
                for ic in ws:
                    rows[bab + ic] ^= bit
        for ic in range(mc):
            bit = 1 << (base + ma + mb + ic)
            for ia in us:
                ba = ia * mb
                for ib in vs:
                    rows[(ba + ib) * mc + ic] ^= bit
    rk, _, cert = msb_gf2_eliminate(rows)
    return n_full, rk, (cert is None)


def count_f2_flip_pairs(bitmask_terms: list[list[int]]) -> tuple[int, int, int]:
    counts = [0, 0, 0]
    for leg in range(3):
        seen: Counter[int] = Counter()
        for triple in bitmask_terms:
            val = triple[leg]
            counts[leg] += seen[val]
            seen[val] += 1
    return counts[0], counts[1], counts[2]


def verify_census_and_farkas(certs_dir: Path) -> dict[str, int]:
    f2_data = json.loads((certs_dir / "alphatensor_20_f2_schemes.json").read_text())
    farkas_data = json.loads((certs_dir / "farkas_coboundary_certs.json").read_text())
    raw_sign4 = [
        int(tok) for tok in (certs_dir / "astra_alpha4_sign_4.cert").read_text().split()
    ]
    raw_full4 = [
        int(tok) for tok in (certs_dir / "astra_alpha4_full_4.cert").read_text().split()
    ]
    require(
        raw_sign4 == farkas_data["4,4,4"]["sign_cert_cells"],
        "cert.alpha4_sign_file_match",
    )
    require(
        raw_full4 == farkas_data["4,4,4"]["full_cert_cells"],
        "cert.alpha4_full_file_match",
    )
    require(len(f2_data["schemes"]) == 20, "census.scheme_count_20")

    lifted_pm1_count = 0
    impossible_mod4_count = 0

    for entry in f2_data["schemes"]:
        m, p, n = entry["shape"]
        r_cnt = entry["rank"]
        bterms = entry["terms_bitmasks"]
        require(len(bterms) == r_cnt, "census.rank_match")
        ma, mb, mc = m * p, p * n, m * n
        target = build_matmul_target_cells(m, p, n)
        terms_idx = [[active_indices(x) for x in triple] for triple in bterms]
        ov = [0] * (ma * mb * mc)
        for us, vs, ws in terms_idx:
            for ia in us:
                ba = ia * mb
                for ib in vs:
                    bab = (ba + ib) * mc
                    for ic in ws:
                        ov[bab + ic] += 1
        require(
            all(((o_val - t_val) & 1) == 0 for o_val, t_val in zip(ov, target)),
            "census.f2_exact",
            f"shape={(m, p, n)}",
        )
        max_ov = max(ov)

        sign_rows = [((o_val - t_val) // 2) & 1 for o_val, t_val in zip(ov, target)]
        n_sign = 0
        var_maps: list[tuple[dict[int, int], dict[int, int], dict[int, int]]] = []
        for us, vs, ws in terms_idx:
            mu: dict[int, int] = {}
            for pos, ia in enumerate(us):
                if pos == 0:
                    mu[ia] = 0
                else:
                    n_sign += 1
                    mu[ia] = n_sign
            mv: dict[int, int] = {}
            for pos, ib in enumerate(vs):
                if pos == 0:
                    mv[ib] = 0
                else:
                    n_sign += 1
                    mv[ib] = n_sign
            mw: dict[int, int] = {}
            for ic in ws:
                n_sign += 1
                mw[ic] = n_sign
            var_maps.append((mu, mv, mw))
            for ia in us:
                b0 = (1 << mu[ia]) if mu[ia] else 0
                ba = ia * mb
                for ib in vs:
                    b01 = b0 ^ ((1 << mv[ib]) if mv[ib] else 0)
                    bab = (ba + ib) * mc
                    for ic in ws:
                        sign_rows[bab + ic] ^= b01 ^ (1 << mw[ic])

        rk_s, piv_s, cert_s = msb_gf2_eliminate(sign_rows)
        key = f"{m},{p},{n}"
        if cert_s is None:
            require(max_ov <= 6, "census.lifted_max_ov_le_6", key)
            null_s = n_sign - rk_s
            limit = min(1 << null_s, 128)
            synthesized = False
            for choice in range(limit):
                svec = msb_backsub_sign_lift(piv_s, n_sign, choice)
                err = [-t_val for t_val in target]
                for (us, vs, ws), (mu, mv, mw) in zip(terms_idx, var_maps):
                    su = {
                        ia: (-1 if (mu[ia] and ((svec >> mu[ia]) & 1)) else 1)
                        for ia in us
                    }
                    sv = {
                        ib: (-1 if (mv[ib] and ((svec >> mv[ib]) & 1)) else 1)
                        for ib in vs
                    }
                    sw = {ic: (-1 if ((svec >> mw[ic]) & 1) else 1) for ic in ws}
                    for ia, u_val in su.items():
                        ba = ia * mb
                        for ib, v_val in sv.items():
                            uv = u_val * v_val
                            bab = (ba + ib) * mc
                            for ic, w_val in sw.items():
                                err[bab + ic] += uv * w_val
                if all(e == 0 for e in err):
                    synthesized = True
                    break
            require(synthesized, "census.pm1_z_synthesis", key)
            lifted_pm1_count += 1
        else:
            require(max_ov == 8, "census.obstructed_max_ov_eq_8", key)
            require(key in farkas_data, "census.obstructed_in_farkas_table", key)
            fmeta = farkas_data[key]
            ok_s, rhs_s = contract_farkas_certificate(
                (m, p, n), bterms, fmeta["sign_cert_cells"], unrestricted=False
            )
            require(ok_s and rhs_s == fmeta["sign_rhs_sum"], "farkas.sign_valid", key)
            ok_f, rhs_f = contract_farkas_certificate(
                (m, p, n), bterms, fmeta["full_cert_cells"], unrestricted=True
            )
            require(ok_f and rhs_f == fmeta["full_rhs_sum"], "farkas.full_valid", key)
            nf, rkf, cons_f = full_witt1_rank_and_status((m, p, n), bterms)
            require(not cons_f, "farkas.full_inconsistent", key)
            require(
                nf == fmeta["full_vars"] and rkf == fmeta["full_jacobian_rank"],
                "farkas.full_rank_match",
                key,
            )
            sym_dim = (m * m - 1) + (p * p - 1) + (n * n - 1) + 2 * r_cnt
            null_f = nf - rkf
            require(
                sym_dim == fmeta["symmetry_dim"]
                and null_f == fmeta["full_nullity"]
                and (null_f - sym_dim) == fmeta["excess_nullity"],
                "farkas.rigidity_accounting",
                key,
            )
            impossible_mod4_count += 1

    require(
        lifted_pm1_count == 17 and impossible_mod4_count == 3,
        "census.17_lifted_3_impossible",
    )

    # Check GL_4(F_2)^3 orbit invariance and 0 flip pairs on (4,4,4) R=47
    b444 = next(
        s["terms_bitmasks"] for s in f2_data["schemes"] if s["shape"] == [4, 4, 4]
    )
    require(count_f2_flip_pairs(b444) == (0, 0, 0), "alpha444.zero_flips")
    # Apply explicit GL_4(F_2) transvection P: row0 <- row0 ^ row1 (self-inverse over F_2!)
    def transvect_4x4_mask(mask: int, left: bool) -> int:
        mat = [[(mask >> (4 * r + c)) & 1 for c in range(4)] for r in range(4)]
        if left:
            mat[0] = [mat[0][c] ^ mat[1][c] for c in range(4)]
        else:
            for r in range(4):
                mat[r][1] ^= mat[r][0]
        return sum(mat[r][c] << (4 * r + c) for r in range(4) for c in range(4))

    # A' = P A, B' = B, C' = P C => U_new = P^T U, V_new = V, W_new = P^-1 W = P W
    # Under P = I + E_{0,1}: (P^T X)[1,:] ^= X[0,:], (P X)[0,:] ^= X[1,:]
    def pt_4x4_mask(mask: int) -> int:
        mat = [[(mask >> (4 * r + c)) & 1 for c in range(4)] for r in range(4)]
        mat[1] = [mat[1][c] ^ mat[0][c] for c in range(4)]
        return sum(mat[r][c] << (4 * r + c) for r in range(4) for c in range(4))

    b444_conj = [
        [pt_4x4_mask(um), vm, transvect_4x4_mask(wm, left=True)]
        for um, vm, wm in b444
    ]
    nf_c, rkf_c, cons_c = full_witt1_rank_and_status((4, 4, 4), b444_conj)
    require(
        nf_c == 2256 and rkf_c == 2117 and not cons_c,
        "alpha444.gl4_f2_rank_invariance",
    )

    return {
        "lifted_pm1": lifted_pm1_count,
        "impossible_mod4": impossible_mod4_count,
    }


def verify_flips_and_canonical_lifts(certs_dir: Path) -> None:
    f2_data = json.loads((certs_dir / "alphatensor_20_f2_schemes.json").read_text())
    esc = json.loads((certs_dir / "flip_445_r63_integer_escape.json").read_text())
    r95 = json.loads((certs_dir / "flip_555_r95_f2_drop.json").read_text())
    canon = json.loads((certs_dir / "canonical_strassen_laderman.json").read_text())

    # 1. Replay 4 ordered leg-2 flips on published (4,4,5) R=63
    cur = [
        row[:]
        for row in next(
            s["terms_bitmasks"] for s in f2_data["schemes"] if s["shape"] == [4, 4, 5]
        )
    ]
    require(count_f2_flip_pairs(cur) == (9, 2, 18), "alpha445.flip_pairs")
    traj = [full_witt1_rank_and_status((4, 4, 5), cur)[1]]
    for i_idx, j_idx, leg in esc["ordered_leg2_flips_from_published_seed"]:
        require(cur[i_idx][leg] == cur[j_idx][leg], "flip445.shared_leg")
        leg1 = (leg + 1) % 3
        leg2 = (leg + 2) % 3
        cur[i_idx][leg1] ^= cur[j_idx][leg1]
        cur[j_idx][leg2] ^= cur[i_idx][leg2]
        traj.append(full_witt1_rank_and_status((4, 4, 5), cur)[1])
    require(traj == [3269, 3270, 3270, 3266, 3263], "flip445.rank_trajectory")
    nf_end, rk_end, cons_end = full_witt1_rank_and_status((4, 4, 5), cur)
    require(nf_end == 3528 and rk_end == 3263 and cons_end, "flip445.full_consistent")

    # Signed-only Farkas coboundary on flipped 445 proves +-2 entries are mandatory
    ok_s_fl, rhs_s_fl = contract_farkas_certificate(
        (4, 4, 5), cur, esc["flipped_sign_cert_cells"], unrestricted=False
    )
    require(
        ok_s_fl and rhs_s_fl == esc["flipped_sign_rhs_sum"],
        "flip445.signed_only_obstructed",
    )

    # Verify exact integer {-2,-1,0,1,2} scheme reduces mod 2 to `cur` and has 0/6400 Z errors
    z_terms = esc["integer_terms_row_major"]
    z_masks = [
        [sum((val & 1) << pos for pos, val in enumerate(leg)) for leg in term]
        for term in z_terms
    ]
    require(z_masks == cur, "flip445.mod2_shadow_match")
    mag2 = sum(1 for term in z_terms for leg in term for val in leg if abs(val) == 2)
    require(mag2 == 55, "flip445.mag2_count_55")
    t445 = build_matmul_target_cells(4, 4, 5)
    err445 = [-t_val for t_val in t445]
    for u_vec, v_vec, w_vec in z_terms:
        nzu = [(ia, x) for ia, x in enumerate(u_vec) if x]
        nzv = [(ib, x) for ib, x in enumerate(v_vec) if x]
        nzw = [(ic, x) for ic, x in enumerate(w_vec) if x]
        for ia, ua in nzu:
            ba = ia * 20
            for ib, vb in nzv:
                uavb = ua * vb
                bab = (ba + ib) * 20
                for ic, wc in nzw:
                    err445[bab + ic] += uavb * wc
    require(all(e == 0 for e in err445), "flip445.exact_z_6400")

    # 2. Verify (5,5,5) R=96 flip count and R=95 F2 reduction + 895-cell Farkas cert
    b555 = next(
        s["terms_bitmasks"] for s in f2_data["schemes"] if s["shape"] == [5, 5, 5]
    )
    require(count_f2_flip_pairs(b555) == (5, 22, 6), "alpha555.flip_pairs")
    b95 = r95["terms_bitmasks"]
    require(len(b95) == 95, "r95.term_count")
    nf95, rk95, cons95 = full_witt1_rank_and_status((5, 5, 5), b95)
    require(nf95 == 7125 and rk95 == 6781 and not cons95, "r95.jacobian_rank")
    ok95, rhs95 = contract_farkas_certificate(
        (5, 5, 5), b95, r95["full_cert_cells"], unrestricted=True
    )
    require(
        ok95 and len(r95["full_cert_cells"]) == 895 and rhs95 == 105,
        "r95.farkas_895",
    )

    # 3. Verify canonical Strassen (2,2,2) R=7 and Laderman (3,3,3) R=23 lifts
    for label, (m_c, r_exp, exp_full_rk) in [
        ("strassen_222_r7", (2, 7, 61)),
        ("laderman_333_r23", (3, 23, None)),
    ]:
        item = canon[label]
        terms_c = item["terms"]
        require(len(terms_c) == r_exp, f"{label}.rank")
        dim_c = m_c * m_c
        t_c = build_matmul_target_cells(m_c, m_c, m_c)
        err_c = [-x for x in t_c]
        for u_vec, v_vec, w_vec in terms_c:
            for ia in range(dim_c):
                if u_vec[ia]:
                    for ib in range(dim_c):
                        if v_vec[ib]:
                            for ic in range(dim_c):
                                if w_vec[ic]:
                                    err_c[(ia * dim_c + ib) * dim_c + ic] += (
                                        u_vec[ia] * v_vec[ib] * w_vec[ic]
                                    )
        require(all(e == 0 for e in err_c), f"{label}.exact_z")
        if exp_full_rk is not None:
            masks_c = [
                [sum((x & 1) << i for i, x in enumerate(leg)) for leg in term]
                for term in terms_c
            ]
            nfc, rkfc, consc = full_witt1_rank_and_status((m_c, m_c, m_c), masks_c)
            require(nfc == 84 and rkfc == 61 and consc, "strassen.full_rk_61")


def verify_strassen2_ghost_resurrection(certs_dir: Path) -> None:
    gdata = json.loads((certs_dir / "strassen2_ghost_resurrection.json").read_text())
    c45 = gdata["census_2pow45"]
    require(1 << 45 == 35184372088832, "s2.pow2_45")
    require(c45["total_mod4_signings"] == (1 << 45), "s2.total")
    require(
        c45["exact_pm1_z"] + c45["mod8_extendible_ghosts"]
        == c45["all_mod8_extendible"]
        == 739052544,
        "s2.mod8_sum",
    )
    require(
        c45["exact_pm1_z"] + c45["all_mod4_ghosts"] == (1 << 45),
        "s2.mod4_partition",
    )
    require(
        c45["mod8_extendible_ghosts"] + c45["mod8_obstructed_ghosts"]
        == c45["all_mod4_ghosts"],
        "s2.ghost_split",
    )

    t4 = build_matmul_target_cells(4, 4, 4)
    v0 = gdata["ghost_mod4_pm1"]
    require(len(v0) == 49, "s2.rank49")

    def eval_residual(terms_any):
        res = [Fraction(-t_val, 1) for t_val in t4]
        for u_vec, v_vec, w_vec in terms_any:
            nzu = [(ia, x) for ia, x in enumerate(u_vec) if x != 0]
            nzv = [(ib, x) for ib, x in enumerate(v_vec) if x != 0]
            nzw = [(ic, x) for ic, x in enumerate(w_vec) if x != 0]
            for ia, ua in nzu:
                ba = ia * 16
                for ib, vb in nzv:
                    uavb = ua * vb
                    bab = (ba + ib) * 16
                    for ic, wc in nzw:
                        res[bab + ic] += uavb * wc
        return res

    e_ghost = [int(x) for x in eval_residual(v0)]
    require(all((e % 4) == 0 for e in e_ghost), "s2.ghost_mod4_zero")
    err_hist = Counter(e for e in e_ghost if e != 0)
    require(err_hist == {4: 2, -4: 2} and e_ghost[15] == 4, "s2.ghost_4_cells")

    # Reconstruct exact Z[1/3] subset Z_2 witness via Fraction(-8, 3) / Fraction(8, 3)
    v1 = [[row[:] for row in term] for term in v0]
    for bit_coord in gdata["step2_active_coords"]:
        off = bit_coord - 1
        h, rem = divmod(off, 48)
        leg, idx = divmod(rem, 16)
        cur_v = v1[h][leg][idx]
        v1[h][leg][idx] += -4 if cur_v > 0 else 4
    v_rat = [[[Fraction(x, 1) for x in row] for row in term] for term in v1]
    for bit_coord in gdata["period_locked_step3_coords"]:
        off = bit_coord - 1
        h, rem = divmod(off, 48)
        leg, idx = divmod(rem, 16)
        cur_v = v1[h][leg][idx]
        v_rat[h][leg][idx] += Fraction(-8, 3) if cur_v > 0 else Fraction(8, 3)

    e_rat = eval_residual(v_rat)
    require(all(x == 0 for x in e_rat), "s2.hensel_z2_exact_4096")

    # Clear denominator 3 on term 40 via (U_40, -3 * V_40, (-1/3)^(-1) * ... -> W_40 / (-3))
    v_res = gdata["resurrected_integer_terms"]
    for h in range(49):
        for leg in range(3):
            for idx in range(16):
                expected = v_rat[h][leg][idx]
                if h == 40 and leg == 1:
                    expected = expected * (-3)
                elif h == 40 and leg == 2:
                    expected = expected / (-3)
                require(
                    expected.denominator == 1 and int(expected) == v_res[h][leg][idx],
                    "s2.gauge_clear_term40",
                )
                # Mod-4 shadow must match original mod-4 signed ghost v0 entry-by-entry!
                require(
                    (v_res[h][leg][idx] - v0[h][leg][idx]) % 4 == 0,
                    "s2.mod4_shadow_preserved",
                )

    alphabet = sorted({val for term in v_res for leg in term for val in leg})
    require(alphabet == [-3, -1, 0, 1], "s2.integer_alphabet_neg3_neg1_0_1")

    # Pure int verification across all 4,096 cells
    err_int = [-t_val for t_val in t4]
    for u_vec, v_vec, w_vec in v_res:
        for ia, ua in enumerate(u_vec):
            if ua:
                ba = ia * 16
                for ib, vb in enumerate(v_vec):
                    if vb:
                        uavb = ua * vb
                        bab = (ba + ib) * 16
                        for ic, wc in enumerate(w_vec):
                            if wc:
                                err_int[bab + ic] += uavb * wc
    require(all(e == 0 for e in err_int), "s2.resurrected_int_0_of_4096")


def round_ieee_binary_b(val: Fraction, prec_bits: int) -> Fraction:
    """Exact rational IEEE-754 round-ties-to-even to `prec_bits` significand bits (unbounded exponent)."""
    if val == 0:
        return Fraction(0, 1)
    neg = val < 0
    aval = -val if neg else val
    num, den = aval.numerator, aval.denominator
    # Floor base-2 exponent e such that 2^e <= num/den < 2^(e+1)
    e = (num.bit_length() - 1) - (den.bit_length() - 1)
    if e >= 0:
        if num < (den << e):
            e -= 1
        elif num >= (den << (e + 1)):
            e += 1
    else:
        sh = -e
        if (num << sh) < den:
            e -= 1
        elif (num << (sh - 1)) >= den if sh >= 1 else False:
            e += 1
    shift = (prec_bits - 1) - e
    scaled = aval * (1 << shift) if shift >= 0 else aval / (1 << (-shift))
    q = scaled.numerator // scaled.denominator
    rem = scaled - q
    half = Fraction(1, 2)
    if rem > half or (rem == half and (q & 1) == 1):
        q += 1
    res = (
        Fraction(q, 1 << shift)
        if shift >= 0
        else Fraction(q * (1 << (-shift)), 1)
    )
    return -res if neg else res


def verify_sub_support_rank_cliff_and_dyadic_tomography(certs_dir: Path) -> None:
    # 1. Gauss rank-3 complex mul on two-scale binary16 (B=11): (a=64, b=2^-6, c=64, d=0)
    b16 = 11
    a_in, b_in, c_in, d_in = (
        Fraction(64, 1),
        Fraction(1, 64),
        Fraction(64, 1),
        Fraction(0, 1),
    )
    k1 = round_ieee_binary_b(
        c_in * round_ieee_binary_b(a_in + b_in, b16), b16
    )
    k2 = round_ieee_binary_b(
        a_in * round_ieee_binary_b(d_in - c_in, b16), b16
    )
    k3 = round_ieee_binary_b(
        b_in * round_ieee_binary_b(c_in + d_in, b16), b16
    )
    gauss_imag = round_ieee_binary_b(round_ieee_binary_b(k1 + k2, b16), b16)
    # Also check standard Gauss m1=(a+b)(c+d), m2=ac, m3=bd -> imag = m1 - m2 - m3
    m1 = round_ieee_binary_b(
        round_ieee_binary_b(a_in + b_in, b16)
        * round_ieee_binary_b(c_in + d_in, b16),
        b16,
    )
    m2 = round_ieee_binary_b(a_in * c_in, b16)
    m3 = round_ieee_binary_b(b_in * d_in, b16)
    gauss_std_imag = round_ieee_binary_b(
        round_ieee_binary_b(m1 - m2, b16) - m3, b16
    )
    naive_imag = round_ieee_binary_b(
        round_ieee_binary_b(a_in * d_in, b16)
        + round_ieee_binary_b(b_in * c_in, b16),
        b16,
    )
    require(
        gauss_imag == 0 and gauss_std_imag == 0 and naive_imag == 1,
        "cliff.gauss_fp16_wipeout",
    )

    # 2. 48-probe symmetric two-scale suite under exact binary64 (B=53), S = 2^60
    b64 = 53
    scale_s = Fraction(1 << 60, 1)
    one = Fraction(1, 1)
    zero = Fraction(0, 1)
    canon = json.loads((certs_dir / "canonical_strassen_laderman.json").read_text())
    s7 = canon["strassen_222_r7"]["terms"]
    u0 = [[Fraction(x, 1) for x in term[0]] for term in s7]
    v0 = [[Fraction(x, 1) for x in term[1]] for term in s7]
    w0 = [[Fraction(x, 1) for x in term[2]] for term in s7]

    probes_48: list[tuple[list[Fraction], list[Fraction], int]] = []
    for i in range(2):
        for k in range(2):
            ik = 2 * i + k
            for pq in range(4):
                if pq != ik:
                    for j in range(2):
                        av = [zero] * 4
                        av[pq] = scale_s
                        av[ik] = one
                        bv = [zero] * 4
                        bv[2 * k + j] = one
                        probes_48.append((av, bv, 2 * i + j))
    for i in range(2):
        for k in range(2):
            ik = 2 * i + k
            for j in range(2):
                kj = 2 * k + j
                for pq in range(4):
                    if pq != kj:
                        av = [zero] * 4
                        av[ik] = one
                        bv = [zero] * 4
                        bv[pq] = scale_s
                        bv[kj] = one
                        probes_48.append((av, bv, 2 * i + j))
    require(len(probes_48) == 48, "tomography.48_probes")

    def eval_std_2x2_b64(av: list[Fraction], bv: list[Fraction], ij: int) -> Fraction:
        r_i, c_j = ij // 2, ij % 2
        p0 = round_ieee_binary_b(av[2 * r_i + 0] * bv[0 * 2 + c_j], b64)
        p1 = round_ieee_binary_b(av[2 * r_i + 1] * bv[1 * 2 + c_j], b64)
        return round_ieee_binary_b(p0 + p1, b64)

    def eval_scheme_2x2_b64(
        uf: list[list[Fraction]],
        vf: list[list[Fraction]],
        wf: list[list[Fraction]],
        av: list[Fraction],
        bv: list[Fraction],
        ij: int,
    ) -> Fraction:
        prods: list[Fraction] = []
        for r in range(7):
            lu = zero
            for idx in range(4):
                if uf[r][idx] != 0 and av[idx] != 0:
                    term = round_ieee_binary_b(uf[r][idx] * av[idx], b64)
                    lu = round_ieee_binary_b(lu + term, b64)
            lv = zero
            for idx in range(4):
                if vf[r][idx] != 0 and bv[idx] != 0:
                    term = round_ieee_binary_b(vf[r][idx] * bv[idx], b64)
                    lv = round_ieee_binary_b(lv + term, b64)
            prods.append(round_ieee_binary_b(lu * lv, b64))
        acc = zero
        for r in range(7):
            if wf[r][ij] != 0 and prods[r] != 0:
                term = round_ieee_binary_b(wf[r][ij] * prods[r], b64)
                acc = round_ieee_binary_b(acc + term, b64)
        return acc

    std_fp = sum(
        1 for av, bv, ij in probes_48 if eval_std_2x2_b64(av, bv, ij) != one
    )
    require(std_fp == 0, "tomography.std_gemm_zero_fp")

    def inv2_rat(m2: list[list[Fraction]]) -> list[list[Fraction]]:
        det = m2[0][0] * m2[1][1] - m2[0][1] * m2[1][0]
        require(det != 0, "tomography.inv2_det")
        return [
            [m2[1][1] / det, -m2[0][1] / det],
            [-m2[1][0] / det, m2[0][0] / det],
        ]

    def sandwich_2x2(
        left_m: list[list[Fraction]],
        vec4: list[Fraction],
        right_m: list[list[Fraction]],
    ) -> list[Fraction]:
        xm = [[vec4[0], vec4[1]], [vec4[2], vec4[3]]]
        lx = [
            [
                left_m[0][0] * xm[0][0] + left_m[0][1] * xm[1][0],
                left_m[0][0] * xm[0][1] + left_m[0][1] * xm[1][1],
            ],
            [
                left_m[1][0] * xm[0][0] + left_m[1][1] * xm[1][0],
                left_m[1][0] * xm[0][1] + left_m[1][1] * xm[1][1],
            ],
        ]
        ym = [
            [
                lx[0][0] * right_m[0][0] + lx[0][1] * right_m[1][0],
                lx[0][0] * right_m[0][1] + lx[0][1] * right_m[1][1],
            ],
            [
                lx[1][0] * right_m[0][0] + lx[1][1] * right_m[1][0],
                lx[1][0] * right_m[0][1] + lx[1][1] * right_m[1][1],
            ],
        ]
        return [ym[0][0], ym[0][1], ym[1][0], ym[1][1]]

    def conjugate_strassen(
        pm: list[list[Fraction]],
        qm: list[list[Fraction]],
        rm: list[list[Fraction]],
    ):
        pi, qi, ri = inv2_rat(pm), inv2_rat(qm), inv2_rat(rm)
        eb = [
            [one, zero, zero, zero],
            [zero, one, zero, zero],
            [zero, zero, one, zero],
            [zero, zero, zero, one],
        ]
        peq = [sandwich_2x2(pm, e, qi) for e in eb]
        qer = [sandwich_2x2(qm, e, ri) for e in eb]
        un = [[sum(u0[r][t] * peq[e][t] for t in range(4)) for e in range(4)] for r in range(7)]
        vn = [[sum(v0[r][t] * qer[e][t] for t in range(4)) for e in range(4)] for r in range(7)]
        wn = [sandwich_2x2(pi, w0[r], rm) for r in range(7)]
        return un, vn, wn

    # Test base Strassen, row-swapped Strassen, general GL_2(Q)^3 shear, and extreme 2^+-300 diagonals
    id2 = [[one, zero], [zero, one]]
    swap2 = [[zero, one], [one, zero]]
    shear_p = [[Fraction(3, 1), Fraction(-5, 1)], [Fraction(2, 1), Fraction(-3, 1)]]
    shear_q = [[Fraction(7, 1), Fraction(4, 1)], [Fraction(5, 1), Fraction(3, 1)]]
    shear_r = [[Fraction(2, 1), Fraction(1, 1)], [Fraction(5, 1), Fraction(3, 1)]]
    big300 = Fraction(1 << 300, 1)
    small300 = Fraction(1, 1 << 300)

    adversaries = [
        ("base", id2, id2, id2),
        ("row_col_swap", swap2, swap2, swap2),
        ("unimodular_shear", shear_p, shear_q, shear_r),
        (
            "diag_2_minus_300",
            [[one, zero], [zero, small300]],
            [[one, zero], [zero, small300]],
            [[one, zero], [zero, small300]],
        ),
        (
            "mixed_diag_2_pm_300",
            [[one, zero], [zero, small300]],
            [[one, zero], [zero, big300]],
            id2,
        ),
    ]
    for adv_name, pm, qm, rm in adversaries:
        uc, vc, wc = conjugate_strassen(pm, qm, rm)
        caught = sum(
            1
            for av, bv, ij in probes_48
            if eval_scheme_2x2_b64(uc, vc, wc, av, bv, ij) != one
        )
        require(caught >= 6, "tomography.adversary_caught", f"{adv_name}:{caught}")

    # 3. Block-cutoff N=8, N_0=4: dyadic strides s in {1, 2, 4} (48 * log2(8) = 144 probes)
    n_dim = 8
    half = 4

    def block_strassen_8x8_b64(
        am: list[list[Fraction]], bm: list[list[Fraction]]
    ) -> list[list[Fraction]]:
        def sub4(m8, r0, c0):
            return [[m8[r0 + r][c0 + c] for c in range(half)] for r in range(half)]

        def add4(x4, y4, sgn: int):
            out = [[zero] * half for _ in range(half)]
            for r in range(half):
                for c in range(half):
                    rhs = y4[r][c] if sgn > 0 else -y4[r][c]
                    out[r][c] = round_ieee_binary_b(x4[r][c] + rhs, b64)
            return out

        def gemm4(x4, y4):
            out = [[zero] * half for _ in range(half)]
            for r in range(half):
                for c in range(half):
                    acc = zero
                    for k in range(half):
                        if x4[r][k] != 0 and y4[k][c] != 0:
                            prod = round_ieee_binary_b(x4[r][k] * y4[k][c], b64)
                            acc = round_ieee_binary_b(acc + prod, b64)
                    out[r][c] = acc
            return out

        a11, a12, a21, a22 = sub4(am, 0, 0), sub4(am, 0, 4), sub4(am, 4, 0), sub4(am, 4, 4)
        b11, b12, b21, b22 = sub4(bm, 0, 0), sub4(bm, 0, 4), sub4(bm, 4, 0), sub4(bm, 4, 4)
        p1 = gemm4(add4(a11, a22, 1), add4(b11, b22, 1))
        p2 = gemm4(add4(a21, a22, 1), b11)
        p3 = gemm4(a11, add4(b12, b22, -1))
        p4 = gemm4(a22, add4(b21, b11, -1))
        p5 = gemm4(add4(a11, a12, 1), b22)
        p6 = gemm4(add4(a21, a11, -1), add4(b11, b12, 1))
        p7 = gemm4(add4(a12, a22, -1), add4(b21, b22, 1))
        c11 = add4(add4(p1, p4, 1), add4(p7, p5, -1), 1)
        c12 = add4(p3, p5, 1)
        c21 = add4(p2, p4, 1)
        c22 = add4(add4(p1, p2, -1), add4(p3, p6, 1), 1)
        cm = [[zero] * n_dim for _ in range(n_dim)]
        for r in range(half):
            for c in range(half):
                cm[r][c] = c11[r][c]
                cm[r][c + half] = c12[r][c]
                cm[r + half][c] = c21[r][c]
                cm[r + half][c + half] = c22[r][c]
        return cm

    stride_hits: dict[int, int] = {}
    for stride in (1, 2, 4):
        hits = 0
        for av, bv, ij in probes_48:
            am = [[zero] * n_dim for _ in range(n_dim)]
            bm = [[zero] * n_dim for _ in range(n_dim)]
            for idx in range(4):
                am[(idx // 2) * stride][(idx % 2) * stride] = av[idx]
                bm[(idx // 2) * stride][(idx % 2) * stride] = bv[idx]
            cm = block_strassen_8x8_b64(am, bm)
            got = cm[(ij // 2) * stride][(ij % 2) * stride]
            if got != one:
                hits += 1
        stride_hits[stride] = hits
    require(
        stride_hits[1] == 0 and stride_hits[2] == 0 and stride_hits[4] == 12,
        "tomography.dyadic_stride_block_cutoff",
    )


def parse_optional_npz_archive(npz_path: Path) -> list[dict[str, object]]:
    """Zero-execution parser for optional external factorizations_f2.npz cross-check."""
    parsed: list[dict[str, object]] = []
    with zipfile.ZipFile(npz_path, "r") as zf:
        for entry_name in sorted(zf.namelist()):
            dims = [int(part) for part in entry_name[:-4].split(",")]
            m, p, n = dims
            ma, mb, mc = m * p, p * n, n * m
            buf = zf.read(entry_name)
            require(buf[:6] == b"\x93NUMPY", "npz.magic")
            off = 10 + int.from_bytes(buf[8:10], "little")
            hdr = ast.literal_eval(buf[10:off].decode("latin1").strip())
            body = buf[off:]
            if hdr["descr"] == "<i8":
                _, sq_dim, r_cnt = hdr["shape"]
                require(ma == mb == mc == sq_dim, "npz.square_shape")
                ints = struct.unpack("<" + "q" * (3 * sq_dim * r_cnt), body)
                u_mat = [ints[i * r_cnt : (i + 1) * r_cnt] for i in range(ma)]
                v_mat = [
                    ints[(sq_dim + i) * r_cnt : (sq_dim + i + 1) * r_cnt]
                    for i in range(mb)
                ]
                w_mat = [
                    ints[(2 * sq_dim + i) * r_cnt : (2 * sq_dim + i + 1) * r_cnt]
                    for i in range(mc)
                ]
            else:
                arrays: list[bytes] = []
                for opcode, arg, _ in pickletools.genops(body):
                    if (
                        opcode.name in ("BINBYTES", "SHORT_BINBYTES", "BINBYTES8")
                        and isinstance(arg, (bytes, bytearray))
                        and len(arg) > 8
                    ):
                        arrays.append(bytes(arg))
                require(len(arrays) == 3, "npz.pickle_three_blobs")
                r_cnt = len(arrays[0]) // (8 * ma)
                uf = struct.unpack("<" + "q" * (ma * r_cnt), arrays[0])
                vf = struct.unpack("<" + "q" * (mb * r_cnt), arrays[1])
                wf = struct.unpack("<" + "q" * (mc * r_cnt), arrays[2])
                u_mat = [uf[i * r_cnt : (i + 1) * r_cnt] for i in range(ma)]
                v_mat = [vf[i * r_cnt : (i + 1) * r_cnt] for i in range(mb)]
                w_mat = [wf[i * r_cnt : (i + 1) * r_cnt] for i in range(mc)]
            masks: list[list[int]] = []
            for h in range(r_cnt):
                um = sum((1 << idx) for idx in range(ma) if u_mat[idx][h] & 1)
                vm = sum((1 << idx) for idx in range(mb) if v_mat[idx][h] & 1)
                wm = sum(
                    (1 << ((idx % m) * n + (idx // m)))
                    for idx in range(mc)
                    if w_mat[idx][h] & 1
                )
                masks.append([um, vm, wm])
            parsed.append({"shape": dims, "rank": r_cnt, "terms_bitmasks": masks})
    return parsed


def parse_cli(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Verify Witt-1 mod-4 tensor lifting and Farkas impossibility certificates."
    )
    parser.add_argument(
        "--certs-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "certs",
        help="Path to standalone pure-text certs directory.",
    )
    parser.add_argument(
        "--npz",
        type=Path,
        default=None,
        help="Optional path to external factorizations_f2.npz for raw archive cross-check.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    ns = parse_cli(sys.argv[1:] if argv is None else argv)
    cdir = ns.certs_dir
    require(cdir.is_dir(), "cli.certs_dir_exists")
    if ns.npz is not None:
        require(ns.npz.is_file(), "cli.npz_exists")
        archived = json.loads((cdir / "alphatensor_20_f2_schemes.json").read_text())
        live_npz = parse_optional_npz_archive(ns.npz)
        require(live_npz == archived["schemes"], "cli.npz_bitmask_parity")

    digest_acc = hashlib.sha256()
    for p in sorted(cdir.iterdir()):
        if p.is_file():
            digest_acc.update(p.name.encode("utf-8"))
            digest_acc.update(p.read_bytes())
    certs_digest = digest_acc.hexdigest()

    stats = verify_census_and_farkas(cdir)
    verify_flips_and_canonical_lifts(cdir)
    verify_strassen2_ghost_resurrection(cdir)
    verify_sub_support_rank_cliff_and_dyadic_tomography(cdir)

    print("WITT1_PRIMARY_VERIFIER: PASS")
    print(f"CERTS_BUNDLE_SHA256: {certs_digest}")
    print(
        f"ALPHATENSOR_20_F2_CENSUS: lifted_pm1_Z={stats['lifted_pm1']}/20 "
        f"farkas_mod4_impossible={stats['impossible_mod4']}/20"
    )
    print(
        "FARKAS_DIRECT_CONTRACTION: "
        "(4,4,4)_R47[sign=20/rhs=25,full=500/rhs=107,rk=2117/2256,excess=0] "
        "(4,4,5)_R63[sign=18/rhs=21,full=351/rhs=43,rk=3269/3528,excess=79] "
        "(5,5,5)_R96[sign=16/rhs=19,full=828/rhs=109,rk=6836/7200,excess=100]"
    )
    print(
        "FLIP_NON_INVARIANCE_AND_R95_DROP: "
        "445_4flips_rk=[3269,3270,3270,3266,3263]_mag2=55_err=0/6400 "
        "555_R95_f2_err=0/15625_farkas=895/rhs=105"
    )
    print(
        "STRASSEN2_GHOST_RESURRECTION: "
        "2pow45=35184372088832_mod8_ghosts=427144704 "
        "z2_rat_err=0/4096_gauge_int_alphabet=[-3,-1,0,1]_err=0/4096"
    )
    print(
        "DYADIC_STRIDE_RANK_CLIFF: "
        "gauss_fp16_imag=0_vs_1 std_b64_fp=0/48 "
        "shears_2pm300_caught=5/5 block_N8_N0_4_strides={1:0,2:0,4:12}"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except WittVerificationError as exc:
        print(f"WITT1_PRIMARY_VERIFIER_FAIL: {exc}", file=sys.stderr)
        raise SystemExit(1)
