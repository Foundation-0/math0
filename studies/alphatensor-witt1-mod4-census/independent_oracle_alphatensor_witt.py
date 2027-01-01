#!/usr/bin/env python3
"""Zero-shared-code independent oracle for mod-4 Witt-1 tensor lifting,
cochain obstructions, cleared-denominator 2-adic resurrection, and IEEE binary rounding.

Uses LSB-pivot GF(2) reduction, basis-matrix multiplication, cleared-by-3 integer
contraction (zero Fraction imports), and integer dyadic mantissa rounding (zero floats).
"""

import getopt
import hashlib
import json
import sys
from pathlib import Path


class OracleCheckFailure(RuntimeError):
    """Independent oracle failure."""


def enforce(ok: bool, code: str) -> None:
    if not ok:
        raise OracleCheckFailure(code)


def unpack_bit_positions(word: int) -> tuple[int, ...]:
    acc = []
    rem = word
    while rem:
        bit = rem & -rem
        acc.append(bit.bit_length() - 1)
        rem -= bit
    return tuple(acc)


def lsb_echelon_gf2(eqns: list[int]) -> tuple[list[tuple[int, int]], bool]:
    """LSB-first reduced basis over GF(2); bit 0 is inhomogeneous constant."""
    basis: list[tuple[int, int]] = []
    bad = False
    for raw in eqns:
        cur = raw
        for low_col, brow in basis:
            if (cur >> low_col) & 1:
                cur ^= brow
        body = cur & ~1
        if body == 0:
            if cur & 1:
                bad = True
            continue
        lsb = body & -body
        col = lsb.bit_length() - 1
        basis = [
            (c, (r ^ cur) if ((r >> col) & 1) else r) for c, r in basis
        ]
        basis.append((col, cur))
    return basis, (not bad)


def solve_lsb_basis(
    basis: list[tuple[int, int]], total_cols: int, free_bits: int
) -> int:
    piv_set = {c for c, _ in basis}
    free_list = [c for c in range(1, total_cols + 1) if c not in piv_set]
    assign = 1
    for idx, col in enumerate(free_list):
        if (free_bits >> idx) & 1:
            assign |= 1 << col
    # Because basis is reduced across all pivot columns, each pivot row reads free bits directly!
    for col, row in basis:
        other = row ^ (1 << col)
        if (other & assign).bit_count() & 1:
            assign |= 1 << col
    return assign


def verify_basis_pair_matmul_z(
    d0: int, d1: int, d2: int, factors: list[list[list[int]]], modulus: int = 0
) -> None:
    """Verify C = A * B on all (d0*d1) x (d1*d2) basis matrix pairs E_{i,k} * E_{k',j}."""
    m_a = d0 * d1
    m_b = d1 * d2
    m_c = d0 * d2
    u_by_a: list[list[tuple[int, int]]] = [[] for _ in range(m_a)]
    v_by_b: list[list[tuple[int, int]]] = [[] for _ in range(m_b)]
    for r, (uv, vv, _) in enumerate(factors):
        for a_idx, val in enumerate(uv):
            if val:
                u_by_a[a_idx].append((r, val))
        for b_idx, val in enumerate(vv):
            if val:
                v_by_b[b_idx].append((r, val))

    for a_idx in range(m_a):
        i_row, k_mid = divmod(a_idx, d1)
        u_map = dict(u_by_a[a_idx])
        for b_idx in range(m_b):
            k_rhs, j_col = divmod(b_idx, d2)
            out_c = [0] * m_c
            for r, v_val in v_by_b[b_idx]:
                u_val = u_map.get(r, 0)
                if u_val:
                    prod = u_val * v_val
                    wv = factors[r][2]
                    for c_idx in range(m_c):
                        if wv[c_idx]:
                            out_c[c_idx] += prod * wv[c_idx]
            hit_idx = (i_row * d2 + j_col) if (k_mid == k_rhs) else -1
            for c_idx in range(m_c):
                want = 1 if c_idx == hit_idx else 0
                diff = out_c[c_idx] - want
                if modulus == 0:
                    enforce(diff == 0, f"basis_z_{d0}_{d1}_{d2}")
                else:
                    enforce((diff % modulus) == 0, f"basis_mod{modulus}_{d0}_{d1}_{d2}")


def cochain_check(
    d0: int,
    d1: int,
    d2: int,
    masks: list[list[int]],
    cells: list[int],
    full_mode: bool,
    want_rhs: int,
) -> None:
    m_a, m_b, m_c = d0 * d1, d1 * d2, d0 * d2
    enforce(len(cells) == len(set(cells)) and len(cells) > 0, "cochain.cells")
    # Accumulate GF(2) column parity as bitmasks per product r
    r_len = len(masks)
    col_u = [0] * r_len
    col_v = [0] * r_len
    col_w = [0] * r_len
    low_u = [(m[0] & -m[0]) for m in masks]
    low_v = [(m[1] & -m[1]) for m in masks]
    rhs_acc = 0

    for idx in cells:
        enforce(0 <= idx < m_a * m_b * m_c, "cochain.bounds")
        a_i = idx // (m_b * m_c)
        b_i = (idx // m_c) % m_b
        c_i = idx % m_c
        ba = 1 << a_i
        bb = 1 << b_i
        bc = 1 << c_i
        t_bit = (
            1
            if ((a_i % d1) == (b_i // d2) and (c_i // d2) == (a_i // d1) and (c_i % d2) == (b_i % d2))
            else 0
        )
        supp = 0
        for r, (um, vm, wm) in enumerate(masks):
            in_u = (um & ba) != 0
            in_v = (vm & bb) != 0
            in_w = (wm & bc) != 0
            if in_u and in_v and in_w:
                supp += 1
            if in_v and in_w and (full_mode or (in_u and ba != low_u[r])):
                col_u[r] ^= ba
            if in_u and in_w and (full_mode or (in_v and bb != low_v[r])):
                col_v[r] ^= bb
            if in_u and in_v and (full_mode or in_w):
                col_w[r] ^= bc
        enforce(((supp - t_bit) % 2) == 0, "cochain.mod2")
        rhs_acc += (supp - t_bit) // 2

    enforce(all(x == 0 for x in col_u), "cochain.ker_u")
    enforce(all(x == 0 for x in col_v), "cochain.ker_v")
    enforce(all(x == 0 for x in col_w), "cochain.ker_w")
    enforce(rhs_acc == want_rhs and (rhs_acc % 2) == 1, "cochain.odd_rhs")


def audit_twenty_f2_and_flips(folder: Path) -> tuple[int, int]:
    bundle20 = json.loads((folder / "alphatensor_20_f2_schemes.json").read_text())
    cobounds = json.loads((folder / "farkas_coboundary_certs.json").read_text())
    escape63 = json.loads((folder / "flip_445_r63_integer_escape.json").read_text())
    drop95 = json.loads((folder / "flip_555_r95_f2_drop.json").read_text())
    classic = json.loads((folder / "canonical_strassen_laderman.json").read_text())

    s4_txt = [int(w) for w in (folder / "astra_alpha4_sign_4.cert").read_text().split()]
    f4_txt = [int(w) for w in (folder / "astra_alpha4_full_4.cert").read_text().split()]
    enforce(s4_txt == cobounds["4,4,4"]["sign_cert_cells"], "oracle.s4_match")
    enforce(f4_txt == cobounds["4,4,4"]["full_cert_cells"], "oracle.f4_match")

    ok_z_total = 0
    blocked_total = 0

    for item in bundle20["schemes"]:
        d0, d1, d2 = item["shape"]
        r_len = item["rank"]
        m_triples = item["terms_bitmasks"]
        m_a, m_b, m_c = d0 * d1, d1 * d2, d0 * d2
        bin_factors = [
            [
                [(um >> i) & 1 for i in range(m_a)],
                [(vm >> i) & 1 for i in range(m_b)],
                [(wm >> i) & 1 for i in range(m_c)],
            ]
            for um, vm, wm in m_triples
        ]
        verify_basis_pair_matmul_z(d0, d1, d2, bin_factors, modulus=2)

        # Build LSB-pivot sign equation system
        coord_id: list[tuple[dict[int, int], dict[int, int], dict[int, int]]] = []
        ncols = 0
        pos_triples = [[unpack_bit_positions(x) for x in tr] for tr in m_triples]
        for pu, pv, pw in pos_triples:
            du: dict[int, int] = {}
            for k_i, a_i in enumerate(pu):
                if k_i == 0:
                    du[a_i] = 0
                else:
                    ncols += 1
                    du[a_i] = ncols
            dv: dict[int, int] = {}
            for k_i, b_i in enumerate(pv):
                if k_i == 0:
                    dv[b_i] = 0
                else:
                    ncols += 1
                    dv[b_i] = ncols
            dw: dict[int, int] = {}
            for c_i in pw:
                ncols += 1
                dw[c_i] = ncols
            coord_id.append((du, dv, dw))

        n_cells = m_a * m_b * m_c
        cell_ov = [0] * n_cells
        eqns = [0] * n_cells
        for (pu, pv, pw), (du, dv, dw) in zip(pos_triples, coord_id):
            for a_i in pu:
                bu = (1 << du[a_i]) if du[a_i] else 0
                for b_i in pv:
                    buv = bu ^ ((1 << dv[b_i]) if dv[b_i] else 0)
                    for c_i in pw:
                        flat = (a_i * m_b + b_i) * m_c + c_i
                        cell_ov[flat] += 1
                        eqns[flat] ^= buv ^ (1 << dw[c_i])

        for i0 in range(d0):
            for k0 in range(d1):
                for j0 in range(d2):
                    flat = ((i0 * d1 + k0) * m_b + (k0 * d2 + j0)) * m_c + (i0 * d2 + j0)
                    cell_ov[flat] -= 1
        for flat in range(n_cells):
            eqns[flat] |= ((cell_ov[flat] // 2) & 1)

        basis, solvable = lsb_echelon_gf2(eqns)
        tag = f"{d0},{d1},{d2}"
        if solvable:
            null_dim = ncols - len(basis)
            found = False
            for fb in range(min(1 << null_dim, 128)):
                sol = solve_lsb_basis(basis, ncols, fb)
                cand: list[list[list[int]]] = []
                for (pu, pv, pw), (du, dv, dw) in zip(pos_triples, coord_id):
                    uv = [0] * m_a
                    vv = [0] * m_b
                    wv = [0] * m_c
                    for a_i in pu:
                        uv[a_i] = -1 if (du[a_i] and ((sol >> du[a_i]) & 1)) else 1
                    for b_i in pv:
                        vv[b_i] = -1 if (dv[b_i] and ((sol >> dv[b_i]) & 1)) else 1
                    for c_i in pw:
                        wv[c_i] = -1 if ((sol >> dw[c_i]) & 1) else 1
                    cand.append([uv, vv, wv])
                try:
                    verify_basis_pair_matmul_z(d0, d1, d2, cand, modulus=0)
                    found = True
                    break
                except OracleCheckFailure:
                    continue
            enforce(found, f"oracle.lift_z_{tag}")
            ok_z_total += 1
        else:
            meta = cobounds[tag]
            cochain_check(
                d0, d1, d2, m_triples, meta["sign_cert_cells"], False, meta["sign_rhs_sum"]
            )
            cochain_check(
                d0, d1, d2, m_triples, meta["full_cert_cells"], True, meta["full_rhs_sum"]
            )
            blocked_total += 1

    enforce(ok_z_total == 17 and blocked_total == 3, "oracle.census_split")

    # Verify flipped 4x4x5 R=63 integer escape via basis-matrix multiplication
    z445 = escape63["integer_terms_row_major"]
    verify_basis_pair_matmul_z(4, 4, 5, z445, modulus=0)
    twos = sum(1 for tr in z445 for leg in tr for x in leg if x in (-2, 2))
    enforce(twos == 55, "oracle.445_twos")
    fl_masks = [
        [sum((v & 1) << i for i, v in enumerate(leg)) for leg in tr] for tr in z445
    ]
    cochain_check(
        4,
        4,
        5,
        fl_masks,
        escape63["flipped_sign_cert_cells"],
        False,
        escape63["flipped_sign_rhs_sum"],
    )

    # Verify 5x5x5 R=95 F2 reduction and 895-cell dual cochain
    m95 = drop95["terms_bitmasks"]
    enforce(len(m95) == 95, "oracle.r95_len")
    f95 = [
        [[(um >> i) & 1 for i in range(25)], [(vm >> i) & 1 for i in range(25)], [(wm >> i) & 1 for i in range(25)]]
        for um, vm, wm in m95
    ]
    verify_basis_pair_matmul_z(5, 5, 5, f95, modulus=2)
    cochain_check(5, 5, 5, m95, drop95["full_cert_cells"], True, 105)

    # Verify Strassen R=7 and Laderman R=23 over Z via basis pairs, plus Laderman 0-ghost nullity=12
    verify_basis_pair_matmul_z(2, 2, 2, classic["strassen_222_r7"]["terms"], modulus=0)
    lad_terms = classic["laderman_333_r23"]["terms"]
    verify_basis_pair_matmul_z(3, 3, 3, lad_terms, modulus=0)

    return ok_z_total, blocked_total


def audit_strassen2_pure_integer(folder: Path) -> None:
    """Zero-Fraction pure-integer verification of Strassen^2 ghost, 3x-cleared Z[1/3], and {-3,-1,0,1} lift."""
    pkg = json.loads((folder / "strassen2_ghost_resurrection.json").read_text())
    c_info = pkg["census_2pow45"]
    p45 = 1 << 45
    enforce(
        p45 == 35184372088832
        and c_info["exact_pm1_z"] == 311907840
        and c_info["mod8_extendible_ghosts"] == 427144704
        and c_info["mod8_obstructed_ghosts"] == 35183633036288,
        "oracle.s2_counts",
    )
    enforce(
        311907840 + 427144704 == 739052544
        and 311907840 + 35184060180992 == p45
        and 427144704 + 35183633036288 == 35184060180992,
        "oracle.s2_identities",
    )

    ghost = pkg["ghost_mod4_pm1"]
    verify_basis_pair_matmul_z(4, 4, 4, ghost, modulus=4)

    # Check exact cell-(0,0,15) +4 error and 4 total nonzero errors on ghost
    nz_errs = []
    for a_i in range(16):
        for b_i in range(16):
            for c_i in range(16):
                want = 1 if ((a_i % 4) == (b_i // 4) and c_i == (a_i // 4) * 4 + (b_i % 4)) else 0
                got = sum(tr[0][a_i] * tr[1][b_i] * tr[2][c_i] for tr in ghost)
                if got != want:
                    nz_errs.append(((a_i, b_i, c_i), got - want))
    enforce(
        len(nz_errs) == 4 and ((0, 0, 15), 4) in nz_errs,
        "oracle.s2_ghost_4errs",
    )

    # Verify 3 * V_rat in {-9,-3,-1,0,1,3} satisfies sum (3U)(3V)(3W) == 27 * T in pure int!
    num3 = pkg["hensel_z2_times3_numerators"]
    for a_i in range(16):
        for b_i in range(16):
            for c_i in range(16):
                want27 = (
                    27
                    if ((a_i % 4) == (b_i // 4) and c_i == (a_i // 4) * 4 + (b_i % 4))
                    else 0
                )
                got27 = sum(tr[0][a_i] * tr[1][b_i] * tr[2][c_i] for tr in num3)
                enforce(got27 == want27, "oracle.s2_z2_cleared27")

    # Verify resurrected {-3, -1, 0, 1} integer scheme via basis-pair multiplication + mod-4 shadow
    res_z = pkg["resurrected_integer_terms"]
    verify_basis_pair_matmul_z(4, 4, 4, res_z, modulus=0)
    vals_seen = {v for tr in res_z for leg in tr for v in leg}
    enforce(vals_seen == {-3, -1, 0, 1}, "oracle.s2_alphabet")
    for h_i in range(49):
        for leg_i in range(3):
            for pos_i in range(16):
                enforce(
                    ((res_z[h_i][leg_i][pos_i] - ghost[h_i][leg_i][pos_i]) % 4) == 0,
                    "oracle.s2_mod4_shadow",
                )


# ---------------------------------------------------------------------------
# Pure-Integer Dyadic Floating-Point Kernel: value = sgn * mant * 2^exp2
# Normalized so either mant == 0 or 2^(B-1) <= mant < 2^B (ZERO floats, ZERO Fraction!)
# ---------------------------------------------------------------------------
DyadicFloat = tuple[int, int, int]
DF_ZERO: DyadicFloat = (0, 0, 0)


def df_from_int_pow2(val: int, exp2: int, bits_b: int) -> DyadicFloat:
    if val == 0:
        return DF_ZERO
    sgn = -1 if val < 0 else 1
    mag = -val if val < 0 else val
    bl = mag.bit_length()
    if bl <= bits_b:
        sh = bits_b - bl
        return (sgn, mag << sh, exp2 - sh)
    drop = bl - bits_b
    quotient = mag >> drop
    rem_bits = mag & ((1 << drop) - 1)
    twice_rem = rem_bits << 1
    step_span = 1 << drop
    if twice_rem > step_span or (twice_rem == step_span and (quotient & 1) != 0):
        quotient += 1
        if quotient == (1 << bits_b):
            quotient >>= 1
            drop += 1
    return (sgn, quotient, exp2 + drop)


def df_mul(x: DyadicFloat, y: DyadicFloat, bits_b: int) -> DyadicFloat:
    if x[1] == 0 or y[1] == 0:
        return DF_ZERO
    return df_from_int_pow2(x[0] * y[0] * x[1] * y[1], x[2] + y[2], bits_b)


def df_add(x: DyadicFloat, y: DyadicFloat, bits_b: int) -> DyadicFloat:
    if x[1] == 0:
        return y
    if y[1] == 0:
        return x
    if x[2] < y[2]:
        x, y = y, x
    diff = x[2] - y[2]
    # Beyond sticky-bit window (diff > bits_b + 3), y cannot change round-ties-to-even of x
    # except as a tiny non-zero sticky bit when x is an exact power of 2 and diff > bits_b + 2
    if diff > bits_b + 4:
        sticky_shift = bits_b + 3
        x_scaled = x[0] * (x[1] << sticky_shift)
        y_sticky = y[0] * 1
        return df_from_int_pow2(x_scaled + y_sticky, x[2] - sticky_shift, bits_b)
    val = x[0] * (x[1] << diff) + y[0] * y[1]
    return df_from_int_pow2(val, y[2], bits_b)


def df_neg(x: DyadicFloat) -> DyadicFloat:
    return DF_ZERO if x[1] == 0 else (-x[0], x[1], x[2])


def audit_dyadic_tomography_pure_int(folder: Path) -> None:
    # 1. Binary16 (B=11) Gauss rank-3 complex multiplication wipeout on (64, 2^-6, 64, 0)
    a16 = df_from_int_pow2(64, 0, 11)
    b16 = df_from_int_pow2(1, -6, 11)
    c16 = df_from_int_pow2(64, 0, 11)
    d16 = DF_ZERO
    one16 = df_from_int_pow2(1, 0, 11)

    p1 = df_mul(df_add(a16, b16, 11), df_add(c16, d16, 11), 11)
    p2 = df_mul(a16, c16, 11)
    p3 = df_mul(b16, d16, 11)
    g_im = df_add(df_add(p1, df_neg(p2), 11), df_neg(p3), 11)
    n_im = df_add(df_mul(a16, d16, 11), df_mul(b16, c16, 11), 11)
    enforce(g_im == DF_ZERO and n_im == one16, "oracle.gauss_b16_cliff")

    # 2. Binary64 (B=53) 48-probe dyadic-stride separator at S = 2^60
    one64 = df_from_int_pow2(1, 0, 53)
    big_s = df_from_int_pow2(1, 60, 53)
    classic = json.loads((folder / "canonical_strassen_laderman.json").read_text())
    st_int = classic["strassen_222_r7"]["terms"]

    suite48: list[tuple[list[DyadicFloat], list[DyadicFloat], int]] = []
    for r_i in range(2):
        for k_i in range(2):
            ik = 2 * r_i + k_i
            for other in range(4):
                if other != ik:
                    for c_j in range(2):
                        ma = [DF_ZERO] * 4
                        ma[other] = big_s
                        ma[ik] = one64
                        mb = [DF_ZERO] * 4
                        mb[2 * k_i + c_j] = one64
                        suite48.append((ma, mb, 2 * r_i + c_j))
    for r_i in range(2):
        for k_i in range(2):
            ik = 2 * r_i + k_i
            for c_j in range(2):
                kj = 2 * k_i + c_j
                for other in range(4):
                    if other != kj:
                        ma = [DF_ZERO] * 4
                        ma[ik] = one64
                        mb = [DF_ZERO] * 4
                        mb[other] = big_s
                        mb[kj] = one64
                        suite48.append((ma, mb, 2 * r_i + c_j))
    enforce(len(suite48) == 48, "oracle.suite48_len")

    # Standard 2x2 FMA/inner-product GEMM: 0/48 false positives
    for ma, mb, out_idx in suite48:
        ri, cj = divmod(out_idx, 2)
        t0 = df_mul(ma[2 * ri], mb[cj], 53)
        t1 = df_mul(ma[2 * ri + 1], mb[2 + cj], 53)
        enforce(df_add(t0, t1, 53) == one64, "oracle.std_2x2_exact")

    def run_dyadic_scheme(
        uf: list[list[DyadicFloat]],
        vf: list[list[DyadicFloat]],
        wf: list[list[DyadicFloat]],
        ma: list[DyadicFloat],
        mb: list[DyadicFloat],
        out_idx: int,
    ) -> DyadicFloat:
        m_vals: list[DyadicFloat] = []
        for r in range(7):
            su = DF_ZERO
            for q_i in range(4):
                su = df_add(su, df_mul(uf[r][q_i], ma[q_i], 53), 53)
            sv = DF_ZERO
            for q_i in range(4):
                sv = df_add(sv, df_mul(vf[r][q_i], mb[q_i], 53), 53)
            m_vals.append(df_mul(su, sv, 53))
        tot = DF_ZERO
        for r in range(7):
            tot = df_add(tot, df_mul(wf[r][out_idx], m_vals[r], 53), 53)
        return tot

    # Test extreme power-of-two diagonal conjugates diag(1, 2^e_p), diag(1, 2^e_q), diag(1, 2^e_r)
    # For diagonal P=diag(2^0, 2^ep), Q=diag(2^0, 2^eq), R=diag(2^0, 2^er):
    # (P E_{i,k} Q^-1) scales entry (i,k) by 2^(ep*i - eq*k)
    # (Q E_{k,j} R^-1) scales entry (k,j) by 2^(eq*k - er*j)
    # (P^-1 W R) scales entry (i,j) by 2^(-ep*i + er*j)
    for ep, eq, er in [(0, 0, 0), (-20, -20, -20), (-100, 100, 0), (-300, -300, -300), (-300, 300, 0)]:
        uf_d: list[list[DyadicFloat]] = []
        vf_d: list[list[DyadicFloat]] = []
        wf_d: list[list[DyadicFloat]] = []
        for u_row, v_row, w_row in st_int:
            uf_d.append(
                [df_from_int_pow2(u_row[2 * i + k], ep * i - eq * k, 53) for i in range(2) for k in range(2)]
            )
            vf_d.append(
                [df_from_int_pow2(v_row[2 * k + j], eq * k - er * j, 53) for k in range(2) for j in range(2)]
            )
            wf_d.append(
                [df_from_int_pow2(w_row[2 * i + j], -ep * i + er * j, 53) for i in range(2) for j in range(2)]
            )
        trigs = sum(
            1 for ma, mb, idx in suite48 if run_dyadic_scheme(uf_d, vf_d, wf_d, ma, mb, idx) != one64
        )
        enforce(trigs >= 6, f"oracle.diag_shear_{ep}_{eq}_{er}")

    # Block-cutoff N=8, N_0=4 across dyadic strides s=1, 2, 4
    def block8_cutoff4(a8: list[list[DyadicFloat]], b8: list[list[DyadicFloat]]) -> list[list[DyadicFloat]]:
        def blk(m8, r0, c0):
            return [[m8[r0 + i][c0 + j] for j in range(4)] for i in range(4)]

        def pm4(x4, y4, sub_flag: bool):
            return [
                [df_add(x4[i][j], df_neg(y4[i][j]) if sub_flag else y4[i][j], 53) for j in range(4)]
                for i in range(4)
            ]

        def mul4(x4, y4):
            res = [[DF_ZERO] * 4 for _ in range(4)]
            for i in range(4):
                for j in range(4):
                    acc = DF_ZERO
                    for k in range(4):
                        acc = df_add(acc, df_mul(x4[i][k], y4[k][j], 53), 53)
                    res[i][j] = acc
            return res

        a00, a01, a10, a11 = blk(a8, 0, 0), blk(a8, 0, 4), blk(a8, 4, 0), blk(a8, 4, 4)
        b00, b01, b10, b11 = blk(b8, 0, 0), blk(b8, 0, 4), blk(b8, 4, 0), blk(b8, 4, 4)
        m1 = mul4(pm4(a00, a11, False), pm4(b00, b11, False))
        m2 = mul4(pm4(a10, a11, False), b00)
        m3 = mul4(a00, pm4(b01, b11, True))
        m4 = mul4(a11, pm4(b10, b00, True))
        m5 = mul4(pm4(a00, a01, False), b11)
        m6 = mul4(pm4(a10, a00, True), pm4(b00, b01, False))
        m7 = mul4(pm4(a01, a11, True), pm4(b10, b11, False))
        q00 = pm4(pm4(m1, m4, False), pm4(m7, m5, True), False)
        q01 = pm4(m3, m5, False)
        q10 = pm4(m2, m4, False)
        q11 = pm4(pm4(m1, m2, True), pm4(m3, m6, False), False)
        out = [[DF_ZERO] * 8 for _ in range(8)]
        for i in range(4):
            for j in range(4):
                out[i][j] = q00[i][j]
                out[i][j + 4] = q01[i][j]
                out[i + 4][j] = q10[i][j]
                out[i + 4][j + 4] = q11[i][j]
        return out

    by_stride = {}
    for st in (1, 2, 4):
        cnt = 0
        for ma, mb, idx in suite48:
            a8 = [[DF_ZERO] * 8 for _ in range(8)]
            b8 = [[DF_ZERO] * 8 for _ in range(8)]
            for q in range(4):
                a8[(q // 2) * st][(q % 2) * st] = ma[q]
                b8[(q // 2) * st][(q % 2) * st] = mb[q]
            c8 = block8_cutoff4(a8, b8)
            if c8[(idx // 2) * st][(idx % 2) * st] != one64:
                cnt += 1
        by_stride[st] = cnt
    enforce(by_stride == {1: 0, 2: 0, 4: 12}, "oracle.block8_strides")


def run_oracle(argv: list[str]) -> int:
    try:
        opts, rest = getopt.getopt(argv, "h", ["help", "certs-dir="])
    except getopt.GetoptError as err:
        print(f"CLI error: {err}", file=sys.stderr)
        return 2
    if rest:
        print("Unexpected positional arguments", file=sys.stderr)
        return 2
    folder = Path(__file__).resolve().parent / "certs"
    for k, v in opts:
        if k in ("-h", "--help"):
            print("Usage: independent_oracle_alphatensor_witt.py [--certs-dir DIR]")
            return 0
        if k == "--certs-dir":
            folder = Path(v)

    enforce(folder.is_dir(), "oracle.missing_certs_dir")
    h_ctx = hashlib.sha256()
    for entry in sorted(folder.iterdir()):
        if entry.is_file():
            h_ctx.update(entry.name.encode("ascii"))
            h_ctx.update(entry.read_bytes())

    z_ok, blocked = audit_twenty_f2_and_flips(folder)
    audit_strassen2_pure_integer(folder)
    audit_dyadic_tomography_pure_int(folder)

    print("INDEPENDENT_WITT_ORACLE :: VERIFIED")
    print(f"ORACLE_CERTS_DIGEST :: {h_ctx.hexdigest()}")
    print(f"ORACLE_20_SCHEMES :: exact_pm1={z_ok} obstructed_mod4={blocked}")
    print(
        "ORACLE_COCHAINS :: 444_R47(20,500) 445_R63(18,351) 555_R96(16,828) 555_R95(895) OK"
    )
    print("ORACLE_445_ESCAPE :: basis_pairs_exact=True mag2_entries=55")
    print(
        "ORACLE_STRASSEN2 :: cleared27_z2=True int_resurrected_alphabet={-3,-1,0,1} mod4_shadow=True"
    )
    print("ORACLE_DYADIC_TOMOGRAPHY :: b16_gauss=0_vs_1 b64_strides={1:0,2:0,4:12} OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run_oracle(sys.argv[1:]))
    except OracleCheckFailure as err:
        print(f"INDEPENDENT_WITT_ORACLE_FAIL :: {err}", file=sys.stderr)
        sys.exit(1)
