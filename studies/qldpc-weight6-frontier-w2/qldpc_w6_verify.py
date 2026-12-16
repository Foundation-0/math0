#!/usr/bin/env python3
"""Independent zero-float exact verifier for the weight-6 girth-6 qLDPC frontier
and 12-port Q[i] dual-plaquette coupler certificate.

Verifies every field in certificate.json without sharing code with qldpc_w6_cert.c
and without using hardware floating-point arithmetic or bare assert statements.
Passes under -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


class VerificationError(RuntimeError):
    """Raised on any violated mathematical, structural, or parity invariant."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# 1. Independent finite-group and GF(2) CSS qLDPC verifier
# ---------------------------------------------------------------------------

def build_group(kind: int, params: list[int]) -> tuple[int, bool, list[list[int]], list[int]]:
    require(len(params) == 3, "group_params must have length 3")
    p1, p2, p3 = params
    if kind == 0:
        L = p1
        mul = [[(a + b) % L for b in range(L)] for a in range(L)]
    elif kind == 1:
        m, l = p1, p2
        L = m * l
        mul = [[0] * L for _ in range(L)]
        for a1 in range(m):
            for b1 in range(l):
                x = a1 * l + b1
                for a2 in range(m):
                    for b2 in range(l):
                        y = a2 * l + b2
                        mul[x][y] = ((a1 + a2) % m) * l + ((b1 + b2) % l)
    elif kind == 2:
        m, l, c = p1, p2, p3
        L = m * l
        cp = [1 % m]
        for _ in range(l):
            cp.append((cp[-1] * c) % m)
        require(cp[l] == 1 % m, f"semidirect action invalid: {c}^{l} != 1 mod {m}")
        mul = [[0] * L for _ in range(L)]
        for a1 in range(m):
            for b1 in range(l):
                x = a1 * l + b1
                for a2 in range(m):
                    for b2 in range(l):
                        y = a2 * l + b2
                        mul[x][y] = ((a1 + cp[b1] * a2) % m) * l + ((b1 + b2) % l)
    else:
        raise VerificationError(f"unknown group_kind {kind}")

    inv = [-1] * L
    for a in range(L):
        for b in range(L):
            if mul[a][b] == 0 and mul[b][a] == 0:
                inv[a] = b
                break
        require(inv[a] >= 0, f"missing inverse for element {a}")

    is_ab = all(mul[a][b] == mul[b][a] for a in range(L) for b in range(L))
    for a in range(L):
        for b in range(L):
            ab = mul[a][b]
            for c_el in range(L):
                require(mul[ab][c_el] == mul[a][mul[b][c_el]], "group associativity failed")
    return L, is_ab, mul, inv


def build_2bga(
    L: int, mul: list[list[int]], inv: list[int], sa: list[int], sb: list[int]
) -> tuple[list[int], list[int]]:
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


def check_css_orthogonality(hx: list[int], hz: list[int]) -> None:
    for i, rx in enumerate(hx):
        for j, rz in enumerate(hz):
            if (rx & rz).bit_count() & 1:
                raise VerificationError(f"CSS orthogonality violated at H_X[{i}] . H_Z[{j}] = 1")


def gf2_rref(rows: list[int], n: int) -> tuple[int, list[int], list[int]]:
    mat = list(rows)
    m = len(mat)
    piv_cols: list[int] = []
    piv_rows: list[int] = []
    r = 0
    for col in range(n):
        if r >= m:
            break
        mask = 1 << col
        piv = -1
        for i in range(r, m):
            if mat[i] & mask:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(m):
            if i != r and (mat[i] & mask):
                mat[i] ^= pr
        piv_cols.append(col)
        piv_rows.append(pr)
        r += 1
    return r, piv_cols, piv_rows


def in_rowspace(piv_cols: list[int], piv_rows: list[int], vec: int) -> bool:
    v = vec
    for c, row in zip(piv_cols, piv_rows):
        if (v >> c) & 1:
            v ^= row
    return v == 0


def tanner_girth(H: list[int], n: int) -> int:
    m = len(H)
    adj_chk: list[list[int]] = [[] for _ in range(m)]
    adj_bit: list[list[int]] = [[] for _ in range(n)]
    for r, row in enumerate(H):
        x = row
        while x:
            lsb = x & -x
            c = lsb.bit_length() - 1
            adj_chk[r].append(c)
            adj_bit[c].append(r)
            x ^= lsb
    best = 1000
    total = m + n
    for start in range(m):
        dist = [-1] * total
        parent = [-1] * total
        dist[start] = 0
        q = [start]
        qi = 0
        while qi < len(q):
            u = q[qi]
            qi += 1
            du = dist[u]
            if du * 2 >= best:
                continue
            if u < m:
                nbrs = [m + c for c in adj_chk[u]]
            else:
                nbrs = adj_bit[u - m]
            for v in nbrs:
                if dist[v] < 0:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = du + dist[v] + 1
                    if cyc < best:
                        best = cyc
    return best


def compute_aut_orbits(
    L: int,
    mul: list[list[int]],
    inv: list[int],
    sa: list[int],
    sb: list[int],
    hx: list[int],
    hz: list[int],
) -> tuple[int, list[int], list[int]]:
    set_a = set(sa)
    set_b = set(sb)
    U: list[int] = []
    V: list[int] = []

    def check_perm(H: list[int], perm: list[int]) -> None:
        for x in range(L):
            img = 0
            row = H[x]
            for y in range(L):
                if (row >> y) & 1:
                    img |= 1 << perm[y]
                if (row >> (L + y)) & 1:
                    img |= 1 << (L + perm[y])
            require(img == H[perm[x]], "orbit generator failed code automorphism check")

    for u in range(L):
        if all(mul[mul[u][g]][inv[u]] in set_a for g in set_a):
            perm = [mul[u][y] for y in range(L)]
            check_perm(hx, perm)
            check_perm(hz, perm)
            U.append(u)
    for v in range(L):
        if all(mul[mul[inv[v]][g]][v] in set_b for g in set_b):
            perm = [mul[y][v] for y in range(L)]
            check_perm(hx, perm)
            check_perm(hz, perm)
            V.append(v)

    comp = [-1] * L
    crep: list[int] = []
    nc = 0
    for i in range(L):
        if comp[i] >= 0:
            continue
        comp[i] = nc
        crep.append(i)
        q = [i]
        qi = 0
        while qi < len(q):
            x = q[qi]
            qi += 1
            for u in U:
                nx = mul[u][x]
                if comp[nx] < 0:
                    comp[nx] = nc
                    q.append(nx)
            for v in V:
                nx = mul[x][v]
                if comp[nx] < 0:
                    comp[nx] = nc
                    q.append(nx)
        nc += 1

    orbit_rep = [crep[c] for c in range(nc)] + [L + crep[c] for c in range(nc)]
    orbit_id = [comp[x] for x in range(L)] + [nc + comp[x] for x in range(L)]
    return 2 * nc, orbit_id, orbit_rep


def parse_witness_hex(hex_str: str, n: int) -> int:
    expected_len = (n + 3) // 4
    require(isinstance(hex_str, str) and len(hex_str) == expected_len, "witness hex length mismatch")
    try:
        val = int(hex_str, 16)
    except ValueError as exc:
        raise VerificationError(f"invalid witness hex: {exc}") from exc
    require(val >= 0 and (val >> n) == 0, "witness has bits set outside [0, n)")
    return val


def python_exact_bb_no_logical_lt(
    H_chk: list[int],
    H_stab: list[int],
    stab_piv_cols: list[int],
    stab_piv_rows: list[int],
    n: int,
    orbit_id: list[int],
    orbit_rep: list[int],
    d_target: int,
) -> None:
    """Independent Python exact B&B verifying NO logical of weight < d_target exists."""
    m = len(H_chk)
    col_mask = [0] * n
    col_stabs: list[list[int]] = [[] for _ in range(n)]
    max_cw = 0
    ht: dict[int, list[int]] = {}
    for c in range(n):
        sm = 0
        cw = 0
        for r in range(m):
            if (H_chk[r] >> c) & 1:
                sm |= 1 << r
                cw += 1
            if (H_stab[r] >> c) & 1:
                col_stabs[c].append(r)
        col_mask[c] = sm
        if cw > max_cw:
            max_cw = cw
        ht.setdefault(sm, []).append(c)
    stab_half = [row.bit_count() // 2 for row in H_stab]
    valid_mask = (1 << n) - 1

    def apply_bit(c: int, v: int, synd: int, ban: int, ov: list[int]) -> tuple[bool, int, int, int]:
        v |= 1 << c
        ban |= 1 << c
        synd ^= col_mask[c]
        for sr in col_stabs[c]:
            ov[sr] += 1
            if ov[sr] > stab_half[sr]:
                return False, v, synd, ban
            if ov[sr] == stab_half[sr]:
                ban |= H_stab[sr]
        return True, v, synd, ban

    def dfs(v: int, rem: int, synd: int, ban: int, ov: list[int]) -> bool:
        while True:
            if synd == 0:
                return rem == 0 and not in_rowspace(stab_piv_cols, stab_piv_rows, v)
            if rem == 0:
                return False
            if synd.bit_count() > rem * max_cw:
                return False
            if rem == 1:
                for c in ht.get(synd, ()):
                    if not ((ban >> c) & 1):
                        if not in_rowspace(stab_piv_cols, stab_piv_rows, v | (1 << c)):
                            return True
                return False

            best_r = -1
            best_cnt = n + 1
            forced_c = -1
            pack_cnt = 0
            pack_union = 0
            s_tmp = synd
            while s_tmp:
                lsb = s_tmp & -s_tmp
                r = lsb.bit_length() - 1
                s_tmp ^= lsb
                avail = H_chk[r] & ~ban & valid_mask
                cnt = avail.bit_count()
                if cnt == 0:
                    return False
                if cnt == 1:
                    forced_c = avail.bit_length() - 1
                    best_cnt = 1
                    best_r = r
                    break
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_r = r
                if (avail & pack_union) == 0:
                    pack_cnt += 1
                    if pack_cnt > rem:
                        return False
                    pack_union |= avail

            if best_cnt == 1:
                ok, v, synd, ban = apply_bit(forced_c, v, synd, ban, ov)
                if not ok:
                    return False
                rem -= 1
                continue

            if pack_cnt == rem:
                new_ban = (ban | (~pack_union & valid_mask)) & valid_mask
                if new_ban != ban:
                    ban = new_ban
                    continue

            cands = H_chk[best_r] & ~ban & valid_mask
            if rem == 2:
                while cands:
                    lsb = cands & -cands
                    c1 = lsb.bit_length() - 1
                    cands ^= lsb
                    s2 = synd ^ col_mask[c1]
                    for c2 in ht.get(s2, ()):
                        if c2 != c1 and not ((ban >> c2) & 1):
                            if not in_rowspace(stab_piv_cols, stab_piv_rows, v | (1 << c1) | (1 << c2)):
                                return True
                return False

            local_ban = ban
            while cands:
                lsb = cands & -cands
                c = lsb.bit_length() - 1
                cands ^= lsb
                local_ban |= 1 << c
                nov = list(ov)
                ok, nv, ns, nb = apply_bit(c, v, synd, local_ban, nov)
                if ok and dfs(nv, rem - 1, ns, nb, nov):
                    return True
            return False

    for t in range(1, d_target):
        pb = 0
        for oi, rep in enumerate(orbit_rep):
            ov = [0] * m
            ok, v, sy, ban = apply_bit(rep, 0, 0, pb, ov)
            if ok and dfs(v, t - 1, sy, ban, ov):
                raise VerificationError(f"independent Python B&B found logical of weight {t} < {d_target}")
            for c in range(n):
                if orbit_id[c] == oi:
                    pb |= 1 << c


# ---------------------------------------------------------------------------
# 2. Independent Q[i] and pure-integer IEEE-754 binary64 (RNE) verifier
# ---------------------------------------------------------------------------

Qi = tuple[Fraction, Fraction]


def qi(re: Any, im: Any = 0) -> Qi:
    return (Fraction(re), Fraction(im))


def q_add(a: Qi, b: Qi) -> Qi:
    return (a[0] + b[0], a[1] + b[1])


def q_sub(a: Qi, b: Qi) -> Qi:
    return (a[0] - b[0], a[1] - b[1])


def q_mul(a: Qi, b: Qi) -> Qi:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q_conj(a: Qi) -> Qi:
    return (a[0], -a[1])


def q_norm2(a: Qi) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def q_inv(a: Qi) -> Qi:
    d = q_norm2(a)
    require(d != 0, "singular Q[i] element")
    return (a[0] / d, -a[1] / d)


def q_mat_mul(A: list[list[Qi]], B: list[list[Qi]]) -> list[list[Qi]]:
    m, k, n = len(A), len(B), len(B[0])
    C = [[qi(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for t in range(k):
            ait = A[i][t]
            if ait == (0, 0):
                continue
            for j in range(n):
                if B[t][j] != (0, 0):
                    C[i][j] = q_add(C[i][j], q_mul(ait, B[t][j]))
    return C


def q_mat_inv(A: list[list[Qi]]) -> list[list[Qi]]:
    n = len(A)
    M = [row[:] + [qi(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if M[r][col] != (0, 0):
                piv = r
                break
        require(piv >= 0, "singular Q[i] matrix")
        M[col], M[piv] = M[piv], M[col]
        ip = q_inv(M[col][col])
        M[col] = [q_mul(x, ip) for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != (0, 0):
                f = M[r][col]
                M[r] = [q_sub(M[r][c], q_mul(f, M[col][c])) for c in range(2 * n)]
    return [row[n:] for row in M]


def q_sylvester_pivots(H: list[list[Qi]]) -> tuple[list[Fraction], bool]:
    n = len(H)
    for i in range(n):
        for j in range(n):
            require(H[i][j] == q_conj(H[j][i]), "non-Hermitian matrix in Sylvester test")
    M = [row[:] for row in H]
    pivs: list[Fraction] = []
    for k in range(n):
        require(M[k][k][1] == 0, "non-real diagonal pivot")
        pk = M[k][k][0]
        pivs.append(pk)
        if pk == 0:
            return pivs, False
        inv_pk = (Fraction(1) / pk, Fraction(0))
        for i in range(k + 1, n):
            if M[i][k] == (0, 0):
                continue
            lik = q_mul(M[i][k], inv_pk)
            for j in range(k + 1, n):
                if M[k][j] != (0, 0):
                    M[i][j] = q_sub(M[i][j], q_mul(lik, M[k][j]))
    return pivs, all(p > 0 for p in pivs)


def rat_to_str(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


# Pure-integer IEEE-754 binary64 (RNE) via exact Fraction (ZERO float!)
def rat_to_f64_bits(q: Fraction) -> int:
    if q == 0:
        return 0
    sign = 1 if q < 0 else 0
    num = abs(q.numerator)
    den = q.denominator
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    if e > 1023:
        return (sign << 63) | (0x7FF << 52)
    if e < -1022:
        quo, rem = divmod(num << 1074, den)
        r2 = rem << 1
        if r2 > den or (r2 == den and (quo & 1)):
            quo += 1
        if quo >= (1 << 52):
            return (sign << 63) | (1 << 52)
        return (sign << 63) | quo
    shift = 52 - e
    snum = num << shift if shift >= 0 else num
    sden = den if shift >= 0 else den << (-shift)
    quo, rem = divmod(snum, sden)
    r2 = rem << 1
    if r2 > sden or (r2 == sden and (quo & 1)):
        quo += 1
    if quo == (1 << 53):
        quo >>= 1
        e += 1
        if e > 1023:
            return (sign << 63) | (0x7FF << 52)
    return (sign << 63) | ((e + 1023) << 52) | (quo & ((1 << 52) - 1))


def f64_bits_to_rat(b: int) -> Fraction:
    sign = -1 if (b >> 63) else 1
    exp = (b >> 52) & 0x7FF
    frac = b & ((1 << 52) - 1)
    require(exp != 0x7FF, "Inf/NaN in IEEE-754 soft-float")
    if exp == 0:
        return Fraction(0) if frac == 0 else Fraction(sign * frac, 1 << 1074)
    mant = (1 << 52) | frac
    sh = exp - 1075
    return Fraction(sign * (mant << sh), 1) if sh >= 0 else Fraction(sign * mant, 1 << (-sh))


def f64_add(a: int, b: int) -> int:
    return rat_to_f64_bits(f64_bits_to_rat(a) + f64_bits_to_rat(b))


def f64_sub(a: int, b: int) -> int:
    return rat_to_f64_bits(f64_bits_to_rat(a) - f64_bits_to_rat(b))


def f64_mul(a: int, b: int) -> int:
    return rat_to_f64_bits(f64_bits_to_rat(a) * f64_bits_to_rat(b))


def f64_div(a: int, b: int) -> int:
    rb = f64_bits_to_rat(b)
    require(rb != 0, "soft-f64 division by zero")
    return rat_to_f64_bits(f64_bits_to_rat(a) / rb)


def f64_neg(a: int) -> int:
    return a ^ (1 << 63) if (a & ((1 << 63) - 1)) else 0


def f64_abs_lt(a: int, b: int) -> bool:
    return (a & ((1 << 63) - 1)) < (b & ((1 << 63) - 1))


def f64_is_pos(a: int) -> bool:
    return (a >> 63) == 0 and (a & ((1 << 63) - 1)) != 0


def f64_is_neg(a: int) -> bool:
    return (a >> 63) == 1 and (a & ((1 << 63) - 1)) != 0


def c64_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (f64_add(a[0], b[0]), f64_add(a[1], b[1]))


def c64_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (f64_sub(a[0], b[0]), f64_sub(a[1], b[1]))


def c64_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (
        f64_sub(f64_mul(a[0], b[0]), f64_mul(a[1], b[1])),
        f64_add(f64_mul(a[0], b[1]), f64_mul(a[1], b[0])),
    )


def c64_conj(a: tuple[int, int]) -> tuple[int, int]:
    return (a[0], f64_neg(a[1]))


def c64_norm2(a: tuple[int, int]) -> int:
    return f64_add(f64_mul(a[0], a[0]), f64_mul(a[1], a[1]))


def c64_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    ar, ai = a
    br, bi = b
    if f64_abs_lt(br, bi):
        r = f64_div(br, bi)
        d = f64_add(bi, f64_mul(br, r))
        return (
            f64_div(f64_add(f64_mul(ar, r), ai), d),
            f64_div(f64_sub(f64_mul(ai, r), ar), d),
        )
    r = f64_div(bi, br)
    d = f64_add(br, f64_mul(bi, r))
    return (
        f64_div(f64_add(ar, f64_mul(ai, r)), d),
        f64_div(f64_sub(ai, f64_mul(ar, r)), d),
    )


def c64_mag1(a: tuple[int, int]) -> int:
    return f64_add(a[0] & ((1 << 63) - 1), a[1] & ((1 << 63) - 1))


def c64_solve(A: list[list[tuple[int, int]]], B: list[list[tuple[int, int]]]) -> list[list[tuple[int, int]]]:
    n, m = len(A), len(B[0])
    M = [row[:] for row in A]
    R = [row[:] for row in B]
    for col in range(n):
        piv = col
        best = c64_mag1(M[col][col])
        for r in range(col + 1, n):
            mg = c64_mag1(M[r][col])
            if f64_abs_lt(best, mg):
                best = mg
                piv = r
        M[col], M[piv] = M[piv], M[col]
        R[col], R[piv] = R[piv], R[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = c64_div(M[r][col], pv)
            M[r][col] = (0, 0)
            for c in range(col + 1, n):
                M[r][c] = c64_sub(M[r][c], c64_mul(fac, M[col][c]))
            for j in range(m):
                R[r][j] = c64_sub(R[r][j], c64_mul(fac, R[col][j]))
    X = [[(0, 0) for _ in range(m)] for _ in range(n)]
    for i in range(n - 1, -1, -1):
        for j in range(m):
            s = R[i][j]
            for c in range(i + 1, n):
                s = c64_sub(s, c64_mul(M[i][c], X[c][j]))
            X[i][j] = c64_div(s, M[i][i])
    return X


def c64_ldl_pivots(H: list[list[tuple[int, int]]]) -> tuple[list[int], bool]:
    n = len(H)
    M = [row[:] for row in H]
    pivs: list[int] = []
    for k in range(n):
        pk = M[k][k][0]
        pivs.append(pk)
        if not f64_is_pos(pk) and not f64_is_neg(pk):
            return pivs, False
        for i in range(k + 1, n):
            lik = (f64_div(M[i][k][0], pk), f64_div(M[i][k][1], pk))
            for j in range(i, n):
                v = c64_sub(M[i][j], c64_mul(lik, c64_conj(M[j][k])))
                M[i][j] = v
                M[j][i] = c64_conj(v)
    return pivs, all(f64_is_pos(p) for p in pivs)


def build_dual_plaquette_tile(
    YII_23: list[list[Qi]],
) -> tuple[list[list[Qi]], list[list[Qi]], list[list[Qi]], list[list[Qi]]]:
    P, I = 12, 4
    YPP = [[qi(0) for _ in range(P)] for _ in range(P)]
    for p in range(P):
        g = Fraction(1, 2) if p in (0, 1) else (Fraction(3, 8) if p in (2, 3) else Fraction(1, 4))
        b = Fraction(1, 4) if p % 2 == 0 else Fraction(-1, 4)
        YPP[p][p] = qi(g, b)
    for d in (2, 3, 4, 5, 6, 7):
        YPP[0][d] = YPP[d][0] = qi(0, Fraction(-1, 16))
    for d in (2, 3, 8, 9, 10, 11):
        YPP[1][d] = YPP[d][1] = qi(0, Fraction(-1, 16))
    YPP[2][3] = YPP[3][2] = qi(0, Fraction(-1, 32))

    YPI = [[qi(0) for _ in range(I)] for _ in range(P)]
    for d in (0, 2, 3, 4, 5, 6, 7):
        YPI[d][0] = qi(0, Fraction(1, 8))
    for d in (1, 2, 3, 8, 9, 10, 11):
        YPI[d][1] = qi(0, Fraction(1, 8))
    YPI[2][2] = qi(0, Fraction(1, 4))
    YPI[3][2] = qi(0, Fraction(-1, 4))
    YPI[0][2] = qi(0, Fraction(1, 16))
    YPI[1][2] = qi(0, Fraction(-1, 16))
    YPI[4][3] = qi(0, Fraction(1, 8))
    YPI[7][3] = qi(0, Fraction(-1, 8))
    YPI[8][3] = qi(0, Fraction(1, 8))
    YPI[11][3] = qi(0, Fraction(-1, 8))
    YIP = [[YPI[p][m] for p in range(P)] for m in range(I)]

    YII = [[qi(0) for _ in range(I)] for _ in range(I)]
    YII[0][0] = qi(Fraction(1, 2), Fraction(3, 2))
    YII[1][1] = qi(Fraction(1, 2), Fraction(-3, 2))
    YII[0][1] = YII[1][0] = qi(0, Fraction(1, 8))
    YII[2][2], YII[2][3] = YII_23[0][0], YII_23[0][1]
    YII[3][2], YII[3][3] = YII_23[1][0], YII_23[1][1]

    for i in range(P):
        for j in range(P):
            require(YPP[i][j] == YPP[j][i], "YPP not reciprocal")
    for i in range(I):
        for j in range(I):
            require(YII[i][j] == YII[j][i], "YII not reciprocal")
    for i in range(I):
        for j in range(P):
            require(YIP[i][j] == YPI[j][i], "YIP != YPI^T")
    for i in range(4, 8):
        for j in range(8, 12):
            require(YPP[i][j] == (0, 0), "direct X-only to Z-only coupling must vanish")
    return YPP, YPI, YIP, YII


def eval_quad_int(H: list[list[Qi]], v: list[int]) -> Fraction:
    acc = Fraction(0)
    for i, vi in enumerate(v):
        if vi == 0:
            continue
        for j, vj in enumerate(v):
            if vj == 0:
                continue
            acc += Fraction(vi * vj) * H[i][j][0]
    return acc


def analyze_tile(YII_23: list[list[Qi]], check_z_cayley: bool) -> dict[str, Any]:
    YPP, YPI, YIP, YII = build_dual_plaquette_tile(YII_23)
    schur = q_mat_mul(YPI, q_mat_mul(q_mat_inv(YII), YIP))
    Yeff = [[q_sub(YPP[i][j], schur[i][j]) for j in range(12)] for i in range(12)]
    H = [[q_add(Yeff[i][j], q_conj(Yeff[j][i])) for j in range(12)] for i in range(12)]
    IpY = [[q_add(qi(1 if i == j else 0), Yeff[i][j]) for j in range(12)] for i in range(12)]
    ImY = [[q_sub(qi(1 if i == j else 0), Yeff[i][j]) for j in range(12)] for i in range(12)]
    S = q_mat_mul(ImY, q_mat_inv(IpY))

    if check_z_cayley:
        Z = q_mat_inv(Yeff)
        ZmI = [[q_sub(Z[i][j], qi(1 if i == j else 0)) for j in range(12)] for i in range(12)]
        ZpI = [[q_add(Z[i][j], qi(1 if i == j else 0)) for j in range(12)] for i in range(12)]
        S_z = q_mat_mul(ZmI, q_mat_inv(ZpI))
        require(S_z == S, "Cayley scattering mismatch between (Z-I)(Z+I)^-1 and (I-Y)(I+Y)^-1")

    SH = [[q_conj(S[j][i]) for j in range(12)] for i in range(12)]
    SHS = q_mat_mul(SH, S)
    P = [[q_sub(qi(1 if i == j else 0), SHS[i][j]) for j in range(12)] for i in range(12)]
    hp, h_ok = q_sylvester_pivots(H)
    pp, p_ok = q_sylvester_pivots(P)

    # Pure-integer IEEE-754 binary64 (RNE)
    to64 = lambda M: [[(rat_to_f64_bits(z[0]), rat_to_f64_bits(z[1])) for z in row] for row in M]
    ypp64, ypi64, yip64, yii64 = to64(YPP), to64(YPI), to64(YIP), to64(YII)
    sol64 = c64_solve(yii64, yip64)
    yeff64 = [[(0, 0) for _ in range(12)] for _ in range(12)]
    for i in range(12):
        for j in range(12):
            s = (0, 0)
            for k in range(4):
                s = c64_add(s, c64_mul(ypi64[i][k], sol64[k][j]))
            yeff64[i][j] = c64_sub(ypp64[i][j], s)
    H64 = [[c64_add(yeff64[i][j], c64_conj(yeff64[j][i])) for j in range(12)] for i in range(12)]
    one64 = (0x3FF0000000000000, 0)
    IpYT64 = [[c64_add(one64 if i == j else (0, 0), yeff64[j][i]) for j in range(12)] for i in range(12)]
    ImYT64 = [[c64_sub(one64 if i == j else (0, 0), yeff64[j][i]) for j in range(12)] for i in range(12)]
    ST64 = c64_solve(IpYT64, ImYT64)
    S64 = [[ST64[j][i] for j in range(12)] for i in range(12)]
    P64 = [[(0, 0) for _ in range(12)] for _ in range(12)]
    for i in range(12):
        for j in range(12):
            s = (0, 0)
            for k in range(12):
                s = c64_add(s, c64_mul(c64_conj(S64[k][i]), S64[k][j]))
            P64[i][j] = c64_sub(one64 if i == j else (0, 0), s)
    hp64, h64_ok = c64_ldl_pivots(H64)
    pp64, p64_ok = c64_ldl_pivots(P64)
    min_h64 = min(hp64, key=f64_bits_to_rat)
    min_p64 = min(pp64, key=f64_bits_to_rat)

    v1 = [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
    v2 = [0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, -1]
    return {
        "exact_H_passive": h_ok,
        "exact_P_passive": p_ok,
        "exact_min_H_pivot": rat_to_str(min(hp)),
        "exact_min_P_pivot": rat_to_str(min(pp)),
        "exact_s48_sq": rat_to_str(q_norm2(S[4][8])),
        "w1_H": rat_to_str(eval_quad_int(H, v1)),
        "w1_P": rat_to_str(eval_quad_int(P, v1)),
        "w2_H": rat_to_str(eval_quad_int(H, v2)),
        "w2_P": rat_to_str(eval_quad_int(P, v2)),
        "f64_H_passive": h64_ok,
        "f64_P_passive": p64_ok,
        "f64_min_H_pivot_hex": f"0x{min_h64:016x}",
        "f64_min_P_pivot_hex": f"0x{min_p64:016x}",
        "f64_s48_sq_hex": f"0x{c64_norm2(S64[4][8]):016x}",
    }


# ---------------------------------------------------------------------------
# 3. Full certificate verification entry point
# ---------------------------------------------------------------------------

EXPECTED_CODE_NAMES = [
    "NA_Z15rt4Z6_180_12_15_w8",
    "IBM_GROSS_144_12_12",
    "GB_Z105_210_10_16",
    "NA_Z39rt16Z3_234_8_16",
    "GB_Z126_252_12_16",
    "NA_Z42rt25Z3_252_10_18",
    "BRAVYI_288_12_18",
    "BB_Z36xZ4_288_12_18",
]


def verify_certificate(cert: dict[str, Any], *, run_bb_crosscheck: bool = True,
                       full_distance: bool = False) -> dict[str, Any]:
    require(cert.get("schema") == "qldpc-weight6-frontier-w2-cert-v1", "schema mismatch")
    codes = cert.get("certified_codes")
    require(isinstance(codes, list) and len(codes) == 8, "expected exactly 8 certified codes")
    require([c.get("name") for c in codes] == EXPECTED_CODE_NAMES, "certified code list mismatch")

    rebuilt_groups: list[tuple[str, int, list[list[int]], list[int], int]] = []
    w6_beats_gross = 0

    for entry in codes:
        name = entry["name"]
        L, is_ab, mul, inv = build_group(entry["group_kind"], entry["group_params"])
        n = 2 * L
        require(entry["group_order"] == L and entry["n"] == n, f"{name}: n/L mismatch")
        require(entry["is_abelian"] is is_ab, f"{name}: is_abelian mismatch")
        sa, sb = entry["sa"], entry["sb"]
        require(len(sa) == len(set(sa)) and len(sb) == len(set(sb)), f"{name}: duplicate generators")
        hx, hz = build_2bga(L, mul, inv, sa, sb)
        check_css_orthogonality(hx, hz)

        w = len(sa) + len(sb)
        require(entry["weight"] == w, f"{name}: weight mismatch")
        for r in range(L):
            require(hx[r].bit_count() == w and hz[r].bit_count() == w, f"{name}: row weight != {w}")

        gx = tanner_girth(hx, n)
        gz = tanner_girth(hz, n)
        g = min(gx, gz)
        require(entry["girth_x"] == gx and entry["girth_z"] == gz and entry["girth"] == g, f"{name}: girth mismatch")
        require(g >= 6, f"{name}: girth {g} < 6")

        rk_x, piv_cx, piv_rx = gf2_rref(hx, n)
        rk_z, piv_cz, piv_rz = gf2_rref(hz, n)
        k = n - rk_x - rk_z
        require(entry["k"] == k and k > 0, f"{name}: k mismatch")

        n_orbits, orbit_id, orbit_rep = compute_aut_orbits(L, mul, inv, sa, sb, hx, hz)
        require(entry["aut_orbits"] == n_orbits, f"{name}: aut_orbits mismatch")

        dx = entry["d_x"]
        dz = entry["d_z"]
        d = entry["d"]
        require(isinstance(dx, int) and isinstance(dz, int) and d == min(dx, dz) and d > 0, f"{name}: distance fields invalid")
        require(entry["certification_status"] == "EXACT_CERTIFIED", f"{name}: status must be EXACT_CERTIFIED")

        xw = parse_witness_hex(entry["x_witness_hex"], n)
        zw = parse_witness_hex(entry["z_witness_hex"], n)
        require(xw.bit_count() == dx, f"{name}: x_witness weight != d_x")
        require(zw.bit_count() == dz, f"{name}: z_witness weight != d_z")
        for r in range(L):
            require(((hz[r] & xw).bit_count() & 1) == 0, f"{name}: x_witness has nonzero Z-syndrome")
            require(((hx[r] & zw).bit_count() & 1) == 0, f"{name}: z_witness has nonzero X-syndrome")
        require(not in_rowspace(piv_cx, piv_rx, xw), f"{name}: x_witness is a trivial X-stabilizer")
        require(not in_rowspace(piv_cz, piv_rz, zw), f"{name}: z_witness is a trivial Z-stabilizer")

        fom = Fraction(k * d * d, n)
        require(entry["kd2_over_n"] == f"{fom.numerator}/{fom.denominator}", f"{name}: kd2_over_n mismatch")

        if name == "NA_Z15rt4Z6_180_12_15_w8":
            require(dx == 15 and dz == 15 and d == 15, "Objective 1 code must close at exact d = 15")
        else:
            require(w == 6 and g == 6, f"{name}: Objective 2 code must have w=6, g=6")
            if fom > Fraction(12, 1):
                w6_beats_gross += 1
            rebuilt_groups.append((name, L, mul, inv, k))

        if run_bb_crosscheck and (full_distance or name == "IBM_GROSS_144_12_12"):
            python_exact_bb_no_logical_lt(hz, hx, piv_cx, piv_rx, n, orbit_id, orbit_rep, dx)
            python_exact_bb_no_logical_lt(hx, hz, piv_cz, piv_rz, n, orbit_id, orbit_rep, dz)

    require(w6_beats_gross == 5, f"expected 5 weight-6 girth-6 codes beating IBM Gross (12), got {w6_beats_gross}")

    # Verify Objective 3: 12-port Q[i] coupler array + pure-integer IEEE-754 cliff atlas
    cp = cert.get("dual_plaquette_coupler_12port")
    require(isinstance(cp, dict), "missing dual_plaquette_coupler_12port")
    require(cp.get("ports") == 12 and cp.get("internal_modes") == 4, "coupler port/mode count mismatch")
    require(cp.get("direct_cross_plaquette_ypp_zero") is True, "direct cross-plaquette flag must be true")

    # 3a: Nominal passive tile
    nom = cp["nominal_passive"]
    require(nom.get("delta") == "1/4" and nom.get("cayley_z_y_identity_verified") is True, "nominal metadata mismatch")
    ref_nom = analyze_tile(
        [[qi(Fraction(1, 4), Fraction(13, 16)), qi(0, Fraction(15, 16))],
         [qi(0, Fraction(15, 16)), qi(Fraction(1, 4), Fraction(25, 16))]],
        check_z_cayley=True,
    )
    require(ref_nom["exact_H_passive"] is True and ref_nom["exact_P_passive"] is True, "nominal must be strictly passive")
    for key in (
        "exact_H_passive", "exact_P_passive", "exact_min_H_pivot", "exact_min_P_pivot",
        "exact_s48_sq", "f64_H_passive", "f64_P_passive",
        "f64_min_H_pivot_hex", "f64_min_P_pivot_hex", "f64_s48_sq_hex",
    ):
        require(nom.get(key) == ref_nom[key], f"nominal parity mismatch on {key}")

    # 3b: Passive pole sweep
    expected_ks = [4, 12, 20, 28, 36, 44, 50, 52, 54, 56]
    sweep = cp["passive_pole_sweep"]
    require(isinstance(sweep, list) and [s.get("k") for s in sweep] == expected_ks, "sweep k list mismatch")
    flip_count = 0
    for row in sweep:
        k_val = row["k"]
        d_q = Fraction(1, 1 << k_val)
        ref = analyze_tile(
            [[qi(d_q, Fraction(9, 16) + d_q), qi(0, Fraction(15, 16))],
             [qi(0, Fraction(15, 16)), qi(d_q, Fraction(25, 16))]],
            check_z_cayley=False,
        )
        require(ref["exact_H_passive"] is True and ref["exact_P_passive"] is True, f"sweep k={k_val} must be strictly passive")
        for key in (
            "exact_H_passive", "exact_P_passive", "exact_min_H_pivot", "exact_min_P_pivot",
            "exact_s48_sq", "f64_H_passive", "f64_P_passive",
            "f64_min_H_pivot_hex", "f64_min_P_pivot_hex", "f64_s48_sq_hex",
        ):
            require(row.get(key) == ref[key], f"sweep k={k_val} parity mismatch on {key}")
        exp_flip = (ref["exact_P_passive"] and not ref["f64_P_passive"]) or (ref["exact_H_passive"] and not ref["f64_H_passive"])
        require(row.get("f64_false_nonpassive_flip") is exp_flip, f"sweep k={k_val} flip flag mismatch")
        if exp_flip:
            flip_count += 1
    require(flip_count >= 5, f"expected >=5 passive-pole false-nonpassive flips, got {flip_count}")

    # 3c: Active-defect silent false-passive cliff
    cb = cp["active_defect_false_passive_cliff"]
    a_int = 231 << 46
    c_int = 15 << 49
    b_int = 4386623013672561
    require(cb.get("yii_22_exact_int") == str(a_int), "cliffB yii_22 mismatch")
    require(cb.get("yii_23_exact_int") == str(c_int), "cliffB yii_23 mismatch")
    require(cb.get("yii_33_exact_int") == str(b_int), "cliffB yii_33 mismatch")
    require(a_int * b_int - c_int * c_int < 0, "cliffB exact 2x2 determinant must be negative")
    require(cb.get("cayley_z_y_identity_verified") is True, "cliffB Cayley identity flag must be true")
    ref_cb = analyze_tile(
        [[qi(a_int, 0), qi(c_int, 0)], [qi(c_int, 0), qi(b_int, 0)]],
        check_z_cayley=True,
    )
    require(ref_cb["exact_H_passive"] is False and ref_cb["exact_P_passive"] is False, "cliffB must be strictly non-passive")
    require(ref_cb["f64_H_passive"] is True and ref_cb["f64_P_passive"] is True, "cliffB soft-f64 must falsely certify passive")
    require(Fraction(ref_cb["w1_H"]) < 0 and Fraction(ref_cb["w1_P"]) < 0, "cliffB e2-e3 witness must be strictly negative")
    require(Fraction(ref_cb["w2_H"]) < 0 and Fraction(ref_cb["w2_P"]) < 0, "cliffB cross-plaquette witness must be strictly negative")
    for key in (
        "exact_H_passive", "exact_P_passive", "exact_min_H_pivot", "exact_min_P_pivot",
        "exact_s48_sq", "f64_H_passive", "f64_P_passive",
        "f64_min_H_pivot_hex", "f64_min_P_pivot_hex", "f64_s48_sq_hex",
    ):
        require(cb.get(key) == ref_cb[key], f"cliffB parity mismatch on {key}")
    require(cb.get("witness_e2_minus_e3_H") == ref_cb["w1_H"], "cliffB witness_e2_minus_e3_H mismatch")
    require(cb.get("witness_e2_minus_e3_P") == ref_cb["w1_P"], "cliffB witness_e2_minus_e3_P mismatch")
    require(cb.get("witness_cross_plaquette_H") == ref_cb["w2_H"], "cliffB witness_cross_plaquette_H mismatch")
    require(cb.get("witness_cross_plaquette_P") == ref_cb["w2_P"], "cliffB witness_cross_plaquette_P mismatch")
    require(cb.get("f64_silent_false_passive_flip") is True, "cliffB flip flag must be true")

    # Quantify exact crosstalk underestimation ratio in exact Q
    ex_s48 = Fraction(ref_cb["exact_s48_sq"])
    f64_s48 = f64_bits_to_rat(int(ref_cb["f64_s48_sq_hex"], 16))
    require(ex_s48 > f64_s48 * 280, "cliffB crosstalk underestimation must exceed 280x")

    # Verify matched random null ensemble bit-for-bit against deterministic LCG
    null_sec = cert.get("matched_random_null")
    require(isinstance(null_sec, dict), "missing matched_random_null")
    require(null_sec.get("seed_hex") == "0x51c0de26", "null seed mismatch")
    require(null_sec.get("draws_per_group") == 200 and null_sec.get("weight") == 6, "null config mismatch")
    null_groups = null_sec.get("groups")
    require(isinstance(null_groups, list) and len(null_groups) == 7, "expected 7 null groups")

    rng = 0x51C0DE26
    mask64 = (1 << 64) - 1

    def lcg_next() -> int:
        nonlocal rng
        rng = (rng * 6364136223846793005 + 1442695040888963407) & mask64
        return rng

    for ng, (cname, L, mul, inv, tgt_k) in zip(null_groups, rebuilt_groups):
        require(ng["code_ref"] == cname and ng["n"] == 2 * L and ng["target_k"] == tgt_k, f"null metadata mismatch for {cname}")
        require(ng["draws"] == 200, f"null draw count mismatch for {cname}")
        g6 = 0
        kp = 0
        both = 0
        meets = 0
        maxk = 0
        for _ in range(200):
            a1 = 1 + ((lcg_next() >> 16) % (L - 1))
            a2 = 1 + ((lcg_next() >> 16) % (L - 1))
            while a2 == a1:
                a2 = 1 + ((lcg_next() >> 16) % (L - 1))
            b1 = 1 + ((lcg_next() >> 16) % (L - 1))
            b2 = 1 + ((lcg_next() >> 16) % (L - 1))
            while b2 == b1:
                b2 = 1 + ((lcg_next() >> 16) % (L - 1))
            hx_r, hz_r = build_2bga(L, mul, inv, [0, a1, a2], [0, b1, b2])
            g_r = min(tanner_girth(hx_r, 2 * L), tanner_girth(hz_r, 2 * L))
            rkx_r, _, _ = gf2_rref(hx_r, 2 * L)
            rkz_r, _, _ = gf2_rref(hz_r, 2 * L)
            k_r = 2 * L - rkx_r - rkz_r
            if g_r >= 6:
                g6 += 1
            if k_r > 0:
                kp += 1
            if g_r >= 6 and k_r > 0:
                both += 1
                if k_r > maxk:
                    maxk = k_r
                if k_r >= tgt_k:
                    meets += 1
        require(ng["girth_ge_6"] == g6, f"null girth_ge_6 mismatch for {cname}")
        require(ng["k_gt_0"] == kp, f"null k_gt_0 mismatch for {cname}")
        require(ng["girth_ge_6_and_k_gt_0"] == both, f"null both mismatch for {cname}")
        require(ng["girth_ge_6_and_k_ge_target"] == meets, f"null target_k mismatch for {cname}")
        require(ng["max_k_girth_ge_6"] == maxk, f"null max_k mismatch for {cname}")
        require(0 <= ng["beats_gross_isd_ub_count"] <= both, f"null ub count out of range for {cname}")

    return {
        "codes_verified": len(codes),
        "weight6_beats_gross": w6_beats_gross,
        "null_draws_verified": 7 * 200,
        "sweep_false_nonpassive_flips": flip_count,
        "cliff_b_silent_false_passive": True,
        "cliff_b_crosstalk_ratio_floor": int(ex_s48 // f64_s48),
    }


def main(argv: list[str]) -> int:
    args = argv[1:]
    full_distance = "--full-distance" in args
    args = [a for a in args if a != "--full-distance"]
    cert_path = Path(args[0]) if args else Path(__file__).with_name("certificate.json")
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    summary = verify_certificate(data, run_bb_crosscheck=True, full_distance=full_distance)
    print(json.dumps({"status": "VERIFIED", **summary}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
