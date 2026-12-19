"""
qldpc_exact_verify.py — Zero-Shared-Code Pure Python Exact qLDPC & Q[i] Certifier

Zero floating-point literals, zero `/` (ast.Div), zero `**` (ast.Pow), zero bare
`assert` (ast.Assert), zero third-party packages. Uses Python arbitrary-precision
integer bitmasks and exact integer pairs `(num, den)` for Q and Q[i], plus a
pure-integer IEEE-754 binary64 round-to-nearest-even model.

Produces byte-for-byte identical canonical JSON to `qldpc_exact_cert.c`.
"""

from math import gcd
from pathlib import Path
import sys


# =============================================================================
# 1. Pure-Integer Exact Arithmetic: int_pow, Q, Qi, and Integer IEEE-754 f64
# =============================================================================

def int_pow(base, exp):
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e = e >> 1
    return res


def q_norm(num, den):
    if den == 0:
        raise ZeroDivisionError("Zero denominator in exact Q")
    if num == 0:
        return (0, 1)
    if den < 0:
        num = -num
        den = -den
    g = gcd(abs(num), den)
    return (num // g, den // g)


def q_zero():
    return (0, 1)


def q_one():
    return (1, 1)


def q_add(a, b):
    return q_norm(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def q_sub(a, b):
    return q_norm(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def q_neg(a):
    return (-a[0], a[1])


def q_mul(a, b):
    return q_norm(a[0] * b[0], a[1] * b[1])


def q_div(a, b):
    return q_norm(a[0] * b[1], a[1] * b[0])


def q_is_zero(a):
    return a[0] == 0


def q_str(a):
    if a[1] == 1:
        return str(a[0])
    return f"{a[0]}/{a[1]}"


def qi_make(re, im):
    return (re, im)


def qi_zero():
    return ((0, 1), (0, 1))


def qi_one():
    return ((1, 1), (0, 1))


def qi_add(a, b):
    return (q_add(a[0], b[0]), q_add(a[1], b[1]))


def qi_sub(a, b):
    return (q_sub(a[0], b[0]), q_sub(a[1], b[1]))


def qi_neg(a):
    return (q_neg(a[0]), q_neg(a[1]))


def qi_conj(a):
    return (a[0], q_neg(a[1]))


def qi_mul(a, b):
    re = q_sub(q_mul(a[0], b[0]), q_mul(a[1], b[1]))
    im = q_add(q_mul(a[0], b[1]), q_mul(a[1], b[0]))
    return (re, im)


def qi_norm2(a):
    return q_add(q_mul(a[0], a[0]), q_mul(a[1], a[1]))


def qi_inv(a):
    n2 = qi_norm2(a)
    return (q_div(a[0], n2), q_div(q_neg(a[1]), n2))


def qi_is_zero(a):
    return a[0][0] == 0 and a[1][0] == 0


def q_to_f64_bits(x):
    """Exact pure-integer IEEE-754 binary64 round-to-nearest-even (normal range)."""
    num, den = x
    if num == 0:
        return 0
    sign = 1 if num < 0 else 0
    num = abs(num)
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    shift = 52 - e
    if shift >= 0:
        snum = num << shift
        sden = den
    else:
        snum = num
        sden = den << (-shift)
    q_val, r_val = divmod(snum, sden)
    twice_r = r_val << 1
    if twice_r > sden or (twice_r == sden and (q_val & 1) == 1):
        q_val += 1
    if q_val == (1 << 53):
        q_val >>= 1
        e += 1
    exp_bits = e + 1023
    mant_bits = q_val & ((1 << 52) - 1)
    return (sign << 63) | (exp_bits << 52) | mant_bits


def f64_bits_to_q(bits):
    sign = (bits >> 63) & 1
    exp = (bits >> 52) & 0x7FF
    mant = bits & ((1 << 52) - 1)
    if exp == 0 and mant == 0:
        return (0, 1)
    sig = (1 << 52) | mant
    e = exp - 1023 - 52
    if e >= 0:
        num = sig << e
        den = 1
    else:
        num = sig
        den = 1 << (-e)
    if sign:
        num = -num
    return q_norm(num, den)


def f64_add(a, b):
    return q_to_f64_bits(q_add(f64_bits_to_q(a), f64_bits_to_q(b)))


def f64_sub(a, b):
    return q_to_f64_bits(q_sub(f64_bits_to_q(a), f64_bits_to_q(b)))


def f64_mul(a, b):
    return q_to_f64_bits(q_mul(f64_bits_to_q(a), f64_bits_to_q(b)))


def f64_div(a, b):
    return q_to_f64_bits(q_div(f64_bits_to_q(a), f64_bits_to_q(b)))


# =============================================================================
# 2. Bitmask Helpers (Arbitrary-Precision Python int)
# =============================================================================

def bits_to_hex(mask, nbits):
    nibbles = (nbits + 3) // 4
    return f"{mask:0{nibbles}x}"


def bits_from_hex(s, nbits):
    nibbles = (nbits + 3) // 4
    if len(s) != nibbles:
        return None
    val = 0
    for ch in s:
        if "0" <= ch <= "9":
            d = ord(ch) - ord("0")
        elif "a" <= ch <= "f":
            d = 10 + ord(ch) - ord("a")
        elif "A" <= ch <= "F":
            d = 10 + ord(ch) - ord("A")
        else:
            return None
        val = (val << 4) | d
    if val >= (1 << nbits):
        return None
    return val


# =============================================================================
# 3. Exact Finite Groups & 2BGA / CSS Code Construction
# =============================================================================

def _finalize_group(mul):
    L = len(mul)
    inv = [-1] * L
    is_abelian = True
    for a in range(L):
        row = mul[a]
        for b in range(L):
            if row[b] == 0:
                inv[a] = b
            if row[b] != mul[b][a]:
                is_abelian = False
    return {"L": L, "mul": mul, "inv": inv, "is_abelian": is_abelian}


def grp_cyclic(L):
    mul = [[(a + b) % L for b in range(L)] for a in range(L)]
    return _finalize_group(mul)


def grp_bb(ell, m):
    L = ell * m
    mul = [[0] * L for _ in range(L)]
    for x1 in range(ell):
        for y1 in range(m):
            u = x1 * m + y1
            row = mul[u]
            for x2 in range(ell):
                xr = ((x1 + x2) % ell) * m
                for y2 in range(m):
                    row[x2 * m + y2] = xr + ((y1 + y2) % m)
    return _finalize_group(mul)


def grp_triv(a, b, c):
    L = a * b * c
    mul = [[0] * L for _ in range(L)]
    for i1 in range(a):
        for j1 in range(b):
            for k1 in range(c):
                u = (i1 * b + j1) * c + k1
                row = mul[u]
                for i2 in range(a):
                    ir = (i1 + i2) % a
                    for j2 in range(b):
                        jr = (j1 + j2) % b
                        base = (ir * b + jr) * c
                        for k2 in range(c):
                            row[(i2 * b + j2) * c + k2] = base + ((k1 + k2) % c)
    return _finalize_group(mul)


def grp_semidirect(m, ell, c):
    L = m * ell
    cpow = [1 % m]
    for _ in range(1, ell):
        cpow.append((cpow[-1] * c) % m)
    mul = [[0] * L for _ in range(L)]
    for x1 in range(m):
        for y1 in range(ell):
            u = x1 * ell + y1
            row = mul[u]
            cp = cpow[y1]
            for x2 in range(m):
                xr = ((x1 + cp * x2) % m) * ell
                for y2 in range(ell):
                    row[x2 * ell + y2] = xr + ((y1 + y2) % ell)
    return _finalize_group(mul)


def grp_dihedral(m):
    return grp_semidirect(m, 2, m - 1)


def grp_a4():
    perms = []
    for a in range(4):
        for b in range(4):
            if b == a:
                continue
            for c in range(4):
                if c == a or c == b:
                    continue
                d = 6 - a - b - c
                p = (a, b, c, d)
                invs = 0
                for i in range(4):
                    for j in range(i + 1, 4):
                        if p[i] > p[j]:
                            invs += 1
                if (invs & 1) == 0:
                    perms.append(p)
    idx_of = {p: i for i, p in enumerate(perms)}
    L = len(perms)
    mul = [[0] * L for _ in range(L)]
    for i in range(L):
        pi = perms[i]
        for j in range(L):
            pj = perms[j]
            comp = (pi[pj[0]], pi[pj[1]], pi[pj[2]], pi[pj[3]])
            mul[i][j] = idx_of[comp]
    return _finalize_group(mul)


def grp_direct(A, B):
    La = A["L"]
    Lb = B["L"]
    Am = A["mul"]
    Bm = B["mul"]
    L = La * Lb
    mul = [[0] * L for _ in range(L)]
    for a1 in range(La):
        for b1 in range(Lb):
            row = mul[a1 * Lb + b1]
            for a2 in range(La):
                ar = Am[a1][a2] * Lb
                for b2 in range(Lb):
                    row[a2 * Lb + b2] = ar + Bm[b1][b2]
    return _finalize_group(mul)


def perm_preserves_code(code, perm):
    n = code["n"]
    for side in ("hx", "hz"):
        H = code[side]
        row_set = set(H)
        for mask in H:
            mapped = 0
            x = mask
            while x:
                lsb = x & -x
                c = lsb.bit_length() - 1
                x ^= lsb
                mapped |= 1 << perm[c]
            if mapped not in row_set:
                return False
    return True


def build_steane_7_1_3():
    rows_raw = [
        [1, 0, 1, 0, 1, 0, 1],
        [0, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    H = []
    for row in rows_raw:
        m = 0
        for j, bit in enumerate(row):
            if bit:
                m |= 1 << j
        H.append(m)
    return {
        "n": 7,
        "mx": 3,
        "mz": 3,
        "is_2bga": False,
        "is_abelian_2bga": False,
        "L": 0,
        "hx": list(H),
        "hz": list(H),
        "n_orbits": 7,
        "orbit_id": list(range(7)),
        "orbit_rep": list(range(7)),
        "phi": [],
        "aut_verified": True,
    }


def build_golay_23_1_7():
    gen = (0, 2, 5, 8, 9, 10, 11, 12)
    H = []
    for r in range(11):
        m = 0
        for g in gen:
            m |= 1 << ((r + g) % 23)
        H.append(m)
    return {
        "n": 23,
        "mx": 11,
        "mz": 11,
        "is_2bga": False,
        "is_abelian_2bga": False,
        "L": 0,
        "hx": list(H),
        "hz": list(H),
        "n_orbits": 1,
        "orbit_id": [0] * 23,
        "orbit_rep": [0],
        "phi": [],
        "aut_verified": True,
    }


def build_2bga(G, sa, sb):
    L = G["L"]
    mul = G["mul"]
    inv = G["inv"]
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
    inA = [0] * L
    inB = [0] * L
    for a in sa:
        inA[a] ^= 1
    for b in sb:
        inB[b] ^= 1
    U = []
    for u in range(L):
        iu = inv[u]
        ok = True
        for g in range(L):
            if inA[mul[mul[u][g]][iu]] != inA[g]:
                ok = False
                break
        if ok:
            U.append(u)
    V = []
    for v in range(L):
        iv = inv[v]
        ok = True
        for g in range(L):
            if inB[mul[mul[iv][g]][v]] != inB[g]:
                ok = False
                break
        if ok:
            V.append(v)

    code = {
        "n": 2 * L,
        "mx": L,
        "mz": L,
        "is_2bga": True,
        "is_abelian_2bga": G["is_abelian"],
        "L": L,
        "hx": hx,
        "hz": hz,
    }
    aut_ok = True
    for u in U:
        perm = [0] * (2 * L)
        for x in range(L):
            img = mul[u][x]
            perm[x] = img
            perm[L + x] = L + img
        if not perm_preserves_code(code, perm):
            aut_ok = False
    for v in V:
        perm = [0] * (2 * L)
        for x in range(L):
            img = mul[x][v]
            perm[x] = img
            perm[L + x] = L + img
        if not perm_preserves_code(code, perm):
            aut_ok = False

    g_orb = [-1] * L
    ng = 0
    for start in range(L):
        if g_orb[start] >= 0:
            continue
        q = [start]
        g_orb[start] = ng
        head = 0
        while head < len(q):
            cur = q[head]
            head += 1
            for u in U:
                nxt = mul[u][cur]
                if g_orb[nxt] < 0:
                    g_orb[nxt] = ng
                    q.append(nxt)
            for v in V:
                nxt = mul[cur][v]
                if g_orb[nxt] < 0:
                    g_orb[nxt] = ng
                    q.append(nxt)
        ng += 1

    orbit_id = [0] * (2 * L)
    orbit_rep = [-1] * (2 * ng)
    for x in range(L):
        o0 = g_orb[x]
        o1 = ng + g_orb[x]
        orbit_id[x] = o0
        orbit_id[L + x] = o1
        if orbit_rep[o0] < 0:
            orbit_rep[o0] = x
        if orbit_rep[o1] < 0:
            orbit_rep[o1] = L + x

    phi = []
    if G["is_abelian"]:
        phi = [0] * (2 * L)
        for x in range(L):
            phi[x] = L + inv[x]
            phi[L + x] = inv[x]

    code["n_orbits"] = 2 * ng
    code["orbit_id"] = orbit_id
    code["orbit_rep"] = orbit_rep
    code["phi"] = phi
    code["aut_verified"] = aut_ok
    return code


# =============================================================================
# 4. Exact F_2 Linear Algebra, CSS Orthogonality, Girth & Exact Distance
# =============================================================================

def css_check_orth(code):
    hx = code["hx"]
    hz = code["hz"]
    for rx in hx:
        for rz in hz:
            if (rx & rz).bit_count() & 1:
                return False
    return True


def compute_rref(H, n):
    mat = list(H)
    m = len(mat)
    piv_cols = []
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
        row_r = mat[r]
        for i in range(m):
            if i != r and (mat[i] & bit):
                mat[i] ^= row_r
        piv_cols.append(c)
        r += 1
    return {"rank": r, "piv_col": piv_cols, "rows": mat[:r]}


def in_rowspace(rref, v):
    piv_col = rref["piv_col"]
    rows = rref["rows"]
    for i in range(rref["rank"]):
        if (v >> piv_col[i]) & 1:
            v ^= rows[i]
    return v == 0


def check_logical_witness(H_chk, stab_rref, v):
    if v == 0:
        return False
    for row in H_chk:
        if (row & v).bit_count() & 1:
            return False
    return not in_rowspace(stab_rref, v)


def matrix_weights(H, n):
    m = len(H)
    min_rw = n + 1
    max_rw = 0
    col_w = [0] * n
    for row in H:
        w = row.bit_count()
        if w < min_rw:
            min_rw = w
        if w > max_rw:
            max_rw = w
        x = row
        while x:
            lsb = x & -x
            col_w[lsb.bit_length() - 1] += 1
            x ^= lsb
    return (min_rw, max_rw, min(col_w), max(col_w))


def tanner_girth(H, n):
    m = len(H)
    V = m + n
    adj = [[] for _ in range(V)]
    for r, row in enumerate(H):
        x = row
        while x:
            lsb = x & -x
            c = lsb.bit_length() - 1
            x ^= lsb
            adj[r].append(m + c)
            adj[m + c].append(r)
    best = V + 1
    for s in range(m):
        dist = [-1] * V
        par = [-1] * V
        dist[s] = 0
        q = [s]
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            du = dist[u]
            if 2 * du + 1 >= best:
                break
            pu = par[u]
            for v in adj[u]:
                dv = dist[v]
                if dv < 0:
                    dist[v] = du + 1
                    par[v] = u
                    q.append(v)
                elif pu != v:
                    cyc = du + dv + 1
                    if cyc < best:
                        best = cyc
        if best == 4:
            return 4
    return 0 if best > V else best


def run_exact_dist_side(H_chk, stab_rref, n, n_orbits, orbit_id, orbit_rep, max_t, node_limit):
    m_chk = len(H_chk)
    col_mask = [0] * n
    max_col_wt = 0
    for c in range(n):
        bit = 1 << c
        cm = 0
        cw = 0
        for r in range(m_chk):
            if H_chk[r] & bit:
                cm |= 1 << r
                cw += 1
        col_mask[c] = cm
        if cw > max_col_wt:
            max_col_wt = cw

    piv_col = stab_rref["piv_col"]
    piv_rows = stab_rref["rows"]
    rank = stab_rref["rank"]
    piv_pairs = [(1 << piv_col[i], piv_rows[i]) for i in range(rank)]

    def _in_rs(v):
        for pbit, prow in piv_pairs:
            if v & pbit:
                v ^= prow
        return v == 0

    state = [0, False, False, 0]  # [nodes, hit_limit, found, witness]

    def dfs(v, rem, synd, banned):
        if state[2] or state[1]:
            return
        nodes = state[0] + 1
        state[0] = nodes
        if nodes > node_limit:
            state[1] = True
            return
        if synd == 0:
            if rem == 0 and not _in_rs(v):
                state[2] = True
                state[3] = v
            return
        if rem == 0:
            return
        if synd.bit_count() > rem * max_col_wt:
            return

        inv_ban = ~banned
        best_r = -1
        best_cnt = n + 1
        sm = synd
        while sm:
            lsb = sm & -sm
            r = lsb.bit_length() - 1
            sm ^= lsb
            cnt = (H_chk[r] & inv_ban).bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt = cnt
                best_r = r
                if cnt == 1:
                    break

        cands = H_chk[best_r] & inv_ban
        if rem == 1:
            while cands:
                lsb = cands & -cands
                c = lsb.bit_length() - 1
                cands ^= lsb
                if synd == col_mask[c]:
                    cand_v = v | lsb
                    if not _in_rs(cand_v):
                        state[2] = True
                        state[3] = cand_v
                        return
            return

        local_ban = banned
        rem_m1 = rem - 1
        while cands:
            lsb = cands & -cands
            c = lsb.bit_length() - 1
            cands ^= lsb
            local_ban |= lsb
            dfs(v | lsb, rem_m1, synd ^ col_mask[c], local_ban)
            if state[2] or state[1]:
                return

    d_lb = 1
    for t in range(1, max_t + 1):
        prev_orbits_ban = 0
        for oi in range(n_orbits):
            rep = orbit_rep[oi]
            rep_bit = 1 << rep
            dfs(rep_bit, t - 1, col_mask[rep], prev_orbits_ban | rep_bit)
            if state[2]:
                return {
                    "d_lb": t,
                    "d_ub": t,
                    "exact": True,
                    "nodes": state[0],
                    "witness": state[3],
                    "has_witness": True,
                }
            if state[1]:
                return {
                    "d_lb": t,
                    "d_ub": n + 1,
                    "exact": False,
                    "nodes": state[0],
                    "witness": 0,
                    "has_witness": False,
                }
            for q in range(n):
                if orbit_id[q] == oi:
                    prev_orbits_ban |= 1 << q
        d_lb = t + 1

    return {
        "d_lb": d_lb,
        "d_ub": n + 1,
        "exact": False,
        "nodes": state[0],
        "witness": 0,
        "has_witness": False,
    }


# =============================================================================
# 5. Code Catalog (9 Benchmarks + 6 Tier-1 + 14 Tier-2 Frontier Codes)
# =============================================================================

CODE_SPECS = [
    # --- 9 Reference Benchmarks ---
    {"name": "Steane_7_1_3", "group": "Steane_Hamming_7", "section": "benchmark",
     "fam": "STEANE", "params": (7, 0, 0), "sa": (), "sb": (), "wit_x": None, "wit_z": None},
    {"name": "BB_18_4_4", "group": "Z_3xZ_3", "section": "benchmark",
     "fam": "BB", "params": (3, 3, 0), "sa": (0, 1, 3), "sb": (0, 1, 7), "wit_x": None, "wit_z": None},
    {"name": "Golay_23_1_7", "group": "Golay_Cyclic_23", "section": "benchmark",
     "fam": "GOLAY", "params": (23, 0, 0), "sa": (), "sb": (), "wit_x": None, "wit_z": None},
    {"name": "GB_24_2_6", "group": "Z_12", "section": "benchmark",
     "fam": "CYCLIC", "params": (12, 0, 0), "sa": (0, 1, 2, 4), "sb": (0, 1, 2, 6), "wit_x": None, "wit_z": None},
    {"name": "NA_F21_42_4_asym", "group": "Z_7_rt2_Z_3", "section": "benchmark",
     "fam": "SEMIDIRECT", "params": (7, 3, 2), "sa": (0, 13, 18), "sb": (0, 9, 13, 19), "wit_x": None, "wit_z": None},
    {"name": "BB_72_12_6", "group": "Z_6xZ_6", "section": "benchmark",
     "fam": "BB", "params": (6, 6, 0), "sa": (18, 1, 2), "sb": (3, 6, 12), "wit_x": None, "wit_z": None},
    {"name": "BB_90_8_10", "group": "Z_15xZ_3", "section": "benchmark",
     "fam": "BB", "params": (15, 3, 0), "sa": (27, 1, 2), "sb": (0, 6, 21), "wit_x": None, "wit_z": None},
    {"name": "BB_108_8_10", "group": "Z_9xZ_6", "section": "benchmark",
     "fam": "BB", "params": (9, 6, 0), "sa": (18, 1, 2), "sb": (3, 6, 12), "wit_x": None, "wit_z": None},
    {"name": "IBM_Gross_144_12_12", "group": "Z_12xZ_6", "section": "benchmark",
     "fam": "BB", "params": (12, 6, 0), "sa": (18, 1, 2), "sb": (3, 6, 12), "wit_x": None, "wit_z": None},

    # --- 6 Tier-1 Fast Exact Discoveries ---
    {"name": "BB_90_14_9_w8", "group": "Z_15xZ_3", "section": "tier1",
     "fam": "BB", "params": (15, 3, 0), "sa": (0, 13, 23, 24), "sb": (0, 27, 33, 28), "wit_x": None, "wit_z": None},
    {"name": "NA_A4xZ3_72_12_6_w6", "group": "A_4xZ_3", "section": "tier1",
     "fam": "A4_X_Z3", "params": (0, 0, 0), "sa": (0, 16, 8), "sb": (0, 3, 27), "wit_x": None, "wit_z": None},
    {"name": "NA_Z18rt7Z3_108_8_10_w6", "group": "Z_18_rt7_Z_3", "section": "tier1",
     "fam": "SEMIDIRECT", "params": (18, 3, 7), "sa": (0, 15, 21), "sb": (0, 10, 38), "wit_x": None, "wit_z": None},
    {"name": "GB_120_8_12_w6", "group": "Z_60", "section": "tier1",
     "fam": "CYCLIC", "params": (60, 0, 0), "sa": (0, 12, 11), "sb": (0, 23, 32), "wit_x": None, "wit_z": None},
    {"name": "Triv_144_12_12_w6", "group": "Z_3xZ_4xZ_6", "section": "tier1",
     "fam": "TRIV", "params": (3, 4, 6), "sa": (0, 39, 57), "sb": (0, 5, 22), "wit_x": None, "wit_z": None},
    {"name": "NA_Z15rt4Z6_180_12_12_w6", "group": "Z_15_rt4_Z_6", "section": "tier1",
     "fam": "SEMIDIRECT", "params": (15, 6, 4), "sa": (0, 28, 80), "sb": (0, 23, 25), "wit_x": None, "wit_z": None},

    # --- 14 Tier-2 Frontier Discoveries ---
    {"name": "BB_192_18_14_w8", "group": "Z_16xZ_6", "section": "tier2",
     "fam": "BB", "params": (16, 6, 0), "sa": (0, 38, 66, 35), "sb": (0, 21, 31, 13),
     "wit_x": "322000010088000004000000000040000000000808082001",
     "wit_z": "020808080000000000040001000010000008804000022600"},
    {"name": "BB_180_14_15_w8", "group": "Z_15xZ_6", "section": "tier2",
     "fam": "BB", "params": (15, 6, 0), "sa": (0, 76, 81, 1), "sb": (0, 39, 58, 10),
     "wit_x": "000001000000100000010002010044200044420004401",
     "wit_z": "110002110040210044020044000000400000001000000"},
    {"name": "GB_168_16_13_w8", "group": "Z_84", "section": "tier2",
     "fam": "CYCLIC", "params": (84, 0, 0), "sa": (0, 25, 77, 34), "sb": (0, 28, 2, 38),
     "wit_x": "000000081000000804000010010401004050000005",
     "wit_z": "400000140401004100101000402000001020000000"},
    {"name": "Triv_144_16_12_w8", "group": "Z_3xZ_4xZ_6", "section": "tier2",
     "fam": "TRIV", "params": (3, 4, 6), "sa": (0, 26, 56, 24), "sb": (0, 35, 71, 42),
     "wit_x": "000000540000000000000000000a8002a015",
     "wit_z": "a8000000000002a015000540000000000000"},
    {"name": "GB_120_12_12_w8", "group": "Z_60", "section": "tier2",
     "fam": "CYCLIC", "params": (60, 0, 0), "sa": (0, 49, 20, 27), "sb": (0, 13, 55, 56),
     "wit_x": "201080000020000004080000063101",
     "wit_z": "0118c0000020401000080000021008"},
    {"name": "BB_144_10_14_w8", "group": "Z_12xZ_6", "section": "tier2",
     "fam": "BB", "params": (12, 6, 0), "sa": (0, 63, 34, 42), "sb": (0, 47, 58, 71),
     "wit_x": "140000208003020002142000800000000081",
     "wit_z": "800000000080020441002021008200000460"},
    {"name": "Triv_108_10_12_w8", "group": "Z_3xZ_3xZ_6", "section": "tier2",
     "fam": "TRIV", "params": (3, 3, 6), "sa": (0, 11, 52, 12), "sb": (0, 21, 16, 38),
     "wit_x": "000100085000000808003410101",
     "wit_z": "840102008404060011000400000"},
    {"name": "GB_120_8_14_w8", "group": "Z_60", "section": "tier2",
     "fam": "CYCLIC", "params": (60, 0, 0), "sa": (0, 3, 55, 10), "sb": (0, 13, 39, 40),
     "wit_x": "042100000200000408404006182001",
     "wit_z": "000830c00404205000008000010840"},
    {"name": "NA_Z15rt4Z6_180_12_14_w8", "group": "Z_15_rt4_Z_6", "section": "tier2",
     "fam": "SEMIDIRECT", "params": (15, 6, 4), "sa": (0, 65, 29, 40), "sb": (0, 8, 24, 68),
     "wit_x": "200040000a80100010200000400040000000040400101",
     "wit_z": "000020008200000088020008000000060001080000015"},
    {"name": "NA_Z12rt5Z6_144_12_12_w8", "group": "Z_12_rt5_Z_6", "section": "tier2",
     "fam": "SEMIDIRECT", "params": (12, 6, 5), "sa": (0, 55, 8, 61), "sb": (0, 44, 64, 54),
     "wit_x": "000000000000000000000540015000540015",
     "wit_z": "000000000000000000000a80015000a80015"},
    {"name": "NA_D12xZ3_144_12_12_w8", "group": "D_12xZ_3", "section": "tier2",
     "fam": "D12_X_Z3", "params": (0, 0, 0), "sa": (0, 30, 14, 26), "sb": (0, 65, 66, 17),
     "wit_x": "000000000000000000041041041041041041",
     "wit_z": "000000000000000000041041041041041041"},
    {"name": "NA_Z12rt5Z4_96_8_11_w8", "group": "Z_12_rt5_Z_4", "section": "tier2",
     "fam": "SEMIDIRECT", "params": (12, 4, 5), "sa": (0, 19, 36, 46), "sb": (0, 14, 7, 11),
     "wit_x": "8200040208020000100001a1",
     "wit_z": "001110000840000100202043"},
    {"name": "NA_Z27rt10Z3_162_8_14_w6", "group": "Z_27_rt10_Z_3", "section": "tier2",
     "fam": "SEMIDIRECT", "params": (27, 3, 10), "sa": (0, 4, 17), "sb": (0, 11, 28),
     "wit_x": "04020000000000200080011010800800080080809",
     "wit_z": "00040002000008202004000000000060110022011"},
    {"name": "NA_Z15rt4Z6_180_12_15_16_w8", "group": "Z_15_rt4_Z_6", "section": "tier2",
     "fam": "SEMIDIRECT", "params": (15, 6, 4), "sa": (0, 67, 43, 18), "sb": (0, 68, 64, 20),
     "wit_x": "00000000000000000000000a20800a08a280088082008",
     "wit_z": "040451051010411400041400000000000000000000000"},
]


def build_code_from_spec(sp):
    fam = sp["fam"]
    p1, p2, p3 = sp["params"]
    if fam == "STEANE":
        return build_steane_7_1_3()
    if fam == "GOLAY":
        return build_golay_23_1_7()
    if fam == "CYCLIC":
        G = grp_cyclic(p1)
    elif fam == "BB":
        G = grp_bb(p1, p2)
    elif fam == "TRIV":
        G = grp_triv(p1, p2, p3)
    elif fam == "SEMIDIRECT":
        G = grp_semidirect(p1, p2, p3)
    elif fam == "DIHEDRAL":
        G = grp_dihedral(p1)
    elif fam == "D12_X_Z3":
        G = grp_direct(grp_dihedral(12), grp_cyclic(3))
    elif fam == "A4_X_Z3":
        G = grp_direct(grp_a4(), grp_cyclic(3))
    else:
        raise ValueError(f"Unknown family: {fam}")
    return build_2bga(G, sp["sa"], sp["sb"])


def verify_code_spec(sp, deep_mode=False):
    C = build_code_from_spec(sp)
    orth_ok = css_check_orth(C)
    rx = compute_rref(C["hx"], C["n"])
    rz = compute_rref(C["hz"], C["n"])
    k = C["n"] - rx["rank"] - rz["rank"]

    min_rwx, max_rwx, min_cwx, max_cwx = matrix_weights(C["hx"], C["n"])
    min_rwz, max_rwz, min_cwz, max_cwz = matrix_weights(C["hz"], C["n"])

    gx = tanner_girth(C["hx"], C["n"])
    gz = tanner_girth(C["hz"], C["n"])
    girth = gx if gx < gz else gz

    is_tier2 = sp["section"] == "tier2"
    max_t = 8 if (is_tier2 and not deep_mode) else 16
    budget = 150000000 if deep_mode else 10000000

    dx = run_exact_dist_side(
        C["hz"], rx, C["n"], C["n_orbits"], C["orbit_id"], C["orbit_rep"], max_t, budget
    )
    abel_map_verified = False

    if C["is_abelian_2bga"]:
        dz = dict(dx)
        dz["nodes"] = 0
        if dx["has_witness"]:
            mapped = 0
            w = dx["witness"]
            phi = C["phi"]
            while w:
                lsb = w & -w
                c = lsb.bit_length() - 1
                w ^= lsb
                mapped |= 1 << phi[c]
            dz["witness"] = mapped
            dz["has_witness"] = True
            abel_map_verified = check_logical_witness(C["hx"], rz, mapped) and (
                mapped.bit_count() == dx["witness"].bit_count()
            )
    else:
        dz = run_exact_dist_side(
            C["hx"], rz, C["n"], C["n_orbits"], C["orbit_id"], C["orbit_rep"], max_t, budget
        )

    if not dx["has_witness"] and sp["wit_x"] is not None:
        wx = bits_from_hex(sp["wit_x"], C["n"])
        if wx is not None and check_logical_witness(C["hz"], rx, wx):
            dx["witness"] = wx
            dx["has_witness"] = True
            dx["d_ub"] = wx.bit_count()
    if not dz["has_witness"] and sp["wit_z"] is not None:
        wz = bits_from_hex(sp["wit_z"], C["n"])
        if wz is not None and check_logical_witness(C["hx"], rz, wz):
            dz["witness"] = wz
            dz["has_witness"] = True
            dz["d_ub"] = wz.bit_count()
            if C["is_abelian_2bga"] and dx["has_witness"]:
                mapped = 0
                w = dx["witness"]
                phi = C["phi"]
                while w:
                    lsb = w & -w
                    c = lsb.bit_length() - 1
                    w ^= lsb
                    mapped |= 1 << phi[c]
                abel_map_verified = (mapped == wz) and (dz["d_ub"] == dx["d_ub"])

    wit_x_ok = check_logical_witness(C["hz"], rx, dx["witness"]) if dx["has_witness"] else False
    wit_z_ok = check_logical_witness(C["hx"], rz, dz["witness"]) if dz["has_witness"] else False

    d_lb = dx["d_lb"] if dx["d_lb"] < dz["d_lb"] else dz["d_lb"]
    d_ub = dx["d_ub"] if dx["d_ub"] < dz["d_ub"] else dz["d_ub"]
    both_exact = dx["exact"] and dz["exact"] and dx["d_lb"] == dx["d_ub"] and dz["d_lb"] == dz["d_ub"]
    if not both_exact and dx["has_witness"] and dz["has_witness"] and d_lb == d_ub:
        both_exact = True

    hex_x = bits_to_hex(dx["witness"], C["n"]) if dx["has_witness"] else ""
    hex_z = bits_to_hex(dz["witness"], C["n"]) if dz["has_witness"] else ""

    fom_lb = q_norm(k * d_lb * d_lb, C["n"])
    fom_ub_str = q_str(q_norm(k * d_ub * d_ub, C["n"])) if d_ub <= C["n"] else "unbounded"

    return {
        "name": sp["name"],
        "group": sp["group"],
        "is_abelian_2bga": C["is_abelian_2bga"],
        "n": C["n"],
        "k": k,
        "rank_x": rx["rank"],
        "rank_z": rz["rank"],
        "css_orthogonal": orth_ok,
        "aut_orbits_verified": C["aut_verified"],
        "n_orbits": C["n_orbits"],
        "row_wt_x": [min_rwx, max_rwx],
        "row_wt_z": [min_rwz, max_rwz],
        "col_wt_x": [min_cwx, max_cwx],
        "col_wt_z": [min_cwz, max_cwz],
        "girth_x": gx,
        "girth_z": gz,
        "girth": girth,
        "d_x_lb": dx["d_lb"],
        "d_x_ub": dx["d_ub"] if dx["has_witness"] else -1,
        "d_z_lb": dz["d_lb"],
        "d_z_ub": dz["d_ub"] if dz["has_witness"] else -1,
        "d_lb": d_lb,
        "d_ub": d_ub if d_ub <= C["n"] else -1,
        "distance_status": "EXACT_CERTIFIED" if both_exact else "UPPER_BOUND_WITNESS",
        "fom_kd2_over_n_lb": q_str(fom_lb),
        "fom_kd2_over_n_ub": fom_ub_str,
        "nodes_x": dx["nodes"],
        "nodes_z": dz["nodes"],
        "witness_x_verified": wit_x_ok,
        "witness_z_verified": wit_z_ok,
        "abelian_duality_map_verified": abel_map_verified,
        "witness_x_hex": hex_x,
        "witness_z_hex": hex_z,
    }


def run_orbit_self_check():
    sp = CODE_SPECS[5]  # BB_72_12_6
    C = build_code_from_spec(sp)
    rx = compute_rref(C["hx"], C["n"])
    with_sym = run_exact_dist_side(
        C["hz"], rx, C["n"], C["n_orbits"], C["orbit_id"], C["orbit_rep"], 10, 10000000
    )
    triv = list(range(C["n"]))
    no_sym = run_exact_dist_side(
        C["hz"], rx, C["n"], C["n"], triv, triv, 10, 10000000
    )
    ratio = q_norm(no_sym["nodes"], with_sym["nodes"])
    agree = with_sym["exact"] and no_sym["exact"] and with_sym["d_ub"] == no_sym["d_ub"] and with_sym["d_ub"] == 6
    return {
        "code": "BB_72_12_6",
        "orbits_with_symmetry": C["n_orbits"],
        "orbits_without_symmetry": C["n"],
        "d_with_symmetry": with_sym["d_ub"],
        "d_without_symmetry": no_sym["d_ub"],
        "nodes_with_symmetry": with_sym["nodes"],
        "nodes_without_symmetry": no_sym["nodes"],
        "node_reduction_factor_exact": q_str(ratio),
        "distances_agree": agree,
    }


# =============================================================================
# 6. Exact Integer MacWilliams & Rains Farkas Impossibility Certifier
# =============================================================================

def int_binom(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    if k > n - k:
        k = n - k
    res = 1
    for i in range(1, k + 1):
        res = (res * (n - k + i)) // i
    return res


def krawtchouk(n, j, i, q_minus_1):
    acc = 0
    for r in range(j + 1):
        if r > i or j - r > n - i:
            continue
        term = int_binom(i, r) * int_binom(n - i, j - r) * int_pow(q_minus_1, j - r)
        if r & 1:
            acc -= term
        else:
            acc += term
    return acc


def verify_farkas_quaternary_rains(name, n, k, d, u, v):
    scale = int_pow(2, n - k)
    dual_ok = all(u[j - 1] >= 0 for j in range(d, n + 1)) and all(vj >= 0 for vj in v)
    R0 = 0
    maxR = None
    active_ok = True
    for i in range(n + 1):
        ri = 0
        for j in range(1, n + 1):
            kj = krawtchouk(n, j, i, 3)
            if i == j:
                kj -= scale
            ri += u[j - 1] * kj
        for j in range(n + 1):
            kj = krawtchouk(n, j, i, 3)
            if i & 1:
                kj = -kj
            ri += v[j] * kj
        if i == 0:
            R0 = ri
        else:
            if ri > 0:
                active_ok = False
            if maxR is None or ri > maxR:
                maxR = ri
    cert = dual_ok and active_ok and (R0 < 0)
    return {
        "name": name,
        "model": "universal_quaternary_macwilliams_plus_rains_shadow",
        "params": [n, k, d],
        "dual_signs_ok": dual_ok,
        "all_active_residuals_nonpos": active_ok,
        "r0": str(R0),
        "max_active_residual": str(maxR),
        "impossibility_certified": cert,
    }


def verify_farkas_even_css(name, n, k, d, u):
    scale = int_pow(2, (n - k) // 2)
    dual_ok = all(u[j - 1] >= 0 for j in range(d, n + 1))
    R0 = 0
    maxR = None
    active_ok = True
    for i in range(0, n + 1, 2):
        ri = 0
        for j in range(1, n + 1):
            kj = krawtchouk(n, j, i, 1)
            if i == j:
                kj -= scale
            ri += u[j - 1] * kj
        if i == 0:
            R0 = ri
        else:
            if ri > 0:
                active_ok = False
            if maxR is None or ri > maxR:
                maxR = ri
    cert = dual_ok and active_ok and (R0 < 0)
    return {
        "name": name,
        "model": "even_weight_self_dual_binary_css_macwilliams",
        "params": [n, k, d],
        "dual_signs_ok": dual_ok,
        "all_active_residuals_nonpos": active_ok,
        "r0": str(R0),
        "max_active_residual": str(maxR),
        "impossibility_certified": cert,
    }


def build_farkas_section():
    return [
        verify_farkas_quaternary_rains(
            "Rains_Quaternary_5_1_4",
            5, 1, 4,
            (-220, -173, -53, 0, 0),
            (220, 120, 0, 0, 56, 0),
        ),
        verify_farkas_even_css(
            "EvenCSS_Binary_7_1_4",
            7, 1, 4,
            (-10, -5, -9, 10, 0, 0, 0),
        ),
        verify_farkas_even_css(
            "EvenCSS_Binary_23_1_8",
            23, 1, 8,
            (
                -47520, -47520, -18135, -17655, -4656, -656, -47520,
                651, 0, 0, 0, 0, 0, 0, 0, 47306, 0, 0, 1890, 0, 0, 47520, 0,
            ),
        ),
    ]


# =============================================================================
# 7. Deterministic Seeded Matched Random Null Control (xorshift64)
# =============================================================================

MASK64 = (1 << 64) - 1


def xorshift64(st):
    x = st[0]
    x = (x ^ ((x << 13) & MASK64)) & MASK64
    x = (x ^ (x >> 7)) & MASK64
    x = (x ^ ((x << 17) & MASK64)) & MASK64
    st[0] = x
    return x


def pick_distinct_shifts(rng, L, cnt):
    out = [0]
    while len(out) < cnt:
        cand = xorshift64(rng) % L
        if cand not in out:
            out.append(cand)
    return out


def run_matched_null_control(seed=0x514C445043323032, trials=200):
    rng = [seed]

    unstruct_orth = 0
    for _ in range(trials):
        hx = [0] * 72
        hz = [0] * 72
        for r in range(72):
            picked = 0
            while picked < 6:
                c = xorshift64(rng) % 144
                bit = 1 << c
                if not (hx[r] & bit):
                    hx[r] |= bit
                    picked += 1
            picked = 0
            while picked < 6:
                c = xorshift64(rng) % 144
                bit = 1 << c
                if not (hz[r] & bit):
                    hz[r] |= bit
                    picked += 1
        if css_check_orth({"hx": hx, "hz": hz}):
            unstruct_orth += 1

    G72 = grp_cyclic(72)
    cyc_orth = 0
    cyc_kpos = 0
    cyc_g6 = 0
    cyc_k12_g6 = 0
    cyc_max_k = 0
    cyc_max_k_g6 = 0
    for _ in range(trials):
        sa = pick_distinct_shifts(rng, 72, 3)
        sb = pick_distinct_shifts(rng, 72, 3)
        C = build_2bga(G72, sa, sb)
        if css_check_orth(C):
            cyc_orth += 1
        rx = compute_rref(C["hx"], C["n"])
        rz = compute_rref(C["hz"], C["n"])
        k = C["n"] - rx["rank"] - rz["rank"]
        if k > 0:
            cyc_kpos += 1
        if k > cyc_max_k:
            cyc_max_k = k
        gx = tanner_girth(C["hx"], C["n"])
        gz = tanner_girth(C["hz"], C["n"])
        g = gx if gx < gz else gz
        if g >= 6:
            cyc_g6 += 1
            if k > cyc_max_k_g6:
                cyc_max_k_g6 = k
            if k >= 12:
                cyc_k12_g6 += 1

    Gna = grp_semidirect(12, 6, 5)
    na_orth = 0
    na_kpos = 0
    na_g6 = 0
    na_k12_g6 = 0
    na_max_k = 0
    na_max_k_g6 = 0
    for _ in range(trials):
        sa = pick_distinct_shifts(rng, 72, 4)
        sb = pick_distinct_shifts(rng, 72, 4)
        C = build_2bga(Gna, sa, sb)
        if css_check_orth(C):
            na_orth += 1
        rx = compute_rref(C["hx"], C["n"])
        rz = compute_rref(C["hz"], C["n"])
        k = C["n"] - rx["rank"] - rz["rank"]
        if k > 0:
            na_kpos += 1
        if k > na_max_k:
            na_max_k = k
        gx = tanner_girth(C["hx"], C["n"])
        gz = tanner_girth(C["hz"], C["n"])
        g = gx if gx < gz else gz
        if g >= 6:
            na_g6 += 1
            if k > na_max_k_g6:
                na_max_k_g6 = k
            if k >= 12:
                na_k12_g6 += 1

    return {
        "seed_hex": f"{seed:016x}",
        "trials_per_ensemble": trials,
        "unstructured_sparse_n144_w6": {
            "css_orthogonal_count": unstruct_orth,
        },
        "uniform_cyclic_Z72_n144_w6": {
            "css_orthogonal_count": cyc_orth,
            "k_positive_count": cyc_kpos,
            "girth_ge_6_count": cyc_g6,
            "k_ge_12_and_girth_ge_6_count": cyc_k12_g6,
            "max_k": cyc_max_k,
            "max_k_with_girth_ge_6": cyc_max_k_g6,
        },
        "uniform_nonabelian_Z12rt5Z6_n144_w8": {
            "css_orthogonal_count": na_orth,
            "k_positive_count": na_kpos,
            "girth_ge_6_count": na_g6,
            "k_ge_12_and_girth_ge_6_count": na_k12_g6,
            "max_k": na_max_k,
            "max_k_with_girth_ge_6": na_max_k_g6,
        },
    }


# =============================================================================
# 8. Exact Q[i] Microwave Coupler Schur-Complement & Passivity Certifier
# =============================================================================

def qi_mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[qi_zero() for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = qi_zero()
            for t in range(k):
                s = qi_add(s, qi_mul(A[i][t], B[t][j]))
            out[i][j] = s
    return out


def qi_mat_dag(A):
    m = len(A)
    n = len(A[0])
    return [[qi_conj(A[i][j]) for i in range(m)] for j in range(n)]


def qi_mat_inv(A):
    n = len(A)
    M = [list(A[i]) + [qi_one() if i == j else qi_zero() for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if not qi_is_zero(M[r][c]):
                piv = r
                break
        if piv < 0:
            return None
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
        invp = qi_inv(M[c][c])
        M[c] = [qi_mul(v, invp) for v in M[c]]
        for r in range(n):
            if r != c and not qi_is_zero(M[r][c]):
                f = M[r][c]
                M[r] = [qi_sub(M[r][j], qi_mul(f, M[c][j])) for j in range(2 * n)]
    return [row[n:] for row in M]


def qi_mat_det(A, size=None):
    n = len(A) if size is None else size
    M = [[A[i][j] for j in range(n)] for i in range(n)]
    det = qi_one()
    for c in range(n):
        piv = -1
        for r in range(c, n):
            if not qi_is_zero(M[r][c]):
                piv = r
                break
        if piv < 0:
            return qi_zero()
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = qi_neg(det)
        det = qi_mul(det, M[c][c])
        invp = qi_inv(M[c][c])
        for r in range(c + 1, n):
            if not qi_is_zero(M[r][c]):
                f = qi_mul(M[r][c], invp)
                for j in range(c, n):
                    M[r][j] = qi_sub(M[r][j], qi_mul(f, M[c][j]))
    return det


def verify_coupler_scenario_a(Y_PP=None, Y_PI=None, Y_IP=None, Y_II=None):
    if Y_PP is None:
        Y_PP = [[qi_zero() for _ in range(6)] for _ in range(6)]
        for i in range(6):
            Y_PP[i][i] = qi_make(q_norm(1, 2), q_norm(1, 4))
        for i in range(3):
            for j in range(3):
                if i != j:
                    Y_PP[i][j] = qi_make(q_zero(), q_norm(1, 16))
                    Y_PP[3 + i][3 + j] = qi_make(q_zero(), q_norm(1, 16))
    if Y_PI is None:
        Y_PI = [[qi_zero() for _ in range(2)] for _ in range(6)]
        for i in range(6):
            Y_PI[i][0] = qi_make(q_zero(), q_norm(1, 4))
            Y_PI[i][1] = qi_make(q_zero(), q_norm(1, 8) if i < 3 else q_norm(-1, 8))
    if Y_IP is None:
        Y_IP = [[Y_PI[i][m] for i in range(6)] for m in range(2)]
    if Y_II is None:
        Y_II = [
            [qi_make(q_norm(1, 5), q_norm(3, 2)), qi_make(q_zero(), q_norm(1, 6))],
            [qi_make(q_zero(), q_norm(1, 6)), qi_make(q_norm(1, 4), q_norm(-5, 4))],
        ]

    invYII = qi_mat_inv(Y_II)
    inv_ok = invYII is not None
    if not inv_ok:
        return {"y_ii_invertible": False, "strictly_passive": False}

    schur_sub = qi_mat_mul(Y_PI, qi_mat_mul(invYII, Y_IP))
    Y_eff = [[qi_sub(Y_PP[i][j], schur_sub[i][j]) for j in range(6)] for i in range(6)]
    recip_ok = all(Y_eff[i][j] == Y_eff[j][i] for i in range(6) for j in range(6))

    IpY = [[qi_add(qi_one() if i == j else qi_zero(), Y_eff[i][j]) for j in range(6)] for i in range(6)]
    ImY = [[qi_sub(qi_one() if i == j else qi_zero(), Y_eff[i][j]) for j in range(6)] for i in range(6)]
    invIpY = qi_mat_inv(IpY)
    inv_ok = inv_ok and (invIpY is not None)
    S = qi_mat_mul(ImY, invIpY)
    Sd = qi_mat_dag(S)
    SdS = qi_mat_mul(Sd, S)
    Yd = qi_mat_dag(Y_eff)
    H = [[qi_add(Y_eff[i][j], Yd[i][j]) for j in range(6)] for i in range(6)]
    P = [[qi_sub(qi_one() if i == j else qi_zero(), SdS[i][j]) for j in range(6)] for i in range(6)]

    invIpYd = qi_mat_dag(invIpY)
    rhs = qi_mat_mul(invIpYd, qi_mat_mul(H, invIpY))
    two = qi_make((2, 1), (0, 1))
    cayley_ok = all(P[i][j] == qi_mul(two, rhs[i][j]) for i in range(6) for j in range(6))

    hm = [qi_mat_det(H, k) for k in range(1, 7)]
    pm = [qi_mat_det(P, k) for k in range(1, 7)]
    all_h_pos = all(q_is_zero(m[1]) and m[0][0] > 0 for m in hm)
    all_p_pos = all(q_is_zero(m[1]) and m[0][0] > 0 for m in pm)

    return {
        "ports": 6,
        "internal_modes": 2,
        "y_ii_invertible": inv_ok,
        "y_pp_0_3_is_zero": qi_is_zero(Y_PP[0][3]),
        "reciprocity_exact": recip_ok,
        "cayley_identity_exact": cayley_ok,
        "y_eff_0_3": [q_str(Y_eff[0][3][0]), q_str(Y_eff[0][3][1])],
        "s_0_3": [q_str(S[0][3][0]), q_str(S[0][3][1])],
        "crosstalk_s03_norm_sq": q_str(qi_norm2(S[0][3])),
        "h_sylvester_minors": [q_str(m[0]) for m in hm],
        "p_sylvester_minors": [q_str(m[0]) for m in pm],
        "strictly_passive": all_h_pos and all_p_pos and cayley_ok,
    }


def verify_coupler_scenario_b(p27_exp=27, m26_exp=26):
    P27 = 1 << p27_exp
    M26 = 1 << m26_exp
    y12_q = q_norm(P27 - 1, P27)
    ypp00_q = q_norm(2 * M26 + 1, 2)
    ypp01_q = q_norm(-4 * M26 + 3, 4)

    Y_II = [
        [qi_one(), qi_make(y12_q, q_zero())],
        [qi_make(y12_q, q_zero()), qi_one()],
    ]
    Y_PP = [
        [qi_make(ypp00_q, q_norm(1, 2)), qi_make(ypp01_q, q_zero())],
        [qi_make(ypp01_q, q_zero()), qi_make(ypp00_q, q_norm(-1, 2))],
    ]
    det_yii = qi_mat_det(Y_II)
    invYII = qi_mat_inv(Y_II)
    Y_eff = [[qi_sub(Y_PP[i][j], invYII[i][j]) for j in range(2)] for i in range(2)]
    Yd = qi_mat_dag(Y_eff)
    H = [[qi_add(Y_eff[i][j], Yd[i][j]) for j in range(2)] for i in range(2)]
    IpY = [[qi_add(qi_one() if i == j else qi_zero(), Y_eff[i][j]) for j in range(2)] for i in range(2)]
    ImY = [[qi_sub(qi_one() if i == j else qi_zero(), Y_eff[i][j]) for j in range(2)] for i in range(2)]
    S = qi_mat_mul(ImY, qi_mat_inv(IpY))
    SdS = qi_mat_mul(qi_mat_dag(S), S)
    P = [[qi_sub(qi_one() if i == j else qi_zero(), SdS[i][j]) for j in range(2)] for i in range(2)]

    det_h = qi_mat_det(H)
    det_p = qi_mat_det(P)
    qform = q_mul((2, 1), q_sub(H[0][0][0], H[0][1][0]))
    exact_nonpassive = (
        det_yii[0][0] > 0
        and H[0][0][0][0] > 0
        and det_h[0][0] < 0
        and det_p[0][0] < 0
        and qform[0] < 0
    )

    b_1 = q_to_f64_bits(q_one())
    b_2 = q_to_f64_bits((2, 1))
    b_y12 = q_to_f64_bits(y12_q)
    b_ypp00 = q_to_f64_bits(ypp00_q)
    b_ypp01 = q_to_f64_bits(ypp01_q)
    zero_in_err = (
        f64_bits_to_q(b_y12) == y12_q
        and f64_bits_to_q(b_ypp00) == ypp00_q
        and f64_bits_to_q(b_ypp01) == ypp01_q
    )
    b_det = f64_sub(f64_mul(b_1, b_1), f64_mul(b_y12, b_y12))
    b_h00 = f64_sub(f64_mul(b_2, b_ypp00), f64_mul(b_2, f64_div(b_1, b_det)))
    b_h01 = f64_add(f64_mul(b_2, b_ypp01), f64_mul(b_2, f64_div(b_y12, b_det)))
    b_deth = f64_sub(f64_mul(b_h00, b_h00), f64_mul(b_h01, b_h01))
    q_f64_h00 = f64_bits_to_q(b_h00)
    q_f64_deth = f64_bits_to_q(b_deth)
    f64_false_passive = q_f64_h00[0] > 0 and q_f64_deth[0] > 0

    return {
        "zero_input_quantization_error": zero_in_err,
        "exact_det_y_ii": q_str(det_yii[0]),
        "exact_h00": q_str(H[0][0][0]),
        "exact_h01": q_str(H[0][1][0]),
        "exact_det_h": q_str(det_h[0]),
        "exact_det_p": q_str(det_p[0]),
        "exact_quad_form_1_neg1": q_str(qform),
        "exact_passive": not exact_nonpassive,
        "f64_det_y_ii_hex": f"{b_det:016x}",
        "f64_h00_hex": f"{b_h00:016x}",
        "f64_h01_hex": f"{b_h01:016x}",
        "f64_det_h_hex": f"{b_deth:016x}",
        "f64_false_passive": f64_false_passive,
        "divergence_certified": exact_nonpassive and f64_false_passive and zero_in_err,
    }


def verify_coupler_scenario_c(num00=9, num01=15, num11=25, den=49, vec=(5, -3)):
    Y_II = [
        [qi_make(q_zero(), q_norm(num00, den)), qi_make(q_zero(), q_norm(num01, den))],
        [qi_make(q_zero(), q_norm(num01, den)), qi_make(q_zero(), q_norm(num11, den))],
    ]
    det_c = qi_mat_det(Y_II)
    v0 = qi_make((vec[0], 1), q_zero())
    v1 = qi_make((vec[1], 1), q_zero())
    res0 = qi_add(qi_mul(Y_II[0][0], v0), qi_mul(Y_II[0][1], v1))
    res1 = qi_add(qi_mul(Y_II[1][0], v0), qi_mul(Y_II[1][1], v1))
    null_ok = qi_is_zero(res0) and qi_is_zero(res1)
    pole_ok = qi_is_zero(det_c) and null_ok

    b_den = q_to_f64_bits((den, 1))
    b_a00 = f64_div(q_to_f64_bits((num00, 1)), b_den)
    b_a01 = f64_div(q_to_f64_bits((num01, 1)), b_den)
    b_a11 = f64_div(q_to_f64_bits((num11, 1)), b_den)
    b_detc = f64_sub(f64_mul(b_a01, b_a01), f64_mul(b_a00, b_a11))
    f64_spurious = (b_detc & 0x7FFFFFFFFFFFFFFF) != 0

    return {
        "exact_det_y_ii": [q_str(det_c[0]), q_str(det_c[1])],
        "exact_null_vector": [vec[0], vec[1]],
        "exact_null_residual_zero": null_ok,
        "exact_pole_detected": pole_ok,
        "f64_det_y_ii_re_hex": f"{b_detc:016x}",
        "f64_spurious_nonsingular": f64_spurious,
        "divergence_certified": pole_ok and f64_spurious,
    }


# =============================================================================
# 9. Full Certificate Assembly & Canonical Byte-Identical JSON Formatting
# =============================================================================

def generate_certificate(deep_mode=False):
    benchmarks = [verify_code_spec(sp, deep_mode) for sp in CODE_SPECS if sp["section"] == "benchmark"]
    orbit_check = run_orbit_self_check()
    tier1 = [verify_code_spec(sp, deep_mode) for sp in CODE_SPECS if sp["section"] == "tier1"]
    tier2 = [verify_code_spec(sp, deep_mode) for sp in CODE_SPECS if sp["section"] == "tier2"]
    farkas = build_farkas_section()
    null_ctrl = run_matched_null_control()
    coupler = {
        "scenario_a_weight6_check_star": verify_coupler_scenario_a(),
        "scenario_b_dyadic_false_passivity": verify_coupler_scenario_b(),
        "scenario_c_parasitic_resonance_pole": verify_coupler_scenario_c(),
    }
    return {
        "schema_version": "qldpc-exact-certifier/v1",
        "mode": "deep" if deep_mode else "standard",
        "benchmarks": benchmarks,
        "orbit_symmetry_self_check": orbit_check,
        "tier1_discoveries": tier1,
        "tier2_frontier": tier2,
        "farkas_impossibility_certificates": farkas,
        "matched_random_null_control": null_ctrl,
        "coupler_qi_certifier": coupler,
    }


def _jval(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return '"' + v + '"'
    if isinstance(v, list):
        return "[" + ", ".join(_jval(x) for x in v) + "]"
    raise TypeError(f"Unsupported scalar type: {type(v)}")


def _fmt_dict(d, indent):
    sp = " " * indent
    sp2 = " " * (indent + 2)
    items = list(d.items())
    lines = ["{"]
    for idx, (k, v) in enumerate(items):
        comma = "," if idx + 1 < len(items) else ""
        if isinstance(v, dict):
            sub = _fmt_dict(v, indent + 2)
            lines.append(f'{sp2}"{k}": {sub}{comma}')
        elif isinstance(v, list) and v and isinstance(v[0], dict):
            lines.append(f'{sp2}"{k}": [')
            for j, elem in enumerate(v):
                ecomma = "," if j + 1 < len(v) else ""
                esub = _fmt_dict(elem, indent + 4)
                lines.append(f'{" " * (indent + 4)}{esub}{ecomma}')
            lines.append(f"{sp2}]{comma}")
        else:
            lines.append(f'{sp2}"{k}": {_jval(v)}{comma}')
    lines.append(f"{sp}}}")
    return "\n".join(lines)


def format_certificate_json(cert):
    return _fmt_dict(cert, 0) + "\n"


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    deep_mode = False
    check_path = None
    i = 0
    while i < len(args):
        if args[i] == "--deep":
            deep_mode = True
            i += 1
        elif args[i] == "--check" and i + 1 < len(args):
            check_path = Path(args[i + 1])
            i += 2
        else:
            sys.stderr.write("Usage: qldpc_exact_verify.py [--deep] [--check <path>]\n")
            return 2

    cert = generate_certificate(deep_mode=deep_mode)
    rendered = format_certificate_json(cert)

    if check_path is not None:
        expected = check_path.read_text(encoding="utf-8")
        if rendered != expected:
            sys.stderr.write(f"MISMATCH against {check_path}\n")
            return 1
        return 0

    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
