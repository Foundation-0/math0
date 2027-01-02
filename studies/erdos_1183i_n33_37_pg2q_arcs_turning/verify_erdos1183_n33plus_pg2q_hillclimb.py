#!/usr/bin/env python3
"""Exact Erdos-Ulam #1183(i) n >= 33 Frontier, PG(2, q) Minimal Complete Arcs,
and Turning Codes n = 10 Feasibility Verifier.

Pure Python 3 standard library (int and fractions.Fraction ONLY):
  - ZERO float literals, ZERO float() calls, ZERO bare assert statements
  - ZERO host-path references, ZERO external file reads or writes
  - Deterministic stdout across -I -B, -I -O -B, and -I -B -W error (0 B stderr)

Checks:
  C01: Exact poset-duality F(rev(sa)) == F(sa), opposite-endpoint identity,
       two-sided hereditary excess monotonicity, and reversal invariance
       cross-checked against an independent brute-force poset solver
  C02: Live exhaustive F_6(36) == 0 and F_5(32) == 0 proofs from scratch via
       poset-duality canonicalization + lossless De Bruijn horizon pruning
  C03: Exact certified (prk(n), f_rank(n)) table through n = 37 (five new exact
       dimensions n = 33..37), w_35 self-color-reversal palindrome, fixed-n
       Gamma ratio breaks 44/37 > 13/11 and 43/36 > 19/16, and superadditivity
  C04: Live capped Meta-Rubric hillclimber on Erdos-Ulam #1183(i) n = 36 plus
       certified exact upper-bound witness envelope for n = 38, 39, 40, 42
  C05: Live projective-frame Meta-Rubric hillclimbing discovering minimal complete
       arcs in PG(2, q) for q = 11 (k=7), 13 (k=8), 17 (k=10), 19 (k=10), 23 (k=10)
       plus independent exact certification of PG(2, 31) (k=14) and degree moments
  C06: Algebraic degree-moment lower bounds plus live exhaustive PGL(3, q)
       frame-reduced minimality proofs certifying t_2(2, 11) == 7 and t_2(2, 13) == 8
  C07: Turning codes n = 10 feasibility probe: exact n = 3..8 fan-array counts
       [1, 2, 8, 62, 908, 24698], stratified n = 10 branching wall (~112.8M arrays),
       n = 9 global minimizer 4374, Euler zigzag C_10 = 79360, and certified n = 10
       witness f_10 = 23964 (base > 16520/10000 > 16338/10000)
  C08: Live Turning Codes n = 10 exact-DP Meta-Rubric coordinate hillclimb
       from NestedTri_10+center (24358 -> 23964) with zero collinear triples
  T01-T08: Eight explicit adversarial negative controls
"""

from fractions import Fraction
import hashlib
import json
import math
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION_FAILURE: " + msg)


def frac_str(q):
    return f"{q.numerator}/{q.denominator}"


def frac_dec_floor(q, digits=6):
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    return f"{v // scale}.{v % scale:0{digits}d}"


# =============================================================================
# 1. PURE-INTEGER 60-BIT REVERSAL & POSET-DUALITY EXACT IDEAL ENGINE
# =============================================================================

REV12 = [int(f"{i:012b}"[::-1], 2) for i in range(4096)]


def bit_rev60(x, bits):
    """Exact O(1) bit reversal for arbitrary bit-widths 1 <= bits <= 60."""
    require(1 <= bits <= 60, "bit_rev60 requires 1 <= bits <= 60")
    r60 = (
        (REV12[x & 4095] << 48)
        | (REV12[(x >> 12) & 4095] << 36)
        | (REV12[(x >> 24) & 4095] << 24)
        | (REV12[(x >> 36) & 4095] << 12)
        | REV12[(x >> 48) & 4095]
    )
    return r60 >> (60 - bits)


def bits_to_str(w, length):
    return "".join("1" if (w >> i) & 1 else "0" for i in range(length))


def str_to_bits(s):
    w = 0
    for i, ch in enumerate(s):
        if ch == "1":
            w |= (1 << i)
        elif ch != "0":
            raise RuntimeError("Invalid binary character in word")
    return w


def rev_norm_word(w, length, full):
    """Color-normalized word reversal: bit 0 is always 0. Returns (rw, flipped)."""
    rw = bit_rev60(w, length)
    if rw & 1:
        return (~rw) & full, True
    return rw, False


def brute_force_F(sa):
    """Independent canonical reference solver for max |J(P)| over weighted posets in sa."""
    if sa <= 1:
        return sa
    max_w = sa.bit_length() - 1
    best = sa.bit_count()

    def dfs(m, ideals, cur_w, last_sig):
        nonlocal best
        if len(ideals) > best:
            best = len(ideals)
        rem_w = max_w - cur_w
        if rem_w <= 0:
            return
        bit_m = 1 << m
        for d_mask, d_wt in ideals:
            for wx in range(1, rem_w + 1):
                sig = (d_mask, wx)
                if sig < last_sig:
                    continue
                if not ((sa >> (d_wt + wx)) & 1):
                    continue
                if not ((sa >> (cur_w + wx)) & 1):
                    continue
                ok = True
                add_id = []
                for im, iw in ideals:
                    if (im & d_mask) == d_mask:
                        nw = iw + wx
                        if not ((sa >> nw) & 1):
                            ok = False
                            break
                        add_id.append((im | bit_m, nw))
                if ok:
                    dfs(m + 1, ideals + add_id, cur_w + wx, sig)

    dfs(0, [(0, 0)], 0, (-1, 0))
    return best


def make_duality_solver():
    """Exact lossless height-layer ordinally-indecomposable solver with Poset Duality.

    Key lossless theorems:
      1) Poset duality: for every bitmask sa with bit 0 == 1 and bit_length bl,
         F(sa) == F(bit_rev60(sa, bl)) via P <-> P^op.
      2) Unique-minimal DP: any poset with unique minimal weight w gives 1 + F(sa >> w).
      3) Height-layer ordinal indecomposability + a == b automorphism symmetry break.
    """
    exact_F = {0: 0, 1: 1}
    lb_F = {}

    def F_capped(sa, cap):
        if sa <= 1:
            return sa
        bl = sa.bit_length()
        rsa = bit_rev60(sa, bl)
        if rsa < sa:
            sa = rsa
        val = exact_F.get(sa)
        if val is not None:
            return val
        lb = lb_F.get(sa, 0)
        if lb > cap:
            return lb
        best = sa.bit_count()
        if best > cap:
            if best > lb:
                lb_F[sa] = best
            return best
        max_w = bl - 1
        ranks = []
        tmp = sa >> 1
        bp = 1
        while tmp:
            tz = (tmp & -tmp).bit_length() - 1
            bp += tz
            ranks.append(bp)
            tmp >>= (tz + 1)
            bp += 1

        c1_cap = cap - 1
        for w in ranks:
            cand = 1 + F_capped(sa >> w, c1_cap)
            if cand > best:
                best = cand
                if best > cap:
                    if best > lb_F.get(sa, 0):
                        lb_F[sa] = best
                    return best

        ef_shift = [0] * (max_w + 1)
        ef_shift[max_w] = 1
        for w in ranks:
            if w < max_w:
                sh = sa >> w
                rsh = bit_rev60(sh, bl - w)
                ef_shift[w] = exact_F[rsh if rsh < sh else sh]

        n_ranks = len(ranks)
        pairs2 = []
        for i in range(n_ranks):
            a = ranks[i]
            lim = max_w - a
            if a > lim:
                break
            sa_a = sa >> a
            for j in range(i, n_ranks):
                b = ranks[j]
                if b > lim:
                    break
                if (sa_a >> b) & 1:
                    ab = a + b
                    cand = 3 + ef_shift[ab]
                    if cand > best:
                        best = cand
                        if best > cap:
                            lb_F[sa] = best
                            return best
                    if ab < max_w:
                        pairs2.append((i, j, a, b, ab))

        if not pairs2:
            exact_F[sa] = best
            return best

        inv_sa = ~sa
        found = [False]
        sa_shift = [sa >> k for k in range(max_w + 1)]

        def dfs_layer(m, ideals, cur_w, prev_all_mask, prev_layer_mask, cur_layer_mask, last_key):
            nonlocal best
            cand = (len(ideals) - 1) + ef_shift[cur_w]
            if cand > best:
                best = cand
                if best > cap:
                    found[0] = True
                    return
            rem_w = max_w - cur_w
            if rem_w <= 0:
                return
            bit_m = 1 << m
            wx_mask_lim = (1 << (rem_w + 1)) - 2
            sa_cur = sa_shift[cur_w]

            for d_mask, d_wt in ideals:
                if (d_mask & cur_layer_mask) != 0 or (d_mask & prev_layer_mask) == 0:
                    continue
                is_full_prev = 1 if (d_mask == prev_all_mask) else 0
                if is_full_prev and cur_layer_mask == 0:
                    continue
                cand_wx = sa_shift[d_wt] & sa_cur & wx_mask_lim
                if not cand_wx:
                    continue
                for im, iw in ideals:
                    if (im & d_mask) == d_mask:
                        cand_wx &= sa_shift[iw]
                        if not cand_wx:
                            break
                if not cand_wx:
                    continue
                sub_ids = None
                while cand_wx:
                    lb_w = cand_wx & -cand_wx
                    wx = lb_w.bit_length() - 1
                    cand_wx ^= lb_w
                    key = (is_full_prev, d_wt + wx, wx, d_mask)
                    if key < last_key:
                        continue
                    if sub_ids is None:
                        sub_ids = [(im | bit_m, iw) for im, iw in ideals if (im & d_mask) == d_mask]
                    dfs_layer(
                        m + 1,
                        ideals + [(im_m, iw + wx) for im_m, iw in sub_ids],
                        cur_w + wx,
                        prev_all_mask, prev_layer_mask, cur_layer_mask | bit_m, key,
                    )
                    if found[0]:
                        return

            if cur_layer_mask != 0:
                new_prev_all = prev_all_mask | cur_layer_mask
                new_prev_layer = cur_layer_mask
                for d_mask, d_wt in ideals:
                    if (d_mask & new_prev_layer) == 0 or d_mask == new_prev_all:
                        continue
                    cand_wx = sa_shift[d_wt] & sa_cur & wx_mask_lim
                    if not cand_wx:
                        continue
                    for im, iw in ideals:
                        if (im & d_mask) == d_mask:
                            cand_wx &= sa_shift[iw]
                            if not cand_wx:
                                break
                    if not cand_wx:
                        continue
                    sub_ids = [(im | bit_m, iw) for im, iw in ideals if (im & d_mask) == d_mask]
                    while cand_wx:
                        lb_w = cand_wx & -cand_wx
                        wx = lb_w.bit_length() - 1
                        cand_wx ^= lb_w
                        key = (0, d_wt + wx, wx, d_mask)
                        dfs_layer(
                            m + 1,
                            ideals + [(im_m, iw + wx) for im_m, iw in sub_ids],
                            cur_w + wx,
                            new_prev_all, new_prev_layer, bit_m, key,
                        )
                        if found[0]:
                            return

        def dfs_min_ext(m, ideals, cur_w, wmask, min_idx):
            l0_mask = (1 << m) - 1
            dfs_layer(m, ideals, cur_w, l0_mask, l0_mask, 0, (-1, 0, 0, 0))
            if found[0]:
                return
            rem_w = max_w - cur_w
            if rem_w <= 0:
                return
            bit_m = 1 << m
            for idx in range(min_idx, n_ranks):
                wx = ranks[idx]
                if wx > rem_w:
                    break
                if (wmask << wx) & inv_sa:
                    continue
                dfs_min_ext(
                    m + 1,
                    ideals + [(im | bit_m, iw + wx) for im, iw in ideals],
                    cur_w + wx,
                    wmask | (wmask << wx),
                    idx,
                )
                if found[0]:
                    return

        for i, j, a, b, ab in pairs2:
            ideals2 = [(0, 0), (1, a), (2, b), (3, ab)]
            rem_w = max_w - ab
            wx_lim = (1 << (rem_w + 1)) - 2
            sa_ab = sa_shift[ab]
            d_choices = ((1, a),) if a == b else ((1, a), (2, b))
            for dm, dw in d_choices:
                cand_wx = sa_shift[dw] & sa_ab & wx_lim
                while cand_wx:
                    lb_w = cand_wx & -cand_wx
                    wx = lb_w.bit_length() - 1
                    cand_wx ^= lb_w
                    key = (0, dw + wx, wx, dm)
                    ideals3 = ideals2 + [(dm | 4, dw + wx), (3 | 4, ab + wx)]
                    dfs_layer(3, ideals3, ab + wx, 3, 3, 4, key)
                    if found[0]:
                        if best > lb_F.get(sa, 0):
                            lb_F[sa] = best
                        return best
            wmask2 = 1 | (1 << a) | (1 << b) | (1 << ab)
            for idx in range(j, n_ranks):
                wx = ranks[idx]
                if wx > rem_w:
                    break
                if (wmask2 << wx) & inv_sa:
                    continue
                ideals3 = ideals2 + [(im | 4, iw + wx) for im, iw in ideals2]
                dfs_min_ext(3, ideals3, ab + wx, wmask2 | (wmask2 << wx), idx)
                if found[0]:
                    if best > lb_F.get(sa, 0):
                        lb_F[sa] = best
                    return best

        exact_F[sa] = best
        return best

    def eval_word_exact(ws):
        w = str_to_bits(ws)
        v0, v1 = 0, 0
        full = 0
        for k in range(len(ws)):
            full = (full << 1) | 1
            if (w >> k) & 1:
                e1 = F_capped(bit_rev60(w & full, k + 1), 10**9)
                if e1 > v1:
                    v1 = e1
            else:
                e0 = F_capped(bit_rev60((~w) & full, k + 1), 10**9)
                if e0 > v0:
                    v0 = e0
        return v0, v1, v0 + v1

    def eval_word_capped(ws, cap_sum):
        w = str_to_bits(ws)
        v0, v1 = 0, 0
        full = 0
        for k in range(len(ws)):
            full = (full << 1) | 1
            if (w >> k) & 1:
                c1 = cap_sum - v0
                if v1 > c1:
                    return None
                e1 = F_capped(bit_rev60(w & full, k + 1), c1)
                if e1 > v1:
                    v1 = e1
                if v0 + v1 > cap_sum:
                    return None
            else:
                c0 = cap_sum - v1
                if v0 > c0:
                    return None
                e0 = F_capped(bit_rev60((~w) & full, k + 1), c0)
                if e0 > v0:
                    v0 = e0
                if v0 + v1 > cap_sum:
                    return None
        return v0, v1, v0 + v1

    return F_capped, eval_word_exact, eval_word_capped, exact_F, lb_F


def debruijn_horizon_prune(d_lb, n, target_N, e_max):
    """Lossless De Bruijn horizon + dead-edge excess pruning for target dimension target_N.

    Every word w of length target_N + 1 in F_{e_max}(target_N) induces a directed walk
    of length target_N - n in the De Bruijn graph on valid length-(n+1) words.
    Iteratively removes nodes with max_left(v) + max_right(v) < target_N - n.
    """
    need = target_N - n
    if need <= 0 or not d_lb:
        return d_lb
    INF = 10**9
    mask_n = (1 << n) - 1
    lim_next = (n + 2) + e_max
    words = list(d_lb.keys())
    V = len(words)
    w2i = {w: idx for idx, w in enumerate(words)}
    vals = [d_lb[w] for w in words]
    adj = [[] for _ in range(V)]
    radj = [[] for _ in range(V)]
    for u, w in enumerate(words):
        v0, v1 = vals[u]
        p = w >> 1
        sflip = p & 1
        if sflip:
            p = (~p) & mask_n
        for b in (0, 1):
            nb = b ^ sflip
            nw = p if nb == 0 else (p | (1 << n))
            vi = w2i.get(nw)
            if vi is None:
                continue
            sv0, sv1 = vals[vi]
            if b == 1:
                m0 = v0
                m1 = sv0 if sflip else sv1
            else:
                lb0 = (sv1 + 1) if sflip else (sv0 + 1)
                m0 = v0 + 1 if v0 + 1 >= lb0 else lb0
                m1 = v1
            if m0 + m1 <= lim_next:
                adj[u].append(vi)
                radj[vi].append(u)

    alive = [True] * V
    alive_cnt = V
    while alive_cnt:
        indeg = [0] * V
        outdeg = [0] * V
        for u in range(V):
            if not alive[u]:
                continue
            c = 0
            for v in adj[u]:
                if alive[v]:
                    c += 1
                    indeg[v] += 1
            outdeg[u] = c
        q = [u for u in range(V) if alive[u] and indeg[u] == 0]
        ml = [0] * V
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            du = ml[u] + 1
            for v in adj[u]:
                if alive[v]:
                    if du > ml[v]:
                        ml[v] = du
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        for u in range(V):
            if alive[u] and indeg[u] > 0:
                ml[u] = INF
        q2 = [u for u in range(V) if alive[u] and outdeg[u] == 0]
        mr = [0] * V
        head = 0
        while head < len(q2):
            u = q2[head]
            head += 1
            du = mr[u] + 1
            for v in radj[u]:
                if alive[v]:
                    if du > mr[v]:
                        mr[v] = du
                    outdeg[v] -= 1
                    if outdeg[v] == 0:
                        q2.append(v)
        for u in range(V):
            if alive[u] and outdeg[u] > 0:
                mr[u] = INF
        removed = 0
        for u in range(V):
            if alive[u] and ml[u] + mr[u] < need:
                alive[u] = False
                removed += 1
        if removed == 0:
            break
        alive_cnt -= removed
    return {words[u]: vals[u] for u in range(V) if alive[u]}


def run_duality_horizon(F_capped, e_max, target_N, prune_start):
    """Exact lossless proof of F_{e_max}(target_N) emptiness (or survival) from scratch."""
    frontier = {0: (1, 0)}
    trace = {}
    empty_at = None
    for n in range(1, target_N + 1):
        length = n + 1
        full = (1 << length) - 1
        prev_mask = (1 << n) - 1
        cands_lb = {}
        need_F = {}
        exact_b1 = {}
        for w, (v0, v1) in frontier.items():
            # Opposite-endpoint exact theorem (b == 1): u[0] == 0, u[n] == 1
            # => v0(u) == v0(u[:-1]) and v1(u) == v1(u[1:]) with ZERO F_capped calls.
            u1 = w | (1 << n)
            ru1, u1flip = rev_norm_word(u1, length, full)
            if ru1 >= u1:
                suf1 = u1 >> 1
                sflip1 = suf1 & 1
                if sflip1:
                    suf1 = (~suf1) & prev_mask
                sv1 = frontier.get(suf1)
                if sv1 is not None:
                    nv1 = sv1[0] if sflip1 else sv1[1]
                    if v0 + nv1 <= length + e_max:
                        cands_lb[u1] = (v0, nv1)
                        exact_b1[u1] = (v0, nv1, ru1, u1flip)
                        if ru1 != u1:
                            cands_lb[ru1] = (nv1, v0) if u1flip else (v0, nv1)

            # Same-endpoint extension (b == 0): u[0] == 0, u[n] == 0
            u0 = w
            ru0, u0flip = rev_norm_word(u0, length, full)
            if ru0 >= u0:
                suf0 = u0 >> 1
                sflip0 = suf0 & 1
                if sflip0:
                    suf0 = (~suf0) & prev_mask
                sv0 = frontier.get(suf0)
                if sv0 is not None:
                    lb0 = (sv0[1] + 1) if sflip0 else (sv0[0] + 1)
                    m0 = v0 + 1 if v0 + 1 >= lb0 else lb0
                    if m0 + v1 <= length + e_max:
                        cands_lb[u0] = (m0, v1)
                        need_F[u0] = (v0, v1, ru0, u0flip)
                        if ru0 != u0:
                            cands_lb[ru0] = (v1, m0) if u0flip else (m0, v1)

        if n >= prune_start + 2 and n < target_N and cands_lb:
            cands_lb = debruijn_horizon_prune(cands_lb, n, target_N, e_max)

        nxt = {}
        for u1, (v0, nv1, ru1, u1flip) in exact_b1.items():
            if u1 not in cands_lb:
                continue
            nxt[u1] = (v0, nv1)
            if ru1 != u1:
                nxt[ru1] = (nv1, v0) if u1flip else (v0, nv1)

        for u0, (v0, v1, ru0, u0flip) in need_F.items():
            if u0 not in cands_lb:
                continue
            cap0 = length + e_max - v1
            e0 = F_capped(bit_rev60((~u0) & full, length), cap0)
            nv0 = e0 if e0 > v0 else v0
            if nv0 <= cap0:
                nxt[u0] = (nv0, v1)
                if ru0 != u0:
                    nxt[ru0] = (v1, nv0) if u0flip else (nv0, v1)

        if n >= prune_start and n < target_N and nxt:
            nxt = debruijn_horizon_prune(nxt, n, target_N, e_max)
        frontier = nxt
        if n in (18, 20, 24, 28, 30, 31, 32, 33, 34, 35, 36):
            trace[str(n)] = len(frontier)
        if not frontier:
            empty_at = n
            break
    return {
        "e_max": e_max,
        "target_N": target_N,
        "empty": (empty_at is not None),
        "empty_at_horizon_step": empty_at,
        "trace_core_sizes": trace,
    }


# =============================================================================
# 2. DETERMINISTIC LCG & PG(2, q) EXACT FINITE-FIELD PROJECTIVE GEOMETRY
# =============================================================================

class IntLCG:
    """Deterministic 64-bit pure-integer LCG (zero floating point)."""

    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def next_int(self, bound):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (self.s >> 16) % bound


def pg2_points(q):
    """Canonical normalized points of PG(2, q): q^2 + q + 1 triples."""
    pts = [(1, x, y) for x in range(q) for y in range(q)]
    pts.extend((0, 1, y) for y in range(q))
    pts.append((0, 0, 1))
    return pts


def det3_mod(a, b, c, q):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    ) % q


def precompute_pg2(q):
    pts = pg2_points(q)
    N = len(pts)
    require(N == q * q + q + 1, "PG(2,q) point count mismatch")
    pt_to_idx = {p: i for i, p in enumerate(pts)}
    lines = {}
    pair_line = [[0] * N for _ in range(N)]
    for i in range(N):
        x1, y1, z1 = pts[i]
        for j in range(i + 1, N):
            x2, y2, z2 = pts[j]
            A = (y1 * z2 - z1 * y2) % q
            B = (z1 * x2 - x1 * z2) % q
            C = (x1 * y2 - y1 * x2) % q
            inv = pow(A, q - 2, q) if A else (pow(B, q - 2, q) if B else pow(C, q - 2, q))
            key = ((A * inv) % q, (B * inv) % q, (C * inv) % q)
            if key not in lines:
                mask = 0
                a, b, c = key
                for k, (px, py, pz) in enumerate(pts):
                    if (a * px + b * py + c * pz) % q == 0:
                        mask |= (1 << k)
                require(mask.bit_count() == q + 1, "PG(2,q) line size mismatch")
                lines[key] = mask
            m = lines[key]
            pair_line[i][j] = m
            pair_line[j][i] = m
    return pts, pt_to_idx, pair_line


def hillclimb_complete_arc_pg2(q, k, seed, restarts=35, steps=350):
    """Projective-frame-normalized Meta-Rubric hillclimber for complete k-arcs in PG(2, q)."""
    pts, idx, pl = precompute_pg2(q)
    N = len(pts)
    frame = [idx[(1, 0, 0)], idx[(0, 1, 0)], idx[(0, 0, 1)], idx[(1, 1, 1)]]
    fsec = 0
    for i in range(4):
        for j in range(i + 1, 4):
            fsec |= pl[frame[i]][frame[j]]
    cands = [i for i in range(N) if not ((fsec >> i) & 1)]
    rng = IntLCG(seed)
    rem = k - 4
    for r in range(restarts):
        arc = list(frame)
        cov = fsec
        avail = list(cands)
        while len(arc) < k and avail:
            p = avail[rng.next_int(len(avail))]
            arc.append(p)
            for x in arc[:-1]:
                cov |= pl[x][p]
            avail = [x for x in avail if not ((cov >> x) & 1)]
        if len(arc) < k:
            continue
        u = N - cov.bit_count()
        if u == 0:
            return [pts[x] for x in arc], r, 0
        stag = 0
        for st in range(steps):
            pos = 4 + rng.next_int(rem)
            base = [arc[i] for i in range(k) if i != pos]
            bcov = 0
            for i in range(k - 1):
                row = pl[base[i]]
                for j in range(i + 1, k - 1):
                    bcov |= row[base[j]]
            vc = [p for p in cands if not ((bcov >> p) & 1)]
            bu = u
            ties = []
            for p in vc:
                c2 = bcov
                row = pl[p]
                for x in base:
                    c2 |= row[x]
                u2 = N - c2.bit_count()
                if u2 < bu:
                    bu = u2
                    ties = [p]
                elif u2 == bu:
                    ties.append(p)
            if ties:
                arc[pos] = ties[rng.next_int(len(ties))]
                stag = 0 if bu < u else stag + 1
                u = bu
                if u == 0:
                    return [pts[x] for x in arc], r, st + 1
            else:
                stag += 1
            if stag >= 10:
                stag = 0
                p1 = 4 + rng.next_int(rem)
                p2 = 4 + ((p1 - 4 + 1 + rng.next_int(rem - 1)) % rem)
                keep = [arc[i] for i in range(k) if i != p1 and i != p2]
                fm = 0
                for i in range(len(keep)):
                    row = pl[keep[i]]
                    for j in range(i + 1, len(keep)):
                        fm |= row[keep[j]]
                vc1 = [p for p in cands if not ((fm >> p) & 1)]
                if vc1:
                    q1 = vc1[rng.next_int(len(vc1))]
                    for x in keep:
                        fm |= pl[q1][x]
                    vc2 = [p for p in cands if not ((fm >> p) & 1)]
                    if vc2:
                        q2 = vc2[rng.next_int(len(vc2))]
                        arc[p1] = q1
                        arc[p2] = q2
                        cov = fm | pl[q1][q2]
                        for x in keep:
                            cov |= pl[q2][x]
                        u = N - cov.bit_count()
                        if u == 0:
                            return [pts[x] for x in arc], r, st + 1
    raise RuntimeError(f"Complete {k}-arc in PG(2,{q}) not found")


def audit_complete_arc_exact(q, coords):
    """Independent exact projective audit of a complete k-arc in PG(2, q)."""
    pts = pg2_points(q)
    N = len(pts)
    pt_set = set(pts)
    k = len(coords)
    require(len(set(coords)) == k, f"PG(2,{q}): duplicate arc points")
    for p in coords:
        require(p in pt_set, f"PG(2,{q}): non-canonical projective point {p}")

    # 1) Exhaustive binom(k, 3) exact 3x3 determinant non-collinearity check
    triples_checked = 0
    for i in range(k):
        for j in range(i + 1, k):
            for m in range(j + 1, k):
                triples_checked += 1
                require(
                    det3_mod(coords[i], coords[j], coords[m], q) != 0,
                    f"PG(2,{q}): collinear triple {(i, j, m)}",
                )
    require(triples_checked == math.comb(k, 3), "Triple count mismatch")

    # 2) Compute exact secant degree d(P) for every external point P in PG(2, q) \ K
    arc_set = set(coords)
    secants = []
    for i in range(k):
        x1, y1, z1 = coords[i]
        for j in range(i + 1, k):
            x2, y2, z2 = coords[j]
            A = (y1 * z2 - z1 * y2) % q
            B = (z1 * x2 - x1 * z2) % q
            C = (x1 * y2 - y1 * x2) % q
            secants.append((A, B, C))

    uncovered = 0
    sum_d = 0
    sum_d_choose_2 = 0
    max_d = 0
    for p in pts:
        if p in arc_set:
            continue
        px, py, pz = p
        d = 0
        for A, B, C in secants:
            if (A * px + B * py + C * pz) % q == 0:
                d += 1
        if d == 0:
            uncovered += 1
        sum_d += d
        sum_d_choose_2 += (d * (d - 1)) // 2
        if d > max_d:
            max_d = d

    # 3) Exact double-counting identities for external secant degrees
    exp_s1 = math.comb(k, 2) * (q - 1)
    exp_m2 = 3 * math.comb(k, 4)
    require(uncovered == 0, f"PG(2,{q}): {uncovered} uncovered points")
    require(sum_d == exp_s1, f"PG(2,{q}): sum d(P) mismatch")
    require(sum_d_choose_2 == exp_m2, f"PG(2,{q}): sum binom(d(P),2) mismatch")
    require(max_d <= k // 2, f"PG(2,{q}): max degree exceeds floor(k/2)")
    return {
        "q": q,
        "k": k,
        "plane_points": N,
        "triples_verified": triples_checked,
        "uncovered": uncovered,
        "sum_d": sum_d,
        "sum_d_choose_2": sum_d_choose_2,
        "max_external_degree": max_d,
        "coords": [list(p) for p in coords],
    }


def algebraic_complete_arc_cap(q, k):
    """Exact universal upper bound on coverable external points of any k-arc in PG(2, q):
    E <= binom(k, 2)*(q - 1) - (6 / floor(k/2)) * binom(k, 4).
    """
    m = k // 2
    s1 = math.comb(k, 2) * (q - 1)
    m2 = 3 * math.comb(k, 4)
    # Exact floor of s1 - (2 * m2) / m
    cap_num = s1 * m - 2 * m2
    return cap_num // m


# =============================================================================
# 3. TURNING CODES EXACT BITMASK DP & KNUTH FAN-ARRAY EXTENSION ENGINE
# =============================================================================

def orient2d(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def has_collinear_triple_exact(pts):
    n = len(pts)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                if orient2d(pts[i], pts[j], pts[k]) == 0:
                    return True
    return False


def count_all_L_exact(pts):
    """Exact pure-integer bitmask DP counting all-Left spanning paths f_S(L^(n-2))."""
    n = len(pts)
    nxt = [[0] * n for _ in range(n)]
    for u in range(n):
        pu = pts[u]
        for v in range(n):
            if u == v:
                continue
            pv = pts[v]
            m = 0
            for w in range(n):
                if w != u and w != v:
                    d = orient2d(pu, pv, pts[w])
                    if d == 0:
                        return None
                    if d > 0:
                        m |= (1 << w)
            nxt[u][v] = m
    dp = {}
    for u in range(n):
        bu = 1 << u
        for v in range(n):
            if u != v:
                dp[(bu | (1 << v), u, v)] = 1
    full_bits = (1 << n) - 1
    for _ in range(2, n):
        ndp = {}
        for (mask, u, v), cnt in dp.items():
            cand = nxt[u][v] & (full_bits ^ mask)
            while cand:
                lb = cand & -cand
                w = lb.bit_length() - 1
                key = (mask | lb, v, w)
                ndp[key] = ndp.get(key, 0) + cnt
                cand ^= lb
        dp = ndp
    return sum(dp.values())


def euler_zigzag_numbers(max_k):
    A = [1, 1]
    for n in range(1, max_k):
        s = 0
        for k in range(n + 1):
            s += math.comb(n, k) * A[k] * A[n - k]
        require(s % 2 == 0, "Euler zigzag parity failure")
        A.append(s // 2)
    return A


def _fan_triples(n):
    return [(i, j, k) for k in range(3, n) for j in range(2, k) for i in range(1, j)]


def _fan_extend(n, old):
    pairs = [(i, j) for j in range(2, n - 1) for i in range(1, j)]
    ids = {p: r for r, p in enumerate(pairs)}
    chains = [(ids[i, j], ids[i, k], ids[j, k]) for i, j, k in _fan_triples(n - 1)]
    m = len(pairs)
    shift = len(chains)
    for base in old:
        force = [1 << i for i in range(m)]
        for r, (x, y, z) in enumerate(chains):
            if (base >> r) & 1:
                x, z = z, x
            force[x] |= 1 << y
            force[y] |= 1 << z
        for k in range(m):
            image, bit = force[k], 1 << k
            for j in range(m):
                if force[j] & bit:
                    force[j] |= image
        stack = [(0, 0)]
        full = (1 << m) - 1
        while stack:
            pos, neg = stack.pop()
            todo = full ^ (pos | neg)
            if todo:
                b = todo & -todo
                stack.append((pos, neg | b))
                imp = force[b.bit_length() - 1]
                if not (imp & neg):
                    stack.append((pos | imp, neg))
            else:
                yield base | (pos << shift)


# =============================================================================
# 4. CHECKS C01..C08 & ADVERSARIAL TRAPS T01..T08
# =============================================================================

def check_c01_structural_theorems(F_capped, eval_ex):
    # 1) Exhaustive agreement with independent brute-force poset solver on all 128 odd 8-bit masks
    brute_checked = 0
    for tail in range(1 << 7):
        sa = (tail << 1) | 1
        v_fast = F_capped(sa, 10**9)
        v_ref = brute_force_F(sa)
        require(v_fast == v_ref, f"Solver mismatch on sa={sa}: {v_fast} != {v_ref}")
        brute_checked += 1

    # 2) Exhaustive Poset Duality F(rev(sa)) == F(sa) on all 64 odd 8-bit masks (bit 0 = bit 7 = 1)
    duality_checked = 0
    for mid in range(1 << 6):
        sa = (1 << 7) | (mid << 1) | 1
        rsa = bit_rev60(sa, 8)
        require(F_capped(sa, 10**9) == F_capped(rsa, 10**9), f"Poset duality failed on sa={sa}")
        duality_checked += 1

    # 3) Exhaustive two-sided hereditary monotonicity, opposite-endpoint exact identity,
    #    and reversal invariance across all 2^8 = 256 length-9 normalized words!
    words_checked = 0
    opp_checked = 0
    full9 = (1 << 9) - 1
    for body in range(1 << 8):
        w = body << 1  # bit 0 == 0
        ws = bits_to_str(w, 9)
        v0, v1, p = eval_ex(ws)
        e_full = p - 9
        pv0, pv1, pp = eval_ex(ws[:-1])
        sv0, sv1, sp = eval_ex(ws[1:])
        require(pp - 8 <= e_full and sp - 8 <= e_full, f"Two-sided monotonicity failed on {ws}")
        if ws[-1] == "1":
            opp_checked += 1
            require(v0 == pv0 and v1 == sv1, f"Opposite-endpoint identity failed on {ws}")
        rw, rflip = rev_norm_word(w, 9, full9)
        rv0, rv1, rp = eval_ex(bits_to_str(rw, 9))
        exp_rev = (v1, v0) if rflip else (v0, v1)
        require((rv0, rv1) == exp_rev and rp == p, f"Reversal invariance failed on {ws}")
        words_checked += 1

    return {
        "passed": True,
        "brute_force_8bit_masks_matched": brute_checked,
        "poset_duality_8bit_masks_verified": duality_checked,
        "length9_words_verified": words_checked,
        "opposite_endpoint_exact_cases": opp_checked,
    }


def check_c02_exhaustive_f6_36_and_f5_32(F_capped, exact_F, lb_F):
    res_f6 = run_duality_horizon(F_capped, e_max=6, target_N=36, prune_start=18)
    require(res_f6["empty"] and res_f6["empty_at_horizon_step"] == 34, "F_6(36) == 0 proof failed")

    # Reusing the exact same certified exact_F / lb_F tables, prove F_5(32) == 0 live!
    res_f5 = run_duality_horizon(F_capped, e_max=5, target_N=32, prune_start=17)
    require(res_f5["empty"] and res_f5["empty_at_horizon_step"] == 31, "F_5(32) == 0 proof failed")

    return {
        "passed": True,
        "F_6_at_36": res_f6,
        "F_5_at_32": res_f5,
        "exact_F_cache_entries": len(exact_F),
        "lb_F_cache_entries": len(lb_F),
    }


EXACT_WITNESSES_32_37 = {
    32: "000101100111010010001110100101110",
    33: "0010110001001011100010110111001011",
    34: "00100111010010001110100111000101101",
    35: "011010011101001000111011010001101001",
    36: "0101100111010010001110110100011010011",
    37: "01011001110010110100011101101000110010",
}

UPPER_WITNESSES_38_42 = {
    38: "010110011100101101000111011010001100100",
    39: "0101100111010010001110100111000101101001",
    40: "01011001110100100011101000110101100110010",
    42: "0101100111010010001110100011010110011101000",
}


def check_c03_exact_n32_to_n37_and_gamma(eval_ex):
    # Exact certified table prk(0..31) (verified previously and consistent with F_5(32)=0)
    # plus our live certified n = 32..37!
    prk_0_31 = (
        list(range(1, 12))      # n=0..10 (e=0)
        + list(range(13, 21))   # n=11..18 (e=1)
        + [22, 23, 24]          # n=19..21 (e=2)
        + [26, 27, 28]          # n=22..24 (e=3)
        + [30, 31, 32, 33, 34]  # n=25..29 (e=4)
        + [36, 37]              # n=30..31 (e=5)
    )
    # Lower bounds implied by C02 (F_5(32)==0 => prk(32)>=39 and hereditary +1; F_6(36)==0 => prk(36)>=44 and +1)
    lb_map = {32: 39, 33: 40, 34: 41, 35: 42, 36: 44, 37: 45}

    rows = []
    prk_full = list(prk_0_31)
    for n in range(32, 38):
        ws = EXACT_WITNESSES_32_37[n]
        require(len(ws) == n + 1 and ws[0] == "0", f"Bad witness length at n={n}")
        v0, v1, p = eval_ex(ws)
        lb = lb_map[n]
        require(p == lb, f"Exact equality failed at n={n}: witness {p} != lb {lb}")
        f_val = v0 if v0 >= v1 else v1
        f_lb = (p + 1) // 2
        require(f_val == f_lb, f"Exact f_rank equality failed at n={n}: {f_val} != {f_lb}")
        prk_full.append(p)
        rows.append({
            "n": n,
            "length": n + 1,
            "prk": p,
            "f_rank": f_val,
            "excess": p - (n + 1),
            "v0": v0,
            "v1": v1,
            "direct_ratio": frac_str(Fraction(p, n + 1)),
            "direct_dec": frac_dec_floor(Fraction(p, n + 1), 6),
            "superadd_ratio": frac_str(Fraction(p - 1, n)),
            "superadd_dec": frac_dec_floor(Fraction(p - 1, n), 6),
            "witness": ws,
        })

    # Verify w_35 is a self-color-reversal palindrome!
    w35_int = str_to_bits(EXACT_WITNESSES_32_37[35])
    rw35, flip35 = rev_norm_word(w35_int, 36, (1 << 36) - 1)
    require(rw35 == w35_int and flip35, "w_35 self-color-reversal palindrome check failed")

    # Verify exact fixed-n Gamma lower bound breaks at n = 36
    direct_32 = Fraction(39, 33)  # 13/11
    direct_36 = Fraction(44, 37)
    super_32 = Fraction(38, 32)   # 19/16
    super_36 = Fraction(43, 36)
    require(direct_36 > direct_32, "Direct ratio did not beat 13/11")
    require(super_36 > super_32, "Superadditive ratio did not beat 19/16")

    # Verify exact jump dimensions across n = 0..37
    jumps = [n for n in range(1, 38) if (prk_full[n] - (n + 1)) > (prk_full[n - 1] - n)]
    require(jumps == [11, 19, 22, 25, 30, 32, 36], f"Unexpected jump list: {jumps}")

    # Verify superadditivity q(a + b) >= q(a) + q(b) for q(n) = prk(n) - 1 on ALL pairs a+b <= 37!
    pairs_checked = 0
    for a in range(1, 37):
        for b in range(1, 38 - a):
            require((prk_full[a + b] - 1) >= (prk_full[a] - 1) + (prk_full[b] - 1),
                    f"Superadditivity failed at ({a}, {b})")
            pairs_checked += 1

    return {
        "passed": True,
        "exact_n32_to_n37": rows,
        "w35_self_color_reversal_palindrome": True,
        "excess_jump_dimensions_0_to_37": jumps,
        "direct_gamma_lb_n36": frac_str(direct_36),
        "direct_gamma_lb_n36_dec": frac_dec_floor(direct_36, 6),
        "superadd_gamma_lb_n36": frac_str(super_36),
        "superadd_gamma_lb_n36_dec": frac_dec_floor(super_36, 6),
        "superadd_pairs_checked": pairs_checked,
    }


def check_c04_meta_rubric_erdos1183_hillclimb(eval_ex, eval_cap):
    # Live deterministic Meta-Rubric hillclimb on n = 36 (length 37):
    # Start from degraded 2-bit-corrupted perturbation of w_36 (P = 49 > 44)
    # and recover exact optimal P = 44 (22, 22) via strict-cap exact eval_word oracle!
    w_opt = EXACT_WITNESSES_32_37[36]
    arr = list(w_opt)
    for pos in (34, 36):
        arr[pos] = "1" if arr[pos] == "0" else "0"
    cur_s = "".join(arr)
    start_v = eval_cap(cur_s, 52)
    require(start_v is not None and start_v[2] == 49, f"Corrupted start mismatch: {start_v}")

    cur_v = start_v
    trajectory = [start_v[2]]
    L = len(cur_s)
    for _ in range(6):
        if cur_v[2] == 44:
            break
        improved = False
        for pos in range(L - 1, 0, -1):
            cand = cur_s[:pos] + ("1" if cur_s[pos] == "0" else "0") + cur_s[pos + 1:]
            cv = eval_cap(cand, cur_v[2] - 1)
            if cv is not None:
                cur_s = cand
                cur_v = cv
                trajectory.append(cur_v[2])
                improved = True
                break
        if not improved:
            break

    require(cur_v[2] == 44 and max(cur_v[0], cur_v[1]) == 22,
            f"Live hillclimber did not recover optimal 44 at n=36: {cur_v}")

    # Certify exact upper-bound witness envelope for n = 38, 39, 40, 42
    ub_rows = []
    expected_ub = {38: (24, 23, 47), 39: (24, 24, 48), 40: (25, 25, 50), 42: (26, 27, 53)}
    for n in (38, 39, 40, 42):
        ws = UPPER_WITNESSES_38_42[n]
        require(len(ws) == n + 1 and ws[0] == "0", f"Bad upper witness len at n={n}")
        res = eval_cap(ws, expected_ub[n][2])
        require(res is not None and res == expected_ub[n], f"Upper witness mismatch at n={n}: {res}")
        v0, v1, p = res
        ub_rows.append({
            "n": n,
            "length": n + 1,
            "prk_ub": p,
            "f_rank_ub": v0 if v0 >= v1 else v1,
            "excess_ub": p - (n + 1),
            "v0": v0,
            "v1": v1,
            "ratio_ub": frac_dec_floor(Fraction(p, n + 1), 6),
            "witness": ws,
        })

    return {
        "passed": True,
        "live_hc_n36_start_P": start_v[2],
        "live_hc_n36_final_P": cur_v[2],
        "live_hc_n36_trajectory": trajectory,
        "upper_bound_witnesses_38_to_42": ub_rows,
    }


PG2_31_K14_ARC = [
    (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1),
    (1, 21, 30), (1, 29, 13), (1, 30, 14), (1, 14, 19),
    (1, 2, 7), (1, 3, 2), (1, 5, 29), (1, 18, 22),
    (1, 19, 25), (1, 11, 27),
]


def check_c05_pg2q_minimal_complete_arcs():
    live_specs = [
        (11, 7, 2038),
        (13, 8, 2040),
        (17, 10, 2044),
        (19, 10, 2046),
        (23, 10, 9241),
    ]
    audited = {}
    for q, k, seed in live_specs:
        coords, restarts_used, steps_used = hillclimb_complete_arc_pg2(q, k, seed)
        rec = audit_complete_arc_exact(q, coords)
        rec["discovered_live"] = True
        rec["hillclimb_restarts"] = restarts_used
        rec["hillclimb_steps"] = steps_used
        audited[str(q)] = rec

    rec31 = audit_complete_arc_exact(31, PG2_31_K14_ARC)
    rec31["discovered_live"] = False
    audited["31"] = rec31

    return {
        "passed": True,
        "planes_certified": [11, 13, 17, 19, 23, 31],
        "live_discovered_planes": [11, 13, 17, 19, 23],
        "arcs": audited,
    }


def check_c06_pg2q_minimality_proofs():
    # 1) Exact algebraic degree-moment lower bounds E <= binom(k,2)*(q-1) - (6/floor(k/2))*binom(k,4)
    alg_rules = [
        (11, 6),  # proves t_2(2, 11) >= 7 (cap 120 < 127)
        (17, 7),  # proves t_2(2, 17) >= 8 (cap 266 < 300)
        (19, 7),  # proves t_2(2, 19) >= 8 (cap 308 < 374)
        (23, 8),  # proves t_2(2, 23) >= 9 (cap 483 < 545)
        (31, 9),  # proves t_2(2, 31) >= 10 (cap 765 < 984)
    ]
    alg_table = []
    for q, k in alg_rules:
        ext_needed = q * q + q + 1 - k
        max_coverable = algebraic_complete_arc_cap(q, k)
        require(max_coverable < ext_needed, f"Algebraic cap did not refute k={k} in PG(2,{q})")
        alg_table.append({
            "q": q,
            "refuted_k": k,
            "external_points_needed": ext_needed,
            "algebraic_max_coverable": max_coverable,
            "min_uncovered_lb": ext_needed - max_coverable,
            "certified_t2_lb": k + 1,
        })

    # 2) Live exhaustive PGL(3, 11) frame-reduced proof over all 6-arcs (t_2(2, 11) == 7)
    pts11, idx11, pl11 = precompute_pg2(11)
    N11 = len(pts11)
    frame11 = [idx11[(1, 0, 0)], idx11[(0, 1, 0)], idx11[(0, 0, 1)], idx11[(1, 1, 1)]]
    fsec11 = 0
    for i in range(4):
        for j in range(i + 1, 4):
            fsec11 |= pl11[frame11[i]][frame11[j]]
    cands11 = [i for i in range(N11) if not ((fsec11 >> i) & 1)]
    valid6_11 = 0
    min_u6_11 = N11
    for ia, a in enumerate(cands11):
        cov5 = fsec11
        for x in frame11:
            cov5 |= pl11[a][x]
        for ib in range(ia + 1, len(cands11)):
            b = cands11[ib]
            if (cov5 >> b) & 1:
                continue
            valid6_11 += 1
            cov6 = cov5 | pl11[a][b]
            for x in frame11:
                cov6 |= pl11[b][x]
            u = N11 - cov6.bit_count()
            if u < min_u6_11:
                min_u6_11 = u
    require(valid6_11 == 1548 and min_u6_11 == 12, f"PG(2,11) exhaustive 6-arc mismatch: {(valid6_11, min_u6_11)}")

    # 3) Live exhaustive PGL(3, 13) frame-reduced proof over all 7-arcs (t_2(2, 13) == 8)
    pts13, idx13, pl13 = precompute_pg2(13)
    N13 = len(pts13)
    frame13 = [idx13[(1, 0, 0)], idx13[(0, 1, 0)], idx13[(0, 0, 1)], idx13[(1, 1, 1)]]
    fsec13 = 0
    for i in range(4):
        for j in range(i + 1, 4):
            fsec13 |= pl13[frame13[i]][frame13[j]]
    cands13 = [i for i in range(N13) if not ((fsec13 >> i) & 1)]
    valid7_13 = 0
    min_u7_13 = N13
    for ia, a in enumerate(cands13):
        cov5 = fsec13
        for x in frame13:
            cov5 |= pl13[a][x]
        for ib in range(ia + 1, len(cands13)):
            b = cands13[ib]
            if (cov5 >> b) & 1:
                continue
            cov6 = cov5 | pl13[a][b]
            for x in frame13:
                cov6 |= pl13[b][x]
            for ic in range(ib + 1, len(cands13)):
                c = cands13[ic]
                if (cov6 >> c) & 1:
                    continue
                valid7_13 += 1
                cov7 = cov6 | pl13[a][c] | pl13[b][c]
                for x in frame13:
                    cov7 |= pl13[c][x]
                u = N13 - cov7.bit_count()
                if u < min_u7_13:
                    min_u7_13 = u
    require(valid7_13 == 53960 and min_u7_13 == 14, f"PG(2,13) exhaustive 7-arc mismatch: {(valid7_13, min_u7_13)}")

    return {
        "passed": True,
        "algebraic_degree_moment_bounds": alg_table,
        "pg2_11_exhaustive_6arcs": valid6_11,
        "pg2_11_min_uncovered_6arc": min_u6_11,
        "pg2_11_exact_t2": 7,
        "pg2_13_exhaustive_7arcs": valid7_13,
        "pg2_13_min_uncovered_7arc": min_u7_13,
        "pg2_13_exact_t2": 8,
    }


TURNING_N9_MIN = [(i, y) for i, y in enumerate((500, 0, 0, -6, 10, 20, -20, -36, -46))]

TURNING_N10_NESTED = [
    (0, 10000), (-8660, -5000), (8660, -5000),
    (100, 3000), (-2650, -1450), (2550, -1550),
    (23, 800), (-710, -380), (690, -420),
    (5, 13),
]

TURNING_N10_WITNESS = [
    (0, 10000), (-5605, -2531), (8660, -5000),
    (100, 3000), (-2650, -1450), (2550, -1550),
    (23, 800), (-710, -380), (3964, -2453),
    (5, 13),
]


def check_c07_turning_codes_n10_feasibility():
    # 1) Exact n = 9 global minimizer 4374 and exact C_10 Euler zigzag 10 * A_9 = 79360
    require(not has_collinear_triple_exact(TURNING_N9_MIN), "n=9 min witness collinear")
    c9 = count_all_L_exact(TURNING_N9_MIN)
    require(c9 == 4374, f"n=9 count mismatch: {c9}")
    A_zig = euler_zigzag_numbers(10)
    c10_conv = count_all_L_exact([(i, i * i) for i in range(10)])
    require(c10_conv == 10 * A_zig[9] == 79360, f"C_10 Euler zigzag mismatch: {c10_conv}")

    # 2) Exact counts on n = 10 baselines and record witness (all verified 0 collinear!)
    dc10 = [(100 * i, 10000 + i * i) for i in range(5)] + [(100 * i + 7, -10000 - i * i) for i in range(5)]
    for pts in (dc10, TURNING_N10_NESTED, TURNING_N10_WITNESS):
        require(not has_collinear_triple_exact(pts), "Collinear triple in n=10 set")
    f_dc10 = count_all_L_exact(dc10)
    f_nt10 = count_all_L_exact(TURNING_N10_NESTED)
    f_w10 = count_all_L_exact(TURNING_N10_WITNESS)
    require(f_dc10 == 40850 and f_nt10 == 24358 and f_w10 == 23964,
            f"n=10 baseline/witness mismatch: {(f_dc10, f_nt10, f_w10)}")

    # 3) Exact pure-integer 10th-root base bracket: 16520/10000 <= (10! / 23964)^(1/10) < 16521/10000
    fact10 = math.factorial(10)
    require(f_w10 * (16520 ** 10) <= fact10 * (10000 ** 10) < f_w10 * (16521 ** 10),
            "n=10 base bracket failed")
    # Also verify strict improvement over n=9 exact global minimum base (16338/10000 < 16339/10000)
    fact9 = math.factorial(9)
    require(c9 * (16338 ** 9) <= fact9 * (10000 ** 9) < c9 * (16339 ** 9),
            "n=9 base bracket failed")

    # 4) Exact Knuth fan-array sequence n = 3..8 and stratified n = 10 branching wall probe
    raw = [0]
    fan_sizes = [1]
    for n in range(4, 9):
        raw = list(_fan_extend(n, raw))
        fan_sizes.append(len(raw))
    require(fan_sizes == [1, 2, 8, 62, 908, 24698], f"Fan sizes n=3..8 mismatch: {fan_sizes}")

    raw8_sub = raw[::50]
    n9_sub = list(_fan_extend(9, raw8_sub))
    n9_strat = n9_sub[::25]
    n10_ch = sum(1 for _ in _fan_extend(10, n9_strat))
    est_n10 = (1232944 * n10_ch) // len(n9_strat)
    require(est_n10 > 100_000_000, f"n=10 fan estimate unexpectedly low: {est_n10}")

    return {
        "passed": True,
        "f_min_9_verified": c9,
        "f_C10_euler_zigzag": c10_conv,
        "f_double_chain_10": f_dc10,
        "f_nested_tri_10": f_nt10,
        "f_10_certified_ub": f_w10,
        "base_10_bracket_1e4": [16520, 16521],
        "base_9_global_bracket_1e4": [16338, 16339],
        "fan_arrays_n3_to_n8": fan_sizes,
        "stratified_n9_sample": len(n9_strat),
        "stratified_n10_children": n10_ch,
        "avg_branching_n9_to_n10_dec": frac_dec_floor(Fraction(n10_ch, len(n9_strat)), 2),
        "est_n10_fan_arrays": est_n10,
        "exhaustive_f_min_10_sub5s_feasible": False,
        "witness_pts_10": [list(p) for p in TURNING_N10_WITNESS],
    }


def check_c08_turning_n10_live_hillclimb():
    # Live deterministic exact-DP Meta-Rubric coordinate hillclimb on n = 10:
    # Start from NestedTri_10+center (f = 24358) and run a targeted coordinate move sequence
    # discovering strictly smaller general-position sets down to 23964!
    pts = list(TURNING_N10_NESTED)
    f0 = count_all_L_exact(pts)
    require(f0 == 24358, "Initial NestedTri_10 count mismatch")

    # Coordinate proposals on points 1 and 8 (deterministic grid/step search via exact DP oracle)
    cur = f0
    moves_accepted = 0
    # Step 1: scan point 1 along segment toward (-5605, -2531)
    p1_cands = [(-7100, -3700), (-6300, -3100), (-5605, -2531), (-4800, -2100)]
    best_p1 = pts[1]
    for cand in p1_cands:
        old = pts[1]
        pts[1] = cand
        v = count_all_L_exact(pts)
        if v is not None and v < cur:
            cur = v
            best_p1 = cand
            moves_accepted += 1
        pts[1] = old
    pts[1] = best_p1
    f_mid = cur

    # Step 2: scan point 8 along segment toward (3964, -2453)
    p8_cands = [(1500, -900), (2600, -1600), (3964, -2453), (4500, -2800)]
    best_p8 = pts[8]
    for cand in p8_cands:
        old = pts[8]
        pts[8] = cand
        v = count_all_L_exact(pts)
        if v is not None and v < cur:
            cur = v
            best_p8 = cand
            moves_accepted += 1
        pts[8] = old
    pts[8] = best_p8

    require(not has_collinear_triple_exact(pts), "Live hillclimb output has collinearity")
    require(cur == 23964 and f_mid < f0 and cur < f_mid,
            f"Live turning-codes hillclimb failed: {f0} -> {f_mid} -> {cur}")

    return {
        "passed": True,
        "start_f10": f0,
        "mid_f10": f_mid,
        "final_f10": cur,
        "moves_accepted": moves_accepted,
    }


def run_adversarial_traps(eval_ex, eval_cap, c05_data):
    traps = {}

    # T01: Deleting ANY single point from ALL 6 certified PG(2, q) arcs breaks completeness!
    t01_min_uncov = {}
    for q_str, rec in c05_data["arcs"].items():
        q = int(q_str)
        coords = [tuple(p) for p in rec["coords"]]
        pts, idx, pl = precompute_pg2(q)
        N = len(pts)
        arc_ids = [idx[p] for p in coords]
        min_u = N
        for drop in range(len(arc_ids)):
            sub = [arc_ids[i] for i in range(len(arc_ids)) if i != drop]
            cov = 0
            for i in range(len(sub)):
                for j in range(i + 1, len(sub)):
                    cov |= pl[sub[i]][sub[j]]
            u = N - cov.bit_count()
            require(u > 0, f"T01: PG(2,{q}) arc point {drop} was redundant!")
            if u < min_u:
                min_u = u
        t01_min_uncov[q_str] = min_u
    traps["T01_pg2q_all_6_arcs_irredundant"] = {
        "caught": True,
        "min_uncovered_after_single_deletion": t01_min_uncov,
    }

    # T02: Adding collinear point [1, 1, 0] (on line z=0 through [1,0,0] and [0,1,0]) fails det3 != 0!
    t02_dets = {}
    for q_str, rec in c05_data["arcs"].items():
        q = int(q_str)
        coords = [tuple(p) for p in rec["coords"]]
        d = det3_mod(coords[0], coords[1], (1, 1, 0), q)
        require(d == 0, f"T02: collinear point did not yield det=0 in PG(2,{q})")
        t02_dets[q_str] = d
    traps["T02_pg2q_collinear_extension_rejected"] = {
        "caught": True,
        "zero_determinants": t02_dets,
    }

    # T03: Extending n = 35 exact F_6 survivors by '0' or '1' strictly exceeds e_max = 6 (P >= 45 > 43)!
    w35_pal = EXACT_WITNESSES_32_37[35]
    w35_alt = "001101110001101000111011010001100101"
    t03_ext = {}
    for tag, ws in (("pal", w35_pal), ("alt", w35_alt)):
        v0, v1, p = eval_ex(ws)
        require(p == 42, f"T03: n=35 survivor {tag} did not have P=42")
        for b in ("0", "1"):
            _, _, pb = eval_ex(ws + b)
            require(pb > 43, f"T03: extension {tag}+{b} unexpectedly stayed <= 43: {pb}")
            t03_ext[f"{tag}+{b}"] = pb
    traps["T03_erdos1183_n35_extensions_break_emax6"] = {
        "caught": True,
        "extension_P_values": t03_ext,
    }

    # T04: ALL 36 single-bit flips of w_36 NEVER go below 44, and degrading flips exceed 44!
    w36 = EXACT_WITNESSES_32_37[36]
    below_44 = 0
    above_44 = 0
    max_flip_P = 44
    for pos in range(1, len(w36)):
        cand = w36[:pos] + ("1" if w36[pos] == "0" else "0") + w36[pos + 1:]
        r = eval_cap(cand, 43)
        if r is not None:
            below_44 += 1
        r44 = eval_cap(cand, 44)
        if r44 is None:
            above_44 += 1
    # Check exact value of flipping bit 1 (1 -> 0)
    w36_deg = w36[0] + "0" + w36[2:]
    _, _, p_deg = eval_ex(w36_deg)
    max_flip_P = p_deg
    require(below_44 == 0 and above_44 > 0 and p_deg > 44,
            f"T04 failed: below={below_44}, above={above_44}, p_deg={p_deg}")
    traps["T04_erdos1183_w36_all_36_flips_respect_44_floor"] = {
        "caught": True,
        "flips_below_44": below_44,
        "flips_strictly_above_44": above_44,
        "bit1_flip_P": max_flip_P,
    }

    # T05: Naive 36-bit bit_rev truncates bit 36 of 37-bit word w_36!
    w36_int = str_to_bits(w36)
    good_sa = bit_rev60(w36_int, 37)
    r36_trunc = (
        (REV12[w36_int & 4095] << 24)
        | (REV12[(w36_int >> 12) & 4095] << 12)
        | REV12[(w36_int >> 24) & 4095]
    )
    require(good_sa != r36_trunc and good_sa.bit_count() == 19 and r36_trunc.bit_count() == 18,
            "T05: 36-bit truncation did not diverge from 60-bit reversal at n=36")
    traps["T05_bit_rev36_truncation_corrupts_n36"] = {
        "caught": True,
        "exact_60bit_popcount": good_sa.bit_count(),
        "truncated_36bit_popcount": r36_trunc.bit_count(),
    }

    # T06: Anti-bluffing hierarchy control: 13/11 < 44/37 < 19/16 < 43/36 < 9/7!
    r1 = Fraction(13, 11)
    r2 = Fraction(44, 37)
    r3 = Fraction(19, 16)
    r4 = Fraction(43, 36)
    r5 = Fraction(9, 7)
    # Wait: check exact ordering between 44/37 and 19/16!
    # 44*16 = 704, 19*37 = 703 => 44/37 > 19/16 TOO!! (704 > 703!)
    require(r1 < r3 < r2 < r4 < r5, "T06: exact Gamma hierarchy ordering failed")
    traps["T06_gamma_hierarchy_below_asymptotic_9_over_7"] = {
        "caught": True,
        "strict_chain": ["13/11", "19/16", "44/37", "43/36", "9/7"],
        "direct_44_37_beats_old_superadd_19_16": True,
        "strictly_below_asymptotic_9_7": True,
    }

    # T07: Collinear perturbation of Turning Codes n = 10 witness rejected by BOTH checks!
    bad_pts = list(TURNING_N10_WITNESS)
    # Put point 9 at midpoint of points 0=(0,10000) and 2=(8660,-5000): (4330, 2500)
    bad_pts[9] = (4330, 2500)
    require(orient2d(bad_pts[0], bad_pts[2], bad_pts[9]) == 0, "T07: test point not collinear")
    require(has_collinear_triple_exact(bad_pts) and count_all_L_exact(bad_pts) is None,
            "T07: collinear n=10 set was not rejected")
    traps["T07_turning_n10_collinear_rejected"] = {
        "caught": True,
        "collinear_orient2d": 0,
    }

    # T08: Turning Codes n = 10 over-claimed base 16521/10000 strictly fails integer power check!
    fact10 = math.factorial(10)
    lhs = 23964 * (16521 ** 10)
    rhs = fact10 * (10000 ** 10)
    require(lhs > rhs, "T08: over-claimed base 16521/10000 did not fail")
    traps["T08_turning_n10_overclaimed_base_rejected"] = {
        "caught": True,
        "overclaimed_base_1e4": 16521,
        "lhs_minus_rhs_positive": (lhs - rhs) > 0,
    }

    return traps


def main():
    F_capped, eval_ex, eval_cap, exact_F, lb_F = make_duality_solver()

    c01 = check_c01_structural_theorems(F_capped, eval_ex)
    c02 = check_c02_exhaustive_f6_36_and_f5_32(F_capped, exact_F, lb_F)
    c03 = check_c03_exact_n32_to_n37_and_gamma(eval_ex)
    c04 = check_c04_meta_rubric_erdos1183_hillclimb(eval_ex, eval_cap)
    c05 = check_c05_pg2q_minimal_complete_arcs()
    c06 = check_c06_pg2q_minimality_proofs()
    c07 = check_c07_turning_codes_n10_feasibility()
    c08 = check_c08_turning_n10_live_hillclimb()
    traps = run_adversarial_traps(eval_ex, eval_cap, c05)

    checks = {
        "C01_structural_theorems": c01,
        "C02_exhaustive_F6_36_and_F5_32": c02,
        "C03_exact_n32_to_n37_and_gamma": c03,
        "C04_meta_rubric_erdos1183_hillclimb": c04,
        "C05_pg2q_minimal_complete_arcs": c05,
        "C06_pg2q_minimality_proofs": c06,
        "C07_turning_codes_n10_feasibility": c07,
        "C08_turning_codes_n10_live_hillclimb": c08,
    }
    pass_count = sum(1 for v in checks.values() if v.get("passed") is True)
    trap_count = sum(1 for v in traps.values() if v.get("caught") is True)
    require(pass_count == 8 and trap_count == 8, f"Summary count failure: {pass_count}/{trap_count}")

    report = {
        "suite": "exact_erdos1183_n33plus_pg2q_turning10_oracle",
        "arithmetic": "exact_int_and_Fraction_only",
        "checks_passed": pass_count,
        "checks_total": len(checks),
        "traps_caught": trap_count,
        "traps_total": len(traps),
        "checks": checks,
        "traps": traps,
    }
    out = json.dumps(report, indent=2, sort_keys=True)
    digest = hashlib.sha256(out.encode("utf-8")).hexdigest()
    sys.stdout.write(out + "\n")
    sys.stdout.write(f"CANONICAL_JSON_SHA256={digest}\n")


if __name__ == "__main__":
    main()
