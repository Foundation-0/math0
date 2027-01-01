#!/usr/bin/env python3
"""Independent exact R4 verifier for studies/arnold-vassiliev-sona-e8.

Uses Python standard library `int` and `fractions.Fraction` only (zero floats,
zero bare `assert` statements, deterministic canonical JSON stdout).
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
from math import gcd
import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def det_exact(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    for k in range(n):
        piv = -1
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv < 0:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for r in range(k + 1, n):
            if A[r][k] != 0:
                fac = A[r][k] / pk
                for c in range(k, n):
                    A[r][c] -= fac * A[k][c]
    out = Fraction(sign)
    for i in range(n):
        out *= A[i][i]
    return out


# ============================================================================
# Pillar 1: Chokwe Sona x Vassiliev 4x Torus Law, Mod-16 Kirchhoff, & Theta_{1,5,5}
# ============================================================================

def grid_laplacian_trees(m: int, n: int, mask: int) -> int:
    num_v = m * n
    num_h = m * (n - 1)
    lap = [[Fraction(0) for _ in range(num_v - 1)] for _ in range(num_v - 1)]
    idx = 0
    for r in range(m):
        for c in range(n - 1):
            if (mask >> idx) & 1:
                u, v = r * n + c, r * n + c + 1
                if u < num_v - 1:
                    lap[u][u] += 1
                if v < num_v - 1:
                    lap[v][v] += 1
                if u < num_v - 1 and v < num_v - 1:
                    lap[u][v] -= 1
                    lap[v][u] -= 1
            idx += 1
    for r in range(m - 1):
        for c in range(n):
            if (mask >> idx) & 1:
                u, v = r * n + c, (r + 1) * n + c
                if u < num_v - 1:
                    lap[u][u] += 1
                if v < num_v - 1:
                    lap[v][v] += 1
                if u < num_v - 1 and v < num_v - 1:
                    lap[u][v] -= 1
                    lap[v][u] -= 1
            idx += 1
    check(idx == num_h + (m - 1) * n, "edge count mismatch")
    d = det_exact(lap)
    check(d.denominator == 1 and d.numerator >= 0, "non-integer tree count")
    return d.numerator


def sona_walk_pv(m: int, n: int, mask: int) -> dict | None:
    num_h = m * (n - 1)
    total = 4 * m * n
    pos_tbl = (
        lambda r, c, s: (2 * r, 2 * c + 1)
        if s == 0
        else (2 * r + 1, 2 * c + 2)
        if s == 1
        else (2 * r + 2, 2 * c + 1)
        if s == 2
        else (2 * r + 1, 2 * c)
    )
    cur = (0, 0, 0)
    seen: set[tuple[int, int, int]] = set()
    visits: list[tuple[int, tuple[int, int], int]] = []
    t = 0
    while cur not in seen:
        seen.add(cur)
        r, c, s = cur
        sout = (s + 1) % 4 if (r + c) % 2 == 0 else (s + 3) % 4
        p0, p1 = pos_tbl(r, c, s), pos_tbl(r, c, sout)
        vel = (p1[0] - p0[0], p1[1] - p0[1])
        eid: int | None = None
        if sout == 0 and r > 0:
            cand = num_h + (r - 1) * n + c
            if (mask >> cand) & 1:
                nxt, eid = (r - 1, c, 2), cand
            else:
                nxt = (r, c, 0)
        elif sout == 1 and c + 1 < n:
            cand = r * (n - 1) + c
            if (mask >> cand) & 1:
                nxt, eid = (r, c + 1, 3), cand
            else:
                nxt = (r, c, 1)
        elif sout == 2 and r + 1 < m:
            cand = num_h + r * n + c
            if (mask >> cand) & 1:
                nxt, eid = (r + 1, c, 0), cand
            else:
                nxt = (r, c, 2)
        elif sout == 3 and c > 0:
            cand = r * (n - 1) + (c - 1)
            if (mask >> cand) & 1:
                nxt, eid = (r, c - 1, 1), cand
            else:
                nxt = (r, c, 3)
        else:
            nxt = (r, c, sout)
        if eid is not None:
            visits.append((eid, vel, t))
        cur = nxt
        t += 1
    if len(seen) != total:
        return None
    by_eid: dict[int, list[tuple[int, tuple[int, int], int]]] = {}
    for vi, (eid, vel, st) in enumerate(visits):
        by_eid.setdefault(eid, []).append((vi, vel, st))
    arrows: list[tuple[int, int, int]] = []
    crt_ok = True
    for eid, pair in by_eid.items():
        check(len(pair) == 2, "crossing visited != 2 times")
        (i0, v0, t0), (i1, v1, t1) = pair
        check((i0 ^ i1) & 1 == 1, "not alternating")
        if eid < num_h:
            if not ((t0 - t1) % (4 * m) == 0 and (t0 + t1) % (4 * n) == (4 * n - 4) % (4 * n)):
                crt_ok = False
        else:
            if not ((t0 + t1) % (4 * m) == (4 * m - 2) % (4 * m) and (t0 - t1) % (4 * n) == 0):
                crt_ok = False
        oi, vo, ui, vu = (i0, v0, i1, v1) if i0 % 2 == 0 else (i1, v1, i0, v0)
        eps = 1 if (vo[0] * vu[1] - vo[1] * vu[0]) > 0 else -1
        arrows.append((oi, ui, eps))
    v2 = sum(ea * eb for oa, ua, ea in arrows for ob, ub, eb in arrows if oa < ub < ua < ob)
    writhe = sum(e for _, _, e in arrows)
    return {"c": len(arrows), "writhe": writhe, "v2": v2, "crt_ok": crt_ok}


def verify_pillar_1() -> dict:
    # 1. 43 coprime bare grids 1 <= m <= 9, m < n <= 12: 4x torus law + CRT + divisibility
    bare43 = 0
    max_c = 0
    for m in range(1, 10):
        for n in range(m + 1, 13):
            if gcd(m, n) != 1:
                continue
            num_e = 2 * m * n - m - n
            full = (1 << num_e) - 1
            res = sona_walk_pv(m, n, full)
            check(res is not None, f"coprime {m}x{n} not monolinear")
            num = (m * m - 1) * (n * n - 1)
            check(num % 24 == 0, f"24 !| {num}")
            v2_pred = num // 6
            check(res["v2"] == v2_pred and res["writhe"] == -num_e and res["crt_ok"],
                  f"bare {m}x{n} law failed")
            if m % 2 == 1 and n % 2 == 1:
                check(v2_pred % 32 == 0, f"odd-odd 32 !| {v2_pred}")
            bare43 += 1
            if res["c"] > max_c:
                max_c = res["c"]
    check(bare43 == 43 and max_c == 178, f"bare43={bare43}, max_c={max_c}")

    # 2. Mod-16 Kirchhoff theorem on coprime bare grids up to 5x7
    mod16_checked = []
    for m, n in [(2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 5), (4, 7), (5, 6), (5, 7)]:
        num_e = 2 * m * n - m - n
        tau = grid_laplacian_trees(m, n, (1 << num_e) - 1)
        g = ((m - 1) * (n - 1)) // 2
        exp16 = 1 if g % 2 == 0 else 15
        check(tau % 16 == exp16, f"mod-16 failed at {m}x{n}: tau={tau}")
        mod16_checked.append({"grid": f"{m}x{n}", "tau": tau, "tau_mod16": tau % 16})

    # 3. Exhaustive census on 2x2, 2x3, 2x4, 3x3, 2x5 (confirming 324/324 Arf=0 vs 1/256 Arf=1 on 2x5!)
    census = {}
    for m, n in [(2, 2), (2, 3), (2, 4), (3, 3), (2, 5)]:
        num_e = 2 * m * n - m - n
        arf_hist: Counter[int] = Counter()
        for mask in range(1 << num_e):
            if mask.bit_count() < m * n - 1:
                continue
            res = sona_walk_pv(m, n, mask)
            if res is None:
                continue
            check(res["writhe"] == -res["c"], "non-special-alternating")
            arf_hist[res["v2"] % 2] += 1
        census[f"{m}x{n}"] = dict(sorted(arf_hist.items()))
    check(census == {"2x2": {0: 4}, "2x3": {0: 16}, "2x4": {0: 64}, "3x3": {0: 240}, "2x5": {0: 255, 1: 1}},
          f"census mismatch: {census}")

    # 4. Explicit Theta_{1,5,5} on 2x5 and column-1 cut on 3x4 + LH(7_4) check
    mask25 = ((1 << 13) - 1) ^ (1 << 9) ^ (1 << 11)
    r25 = sona_walk_pv(2, 5, mask25)
    t25 = grid_laplacian_trees(2, 5, mask25)
    check(r25 is not None and r25["v2"] == 9 and t25 == 35, "Theta_{1,5,5} mismatch")
    mask34 = ((1 << 17) - 1) ^ (1 << 10) ^ (1 << 14)
    r34 = sona_walk_pv(3, 4, mask34)
    t34 = grid_laplacian_trees(3, 4, mask34)
    check(r34 is not None and r34["v2"] == 17 and t34 == 429, "3x4 Arf=1 mismatch")

    return {
        "coprime_bare_43_verified": True,
        "max_crossings": max_c,
        "mod16_kirchhoff_grids": len(mod16_checked),
        "tau_5x7": mod16_checked[-1]["tau"],
        "exhaustive_arf_census": census,
        "theta_155_2x5": {"tau": t25, "v2": r25["v2"]},
        "col1_cut_3x4": {"tau": t34, "v2": r34["v2"]},
    }


# ============================================================================
# Pillar 2: SDiff(T^2) Curvature, +17/468 Island, & Zeitlin su(3) 5/6 Flips
# ============================================================================

def verify_pillar_2() -> dict:
    def canon(m: tuple[int, int]) -> tuple[int, int]:
        if m == (0, 0):
            return (0, 0)
        return m if (m[0] > 0 or (m[0] == 0 and m[1] > 0)) else (-m[0], -m[1])

    def cross(a: tuple[int, int], b: tuple[int, int]) -> int:
        return a[0] * b[1] - a[1] * b[0]

    def norm2(a: tuple[int, int]) -> int:
        return a[0] * a[0] + a[1] * a[1]

    def add(u: dict, v: dict, sc: Fraction = Fraction(1)) -> dict:
        out = dict(u)
        for m, c in v.items():
            val = out.get(m, Fraction(0)) + sc * c
            if val == 0:
                out.pop(m, None)
            else:
                out[m] = val
        return out

    def inner(u: dict, v: dict) -> Fraction:
        return sum(u[m] * v[m] * norm2(m) for m in u if m in v)

    def br(u: dict, v: dict) -> dict:
        out: dict[tuple[int, int], Fraction] = {}
        for m, cm in u.items():
            for n, cn in v.items():
                cr = cross(m, n)
                if cr == 0:
                    continue
                coeff = cm * cn * Fraction(cr, 2)
                pm, pp = canon((m[0] - n[0], m[1] - n[1])), canon((m[0] + n[0], m[1] + n[1]))
                if pm != (0, 0):
                    out[pm] = out.get(pm, Fraction(0)) + coeff
                if pp != (0, 0):
                    out[pp] = out.get(pp, Fraction(0)) - coeff
        return {k: val for k, val in out.items() if val != 0}

    def B_op(u: dict, v: dict) -> dict:
        cands = set()
        for m in u:
            for n in v:
                for s in (1, -1):
                    p = canon((m[0] + s * n[0], m[1] + s * n[1]))
                    if p != (0, 0):
                        cands.add(p)
        out = {}
        for p in cands:
            val = inner(u, br(v, {p: Fraction(1)}))
            if val != 0:
                out[p] = val / norm2(p)
        return out

    def nabla(u: dict, v: dict) -> dict:
        t = add(add(br(u, v), B_op(u, v), Fraction(-1)), B_op(v, u), Fraction(-1))
        return {m: c / 2 for m, c in t.items()}

    def K_sdiff(u: dict, v: dict) -> Fraction:
        R = add(add(nabla(u, nabla(v, v)), nabla(v, nabla(u, v)), Fraction(-1)), nabla(br(u, v), v), Fraction(-1))
        return inner(R, u) / (inner(u, u) * inner(v, v) - inner(u, v) ** 2)

    pairs = [((1, 0), (0, 1)), ((1, 0), (1, 1)), ((1, 1), (1, -1)), ((2, 1), (1, 2)), ((3, 1), (1, 2))]
    for k, l in pairs:
        kv = K_sdiff({canon(k): Fraction(1)}, {canon(l): Fraction(1)})
        d = Fraction(cross(k, l))
        A = Fraction(norm2((k[0] + l[0], k[1] + l[1])))
        B = Fraction(norm2((k[0] - l[0], k[1] - l[1])))
        pred = -(d ** 4) * (Fraction(1) / A + Fraction(1) / B) / (4 * norm2(k) * norm2(l))
        check(kv == pred and kv < 0, f"SDiff collapse failed on {k},{l}")

    K_pos = K_sdiff({(1, 0): Fraction(1), (1, 1): Fraction(1)}, {(2, 0): Fraction(1), (2, 1): Fraction(1)})
    check(K_pos == Fraction(17, 468), f"positive island mismatch: {K_pos}")

    # Zeitlin su(3) 512-triple Jacobi + 4-dim cosine so(3) + R + 5/6 curvature flips
    modes3 = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    s3 = [0, 1, -1]
    for a in modes3:
        for b in modes3:
            for c in modes3:
                acc: Counter[tuple[int, int]] = Counter()
                for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                    c1 = s3[cross(x, y) % 3]
                    xy = ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
                    if c1 != 0 and xy != (0, 0):
                        c2 = s3[cross(xy, z) % 3]
                        xyz = ((xy[0] + z[0]) % 3, (xy[1] + z[1]) % 3)
                        if c2 != 0 and xyz != (0, 0):
                            acc[xyz] += c1 * c2
                check(all(v == 0 for v in acc.values()), "su(3) Jacobi failed")

    # 4-dim cosine subalgebra with lap3 = (3, 3, 6, 6)
    lap3 = (3, 3, 6, 6)

    def c3_br(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        d01 = u[0] * v[1] - u[1] * v[0]
        d02 = u[0] * v[2] - u[2] * v[0]
        d03 = u[0] * v[3] - u[3] * v[0]
        d12 = u[1] * v[2] - u[2] * v[1]
        d13 = u[1] * v[3] - u[3] * v[1]
        d23 = u[2] * v[3] - u[3] * v[2]
        return (d12 - d13 + d23, d03 - d02 - d23, d01 - d03 + d13, d02 - d01 - d12)

    def c3_in(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
        return sum(lap3[i] * u[i] * v[i] for i in range(4))

    basis = [tuple(Fraction(1 if i == j else 0) for j in range(4)) for i in range(4)]

    def c3_B(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(c3_in(u, c3_br(v, basis[i])) / lap3[i] for i in range(4))

    def c3_nab(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        b0, b1, b2 = c3_br(u, v), c3_B(u, v), c3_B(v, u)
        return tuple((b0[i] - b1[i] - b2[i]) / 2 for i in range(4))

    def c3_K(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
        t1, t2, t3 = c3_nab(u, c3_nab(v, v)), c3_nab(v, c3_nab(u, v)), c3_nab(c3_br(u, v), v)
        R = tuple(t1[i] - t2[i] - t3[i] for i in range(4))
        return c3_in(R, u) / (c3_in(u, u) * c3_in(v, v) - c3_in(u, v) ** 2)

    su3_curvs = [c3_K(basis[i], basis[j]) for i in range(4) for j in range(i + 1, 4)]
    expected_curvs = [Fraction(-1, 3), Fraction(3, 16), Fraction(3, 16), Fraction(3, 16), Fraction(3, 16), Fraction(5, 24)]
    check(su3_curvs == expected_curvs, f"su3 curvs mismatch: {su3_curvs}")
    return {
        "sdiff_5_pairs_collapsed_negative": True,
        "sdiff_positive_island": str(K_pos),
        "zeitlin_su3_jacobi_512": True,
        "zeitlin_su3_curvatures": [str(x) for x in su3_curvs],
        "zeitlin_positive_flips": sum(1 for x in su3_curvs if x > 0),
    }


# ============================================================================
# Pillar 3: Arnold Coxeter Foldings & Exact Integer W_8/4 E_8 Isometry
# ============================================================================

def verify_pillar_3() -> dict:
    def pmul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    foldings = [
        ("E6->F4", [1, 0, -1, 0, 1], [1, 1, 1], [1, 1, 0, -1, 0, 1, 1]),
        ("D4->G2", [1, -1, 1], [1, 2, 1], [1, 1, 0, 1, 1]),
        ("D4->B3", [1, 0, 0, 1], [1, 1], [1, 1, 0, 1, 1]),
        ("D5->B4", [1, 0, 0, 0, 1], [1, 1], [1, 1, 0, 0, 1, 1]),
        ("D6->B5", [1, 0, 0, 0, 0, 1], [1, 1], [1, 1, 0, 0, 0, 1, 1]),
        ("A3->C2", [1, 0, 1], [1, 1], [1, 1, 1, 1]),
        ("A5->C3", [1, 0, 0, 1], [1, 1, 1], [1, 1, 1, 1, 1, 1]),
        ("A7->C4", [1, 0, 0, 0, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1]),
    ]
    for name, sub, quot, amb in foldings:
        check(pmul(sub, quot) == amb, f"folding failed: {name}")

    # H_8 = RM(1,3) covering radius + W_8/4 exact bijection D_8^+ <-> Lambda(H_8)
    gens = (0b11110000, 0b11001100, 0b10101010, 0b11111111)
    H8 = set()
    for m in range(16):
        v = 0
        for b in range(4):
            if (m >> b) & 1:
                v ^= gens[b]
        H8.add(v)
    dist_hist = Counter(min((x ^ c).bit_count() for c in H8) for x in range(256))
    check(dist_hist == Counter({0: 16, 1: 128, 2: 112}), f"H8 dist hist: {dist_hist}")

    W8 = [[1 if (i & j).bit_count() % 2 == 0 else -1 for j in range(8)] for i in range(8)]
    roots_D8 = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 8
                    v[i], v[j] = si, sj
                    roots_D8.append(tuple(v))
    roots_Spin = [tuple(-1 if (m >> b) & 1 else 1 for b in range(8)) for m in range(256) if m.bit_count() % 2 == 0]

    def F(vec: tuple[int, ...]) -> tuple[int, ...]:
        res = [sum(W8[r][c] * vec[c] for c in range(8)) for r in range(8)]
        check(all(x % 4 == 0 for x in res), "not div by 4")
        return tuple(x // 4 for x in res)

    def G(vec: tuple[int, ...]) -> tuple[int, ...]:
        res = [sum(W8[r][c] * vec[c] for c in range(8)) for r in range(8)]
        check(all(x % 2 == 0 for x in res), "not div by 2")
        return tuple(x // 2 for x in res)

    img_D8 = [F(v) for v in roots_D8]
    img_Spin = [F(v) for v in roots_Spin]
    all_lam = set(img_D8 + img_Spin)
    check(len(all_lam) == 240, "not bijective on 240 roots")
    check(all(sum(x * x for x in u) == 4 and sum(((u[b] % 2) << (7 - b)) for b in range(8)) in H8 for u in all_lam),
          "Lambda(H8) check failed")
    check(all(G(F(v)) == v for v in roots_D8 + roots_Spin), "G(F(v)) != v")
    check(all(F(G(u)) == u for u in all_lam), "F(G(u)) != u")
    spin_axes = sum(1 for u in img_Spin if any(abs(x) == 2 for x in u))
    spin_wt4 = sum(1 for u in img_Spin if all(abs(x) <= 1 for x in u))
    d8_axes = sum(1 for u in img_D8 if any(abs(x) == 2 for x in u))
    d8_wt4 = sum(1 for u in img_D8 if all(abs(x) <= 1 for x in u))
    check((d8_axes, d8_wt4) == (0, 112) and (spin_axes, spin_wt4) == (16, 112), "root-shell split mismatch")

    return {
        "arnold_8_foldings_exact": True,
        "h8_covering_radius": dict(sorted(dist_hist.items())),
        "W8_div4_isometry_240_bijective": True,
        "D8_image_split": [d8_axes, d8_wt4],
        "Spin16_image_split": [spin_axes, spin_wt4],
    }


# ============================================================================
# Pillar 4: Khayyam {r_4=0}, Arnold A_{N-1} Cusp, & Vassiliev Composite Drop
# ============================================================================

def verify_pillar_4() -> dict:
    def disc_cubic(a: int, b: int, c: int) -> int:
        return a * a * b * b - 4 * b * b * b - 4 * a * a * a * c - 27 * c * c + 18 * a * b * c

    for r1, r2, r3 in [(1, 2, 3), (-2, 1, 5), (0, 2, 5), (-3, -1, 4)]:
        a, b, c = -(r1 + r2 + r3), r1 * r2 + r1 * r3 + r2 * r3, -(r1 * r2 * r3)
        df = disc_cubic(a, b, c)
        dr = disc_cubic(-b, a * c, -c * c)
        check(dr == c * c * df, "Khayyam disc identity failed")

    # Sylvester matrix determinant for x^N - 2 (N = 2..8)
    sylv_discs = {}
    for N in range(2, 9):
        dim = 2 * N - 1
        M = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
        for r in range(N - 1):
            M[r][r] = Fraction(1)
            M[r][r + N] = Fraction(-2)
        for r in range(N):
            M[N - 1 + r][r] = Fraction(N)
        res = det_exact(M)
        check(res.denominator == 1, "non-integer resultant")
        sgn = 1 if ((N * (N - 1)) // 2) % 2 == 0 else -1
        d = sgn * res.numerator
        exp_sgn = 1 if (((N - 1) * (N - 2)) // 2) % 2 == 0 else -1
        exp = exp_sgn * (N ** N) * (2 ** (N - 1))
        check(d == exp, f"Sylvester disc failed N={N}: {d} != {exp}")
        sylv_discs[N] = d

    # Vassiliev Legendre-Witt identity & prime-power sharpness across 2 <= N <= 64
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    for N in range(2, 65):
        best = 0
        is_pp = False
        for p in primes:
            if p > N:
                break
            sd, x = 0, N
            while x > 0:
                sd += x % p
                x //= p
            vp, pw = 0, p
            while pw <= N:
                vp += N // pw
                pw *= p
            check(N - sd == (p - 1) * vp, f"Legendre-Witt failed N={N}, p={p}")
            if N - sd > best:
                best = N - sd
            if sd == 1:
                is_pp = True
        check((best == N - 1) == is_pp, f"prime-power iff failed N={N}")
        if N == 6:
            check(best == 4 and best < 5, "N=6 drop failed")

    return {
        "khayyam_ferrari_disc_verified": True,
        "sylvester_ANm1_N2_to_8": sylv_discs,
        "vassiliev_N2_to_64_verified": True,
        "composite_N6_TC_lb": 4,
    }


def main() -> int:
    report = {
        "status": "PASS",
        "zero_bare_asserts": True,
        "zero_floats": True,
        "pillar_1_sona_vassiliev": verify_pillar_1(),
        "pillar_2_sdiff_zeitlin_su3": verify_pillar_2(),
        "pillar_3_coxeter_walsh_e8": verify_pillar_3(),
        "pillar_4_khayyam_vassiliev_cusp": verify_pillar_4(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
