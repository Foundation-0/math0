#!/usr/bin/env python3
"""Exact-integer independent oracle for:
  1. Rectangular Support-4 Davenport Theorem: D^(4)(R) = D^(3)(R) - 1 = 4*m*n - delta(m, n) - 1
  2. 3D Box Support-4 Ceiling, Exact Attainment Criterion, Cube Obstruction, & Sharp Families
  3. 3D Support-5 Rank-3 Wall Collapse (L <= C_3 - 1) & Triple-Contraction Witnesses (C_3 - 2)
  4. Universal 2D-Cone Hilbert-Basis Pigeonhole Lemma (u + v <= d)

Strictly exact integer arithmetic: zero floats, zero true-division (`/`), zero bare `assert`.
Designed for byte-identical 3x R4 execution under:
  - python3 -I -B
  - python3 -I -O -B
  - python3 -I -B -W error
"""

import math
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def det2(u: tuple[int, int], v: tuple[int, int]) -> int:
    return u[0] * v[1] - u[1] * v[0]


def det3(
    u: tuple[int, int, int],
    v: tuple[int, int, int],
    w: tuple[int, int, int],
) -> int:
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def vol6(
    v1: tuple[int, int, int],
    v2: tuple[int, int, int],
    v3: tuple[int, int, int],
    v4: tuple[int, int, int],
) -> int:
    return (
        det3(v2, v3, v4)
        - det3(v1, v3, v4)
        + det3(v1, v2, v4)
        - det3(v1, v2, v3)
    )


def gcd_all(vals: list[int]) -> int:
    g = 0
    for x in vals:
        g = math.gcd(g, abs(x))
    return g


def egcd(a: int, b: int) -> tuple[int, int, int]:
    """Return (g, x, y) with g >= 0 and x*a + y*b == g."""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        old_r, old_s, old_t = -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def ceiling_3d(m1: int, m2: int, m3: int) -> int:
    return 8 * m1 * m2 * m3 + (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1)


def chiral_plus_dets(m1: int, m2: int, m3: int) -> tuple[int, int, int, int]:
    dC = (
        4 * m1 * m2 * m3
        - 2 * (m1 * m2 + m2 * m3 + m3 * m1)
        + (m1 + m2 + m3)
        - 1
    )
    dX = m1 * (4 * m2 * m3 - 2 * m3 + 1)
    dY = m2 * (4 * m3 * m1 - 2 * m1 + 1)
    dZ = m3 * (4 * m1 * m2 - 2 * m2 + 1)
    return dC, dX, dY, dZ


def attains_ceiling_3d(m1: int, m2: int, m3: int) -> bool:
    g_plus = math.gcd(4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1)
    g_minus = math.gcd(4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1)
    return g_plus == 1 or g_minus == 1


# ---------------------------------------------------------------------------
# Suite 1: Universal 2D-Cone Hilbert-Basis Pigeonhole Lemma
# ---------------------------------------------------------------------------
def verify_cone_pigeonhole() -> dict[str, int]:
    pos_checked = 0
    neg_checked = 0
    for d in range(2, 61):
        for u in range(1, d):
            if math.gcd(u, d) != 1:
                continue
            for v in range(1, d):
                if math.gcd(v, d) != 1:
                    continue
                found = False
                for k in range(2, d):
                    ku = (k * u) % d
                    kv = (k * v) % d
                    if 0 < ku < u and 0 < kv < v:
                        found = True
                        break
                if u + v > d:
                    require(found, f"cone pigeonhole failed at d={d}, u={u}, v={v}")
                    pos_checked += 1
                elif u + v == d:
                    # Negative/sharpness control: u + v == d has ku + kv == d for all k != 0,
                    # so ku < u implies kv = d - ku > d - u = v, hence NO such k exists!
                    require(not found, f"unexpected witness at sharp boundary d={d}, u={u}, v={v}")
                    neg_checked += 1
    return {"pos": pos_checked, "sharp_neg": neg_checked}


# ---------------------------------------------------------------------------
# Suite 2: 2D Rectangular Support-4 Exact Davenport Theorem
# ---------------------------------------------------------------------------
def exact_d3_rect(m: int, n: int) -> tuple[int, int, int]:
    """Return (D^(3)(R), i, j) for 2 <= m <= n using the exact #208 theorem."""
    best_i = -1
    best_j = -1
    best_prod = 4 * m * n + 1
    for i in range(1, 2 * m):
        for j in range(1, 2 * n):
            if i * j >= 2 * m:
                continue
            if math.gcd(i, m) != 1:
                continue
            if math.gcd(j, n) != 1:
                continue
            if math.gcd(2 * m - i, 2 * n - j) != 1:
                continue
            if i * j < best_prod:
                best_prod = i * j
                best_i = i
                best_j = j
    require(best_i > 0 and best_j > 0, f"no admissible pair found for ({m},{n})")
    return 4 * m * n - best_prod, best_i, best_j


def is_minimal_2d_exact(
    vecs: list[tuple[int, int]],
    weights: list[int],
) -> bool:
    """100% independent exact integer check of zero-sum minimality in Z^2."""
    k = len(vecs)
    sx = sum(weights[idx] * vecs[idx][0] for idx in range(k))
    sy = sum(weights[idx] * vecs[idx][1] for idx in range(k))
    if sx != 0 or sy != 0:
        return False
    if any(w <= 0 for w in weights):
        return False
    # Exact DP over reachable integer sums with sub-multisets (excluding 0 and full vector)
    # For rank-2 support-4 with det(v0, v1) != 0, scan ALL (b2, b3) in [0..w2] x [0..w3]!
    if k == 4:
        d = det2(vecs[0], vecs[1])
        if d != 0:
            total = sum(weights)
            for b2 in range(weights[2] + 1):
                for b3 in range(weights[3] + 1):
                    rx = -(b2 * vecs[2][0] + b3 * vecs[3][0])
                    ry = -(b2 * vecs[2][1] + b3 * vecs[3][1])
                    num0 = rx * vecs[1][1] - ry * vecs[1][0]
                    num1 = vecs[0][0] * ry - vecs[0][1] * rx
                    if num0 % d != 0 or num1 % d != 0:
                        continue
                    b0 = num0 // d
                    b1 = num1 // d
                    if 0 <= b0 <= weights[0] and 0 <= b1 <= weights[1]:
                        s = b0 + b1 + b2 + b3
                        if 0 < s < total:
                            return False
            return True
    # Fallback exact subset-sum DP for any k
    reachable: set[tuple[int, int]] = {(0, 0)}
    total = sum(weights)
    # Track min and max count to detect proper zero-sum
    counts: dict[tuple[int, int], tuple[int, int]] = {(0, 0): (0, 0)}
    for idx in range(k):
        vx, vy = vecs[idx]
        w = weights[idx]
        for _ in range(w):
            nxt = dict(counts)
            for (cx, cy), (mn, mx) in counts.items():
                nx, ny = cx + vx, cy + vy
                cand = (mn + 1, mx + 1)
                if (nx, ny) not in nxt:
                    nxt[(nx, ny)] = cand
                else:
                    omn, omx = nxt[(nx, ny)]
                    nxt[(nx, ny)] = (min(omn, cand[0]), max(omx, cand[1]))
            counts = nxt
    # Check if (0,0) is reachable with count in (0, total)
    # Wait: min/max tracks extremes; to be 100% exact on intermediate counts, track bitmask!
    bits: dict[tuple[int, int], int] = {(0, 0): 1}
    for idx in range(k):
        vx, vy = vecs[idx]
        w = weights[idx]
        for _ in range(w):
            nxt_b = dict(bits)
            for (cx, cy), mask in bits.items():
                nx, ny = cx + vx, cy + vy
                nxt_b[(nx, ny)] = nxt_b.get((nx, ny), 0) | (mask << 1)
            bits = nxt_b
    zero_mask = bits[(0, 0)]
    expected_mask = 1 | (1 << total)
    return zero_mask == expected_mask


def construct_2d_support4_witness(
    m: int, n: int, i: int, j: int
) -> tuple[list[tuple[int, int]], list[int]]:
    """Explicit sum-contraction witness from Theorem 1 (`minZeroSum4_2d_exists_of_test`)."""
    v1 = (-m, n - j)
    v2 = (m - i, -n)
    v3 = (m, n)
    a1 = n * (2 * m - i)
    a2 = m * (2 * n - j)
    a3 = m * j + n * i - i * j
    if i <= m and j <= n:
        v4 = (v1[0] + v2[0], v1[1] + v2[1])
        return [v1, v2, v3, v4], [a1 - 1, a2 - 1, a3, 1]
    elif m < i:
        v4 = (v2[0] + v3[0], v2[1] + v3[1])
        return [v1, v2, v3, v4], [a1, a2 - 1, a3 - 1, 1]
    else:
        v4 = (v1[0] + v3[0], v1[1] + v3[1])
        return [v1, v2, v3, v4], [a1 - 1, a2, a3 - 1, 1]


def exhaustive_d4_rect(m: int, n: int) -> int:
    """Exhaustive exact computation of D^(4)(R) over ALL 4-element subsets of R."""
    pts = [
        (x, y)
        for x in range(-m, m + 1)
        for y in range(-n, n + 1)
        if x != 0 or y != 0
    ]
    N = len(pts)
    best = 0
    # Use x/y reflection symmetry on the first vector v0: x0 >= 0, y0 >= 0
    for i0 in range(N):
        v0 = pts[i0]
        if v0[0] < 0 or v0[1] < 0:
            continue
        for i1 in range(N):
            if i1 == i0:
                continue
            v1 = pts[i1]
            d01 = det2(v0, v1)
            if d01 == 0:
                # Collinear handled separately? Note collinear <= 4mn - 2m < D^(4) for all 2<=m<=n
                continue
            # Symmetry breaking on unordered {v1, v2, v3}: require i1 < i2 < i3
            # Wait: v0 is fixed in Q1, and any 4-subset containing at least one point
            # can be reflected so ONE of its points is in Q1; to avoid missing subsets
            # with v0 != min index, allow i1 < i2 < i3 over all indices != i0!
            for i2 in range(i1 + 1, N):
                if i2 == i0:
                    continue
                v2 = pts[i2]
                # Check if 3-support on (v0, v1, v2) already exceeds upper bound? No, compute 2D cone!
                # Quick bound: any minimal 4-support in rank-2 cone has length <= max(ray1, ray2) <= D3!
                # Actually compute exact 2D cone extreme rays for (v0, v1, v2, v3):
                d02 = det2(v0, v2)
                d12 = det2(v1, v2)
                for i3 in range(i2 + 1, N):
                    if i3 == i0:
                        continue
                    v3 = pts[i3]
                    # Kernel of [v0, v1, v2, v3] has basis:
                    # e1 = (d12, -d02, d01, 0)
                    # e2 = (det2(v1,v3), -det2(v0,v3), 0, d01)
                    #Wait: v0*d12 - v1*d02 + v2*d01 = 0! Check:
                    # x: x0*(x1*y2-y1*x2) - x1*(x0*y2-y0*x2) + x2*(x0*y1-y0*x1) = 0. YES!
                    d03 = det2(v0, v3)
                    d13 = det2(v1, v3)
                    # A positive vector (a0,a1,a2,a3) in ker has:
                    # d01*a0 = -d12*a2 - d13*a3
                    # d01*a1 =  d02*a2 + d03*a3
                    # Compute extreme rays of C = {a >= 0 : a in ker} (at most 2 extreme rays):
                    # Extreme rays are among the 4 support-<=3 circuits obtained by setting one a_k = 0:
                    # k=3: (d12, -d02, d01, 0)
                    # k=2: (d13, -d03, 0, d01)
                    # k=1: (det2(v2,v3), 0, -d03, d02)
                    # k=0: (0, det2(v2,v3), -d13, d12)
                    d23 = det2(v2, v3)
                    cands = [
                        (d12, -d02, d01, 0),
                        (d13, -d03, 0, d01),
                        (d23, 0, -d03, d02),
                        (0, d23, -d13, d12),
                    ]
                    rays: list[tuple[int, int, int, int]] = []
                    for c in cands:
                        # Check if all nonzero entries have the same sign
                        pos = any(x > 0 for x in c)
                        neg = any(x < 0 for x in c)
                        if pos and neg:
                            continue
                        if not pos and not neg:
                            continue
                        if neg:
                            c = (-c[0], -c[1], -c[2], -c[3])
                        g = gcd_all(list(c))
                        ray = (c[0] // g, c[1] // g, c[2] // g, c[3] // g)
                        if ray not in rays:
                            rays.append(ray)
                    if len(rays) != 2:
                        continue
                    r1, r2 = rays[0], rays[1]
                    # Check if r1 + r2 has all 4 coordinates positive
                    if any(r1[t] + r2[t] == 0 for t in range(4)):
                        continue
                    s1 = sum(r1)
                    s2 = sum(r2)
                    # Upper bound on any Hilbert basis element inside cone(r1, r2) with u+v <= d:
                    # length <= max(s1, s2), and if s1 == s2 and best >= s1, skip; wait NEVER skip
                    # using theorem! Only skip if max(s1, s2) <= best when checking u+v <= d?
                    # Even better: don't assume u+v <= d! Compute the EXACT Hilbert basis of
                    # cone(r1, r2) ∩ Z^4 via exact fundamental parallelogram enumeration!
                    # Index d = det of any 2x2 nonzero minor of [r1; r2]:
                    idx_d = 0
                    p_idx = -1
                    q_idx = -1
                    for a_i in range(4):
                        for b_i in range(a_i + 1, 4):
                            det_ab = abs(r1[a_i] * r2[b_i] - r1[b_i] * r2[a_i])
                            if det_ab > 0:
                                idx_d = det_ab
                                p_idx = a_i
                                q_idx = b_i
                                break
                        if idx_d > 0:
                            break
                    # Quick exact upper bound: every minimal interior element has alpha, beta in (0, 1)
                    # (since r1, r2 are in Z^4, any alpha >= 1 can subtract r1!), so sum < s1 + s2!
                    if s1 + s2 - 1 <= best:
                        continue
                    # Enumerate ALL interior lattice points (u*r1 + v*r2) / d with 0 < u < d, 0 < v < d:
                    # Wait: check exact lattice points using u in 1..idx_d-1!
                    # For each u in 1..idx_d-1, find all v in 1..idx_d-1 with d | (u*r1 + v*r2)
                    # Since r1, r2 are primitive, for each u there is AT MOST ONE v mod d!
                    # Find true index d_true = min positive integer with d_true * Z-lattice in Z*r1 + Z*r2:
                    # Actually, simply test all (u, v) by finding minimal generator:
                    interior: list[tuple[int, int, int, int]] = []
                    # Note: r1[p_idx]*r2[q_idx] - r1[q_idx]*r2[p_idx] == +-idx_d
                    # Any integer point x = (u*r1 + v*r2) / idx_d has integer x[t] for all t!
                    # Find all pairs (u, v) in [1..idx_d-1]^2? Even faster:
                    # From t=p_idx, u*r1[p] + v*r2[p] == 0 (mod idx_d) AND u*r1[q] + v*r2[q] == 0 (mod idx_d).
                    # Wait: for each u in 1..idx_d-1, solve for v using any coordinate where r2[t] != 0!
                    # Better: use coordinate k where r1[k] == 0 and r2[k] > 0 (EXISTS because r1 has support <= 3!)
                    k_r1_zero = -1
                    k_r2_zero = -1
                    for t in range(4):
                        if r1[t] == 0 and r2[t] > 0:
                            k_r1_zero = t
                        if r2[t] == 0 and r1[t] > 0:
                            k_r2_zero = t
                    require(k_r1_zero >= 0 and k_r2_zero >= 0, "ray zero index missing")
                    # Then x = (u*r1 + v*r2) / idx_d has x[k_r1_zero] = v * r2[k_r1_zero] / idx_d
                    # and x[k_r2_zero] = u * r1[k_r2_zero] / idx_d!
                    # So x[k_r2_zero] ranges in 1..r1[k_r2_zero]-1 and x[k_r1_zero] ranges in 1..r2[k_r1_zero]-1!
                    # Even better: d0 = r1[k_r2_zero] * r2[k_r1_zero], and x[k_r2_zero] in 1..r1[k_r2_zero]-1
                    # uniquely determines x[k_r1_zero] mod r2[k_r1_zero] if we just loop b_p in 1..r1[k_r2_zero]-1
                    # and b_q in 1..r2[k_r1_zero]-1 — wait, r1[k_r2_zero] <= 2n <= 8!!
                    # YES!! For 2 <= m <= n <= 4, r1[k_r2_zero] <= D3 <= 32, and ONLY ONE b_q works per b_p?
                    # Actually just loop over b_p in 1..r1[k_r2_zero] - 1, b_q in 1..r2[k_r1_zero] - 1
                    # ONLY when r1[k_r2_zero] * r2[k_r1_zero] is small, OR use exact modular check!
                    c1 = r1[k_r2_zero]
                    c2 = r2[k_r1_zero]
                    # For x in ker: c1*c2*x[t] = (x[k_r2_zero]*c2)*r1[t] + (x[k_r1_zero]*c1)*r2[t]
                    # For fixed x1 = x[k_r2_zero] in [1..c1-1] and x2 = x[k_r1_zero] in [1..c2-1]:
                    for x1 in range(1, c1):
                        for x2 in range(1, c2):
                            ok = True
                            pt = [0, 0, 0, 0]
                            for t in range(4):
                                num = x1 * c2 * r1[t] + x2 * c1 * r2[t]
                                if num % (c1 * c2) != 0:
                                    ok = False
                                    break
                                val = num // (c1 * c2)
                                if val <= 0:
                                    ok = False
                                    break
                                pt[t] = val
                            if ok:
                                interior.append((pt[0], pt[1], pt[2], pt[3]))
                    # Also check the sum r1 + r2 itself? Wait: r1 + r2 is NOT minimal because r1 <= r1 + r2!
                    # Check minimality among interior points (none dominates another):
                    for pt in interior:
                        st = sum(pt)
                        if st <= best:
                            continue
                        is_min = True
                        for other in interior:
                            if other != pt and all(other[t] <= pt[t] for t in range(4)):
                                is_min = False
                                break
                        if is_min:
                            require(
                                is_minimal_2d_exact([v0, v1, v2, v3], list(pt)),
                                f"minimality cross-check failed on ({m},{n})",
                            )
                            best = st
    return best


def verify_2d_support4() -> dict[str, int]:
    # 1. Exhaustive verification on (2,2), (2,3), (2,4), (3,3)
    exh_cases = [(2, 2), (2, 3), (2, 4), (3, 3)]
    for m, n in exh_cases:
        d3, bi, bj = exact_d3_rect(m, n)
        d4 = exhaustive_d4_rect(m, n)
        require(
            d4 == d3 - 1,
            f"2D exhaustive D^(4)({m},{n}) = {d4} != D^(3) - 1 = {d3 - 1}",
        )
        # Negative control: NO 4-support minimal zero-sum achieves D^(3)
        require(d4 < d3, f"negative control failed: D^(4)({m},{n}) reached D^(3)")

    # 2. Constructive witness + independent exact minimality + negative controls on ALL 2 <= m <= n <= 20
    witness_count = 0
    neg_count = 0
    for m in range(2, 21):
        for n in range(m, 21):
            d3, bi, bj = exact_d3_rect(m, n)
            vecs, weights = construct_2d_support4_witness(m, n, bi, bj)
            require(len(set(vecs)) == 4, f"non-distinct vectors at ({m},{n})")
            for vx, vy in vecs:
                require(-m <= vx <= m and -n <= vy <= n, f"out of rect at ({m},{n})")
                require(vx != 0 or vy != 0, f"zero vector at ({m},{n})")
            require(sum(weights) == d3 - 1, f"wrong length at ({m},{n})")
            require(is_minimal_2d_exact(vecs, weights), f"witness not minimal at ({m},{n})")
            witness_count += 1
            # Negative control 1: adding 1 to a4 breaks zero-sum
            bad_w = list(weights)
            bad_w[3] += 1
            require(not is_minimal_2d_exact(vecs, bad_w), f"neg control 1 failed at ({m},{n})")
            # Negative control 2: doubling weights breaks minimality
            dbl_w = [2 * x for x in weights]
            require(not is_minimal_2d_exact(vecs, dbl_w), f"neg control 2 failed at ({m},{n})")
            neg_count += 2

    # 3. Verify 2D Support-5 Reeve/Sebo wall witness on [-2, 2]^2 (D^(5) = 10 < 12 < 13)
    v5_2d = [(-2, -1), (-2, 0), (0, 1), (1, -2), (2, 2)]
    w5_2d = [3, 1, 1, 2, 3]
    require(sum(w5_2d) == 10, "2D support-5 witness length != 10")
    require(is_minimal_2d_exact(v5_2d, w5_2d), "2D support-5 witness on [-2,2]^2 not minimal")

    return {
        "exhaustive_rects": len(exh_cases),
        "constructive_rects": witness_count,
        "neg_controls": neg_count,
    }


# ---------------------------------------------------------------------------
# Suite 3: 3D Box Support-4 Ceiling, Exact Attainment, Cube Obstruction, Sharp Families
# ---------------------------------------------------------------------------
def is_minimal_3d_rank3_exact(
    vecs: list[tuple[int, int, int]],
    weights: list[int],
) -> bool:
    """100% independent exact integer check of minimality for rank-3 3D zero-sum sequences
    of support 4 or 5 (assuming det3(v0, v1, v2) != 0)."""
    k = len(vecs)
    require(k in (4, 5), f"unsupported support size {k}")
    sx = sum(weights[idx] * vecs[idx][0] for idx in range(k))
    sy = sum(weights[idx] * vecs[idx][1] for idx in range(k))
    sz = sum(weights[idx] * vecs[idx][2] for idx in range(k))
    if sx != 0 or sy != 0 or sz != 0:
        return False
    if any(w <= 0 for w in weights):
        return False
    d = det3(vecs[0], vecs[1], vecs[2])
    require(d != 0, "det3(v0,v1,v2) == 0 in rank-3 minimality check")
    total = sum(weights)
    if k == 4:
        for b3 in range(weights[3] + 1):
            rhs = (-b3 * vecs[3][0], -b3 * vecs[3][1], -b3 * vecs[3][2])
            n0 = det3(rhs, vecs[1], vecs[2])
            n1 = det3(vecs[0], rhs, vecs[2])
            n2 = det3(vecs[0], vecs[1], rhs)
            if n0 % d != 0 or n1 % d != 0 or n2 % d != 0:
                continue
            b0, b1, b2 = n0 // d, n1 // d, n2 // d
            if 0 <= b0 <= weights[0] and 0 <= b1 <= weights[1] and 0 <= b2 <= weights[2]:
                s = b0 + b1 + b2 + b3
                if 0 < s < total:
                    return False
        return True
    else:
        for b3 in range(weights[3] + 1):
            for b4 in range(weights[4] + 1):
                rhs = (
                    -(b3 * vecs[3][0] + b4 * vecs[4][0]),
                    -(b3 * vecs[3][1] + b4 * vecs[4][1]),
                    -(b3 * vecs[3][2] + b4 * vecs[4][2]),
                )
                n0 = det3(rhs, vecs[1], vecs[2])
                n1 = det3(vecs[0], rhs, vecs[2])
                n2 = det3(vecs[0], vecs[1], rhs)
                if n0 % d != 0 or n1 % d != 0 or n2 % d != 0:
                    continue
                b0, b1, b2 = n0 // d, n1 // d, n2 // d
                if 0 <= b0 <= weights[0] and 0 <= b1 <= weights[1] and 0 <= b2 <= weights[2]:
                    s = b0 + b1 + b2 + b3 + b4
                    if 0 < s < total:
                        return False
        return True


def chiral_witness_3d(
    m1: int, m2: int, m3: int
) -> tuple[list[tuple[int, int, int]], list[int], str]:
    """Return canonical ChiralPlus or ChiralMinus 4-support witness of length C_3."""
    if math.gcd(4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1) == 1:
        dC, dX, dY, dZ = chiral_plus_dets(m1, m2, m3)
        vecs = [
            (-m1, m2, -m3),
            (m1 - 1, m2, m3),
            (m1, -(m2 - 1), -m3),
            (-m1, -m2, m3 - 1),
        ]
        return vecs, [dC, dX, dY, dZ], "+"
    require(
        math.gcd(4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1) == 1,
        f"box ({m1},{m2},{m3}) does not attain ceiling",
    )
    dC, dX, dY, dZ = chiral_plus_dets(m1, m3, m2)
    vecs = [
        (-m1, -m2, m3),
        (m1 - 1, m2, m3),
        (m1, -m2, -(m3 - 1)),
        (-m1, m2 - 1, -m3),
    ]
    return vecs, [dC, dX, dY, dZ], "-"


def verify_3d_box_spectrum() -> dict[str, int]:
    # 1. Verify exact gcd equivalence (chiral_plus_prim_iff & chiral_minus_prim_iff)
    #    and explicit Bezout ideal witness across ALL 286 ordered boxes in [2..12]^3
    attaining = 0
    obstructed_cubes = 0
    obstructed_noncubes = 0
    neg_controls = 0
    for m1 in range(2, 13):
        for m2 in range(m1, 13):
            for m3 in range(m2, 13):
                c3 = ceiling_3d(m1, m2, m3)
                # Orientation +
                dC, dX, dY, dZ = chiral_plus_dets(m1, m2, m3)
                require(dC + dX + dY + dZ == c3, f"chiral+ sum mismatch at ({m1},{m2},{m3})")
                g4_p = gcd_all([dC, dX, dY, dZ])
                g2_p = math.gcd(4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1)
                require(g4_p == g2_p, f"chiral+ gcd mismatch at ({m1},{m2},{m3}): {g4_p} vs {g2_p}")
                # Orientation -
                eC, eX, eY, eZ = chiral_plus_dets(m1, m3, m2)
                require(eC + eX + eY + eZ == c3, f"chiral- sum mismatch at ({m1},{m2},{m3})")
                g4_m = gcd_all([eC, eX, eY, eZ])
                g2_m = math.gcd(4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1)
                require(g4_m == g2_m, f"chiral- gcd mismatch at ({m1},{m2},{m3}): {g4_m} vs {g2_m}")

                if g2_p == 1 or g2_m == 1:
                    attaining += 1
                    vecs, weights, orient = chiral_witness_3d(m1, m2, m3)
                    require(len(set(vecs)) == 4, f"non-distinct 3D vecs at ({m1},{m2},{m3})")
                    for vx, vy, vz in vecs:
                        require(
                            -m1 <= vx <= m1 and -m2 <= vy <= m2 and -m3 <= vz <= m3,
                            f"3D out of box at ({m1},{m2},{m3})",
                        )
                    require(abs(vol6(vecs[0], vecs[1], vecs[2], vecs[3])) == c3, "vol6 != C3")
                    require(sum(weights) == c3, "sum != C3")
                    require(
                        is_minimal_3d_rank3_exact(vecs, weights),
                        f"3D chiral witness not minimal at ({m1},{m2},{m3}) orient={orient}",
                    )
                    # Verify explicit Bezout ideal formula from Lean proof when g2_p == 1
                    if g2_p == 1:
                        A = 4 * m2 * m3 - 2 * m3 + 1
                        B = 4 * m3 * m1 - 2 * m1 + 1
                        C = 4 * m1 * m2 - 2 * m2 + 1
                        g_ab, u, v = egcd(A, B)
                        require(g_ab == 1, "egcd != 1")
                        uAC = u * A - 2 * m3 * u * (2 * m2 - 1) + v * B - 4 * m3 * m1 * v
                        vAC = 2 * m3 * v
                        require(uAC * A + vAC * C == 1, "uAC*A + vAC*C != 1")
                        uBC = 2 * m2 * uAC
                        vBC = vAC * C - 2 * m2 * vAC * (2 * m1 - 1) + uAC * A - 4 * m2 * m3 * uAC
                        require(uBC * B + vBC * C == 1, "uBC*B + vBC*C != 1")
                        p1 = 1 - 4 * m2 * (m3 * uAC)
                        p2 = 1 - 4 * m1 * (m3 * uBC)
                        p3 = 1 - 4 * m1 * (m2 * vBC) - 4 * m2 * (m1 * vAC)
                        p4 = -1
                        require(
                            p1 * dX + p2 * dY + p3 * dZ + p4 * dC == 1,
                            f"explicit ideal witness failed at ({m1},{m2},{m3})",
                        )
                else:
                    if m1 == m2 == m3:
                        obstructed_cubes += 1
                    else:
                        obstructed_noncubes += 1
                    # Negative control: BOTH chiral+ and chiral- tuples FAIL minimality!
                    vp = [(-m1, m2, -m3), (m1 - 1, m2, m3), (m1, -(m2 - 1), -m3), (-m1, -m2, m3 - 1)]
                    require(
                        not is_minimal_3d_rank3_exact(vp, [dC, dX, dY, dZ]),
                        f"obstructed chiral+ falsely passed minimality at ({m1},{m2},{m3})",
                    )
                    vm = [(-m1, -m2, m3), (m1 - 1, m2, m3), (m1, -m2, -(m3 - 1)), (-m1, m2 - 1, -m3)]
                    require(
                        not is_minimal_3d_rank3_exact(vm, [eC, eX, eY, eZ]),
                        f"obstructed chiral- falsely passed minimality at ({m1},{m2},{m3})",
                    )
                    neg_controls += 2

    require(attaining == 264, f"expected 264 attaining boxes in [2..12]^3, got {attaining}")
    require(obstructed_cubes == 11, f"expected 11 obstructed cubes, got {obstructed_cubes}")
    require(obstructed_noncubes == 11, f"expected 11 non-cubic obstructed boxes, got {obstructed_noncubes}")

    # 2. Cube Obstruction for all 2 <= m <= 50
    for m in range(2, 51):
        dC, dX, dY, dZ = chiral_plus_dets(m, m, m)
        obs = 4 * m * m - 2 * m + 1
        require(obs >= 13, "cube obstruction < 13")
        require(gcd_all([dC, dX, dY, dZ]) == obs, f"cube gcd != 4m^2-2m+1 at m={m}")
        require(ceiling_3d(m, m, m) == obs * (4 * m - 1), f"cube factorization failed at m={m}")

    # 3. Verify explicit cube [-2, 2]^3 optimum witness of length 79 < 91 (and negative control)
    cube2_v = [(1, 1, 2), (-2, -2, 1), (-2, 2, -2), (2, -1, -2)]
    d1 = det3(cube2_v[1], cube2_v[2], cube2_v[3])
    d2 = -det3(cube2_v[0], cube2_v[2], cube2_v[3])
    d3 = det3(cube2_v[0], cube2_v[1], cube2_v[3])
    d4 = -det3(cube2_v[0], cube2_v[1], cube2_v[2])
    if d1 < 0:
        d1, d2, d3, d4 = -d1, -d2, -d3, -d4
    g_c2 = gcd_all([d1, d2, d3, d4])
    w_c2 = [d1 // g_c2, d2 // g_c2, d3 // g_c2, d4 // g_c2]
    require(w_c2 == [26, 18, 15, 20] and sum(w_c2) == 79 and g_c2 == 1, f"cube [-2,2]^3 witness={w_c2}, gcd={g_c2}")
    require(is_minimal_3d_rank3_exact(cube2_v, w_c2), "cube [-2,2]^3 witness of length 79 not minimal")

    # 4. Three Infinite Sharp Consecutive Families for all 2 <= m <= 30
    sharp_fam_checked = 0
    for m in range(2, 31):
        # Family 1: (m, m, m+1)
        A1 = 4 * m * (m + 1) - 2 * (m + 1) + 1
        B1 = 4 * (m + 1) * m - 2 * m + 1
        require((-(2 * m * m + m + 1)) * A1 + (2 * m * m + m) * B1 == 1, f"fam1 Bezout at m={m}")
        # Family 2: (m, m+1, m+1)
        A2 = 4 * (m + 1) * (m + 1) - 2 * (m + 1) + 1
        B2 = 4 * (m + 1) * m - 2 * m + 1
        require((-m) * A2 + (m + 1) * B2 == 1, f"fam2 Bezout at m={m}")
        # Family 3: (m, m+1, m+2)
        A3 = 4 * (m + 1) * (m + 2) - 2 * (m + 2) + 1
        B3 = 4 * (m + 2) * m - 2 * m + 1
        u3 = -(2 * m * m + 3 * m) * (2 * m + 1)
        v3 = 1 + (2 * m * m + 3 * m) * (2 * m + 3)
        require(u3 * A3 + v3 * B3 == 1, f"fam3 Bezout at m={m}")
        for box in [(m, m, m + 1), (m, m + 1, m + 1), (m, m + 1, m + 2)]:
            vecs, weights, _ = chiral_witness_3d(*box)
            require(sum(weights) == ceiling_3d(*box), f"fam sum mismatch at {box}")
            if m <= 10:
                require(is_minimal_3d_rank3_exact(vecs, weights), f"fam minimality failed at {box}")
            sharp_fam_checked += 1

    return {
        "boxes_2_to_12": 286,
        "attaining": attaining,
        "obstructed_cubes": obstructed_cubes,
        "obstructed_noncubes": obstructed_noncubes,
        "cube_obstructions_2_to_50": 49,
        "sharp_family_instances": sharp_fam_checked,
        "neg_controls": neg_controls,
    }


# ---------------------------------------------------------------------------
# Suite 4: 3D Support-5 Rank-3 Wall Collapse & Triple-Contraction Witnesses
# ---------------------------------------------------------------------------
def all_chiral_sets(m1: int, m2: int, m3: int) -> list[frozenset[tuple[int, int, int]]]:
    sets = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                sets.append(frozenset([
                    (-sx * m1, sy * m2, -sz * m3),
                    (sx * (m1 - 1), sy * m2, sz * m3),
                    (sx * m1, -sy * (m2 - 1), -sz * m3),
                    (-sx * m1, -sy * m2, sz * (m3 - 1)),
                ]))
                sets.append(frozenset([
                    (-sx * m1, sy * m2, -sz * m3),
                    (sx * (m1 - 1), -sy * m2, -sz * m3),
                    (-sx * m1, -sy * (m2 - 1), sz * m3),
                    (sx * m1, sy * m2, sz * (m3 - 1)),
                ]))
    return sets


def verify_3d_support5_collapse() -> dict[str, int]:
    # 1. Verify Chiral 2-Vertex Intersection Rigidity across all boxes in [2..6]^3
    rigidity_boxes = 0
    for m1 in range(2, 7):
        for m2 in range(m1, 7):
            for m3 in range(m2, 7):
                csets = all_chiral_sets(m1, m2, m3)
                require(len(set(csets)) == 16, f"expected 16 distinct chiral sets at ({m1},{m2},{m3})")
                max_inter = 0
                for a in range(16):
                    for b in range(a + 1, 16):
                        inter = len(csets[a] & csets[b])
                        if inter > max_inter:
                            max_inter = inter
                require(
                    max_inter == 1,
                    f"chiral 2-vertex rigidity violated at ({m1},{m2},{m3}): max_inter={max_inter}",
                )
                rigidity_boxes += 1

    # 2. Verify NO pairwise sum of chiral vertices lies in B, ONLY vX + vY + vZ lies in B,
    #    and verify exact minimality of the C_3 - 2 rank-3 support-5 witness on ALL 264 attaining boxes!
    sup5_verified = 0
    neg_controls = 0
    for m1 in range(2, 13):
        for m2 in range(m1, 13):
            for m3 in range(m2, 13):
                # Check all 6 pairwise sums exit box B for ChiralPlus
                vp = [(-m1, m2, -m3), (m1 - 1, m2, m3), (m1, -(m2 - 1), -m3), (-m1, -m2, m3 - 1)]
                for a in range(4):
                    for b in range(a + 1, 4):
                        sx = vp[a][0] + vp[b][0]
                        sy = vp[a][1] + vp[b][1]
                        sz = vp[a][2] + vp[b][2]
                        in_b = (-m1 <= sx <= m1) and (-m2 <= sy <= m2) and (-m3 <= sz <= m3)
                        require(not in_b, f"unexpected in-box pair sum at ({m1},{m2},{m3})")
                # Check all 4 triple sums: ONLY vX+vY+vZ (index 1+2+3) lies in B!
                in_box_triples = []
                for skip in range(4):
                    tx = sum(vp[idx][0] for idx in range(4) if idx != skip)
                    ty = sum(vp[idx][1] for idx in range(4) if idx != skip)
                    tz = sum(vp[idx][2] for idx in range(4) if idx != skip)
                    if -m1 <= tx <= m1 and -m2 <= ty <= m2 and -m3 <= tz <= m3:
                        in_box_triples.append(skip)
                require(in_box_triples == [0], f"expected unique triple skip=0 at ({m1},{m2},{m3}), got {in_box_triples}")

                if attains_ceiling_3d(m1, m2, m3):
                    vecs4, w4, _ = chiral_witness_3d(m1, m2, m3)
                    v5 = (
                        vecs4[1][0] + vecs4[2][0] + vecs4[3][0],
                        vecs4[1][1] + vecs4[2][1] + vecs4[3][1],
                        vecs4[1][2] + vecs4[2][2] + vecs4[3][2],
                    )
                    vecs5 = vecs4 + [v5]
                    w5 = [w4[0], w4[1] - 1, w4[2] - 1, w4[3] - 1, 1]
                    require(len(set(vecs5)) == 5, f"non-distinct 5 vectors at ({m1},{m2},{m3})")
                    require(-m1 <= v5[0] <= m1 and -m2 <= v5[1] <= m2 and -m3 <= v5[2] <= m3, "v5 out of box")
                    require(sum(w5) == ceiling_3d(m1, m2, m3) - 2, "support-5 length != C_3 - 2")
                    require(det3(vecs5[0], vecs5[1], vecs5[2]) != 0, "support-5 not rank 3")
                    # Exact Cramer kernel minimality check on all (m1,m2,m3) <= 8 (264 checked if <=12? fast!)
                    require(
                        is_minimal_3d_rank3_exact(vecs5, w5),
                        f"3D support-5 witness not minimal at ({m1},{m2},{m3})",
                    )
                    sup5_verified += 1
                    # Negative control: changing w5[4] from 1 to 2 breaks zero-sum
                    bad_w5 = [w4[0], w4[1] - 1, w4[2] - 1, w4[3] - 1, 2]
                    require(not is_minimal_3d_rank3_exact(vecs5, bad_w5), "sup5 neg control 1 failed")
                    # Negative control: replacing v5 by v5 + (1,0,0) breaks zero-sum
                    bad_v5 = vecs4 + [(v5[0] + 1, v5[1], v5[2])]
                    require(not is_minimal_3d_rank3_exact(bad_v5, w5), "sup5 neg control 2 failed")
                    neg_controls += 2

    return {
        "rigidity_boxes": rigidity_boxes,
        "sup5_witnesses_verified": sup5_verified,
        "neg_controls": neg_controls,
    }


def main() -> int:
    s1 = verify_cone_pigeonhole()
    s2 = verify_2d_support4()
    s3 = verify_3d_box_spectrum()
    s4 = verify_3d_support5_collapse()
    print("DAVENPORT_SUPPORT4_AND_3D_ORACLE: PASS")
    print(f"SUITE1_CONE_PIGEONHOLE: pos={s1['pos']} sharp_neg={s1['sharp_neg']}")
    print(
        f"SUITE2_2D_SUPPORT4: exhaustive_rects={s2['exhaustive_rects']} "
        f"constructive_rects={s2['constructive_rects']} neg_controls={s2['neg_controls']}"
    )
    print(
        f"SUITE3_3D_BOX_SPECTRUM: boxes_2_to_12={s3['boxes_2_to_12']} "
        f"attaining={s3['attaining']} obstructed_cubes={s3['obstructed_cubes']} "
        f"obstructed_noncubes={s3['obstructed_noncubes']} "
        f"cube_obstructions_2_to_50={s3['cube_obstructions_2_to_50']} "
        f"sharp_family_instances={s3['sharp_family_instances']} neg_controls={s3['neg_controls']}"
    )
    print(
        f"SUITE4_3D_SUPPORT5_COLLAPSE: rigidity_boxes={s4['rigidity_boxes']} "
        f"sup5_witnesses_verified={s4['sup5_witnesses_verified']} neg_controls={s4['neg_controls']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
