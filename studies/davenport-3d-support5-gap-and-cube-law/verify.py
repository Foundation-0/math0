#!/usr/bin/env python3
"""Independent exact-integer companion to the support-five gap closure and the cube law.

Exact integer arithmetic only.  Every failed check raises ValueError.
Output is deterministic and identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.

Sections
  1. Chiral ceiling tetrahedra: cofactors, ceiling identity, primitivity criterion.
  2. Diophantine exclusion: sum_i e_i v_i with sum_i e_i = 2 never lies in the box.
  3. Support-five gap on a chiral tetrahedron plus any fifth box vector (exhaustive in w).
  4. Cube law: explicit families for m = 2..40 (certified circuits); the table CUBE_TABLE
     for m = 2..13 compared with the closed-form family value cube_formula(m) and checked
     against the proved upper bound C3 - 2; exhaustive rank-3 support-4 search on [-2,2]^3
     (m = 2 only).  The table is NOT the output of a search for m >= 3.
  5. Two-dimensional support five: brute-force D3 on four boxes; 27 recorded 5-vector witnesses
     are certified in-box, zero-sum, minimal, of length D3 - 3.  This is a LOWER bound
     D5 >= D3 - 3; no upper bound for D5 is checked here.
  6. Negative controls.
"""

import sys
from math import gcd

CHECKS = [0]


def check(cond, msg):
    if not cond:
        raise ValueError(msg)
    CHECKS[0] += 1


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def cofactors(t):
    t0, t1, t2, t3 = t
    return (det3(t1, t2, t3), -det3(t0, t2, t3), det3(t0, t1, t3), -det3(t0, t1, t2))


def ceiling3(m1, m2, m3):
    return 8 * m1 * m2 * m3 + (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1)


def in_box(v, m):
    return all(-mi <= vi <= mi for vi, mi in zip(v, m))


def gcd_list(xs):
    g = 0
    for x in xs:
        g = gcd(g, x)
    return g


def egcd(a, b):
    """Return (g, u, v) with u*a + v*b = g = gcd(a, b) >= 0."""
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


def ceil_div(a, b):
    """Exact ceiling of a / b for b > 0."""
    return -((-a) // b)


def chiral_tuples(m1, m2, m3):
    """All sixteen chiral ceiling tuples (vC, vX, vY, vZ) with orientation label."""
    out = []
    for sx in (1, -1):
        for sy in (1, -1):
            for sz in (1, -1):
                plus = ((-sx * m1, sy * m2, -sz * m3), (sx * (m1 - 1), sy * m2, sz * m3),
                        (sx * m1, -sy * (m2 - 1), -sz * m3), (-sx * m1, -sy * m2, sz * (m3 - 1)))
                minus = ((-sx * m1, sy * m2, -sz * m3), (sx * (m1 - 1), -sy * m2, -sz * m3),
                         (-sx * m1, -sy * (m2 - 1), sz * m3), (sx * m1, sy * m2, sz * (m3 - 1)))
                out.append(('+', (sx, sy, sz), plus))
                out.append(('-', (sx, sy, sz), minus))
    return out


def chiral_d(m1, m2, m3):
    dx = m1 * (4 * m2 * m3 - 2 * m3 + 1)
    dy = m2 * (4 * m3 * m1 - 2 * m1 + 1)
    dz = m3 * (4 * m1 * m2 - 2 * m2 + 1)
    dc = 4 * m1 * m2 * m3 - 2 * (m1 * m2 + m2 * m3 + m3 * m1) + (m1 + m2 + m3) - 1
    return dc, dx, dy, dz


def attains(m1, m2, m3):
    a, b = 4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1
    a2, b2 = 4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1
    return gcd(a, b) == 1 or gcd(a2, b2) == 1


def kernel_basis(vs):
    """Integer basis of {x in Z^n : sum_i x_i vs[i] = 0} by unimodular column reduction."""
    n = len(vs)
    rows = [[v[k] for v in vs] for k in range(3)]
    unim = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    piv = 0
    for k in range(3):
        while True:
            nz = [j for j in range(piv, n) if rows[k][j] != 0]
            if len(nz) <= 1:
                break
            jmin = min(nz, key=lambda j: abs(rows[k][j]))
            for j in nz:
                if j != jmin:
                    q = rows[k][j] // rows[k][jmin]
                    for rr in rows:
                        rr[j] -= q * rr[jmin]
                    for uu in unim:
                        uu[j] -= q * uu[jmin]
        nz = [j for j in range(piv, n) if rows[k][j] != 0]
        if nz:
            j = nz[0]
            for rr in rows:
                rr[piv], rr[j] = rr[j], rr[piv]
            for uu in unim:
                uu[piv], uu[j] = uu[j], uu[piv]
            piv += 1
    basis = [[unim[i][j] for i in range(n)] for j in range(piv, n)]
    for b in basis:
        for k in range(3):
            check(sum(b[i] * vs[i][k] for i in range(n)) == 0, "kernel basis vector fails")
    return basis


def leq(x, y):
    return all(a <= b for a, b in zip(x, y))


# ---------------------------------------------------------------- 1. chiral tetrahedra
def section_chiral():
    boxes = [(a, b, c) for a in range(2, 7) for b in range(a, 7) for c in range(b, 8)]
    n_att = 0
    for (m1, m2, m3) in boxes:
        C = ceiling3(m1, m2, m3)
        dp = chiral_d(m1, m2, m3)
        dmn = chiral_d(m1, m3, m2)
        check(sum(dp) == C and sum(dmn) == C, "chiral weights do not sum to the ceiling")
        A, B = 4 * m2 * m3 - 2 * m3 + 1, 4 * m3 * m1 - 2 * m1 + 1
        A2, B2 = 4 * m2 * m3 - 2 * m2 + 1, 4 * m1 * m2 - 2 * m1 + 1
        check((gcd_list(dp) == 1) == (gcd(A, B) == 1), "plus primitivity criterion fails")
        check((gcd_list(dmn) == 1) == (gcd(A2, B2) == 1), "minus primitivity criterion fails")
        if attains(m1, m2, m3):
            n_att += 1
        for (lab, _s, t) in chiral_tuples(m1, m2, m3):
            check(all(in_box(v, (m1, m2, m3)) for v in t), "chiral vector outside box")
            check(len(set(t)) == 4, "chiral vectors not distinct")
            cof = cofactors(t)
            for k in range(3):
                check(sum(cof[i] * t[i][k] for i in range(4)) == 0, "Cramer relation fails")
            sg = 1 if cof[0] > 0 else -1
            pos = tuple(sg * c for c in cof)
            check(all(c > 0 for c in pos), "chiral cofactors not of one sign")
            want = dp if lab == '+' else (dmn[0], dmn[1], dmn[3], dmn[2])
            check(pos == want, "chiral cofactors differ from closed form")
    print("[1] chiral tetrahedra: %d boxes x 16 tuples, cofactors = closed forms, "
          "sum = C3, primitivity <-> gcd criterion; attaining boxes: %d" % (len(boxes), n_att))


# ---------------------------------------------------------------- 2. Diophantine exclusion
def dio_solutions(m1, m2, m3, R):
    sols = 0
    for al in range(-R, R + 1):
        for be in range(-R, R + 1):
            x = 2 * (m1 * (al + be - 1)) - al
            if not (-m1 <= x <= m1):
                continue
            for ga in range(-R, R + 1):
                y = 2 * (m2 * (be + ga - 1)) - be
                z = 2 * (m3 * (ga + al - 1)) - ga
                if -m2 <= y <= m2 and -m3 <= z <= m3:
                    sols += 1
    return sols


def section_dio():
    cnt = 0
    for m1 in range(2, 6):
        for m2 in range(2, 6):
            for m3 in range(2, 6):
                check(dio_solutions(m1, m2, m3, 12) == 0, "Diophantine exclusion fails")
                cnt += 1
    for m in range(2, 40):
        for P in range(-30, 31):
            X = m * P
            ok = ((P == 0 and X == 0) or (P >= 1 and m + 2 * P - 2 <= X)
                  or (P <= -1 and X <= -m + 2 * P + 2))
            check(ok, "coordinate bound lemma fails")
    print("[2] Diophantine exclusion: no solution in %d boxes (|alpha|,|beta|,|gamma| <= 12); "
          "coordinate lemma on 38 x 61 grid" % cnt)


# ---------------------------------------------------------------- 3. support-five gap
def gap_config(t, w):
    """Full-support minimal zero-sums on the five vectors t + (w,), grouped by w-level.

    Returns the list of (sum, multiplicity vector) of all full-support atoms with positive
    w-multiplicity.  The kernel is Z y + Z r with r the circuit on t (w-coordinate 0)."""
    vs = list(t) + [w]
    basis = kernel_basis(vs)
    check(len(basis) == 2, "kernel rank is not two")
    b1, b2 = basis
    p1, p2 = b1[4], b2[4]
    g, u, v = egcd(p1, p2)
    check(g > 0, "w-level ideal is zero")
    y = [u * b1[i] + v * b2[i] for i in range(5)]
    r = [(p2 // g) * b1[i] - (p1 // g) * b2[i] for i in range(5)]
    check(y[4] == g and r[4] == 0, "kernel normalisation fails")
    if r[0] < 0:
        r = [-x for x in r]
    check(all(r[i] > 0 for i in range(4)), "tetrahedron circuit not positive")
    # extreme ray: kappa = max_i (-y_i / r_i) = p/q in lowest terms
    best_num, best_den = -y[0], r[0]
    for i in range(1, 4):
        if (-y[i]) * best_den > best_num * r[i]:
            best_num, best_den = -y[i], r[i]
    gg = gcd(best_num, best_den)
    q = best_den // gg
    cands = []
    for lev in range(1, q + 1):
        k = max(ceil_div(-lev * y[i], r[i]) for i in range(4))
        a = [lev * y[i] + k * r[i] for i in range(5)]
        cands.append(a)
    atoms = []
    for idx, a in enumerate(cands):
        if not all(x > 0 for x in a):
            continue
        if any(leq(cands[s], a) for s in range(idx)):
            continue
        atoms.append((sum(a), a))
    return atoms


def section_gap():
    boxes = [(2, 2, 3), (2, 3, 3), (2, 2, 5)]
    total_cfg = 0
    for (m1, m2, m3) in boxes:
        check(attains(m1, m2, m3), "test box does not attain the ceiling")
        C = ceiling3(m1, m2, m3)
        pts = [(x, y, z) for x in range(-m1, m1 + 1) for y in range(-m2, m2 + 1)
               for z in range(-m3, m3 + 1)]
        best = 0
        best_w = None
        for (lab, _s, t) in chiral_tuples(m1, m2, m3):
            prim = gcd_list(cofactors(t)) == 1
            for w in pts:
                if w in t:
                    continue
                total_cfg += 1
                for (sm, a) in gap_config(t, w):
                    check(sm <= C - 2, "support-five atom exceeds C3 - 2")
                    if sm > best:
                        best, best_w = sm, (lab, t, w)
            if prim and lab == '+':
                vC, vX, vY, vZ = t
                w3 = tuple(vX[k] + vY[k] + vZ[k] for k in range(3))
                check(in_box(w3, (m1, m2, m3)), "triple sum not in box")
                sums = [sm for (sm, _a) in gap_config(t, w3)]
                check(max(sums) == C - 2, "triple-sum witness does not reach C3 - 2")
        check(best == C - 2, "maximum support-five length on tetrahedron+w is not C3 - 2")
        print("[3] box %s: C3 = %d, max full-support atom on (chiral tetrahedron + w) = %d = C3 - 2"
              % ((m1, m2, m3), C, best))
    print("[3] support-five gap: %d (tetrahedron, w) configurations, no atom of length >= C3 - 1"
          % total_cfg)


# ---------------------------------------------------------------- 5. cube law
def family_all(m):
    vs = ((-m, m - 1, -(m - 1)), (-(m - 1), -m, m), (m, -(m - 1), -m), (m, m, m))
    co = (m * (4 * m * m - 2 * m + 1), m * (2 * m - 1) ** 2,
          2 * m * (2 * m * m - 2 * m + 1), (2 * m - 1) * (2 * m * m - 2 * m + 1))
    bez = (12 * m * m - 14 * m + 6, 0, 0, -12 * m * m + 2 * m - 1)
    return vs, co, bez


def family_odd(m):
    k = (m - 1) // 2
    q = 4 * m * m - 8 * m + 5
    vs = ((-m, -(m - 2), -m), (-(m - 1), m, m), (m, -m, m - 1), (m, m, -m))
    co = (m * (4 * m * m - 2 * m + 1), 2 * m * (2 * m * m - 2 * m + 1),
          2 * m * (2 * m * m - m + 1), 4 * m ** 3 - 8 * m * m + 5 * m - 2)
    bez = (k * q - 1, 0, 1 - k * q, k)
    return vs, co, bez


def certify_circuit(vs, co, bez, box):
    check(all(in_box(v, box) for v in vs), "family vector outside box")
    check(len(set(vs)) == 4, "family vectors not distinct")
    check(all(c > 0 for c in co), "family coefficient not positive")
    check(cofactors(vs) == co, "family cofactors differ from coefficients")
    for k in range(3):
        check(sum(co[i] * vs[i][k] for i in range(4)) == 0, "family not zero-sum")
    check(sum(b * c for b, c in zip(bez, co)) == 1, "Bezout identity fails")


CUBE_TABLE = [(2, 79), (3, 316), (4, 799), (5, 1648), (6, 2927), (7, 4772), (8, 7231),
              (9, 10456), (10, 14479), (11, 19468), (12, 25439), (13, 32576)]


def cube_formula(m):
    C = ceiling3(m, m, m)
    return C - (2 * m - 1) ** 2 if m % 2 == 1 else C - 2 * m * (2 * m - 1)


def exhaustive_cube_2():
    m = 2
    pts = [(x, y, z) for x in range(-m, m + 1) for y in range(-m, m + 1)
           for z in range(-m, m + 1) if (x, y, z) != (0, 0, 0)]
    reps = [(0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2), (0, 2, 2),
            (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
    best = 0
    for v1 in reps:
        rest = [p for p in pts if p != v1]
        n = len(rest)
        for i in range(n):
            v2 = rest[i]
            c12 = (v1[1] * v2[2] - v1[2] * v2[1], v1[2] * v2[0] - v1[0] * v2[2],
                   v1[0] * v2[1] - v1[1] * v2[0])
            for j in range(i + 1, n):
                v3 = rest[j]
                d123 = c12[0] * v3[0] + c12[1] * v3[1] + c12[2] * v3[2]
                if d123 == 0:
                    continue
                c4 = -d123
                c23 = (v2[1] * v3[2] - v2[2] * v3[1], v2[2] * v3[0] - v2[0] * v3[2],
                       v2[0] * v3[1] - v2[1] * v3[0])
                c13 = (v1[1] * v3[2] - v1[2] * v3[1], v1[2] * v3[0] - v1[0] * v3[2],
                       v1[0] * v3[1] - v1[1] * v3[0])
                for kk in range(j + 1, n):
                    v4 = rest[kk]
                    c1 = c23[0] * v4[0] + c23[1] * v4[1] + c23[2] * v4[2]
                    c2 = -(c13[0] * v4[0] + c13[1] * v4[1] + c13[2] * v4[2])
                    c3 = c12[0] * v4[0] + c12[1] * v4[1] + c12[2] * v4[2]
                    if c4 > 0:
                        if c1 <= 0 or c2 <= 0 or c3 <= 0:
                            continue
                    elif c1 >= 0 or c2 >= 0 or c3 >= 0:
                        continue
                    s = abs(c1) + abs(c2) + abs(c3) + abs(c4)
                    if s <= best:
                        continue
                    L = s // gcd(gcd(c1, c2), gcd(c3, c4))
                    if L > best:
                        best = L
    return best


def section_cube():
    for m in range(2, 41):
        C = ceiling3(m, m, m)
        check(C == 16 * m ** 3 - 12 * m * m + 6 * m - 1, "cube ceiling closed form")
        check(not attains(m, m, m), "cube unexpectedly attains the ceiling")
        vs, co, bez = family_all(m)
        certify_circuit(vs, co, bez, (m, m, m))
        check(sum(co) == C - 2 * m * (2 * m - 1), "universal family length")
        check(sum(co) == 16 * m ** 3 - 16 * m * m + 8 * m - 1, "universal family closed form")
        if m % 2 == 1:
            vs, co, bez = family_odd(m)
            certify_circuit(vs, co, bez, (m, m, m))
            check(sum(co) == C - (2 * m - 1) ** 2, "odd family length")
            check(sum(co) == 16 * m ** 3 - 16 * m * m + 10 * m - 2, "odd family closed form")
    print("[4] cube families certified for m = 2..40 (cofactors = coefficients, Bezout = 1)")
    for (m, D) in CUBE_TABLE:
        check(D == cube_formula(m), "table value differs from closed-form family value")
        check(D <= ceiling3(m, m, m) - 2, "recorded maximum above proved upper bound")
    print("[4] closed-form values m = 2..13 (family formula C3 - (2m-1)^2 odd / C3 - 2m(2m-1) even) "
          "are <= C3 - 2; only m = 2 is backed by a search (see next line)")
    b2 = exhaustive_cube_2()
    check(b2 == 79, "exhaustive [-2,2]^3 rank-3 support-four maximum is not 79")
    print("[4] exhaustive rank-3 four-point search on [-2,2]^3: maximum = %d" % b2)


# ---------------------------------------------------------------- 6. two-dimensional support five
def delta2(m, n):
    best = None
    for i in range(1, 2 * m):
        for j in range(1, 2 * n):
            if gcd(i, m) == 1 and gcd(j, n) == 1 and gcd(2 * m - i, 2 * n - j) == 1:
                if best is None or i * j < best:
                    best = i * j
    return best


def d3_formula(m, n):
    return 4 * m * n - delta2(m, n)


def d3_brute(m, n):
    pts = [(x, y) for x in range(-m, m + 1) for y in range(-n, n + 1) if (x, y) != (0, 0)]
    best = 0
    N = len(pts)
    for i in range(N):
        p = pts[i]
        for j in range(i + 1, N):
            q = pts[j]
            c3 = p[0] * q[1] - p[1] * q[0]
            if c3 == 0:
                continue
            for k in range(j + 1, N):
                r = pts[k]
                c1 = q[0] * r[1] - q[1] * r[0]
                c2 = r[0] * p[1] - r[1] * p[0]
                if (c1 > 0 and c2 > 0 and c3 > 0) or (c1 < 0 and c2 < 0 and c3 < 0):
                    L = (abs(c1) + abs(c2) + abs(c3)) // gcd(gcd(c1, c2), c3)
                    if L > best:
                        best = L
    return best


def det2(p, q):
    return p[0] * q[1] - p[1] * q[0]


def is_minimal_2d(vs, co):
    """True iff no b with 0 <= b <= co, b != 0, b != co, sum b_i v_i = 0."""
    n = len(vs)
    order = sorted(range(n), key=lambda i: co[i])
    free = order[:n - 2]
    i4, i5 = order[n - 2], order[n - 1]
    D = det2(vs[i4], vs[i5])
    if D == 0:
        raise ValueError("solved pair is collinear")

    def rec(pos, b, sx, sy):
        if pos == len(free):
            # solve b4 v4 + b5 v5 = -(sx, sy)
            tx, ty = -sx, -sy
            n4 = tx * vs[i5][1] - ty * vs[i5][0]
            n5 = vs[i4][0] * ty - vs[i4][1] * tx
            if n4 % D or n5 % D:
                return True
            b4, b5 = n4 // D, n5 // D
            if not (0 <= b4 <= co[i4] and 0 <= b5 <= co[i5]):
                return True
            bb = dict(b)
            bb[i4], bb[i5] = b4, b5
            tot = sum(bb.values())
            if tot == 0 or all(bb[i] == co[i] for i in range(n)):
                return True
            return False
        i = free[pos]
        for c in range(co[i] + 1):
            b[i] = c
            if not rec(pos + 1, b, sx + c * vs[i][0], sy + c * vs[i][1]):
                return False
        del b[i]
        return True

    return rec(0, {}, 0, 0)


WALLC_TABLE = [
    (2, 2, 10, ((-2, -2), (-1, 0), (0, 2), (1, 2), (2, -1)), (3, 1, 1, 3, 2)),
    (2, 3, 20, ((-2, -3), (-1, -2), (-1, 3), (1, 1), (2, -2)), (3, 1, 8, 1, 7)),
    (2, 4, 28, ((-2, -4), (-1, -3), (-1, 4), (1, 1), (2, -3)), (4, 1, 12, 1, 10)),
    (2, 5, 35, ((-2, -5), (-1, -3), (-1, 5), (1, 2), (2, -3)), (6, 1, 14, 1, 13)),
    (2, 6, 44, ((-2, -6), (-1, -5), (-1, 6), (1, 1), (2, -5)), (6, 1, 20, 1, 16)),
    (2, 7, 52, ((-2, -7), (-1, -6), (-1, 7), (1, 1), (2, -6)), (7, 1, 24, 1, 19)),
    (2, 8, 58, ((-2, -8), (-1, -5), (-1, 8), (1, 3), (2, -5)), (10, 1, 24, 1, 22)),
    (2, 9, 68, ((-2, -9), (-1, -8), (-1, 9), (1, 1), (2, -8)), (9, 1, 32, 1, 25)),
    (2, 10, 76, ((-2, -10), (-1, -9), (-1, 10), (1, 1), (2, -9)), (10, 1, 36, 1, 28)),
    (2, 11, 83, ((-2, -11), (-1, -9), (-1, 11), (1, 2), (2, -9)), (12, 1, 38, 1, 31)),
    (2, 12, 92, ((-2, -12), (-1, -11), (-1, 12), (1, 1), (2, -11)), (12, 1, 44, 1, 34)),
    (3, 3, 31, ((-3, -3), (-2, -1), (-2, 3), (1, 2), (3, -1)), (6, 1, 10, 1, 13)),
    (3, 4, 44, ((-3, -4), (-2, -3), (-2, 4), (1, 1), (3, -3)), (5, 1, 19, 1, 18)),
    (3, 5, 56, ((-3, -5), (-2, -4), (-2, 5), (1, 1), (3, -4)), (6, 1, 25, 1, 23)),
    (3, 6, 68, ((-3, -6), (-2, -5), (-2, 6), (1, 1), (3, -5)), (7, 1, 31, 1, 28)),
    (3, 7, 80, ((-3, -7), (-2, -6), (-2, 7), (1, 1), (3, -6)), (8, 1, 37, 1, 33)),
    (3, 8, 91, ((-3, -8), (-1, -7), (-1, 8), (2, 1), (3, -7)), (16, 1, 43, 1, 30)),
    (3, 9, 104, ((-3, -9), (-2, -8), (-2, 9), (1, 1), (3, -8)), (10, 1, 49, 1, 43)),
    (3, 10, 116, ((-3, -10), (-2, -9), (-2, 10), (1, 1), (3, -9)), (11, 1, 55, 1, 48)),
    (4, 4, 58, ((-4, -4), (-3, -1), (-3, 4), (1, 3), (4, -1)), (12, 1, 18, 1, 26)),
    (4, 5, 76, ((-4, -5), (-3, -4), (-3, 5), (1, 1), (4, -4)), (7, 1, 34, 1, 33)),
    (4, 6, 92, ((-4, -6), (-3, -5), (-3, 6), (1, 1), (4, -5)), (8, 1, 42, 1, 40)),
    (4, 7, 108, ((-4, -7), (-3, -6), (-3, 7), (1, 1), (4, -6)), (9, 1, 50, 1, 47)),
    (4, 8, 124, ((-4, -8), (-3, -7), (-3, 8), (1, 1), (4, -7)), (10, 1, 58, 1, 54)),
    (5, 5, 95, ((-5, -5), (-4, -3), (-4, 5), (1, 2), (5, -3)), (12, 1, 38, 1, 43)),
    (5, 6, 116, ((-5, -6), (-4, -5), (-4, 6), (1, 1), (5, -5)), (9, 1, 53, 1, 52)),
    (6, 6, 136, ((-6, -6), (-5, -1), (-5, 6), (1, 5), (6, -1)), (30, 1, 40, 1, 64)),
]


def section_wallc():
    brute_boxes = [(2, 2), (2, 3), (2, 4), (3, 3)]
    for (m, n) in brute_boxes:
        check(d3_brute(m, n) == d3_formula(m, n), "D3 brute force differs from delta formula")
    for (m, n, D5, vs, co) in WALLC_TABLE:
        check(len(set(vs)) == 5, "witness vectors not distinct")
        check(all(-m <= v[0] <= m and -n <= v[1] <= n for v in vs), "witness outside box")
        check(all(c > 0 for c in co), "witness multiplicity not positive")
        check(sum(co) == D5, "witness length differs from recorded value")
        check(sum(c * v[0] for c, v in zip(co, vs)) == 0
              and sum(c * v[1] for c, v in zip(co, vs)) == 0, "witness not zero-sum")
        check(is_minimal_2d(vs, co), "witness not minimal")
        check(D5 == d3_formula(m, n) - 3, "witness length != D3 - 3")
    print("[5] 2D support five: D3 delta formula = brute force on %d boxes; %d recorded "
          "witnesses certified (box, distinct, zero-sum, minimal), each of length D3 - 3, "
          "i.e. lower bound D5 >= D3 - 3 (no upper bound checked)"
          % (len(brute_boxes), len(WALLC_TABLE)))


# ---------------------------------------------------------------- 7. negative controls
def section_negative():
    for m in range(2, 41, 2):
        vs, co, _bez = family_odd(m)
        check(gcd_list(co) != 1, "odd family unexpectedly primitive at even m")
    check(dio_solutions(1, 1, 1, 4) > 0, "Diophantine exclusion should fail for m = 1")
    m, n, D5, vs, co = WALLC_TABLE[0]
    bad = (co[0] + 1,) + tuple(co[1:])
    check(sum(c * v[0] for c, v in zip(bad, vs)) != 0
          or sum(c * v[1] for c, v in zip(bad, vs)) != 0, "perturbed witness still zero-sum")
    check(not is_minimal_2d(vs, tuple(2 * c for c in co)), "doubled witness reported minimal")
    vs, co, bez = family_all(3)
    raised = False
    try:
        certify_circuit(vs, tuple(2 * c for c in co), bez, (3, 3, 3))
    except ValueError:
        raised = True
    check(raised, "doubled cube circuit passed certification")
    raised = False
    try:
        certify_circuit(vs, co, bez, (2, 2, 2))
    except ValueError:
        raised = True
    check(raised, "cube circuit for m = 3 accepted in [-2,2]^3")
    for m in range(2, 13):
        check(gcd_list(chiral_d(m, m, m)) != 1, "cube chiral circuit unexpectedly primitive")
    print("[6] negative controls: odd family non-primitive at even m, m = 1 breaks the "
          "Diophantine exclusion, perturbed/doubled witnesses rejected, cube chiral circuits "
          "non-primitive")


def main():
    section_chiral()
    section_dio()
    section_gap()
    section_cube()
    section_wallc()
    section_negative()
    print("ALL CHECKS PASSED: %d" % CHECKS[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
