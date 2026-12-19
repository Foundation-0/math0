#!/usr/bin/env python3
"""Exact-arithmetic cross-check and negative-control suite for Hilbert-Book signed-inertia theorems.

Verifies exact algebraic identities, integer thresholds, explicit witness matrices (over Q, and
over Q(sqrt r) for the sub-3r block construction), negative controls and falsifiers, without
relying on Python's assert statement (safe under -O, -I, -B, -W error).

This is a cross-check, not an independent proof: the sharp minima n_min(1..7) and the lower
barriers rest on the kernel-checked Lean development. Here the upper side is tested by exact
witnesses (tilted family for r = 3..7 at n = n_min; block construction for r = 19, 20, 22, 23),
while the lower side is covered only by the integer inequalities (n-3)^2 <= 64r < (n-2)^2.
"""
from fractions import Fraction
import math
import sys


class Verifier:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.details: list[str] = []

    def check(self, cond: bool, label: str) -> None:
        if cond:
            self.passed += 1
        else:
            self.failed += 1
            self.details.append(f"FAIL: {label}")


def det_exact(mat: list[list[Fraction]]) -> Fraction:
    """Exact Bareiss/Gaussian determinant over Q."""
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    sign = Fraction(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if a[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        for i in range(k + 1, n):
            factor = a[i][k] / a[k][k]
            for j in range(k, n):
                a[i][j] -= factor * a[k][j]
    prod = sign
    for k in range(n):
        prod *= a[k][k]
    return prod


def star_schur_q(h: Fraction, c: list[Fraction], d: list[Fraction]) -> Fraction:
    n = len(c)
    k = Fraction(n - 2)
    dot = sum(ci * di for ci, di in zip(c, d))
    sc = sum(c)
    sd = sum(d)
    return h - dot / 2 + (sc * sd) / (2 * k)


def ldl_inertia_q(mat: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact inertia (pos, neg, zero) for a symmetric Q matrix via congruence elimination."""
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    pos = neg = zero = 0
    i = 0
    while i < n:
        piv = None
        for r in range(i, n):
            if a[r][r] != 0:
                piv = r
                break
        if piv is not None:
            if piv != i:
                a[i], a[piv] = a[piv], a[i]
                for r in range(n):
                    a[r][i], a[r][piv] = a[r][piv], a[r][i]
            d = a[i][i]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                f = a[r][i] / d
                for c in range(i + 1, n):
                    a[r][c] -= f * a[i][c]
            # Every trailing row needs the entire original pivot row.
            for r in range(i + 1, n):
                a[r][i] = a[i][r] = Fraction(0)
            i += 1
        else:
            # Find off-diagonal nonzero entry for 2x2 hyperbolic pivot
            pair = None
            for r in range(i, n):
                for c in range(r + 1, n):
                    if a[r][c] != 0:
                        pair = (r, c)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += n - i
                break
            r0, c0 = pair
            if r0 != i:
                a[i], a[r0] = a[r0], a[i]
                for k in range(n):
                    a[k][i], a[k][r0] = a[k][r0], a[k][i]
                if c0 == i:
                    c0 = r0
            if c0 != i + 1:
                a[i + 1], a[c0] = a[c0], a[i + 1]
                for k in range(n):
                    a[k][i + 1], a[k][c0] = a[k][c0], a[k][i + 1]
            # 2x2 block [[0, b], [b, 0]] has inertia (1, 1, 0)
            b = a[i][i + 1]
            pos += 1
            neg += 1
            for r in range(i + 2, n):
                u = a[r][i] / b
                v = a[r][i + 1] / b
                for c in range(i + 2, n):
                    a[r][c] -= u * a[i + 1][c] + v * a[i][c]
            # Defer clearing both pivot rows until the complete rank-two update.
            for r in range(i + 2, n):
                a[r][i] = a[i][r] = Fraction(0)
                a[r][i + 1] = a[i + 1][r] = Fraction(0)
            i += 2
    return (pos, neg, zero)


class QS:
    """Exact element a + b*sqrt(R) of Q(sqrt R); R is a fixed non-square positive integer."""

    R = 2
    __slots__ = ("a", "b")

    def __init__(self, a, b=0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, QS) else QS(o)
        return QS(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return QS(-self.a, -self.b)

    def __sub__(self, o):
        o = o if isinstance(o, QS) else QS(o)
        return QS(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = o if isinstance(o, QS) else QS(o)
        return QS(self.a * o.a + QS.R * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        n = self.a * self.a - QS.R * self.b * self.b
        return QS(self.a / n, -self.b / n)

    def sign(self) -> int:
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 0 if (a == 0 and b == 0) else 1
        if a <= 0 and b <= 0:
            return -1
        d = a * a - QS.R * b * b  # nonzero for non-square R and (a, b) != (0, 0)
        return (1 if a > 0 else -1) if d > 0 else (1 if b > 0 else -1)


def block_construction_residual(m: int, t: int):
    """Exact Schur form (over Q(sqrt r)) of the sub-3r block construction with r = 3m + t.

    Mirrors `blockMatrix` in lean/TiltedSharp.lean: m blocks of the 8-row (5,12,13) block,
    t one-coordinate blocks of three rows, and five arms with every entry -1/sqrt(r).
    Returns (residual, rows_ok, arm_count).
    """
    r = 3 * m + t
    QS.R = r
    b3 = [[-1, 0, 0], [-1, 0, 0], [0, -1, 0], [0, -1, 0], [0, 0, -1],
          [Fraction(-5, 13), 0, Fraction(-12, 13)], [0, Fraction(-5, 13), Fraction(-12, 13)],
          [Fraction(-6, 13), Fraction(-6, 13), 0]]
    b1 = [Fraction(-1), Fraction(-1), Fraction(-11, 13)]
    rows = []  # (rational part per coordinate, coefficient of sqrt r applied to every coordinate)
    for b in range(m):
        for row in b3:
            vec = [Fraction(0)] * r
            for j in range(3):
                vec[3 * b + j] = Fraction(row[j])
            rows.append((vec, Fraction(0)))
    for c in range(t):
        for x in b1:
            vec = [Fraction(0)] * r
            vec[3 * m + c] = x
            rows.append((vec, Fraction(0)))
    for _ in range(5):
        rows.append(([Fraction(0)] * r, Fraction(-1, r)))  # entry -1/sqrt(r) = -(1/r) sqrt(r)
    # row constraints: entries <= 0 and squared norm <= 1 (a sqrt-row has norm^2 = r * (c^2 * r))
    rows_ok = all(
        all(x <= 0 for x in vec) and irr <= 0
        and sum(x * x for x in vec) + r * irr * irr * r <= 1
        for vec, irr in rows)
    n = len(rows)
    k = n - 2
    ent = [[QS(rows[i][0][j], rows[i][1]) for j in range(r)] for i in range(n)]
    colsum = [sum((ent[i][j] for i in range(n)), QS(0)) for j in range(r)]
    gram = [[sum((ent[i][a] * ent[i][b2] for i in range(n)), QS(0)) for b2 in range(r)]
            for a in range(r)]
    half, inv2k = Fraction(1, 2), Fraction(1, 2 * k)
    resid = [[QS(int(a == b2)) - gram[a][b2] * half + colsum[a] * colsum[b2] * inv2k
              for b2 in range(r)] for a in range(r)]
    return resid, rows_ok, n


def negative_definite_qs(mat) -> bool:
    """Exact test that a symmetric matrix over Q(sqrt R) is negative definite (LDL, all pivots < 0)."""
    n = len(mat)
    a = [[-x for x in row] for row in mat]
    for i in range(n):
        piv = a[i][i]
        if piv.sign() <= 0:
            return False
        pinv = piv.inv()
        for j in range(i + 1, n):
            f = a[j][i] * pinv
            for c in range(i + 1, n):
                a[j][c] = a[j][c] - f * a[i][c]
    return True


def tilted_witness_inertia(r: int, n: int, t: Fraction):
    """Exact inertia of the Schur form of the tilted witness: two axis rows per coordinate,
    r tilted rows with rational unit-norm entries (b, c), and n - 3r zero rows."""
    scale = 1 + (r - 1) * t * t
    b, c = (1 - (r - 1) * t * t) / scale, 2 * t / scale
    rows = [[Fraction(-int(i == j)) for j in range(r)] for i in range(r) for _ in range(2)]
    rows.extend([-(b if i == j else c) for j in range(r)] for i in range(r))
    rows.extend([Fraction(0)] * r for _ in range(n - 3 * r))
    cols = list(zip(*rows))
    resid = [[star_schur_q(Fraction(int(i == j)), cols[i], cols[j]) for j in range(r)]
             for i in range(r)]
    ok_rows = (len(rows) == n and b >= 0 and c >= 0 and all(
        max(row) <= 0 and sum(x * x for x in row) <= 1 for row in rows))
    return ldl_inertia_q(resid), ok_rows


def main() -> int:
    v = Verifier()
    v.check(ldl_inertia_q([[1,1,1],[1,2,2],[1,2,2]]) == (2,0,1),
            "PSD with repeated rows, one-dimensional pivot")
    v.check(ldl_inertia_q([[0,1,1,1],[1,0,1,1],[1,1,3,3],[1,1,3,3]]) == (2,1,1),
            "Repeated rows after a two-dimensional pivot")

    # 1. Exact pivot remainder identity & n=10 -> 11 sharp threshold (Q)
    c10_zero = [Fraction(0)] * 6 + [Fraction(-1)] * 4
    v.check(star_schur_q(Fraction(1), c10_zero, c10_zero) == 0, "n=10 exact zero witness (6 zeros, 4 -1s)")
    c10_ray = [Fraction(1)] + [Fraction(-1)] * 9
    v.check(star_schur_q(Fraction(1), c10_ray, c10_ray) == 0, "n=10 exact star-column zero witness")
    c11_neg = [Fraction(0)] * 6 + [Fraction(-1)] * 5
    v.check(star_schur_q(Fraction(1), c11_neg, c11_neg) == Fraction(-1, 9), "n=11 exact -1/9 witness")

    # Test pivot_remainder identity on five exact Q vectors (both with and without positive entry)
    test_vecs = [
        (3, Fraction(2), [Fraction(1, 2), Fraction(-1), Fraction(-3, 2)]),
        (4, Fraction(3), [Fraction(1), Fraction(-2), Fraction(-2), Fraction(-5, 2)]),
        (7, Fraction(1), [Fraction(1, 3), Fraction(-1, 2), Fraction(-2, 3), Fraction(-1), Fraction(-1, 3), Fraction(-4, 5), Fraction(-1)]),
        (10, Fraction(1), [Fraction(0), Fraction(-1, 2), Fraction(-1, 3), Fraction(-2, 3), Fraction(-1), Fraction(0), Fraction(-1, 4), Fraction(-3, 4), Fraction(-1, 5), Fraction(-4, 5)]),
        (11, Fraction(1), c11_neg),
    ]
    for n, R, c in test_vecs:
        k = Fraction(n - 2)
        s = star_schur_q(R * R, c, c)
        pos_idx = [i for i, x in enumerate(c) if x > 0]
        if pos_idx:
            j = pos_idx[0]
            a = c[j]
            d = [Fraction(0) if i == j else -c[i] - a for i in range(n)]
        else:
            a = Fraction(0)
            d = [-x for x in c]
        L = R - a
        T = sum(d)
        rhs = k * ((8 - k) * L * L + 16 * a * L) + (2 * T - k * L) ** 2 + 4 * k * sum(di * (L - di) for di in d)
        v.check(8 * k * s == rhs, f"pivot_remainder exact Q n={n}")
        if n <= 10:
            v.check(s >= 0, f"n={n} <= 10 nonneg pivot")

    # 2. Exact n-prime star determinant, inverse, and inertia (n = 3..14)
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    for n in [3, 4, 5, 10, 11, 14]:
        # Use exact rational proxies for arm lengths (e.g. p_i / (p_i + 1) > 0, or integer primes)
        ell = [Fraction(primes[i], i + 1) for i in range(n)]
        G = [
            [ell[i] * ell[i] if i == j else -ell[i] * ell[j] for j in range(n)]
            for i in range(n)
        ]
        prod_sq = Fraction(1)
        for li in ell:
            prod_sq *= li * li
        expected_det = Fraction(2 - n) * (Fraction(2) ** (n - 1)) * prod_sq
        v.check(det_exact(G) == expected_det, f"starKernel det exact n={n}")
        v.check(ldl_inertia_q(G) == (n - 1, 1, 0), f"starKernel Lorentzian inertia ({n-1},1,0)")
        # Verify explicit inverse G_inv * G = I
        k = Fraction(n - 2)
        Ginv = [
            [(Fraction(1, 2) if i == j else Fraction(0)) / (ell[i] * ell[j]) - Fraction(1) / (2 * k * ell[i] * ell[j]) for j in range(n)]
            for i in range(n)
        ]
        id_ok = True
        for i in range(n):
            for j in range(n):
                val = sum(G[i][m] * Ginv[m][j] for m in range(n))
                if val != (Fraction(1) if i == j else Fraction(0)):
                    id_ok = False
        v.check(id_ok, f"starKernel exact inverse n={n}")

    # 3. Exact Pythagorean (3,4,5) 14-arm star: S = -(1/25) I_2, degree-2 inverse Pick & Four-Way Inertia!
    def py_corr(x0: Fraction, x1: Fraction) -> list[Fraction]:
        a, b = -x0, -x1
        u = (4 * a + 3 * b) / 5
        w = (3 * a + 4 * b) / 5
        return [a, a, b, b, u, u, w, w] + [Fraction(0)] * 6

    for x, y in [
        ((Fraction(1), Fraction(0)), (Fraction(1), Fraction(0))),
        ((Fraction(0), Fraction(1)), (Fraction(0), Fraction(1))),
        ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))),
        ((Fraction(3, 7), Fraction(5, 11)), (Fraction(2, 5), Fraction(9, 13))),
    ]:
        h = x[0] * y[0] + x[1] * y[1]
        s = star_schur_q(h, py_corr(*x), py_corr(*y))
        v.check(s == -h / 25, f"fourteen bilinear S = -(1/25) x.y on {x},{y}")

    # Exact degree-2 inverse Pick realization (including REPEATED distance d = e = 2!)
    for (d, e), (u0, u1) in [
        ((Fraction(1, 2), Fraction(2)), (Fraction(3), Fraction(5))),
        ((Fraction(2), Fraction(2)), (Fraction(3), Fraction(7, 2))),  # repeated multiplicity!
        ((Fraction(1, 3), Fraction(3, 2)), (Fraction(2), Fraction(4))),
    ]:
        # Pairwise products cancel both normalizing square roots.
        for x in (u0,u1):
            for y in (u0,u1):
                first = 2*d / ((x-d)*(y-d))
                prefactor = ((x+d)*(y+d)) / ((x-d)*(y-d))
                second = 2*e*prefactor / ((x-e)*(y-e))
                product = prefactor * ((x+e)*(y+e)) / ((x-e)*(y-e))
                v.check((1-product)/(x+y) == -(first+second), f"Inverse Pick cocycle {d,e,x,y}")

    # Exact Q bordered 16x16 matrix for (2d, 2e) = (1, 4) -> d=1/2, e=2 (and repeated d=e=2 -> 2d=2e=4!)
    for label, (d, sd, e, se), (u0, u1) in [
        ("distinct_d1/2_e2", (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(2)), (Fraction(3), Fraction(5))),
        ("repeated_d2_e2", (Fraction(2), Fraction(2), Fraction(2), Fraction(2)), (Fraction(3), Fraction(7))),
    ]:
        us = [u0, u1]
        # Exact rational features F_{ij}
        F = [
            [sd / (u - d), se * (u + d) / ((u - d) * (u - e))]
            for u in us
        ]
        # Verify Cauchy-Blaschke-Vandermonde determinant formula!
        det_F = det_exact(F)
        num = sd * se * (-d - e) * (u1 - u0)
        den = (u0 - d) * (u0 - e) * (u1 - d) * (u1 - e)
        v.check(det_F == num / den and det_F != 0, f"PickDet exact formula ({label})")

        # Inverse Blaschke product B(u)^{-1} = ((u+d)/(u-d))*((u+e)/(u-e))
        def invB(u: Fraction) -> Fraction:
            return ((u + d) / (u - d)) * ((u + e) / (u - e))

        # Scaled test vectors y_i = 5 * F[i]
        Y = [[5 * F[i][0], 5 * F[i][1]] for i in range(2)]
        # Build exact 16x16 weighted bordered matrix with prime-like positive weights l_a
        ell14 = [Fraction(primes[a], a + 2) for a in range(14)]
        C = [py_corr(Y[0][0], Y[0][1]), py_corr(Y[1][0], Y[1][1])]  # 2 x 14
        H = [[Y[i][0] * Y[j][0] + Y[i][1] * Y[j][1] for j in range(2)] for i in range(2)]
        K_pick = [[(1 - invB(us[i]) * invB(us[j])) / (us[i] + us[j]) for j in range(2)] for i in range(2)]

        # Check entrywise Schur == Pick
        for i in range(2):
            for j in range(2):
                s_ij = star_schur_q(H[i][j], C[i], C[j])
                v.check(s_ij == K_pick[i][j], f"Fourteen Pick entry ({i},{j}) ({label})")

        # Build 16x16 weighted bordered Gram matrix G_bord(ell)
        M = [[Fraction(0)] * 16 for _ in range(16)]
        for a in range(14):
            for b in range(14):
                M[a][b] = ell14[a] * ell14[b] * (Fraction(1) if a == b else Fraction(-1))
            for j in range(2):
                M[a][14 + j] = ell14[a] * C[j][a]
                M[14 + j][a] = ell14[a] * C[j][a]
        for i in range(2):
            for j in range(2):
                M[14 + i][14 + j] = H[i][j]

        v.check(ldl_inertia_q(K_pick) == (0, 2, 0), f"K_pick inertia (0,2,0) ({label})")
        v.check(ldl_inertia_q(M) == (13, 3, 0), f"G_bordered(ell) inertia (13,3,0) => ind_- - 1 = 2 ({label})")

    # 4. Exact-Q 3-factor inverse Pick determinant & StarPick (8*3+3 = 27 arms) verification!
    d3 = [(Fraction(1, 2), Fraction(1)), (Fraction(2), Fraction(2)), (Fraction(9, 2), Fraction(3))]
    u3 = [Fraction(6), Fraction(8), Fraction(11)]
    F3 = []
    for u in u3:
        row = []
        pref = Fraction(1)
        for dj, sdj in d3:
            row.append(sdj / (u - dj) * pref)
            pref *= (u + dj) / (u - dj)
        F3.append(row)
    det_F3 = det_exact(F3)
    num3 = Fraction(1)
    for _, sdj in d3:
        num3 *= sdj
    for i in range(3):
        for j in range(i + 1, 3):
            num3 *= (-d3[i][0] - d3[j][0]) * (u3[j] - u3[i])
    den3 = Fraction(1)
    for ui in u3:
        for dj, _ in d3:
            den3 *= (ui - dj)
    v.check(det_F3 == num3 / den3 and det_F3 != 0, "PickDet exact 3x3 formula")
    # Check 3x3 StarPick with exact rational sqrt(8*3+1) = sqrt(25) = 5!! (ZERO irrationals!)
    t3 = Fraction(5)  # sqrt(8*3 + 1) = 5!
    a3 = Fraction(8, 6)  # 8 / (t + 1) = 4/3
    Y3 = [[F3[i][m] + a3 * sum(F3[i]) for m in range(3)] for i in range(3)]
    def corr3(x: list[Fraction]) -> list[Fraction]:
        return [-x[0]] * 4 + [-x[1]] * 4 + [-x[2]] * 4 + [Fraction(0)] * 15
    def invB3(u: Fraction) -> Fraction:
        res = Fraction(1)
        for dj, _ in d3:
            res *= (u + dj) / (u - dj)
        return res
    K3 = [[(1 - invB3(u3[i]) * invB3(u3[j])) / (u3[i] + u3[j]) for j in range(3)] for i in range(3)]
    C3 = [corr3(Y3[i]) for i in range(3)]
    H3 = [[sum(Y3[i][m] * Y3[j][m] for m in range(3)) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            v.check(star_schur_q(H3[i][j], C3[i], C3[j]) == K3[i][j], f"StarPick 27-arm entry ({i},{j})")
    # Build 30x30 bordered matrix and check exact inertia (26, 4, 0) => ind_- - 1 = 3!
    M30 = [[Fraction(0)] * 30 for _ in range(30)]
    for i in range(27):
        for j in range(27):
            M30[i][j] = Fraction(1) if i == j else Fraction(-1)
        for m in range(3):
            M30[i][27 + m] = C3[m][i]
            M30[27 + m][i] = C3[m][i]
    for i in range(3):
        for j in range(3):
            M30[27 + i][27 + j] = H3[i][j]
    v.check(ldl_inertia_q(K3) == (0, 3, 0), "K3 inertia (0,3,0)")
    v.check(ldl_inertia_q(M30) == (26, 4, 0), "StarPick 30x30 inertia (26,4,0) => ind_- - 1 = 3")

    # Compressed examples. Two axis rows per coordinate, then r tilted
    # rows and seven zero rows. A rational parametrization keeps the norm one.
    for r, t in [(3, Fraction(4,11)), (4, Fraction(8,25))]:
        n = 3*r+7
        scale = 1 + (r-1)*t*t
        b, c = (1-(r-1)*t*t)/scale, 2*t/scale
        rows = [[Fraction(-int(i == j)) for j in range(r)] for i in range(r) for _ in range(2)]
        rows.extend([-(b if i == j else c) for j in range(r)] for i in range(r))
        rows.extend([Fraction(0)] * r for _ in range(7))
        v.check(len(rows) == n and all(max(row) <= 0 and sum(x*x for x in row) <= 1
                                        for row in rows), f"Compressed row constraints r={r}")
        cols = list(zip(*rows))
        residual = [[star_schur_q(Fraction(int(i == j)), cols[i], cols[j])
                     for j in range(r)] for i in range(r)]
        v.check(ldl_inertia_q(residual) == (0,r,0), f"Compressed {n}-arm negative form")
        # Independent Sylvester criterion on -S.
        v.check(all((-1)**m * det_exact([row[:m] for row in residual[:m]]) > 0
                    for m in range(1,r+1)), f"Compressed {n}-arm leading minors")
        v.check((n-3)**2 <= 64*r < (n-2)**2, f"Integer threshold r={r}")

    # 5. Exact-Q Rank-1 Perfect-Square Unfolding Identity (Book Case B)
    for l1, l2 in [
        (Fraction(1, 3), Fraction(2, 5)),
        (Fraction(3, 10), Fraction(7, 10)),
        (Fraction(4, 5), Fraction(1, 7)),
        (Fraction(1, 2), Fraction(1, 2)),
    ]:
        D = l1 * (1 - l2) + l2 * (1 - l1)
        theta = 2 * l1 * l2 / (l1 + l2)
        t = l1 / (l1 + l2)
        # Test on concrete 3D rational vectors A, B, C
        A = (Fraction(2, 3), Fraction(-5, 7), Fraction(1, 2))
        B = (Fraction(-1, 4), Fraction(3, 5), Fraction(7, 3))
        C = (Fraction(5, 6), Fraction(1, 3), Fraction(-2, 5))
        def n2(u: tuple[Fraction, ...]) -> Fraction:
            return sum(x * x for x in u)
        xm = tuple(B[k] - A[k] + C[k] for k in range(3))
        rm = tuple(A[k] / 2 + B[k] / 2 + (l2 - l1) / (2 * (l1 + l2)) * C[k] for k in range(3))
        lhs = n2(A) / (2 * (1 - l1)) + n2(B) / (2 * (1 - l2)) - n2(xm) / 4 + n2(C) / (2 * (l1 + l2)) - n2(rm) / (1 - theta)
        V = tuple(l1 * (1 - l2) * A[k] - l2 * (1 - l1) * B[k] + (1 - l1) * (1 - l2) * C[k] for k in range(3))
        rhs = n2(V) / (2 * (1 - l1) * (1 - l2) * D)
        v.check(lhs == rhs and rhs >= 0, f"Rank-1 Book Case B exact Q identity ({l1},{l2})")

    # 6. Negative controls & falsifiers
    # 6a. Blaschke cancellation counterexample: Theta_{1/2}(z) * Theta_2(z) = 1 => Pick kernel = 0
    for z in [Fraction(3), Fraction(5, 2), Fraction(7, 3)]:
        th_half = (z - Fraction(1, 2)) / (1 - Fraction(1, 2) * z)
        th_two = (z - Fraction(2)) / (1 - Fraction(2) * z)
        v.check(th_half * th_two == 1, f"Blaschke cancellation counterexample z={z}")

    # 6b. Unrestricted isotropic uniqueness falsifier at n=14 (irrational p=sqrt(2), q=(2+sqrt(2))/(sqrt(12)-1))
    # Rational enclosures certify 1 < q < sqrt(2), so -1+q^2/2 < 0.
    def bounds(m: int) -> tuple[Fraction, Fraction]:
        scale = 10000
        a = math.isqrt(m*scale**2)
        return Fraction(a,scale), Fraction(a+1,scale)
    p_lo, p_hi = bounds(2)
    s_lo, s_hi = bounds(12)
    q_lo, q_hi = (2+p_lo)/(s_hi-1), (2+p_hi)/(s_lo-1)
    v.check(1 < q_lo <= q_hi < p_lo and q_hi**2 < 2, "Irrational isotropic example, strict bounds")
    # After multiplying the cancellation equation by (sqrt(12)-1)^2,
    # reduce coefficients in the basis 1, sqrt(2), sqrt(12), sqrt(24).
    def add(a, b):
        return tuple(x+y for x,y in zip(a,b))
    def mul(a, b):
        result = [0]*4
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                shared = i & j
                result[i^j] += x*y*(2 if shared & 1 else 1)*(12 if shared & 2 else 1)
        return tuple(result)
    def square(a):
        return mul(a,a)
    p0, num, den = (0,1,0,0), (2,1,0,0), (-1,0,1,0)
    left = square(add(mul(num,den),num))
    right = mul((12,0,0,0),add(mul(add(square(p0),(-2,0,0,0)),square(den)),square(num)))
    v.check(left == right, "Irrational isotropic 14-arm cancellation, exact coefficients")

    # 6c. Regime-II barrier check at r=16: 2 + 8*sqrt(16) = 34 => 35 passes Regime I, but Regime II demands n > 32 + 32/7 = 36.57 => n >= 37!
    r16 = Fraction(16)
    s16 = Fraction(4)
    v.check(Fraction(35) > 2 + 8 * s16, "r=16, n=35 passes Regime I")
    v.check(Fraction(36) < 2 * r16 + (2 * r16) / (r16 - 2 * s16 - 1), "r=16, n=36 killed by Regime II")
    v.check(Fraction(37) > 2 * r16 + (2 * r16) / (r16 - 2 * s16 - 1), "r=16, n=37 clears Regime II")

    # 6d. Even-star ordered-fold defect exact saturation: 2 * Delta_int = n*(n-2) for even n=4, 14
    for n in [4, 6, 14]:
        # On unit star: foldr from right cancels pairs to 0; step k (0-indexed from right, remaining length m):
        # if m is even, remaining sum is 0, excess = 0 - (-m) = m; if m is odd (remaining sum is 1 ray), excess = -1 - (-m) = m - 1?
        # Wait: let's compute directly via Tripod exact combine!
        # Represent Tripod point as (ray_id, length) with length >= 0; ray_id = -1 for apex 0
        def t_inner(x: tuple[int, Fraction], y: tuple[int, Fraction]) -> Fraction:
            if x[1] == 0 or y[1] == 0:
                return Fraction(0)
            return x[1] * y[1] if x[0] == y[0] else -x[1] * y[1]
        def t_add(x: tuple[int, Fraction], y: tuple[int, Fraction]) -> tuple[int, Fraction]:
            if x[1] == 0: return y
            if y[1] == 0: return x
            if x[0] == y[0]: return (x[0], x[1] + y[1])
            if x[1] > y[1]: return (x[0], x[1] - y[1])
            if y[1] > x[1]: return (y[0], y[1] - x[1])
            return (-1, Fraction(0))
        pts = [(i, Fraction(1)) for i in range(n)]
        def t_total(lst: list[tuple[int, Fraction]]) -> tuple[int, Fraction]:
            acc = (-1, Fraction(0))
            for p in reversed(lst):
                acc = t_add(p, acc)
            return acc
        def t_excess(z: tuple[int, Fraction], lst: list[tuple[int, Fraction]]) -> Fraction:
            if not lst:
                return Fraction(0)
            x, rest = lst[0], lst[1:]
            s = t_total(rest)
            return (t_inner(z, t_add(x, s)) - (t_inner(z, x) + t_inner(z, s))) + t_excess(z, rest)
        def t_internal(lst: list[tuple[int, Fraction]]) -> Fraction:
            if not lst:
                return Fraction(0)
            return t_internal(lst[1:]) + t_excess(lst[0], lst[1:])
        v.check(t_total(pts)[1] == 0 and 2 * t_internal(pts) == n * (n - 2), f"Even-star exact fold saturation n={n}")

    # 6e. Product antipodal obstruction falsifier: (u,0) and (0,v) have inner 0 != -1
    def dot(x, y):
        return sum(a*b for a,b in zip(x,y))
    x, y = (1,0), (0,1)
    v.check(dot(x, y) == 0 and dot(x, x) == dot(y, y) == 1, "Orthogonal product arms")
    v.check(dot(x, x) != -1 and dot(x, (-1,0)) == -1, "Equal norm split is insufficient")
    v.check(dot((1,), (-1,)) < 0, "Raw mixed Gram fails outside the orthant")


    # 7. Tightened upper-bound checks: exact sharp minima r=3..7 & sub-3r (5,12,13) 3-block
    # 7a. Verify exact rational 8-vector 3-block: norms <= 1, uniform column sum 37/13, M - 2 I_3 > 0
    x3, y3, z3 = Fraction(5, 13), Fraction(12, 13), Fraction(6, 13)
    b3_rows = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
        [-x3, Fraction(0), -y3],
        [Fraction(0), -x3, -y3],
        [-z3, -z3, Fraction(0)],
    ]
    v.check(all(max(row) <= 0 and sum(c * c for c in row) <= 1 for row in b3_rows),
            "Sub-3r 3-block rows nonpositive and norm <= 1")
    b3_colsums = [sum(row[j] for row in b3_rows) for j in range(3)]
    v.check(b3_colsums == [Fraction(-37, 13)] * 3, "Sub-3r 3-block uniform column sum -37/13")
    D3 = [[sum(row[i] * row[j] for row in b3_rows) - (Fraction(2) if i == j else Fraction(0))
           for j in range(3)] for i in range(3)]
    v.check(ldl_inertia_q(D3) == (3, 0, 0), "Sub-3r 3-block M - 2*I_3 strictly positive definite")
    # 7b'. Explicit exact witnesses at n = n_min (upper side), r = 5, 6, 7, with tilt t = 1/3, and the
    # same family one arm short (n_min - 1), which must NOT give a negative definite form.
    for r_val, n_min in [(5, 20), (6, 22), (7, 24)]:
        inertia, rows_ok = tilted_witness_inertia(r_val, n_min, Fraction(1, 3))
        v.check(rows_ok and inertia == (0, r_val, 0),
                f"Exact tilted witness r={r_val}, n={n_min}: rows valid, Schur form negative definite")
        inertia_short, _ = tilted_witness_inertia(r_val, n_min - 1, Fraction(1, 3))
        v.check(inertia_short != (0, r_val, 0),
                f"Same family with n={n_min - 1} is not negative definite (r={r_val})")
    # 7b. Exact-Q check of all five new sharp integer thresholds r = 3..7:
    # (n_min - 3)^2 <= 64*r < (n_min - 2)^2  AND  (n_min - 2 - r - 4)^2 > 16*r (tilted feasibility!)
    for r_val, n_min in [(3, 16), (4, 19), (5, 20), (6, 22), (7, 24)]:
        v.check((n_min - 3) ** 2 <= 64 * r_val < (n_min - 2) ** 2,
                f"Integer lower threshold r={r_val}, n_min={n_min}")
        v.check(n_min >= 3 * r_val and n_min - r_val - 6 > 0 and (n_min - r_val - 6) ** 2 > 16 * r_val,
                f"Tilted upper feasibility r={r_val}, n_min={n_min}")
    # 7c. Exact-Q check of the sub-3r construction at r = 21 (7 blocks of 3, n = 61 < 63 = 3*21):
    # Check 3613*r - 3990 > 14430*sqrt(r) <=> (3613*r - 3990)^2 > 14430^2 * r for r = 19, 21, 30
    for r_big in [19, 20, 21, 22, 30]:
        n_sub = 8 * (r_big // 3) + 3 * (r_big % 3) + 5
        v.check(n_sub < 3 * r_big, f"Sub-3r strict improvement r={r_big}: {n_sub} < {3 * r_big}")
        v.check((3613 * r_big - 3990) ** 2 > (14430 ** 2) * r_big,
                f"Sub-3r polynomial margin r={r_big}")
    # 7d. Exact witnesses over Q(sqrt r) for the sub-3r block construction at r not divisible by 3
    # (r = 19, 20, 22, 23: n = 56, 59, 64, 67 arms) and r divisible by 3 would use only 8-row blocks;
    # the construction is only claimed for r >= 19, so smaller r serve as negative controls.
    for r_blk in [19, 20, 22, 23]:
        m_blk, t_blk = divmod(r_blk, 3)
        resid, rows_ok, n_arms = block_construction_residual(m_blk, t_blk)
        v.check(n_arms == 8 * m_blk + 3 * t_blk + 5 and rows_ok,
                f"Block construction r={r_blk}: {n_arms} arms, rows nonpositive with norm <= 1")
        v.check(negative_definite_qs(resid),
                f"Block construction r={r_blk}: exact Schur form over Q(sqrt r) negative definite")
        v.check(3 * m_blk + t_blk == r_blk and 8 * m_blk + 3 * t_blk + 5 > Fraction(8, 3) * r_blk + 5
                and 8 * m_blk + 3 * t_blk + 5 <= Fraction(8, 3) * r_blk + Fraction(17, 3),
                f"Block count r={r_blk} exceeds (8/3)r+5 and obeys (8/3)r+17/3")
    for r_blk in [7, 10]:  # not claimed below r = 19; checker must be able to reject
        m_blk, t_blk = divmod(r_blk, 3)
        resid, _, _ = block_construction_residual(m_blk, t_blk)
        v.check(not negative_definite_qs(resid),
                f"Negative control: block construction at r={r_blk} < 19 is rejected")

    if v.failed:
        for d in v.details:
            print(d, file=sys.stderr)
        print(f"VERDICT: FAIL ({v.passed} passed, {v.failed} failed)", file=sys.stderr)
        return 1
    print(f"VERDICT: PASS ({v.passed}/{v.passed} exact-arithmetic and negative-control checks, ZERO_BARE_ASSERTS)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
