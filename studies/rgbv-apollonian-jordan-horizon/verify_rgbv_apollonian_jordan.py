#!/usr/bin/env python3
"""Independent exact R4 verifier for RgbvApollonianJordanHorizonCore.

Pure Python standard library (int, Fraction, itertools, math, json).
Zero floating-point arithmetic, zero bare assert statements, deterministic
canonical JSON output (byte-identical across -I -B, -I -O -B, and -I -B -W error).
"""

from fractions import Fraction
import itertools
import json
import math
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


class QSqrt:
    """Exact element a + b * sqrt(d) in Q(sqrt(d))."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d: int):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.d = int(d)

    def __add__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt(self.a + o, self.b, self.d)
        require(self.d == o.d, "field mismatch")
        return QSqrt(self.a + o.a, self.b + o.b, self.d)

    def __sub__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt(self.a - o, self.b, self.d)
        require(self.d == o.d, "field mismatch")
        return QSqrt(self.a - o.a, self.b - o.b, self.d)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            return QSqrt(self.a * o, self.b * o, self.d)
        require(self.d == o.d, "field mismatch")
        return QSqrt(
            self.a * o.a + self.b * o.b * self.d,
            self.a * o.b + self.b * o.a,
            self.d,
        )

    def __eq__(self, o) -> bool:
        if isinstance(o, (int, Fraction)):
            return self.a == Fraction(o) and self.b == 0
        return self.d == o.d and self.a == o.a and self.b == o.b


def mmul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mtr(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mdet(M) -> Fraction:
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            if fac != 0:
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def mueller21(M):
    a, b = Fraction(M[0][0]), Fraction(M[0][1])
    c, d = Fraction(M[1][0]), Fraction(M[1][1])
    return [
        [(a * a + b * b + c * c + d * d) / 2, (a * a - b * b + c * c - d * d) / 2, a * b + c * d],
        [(a * a + b * b - c * c - d * d) / 2, (a * a - b * b - c * c + d * d) / 2, a * b - c * d],
        [a * c + b * d, a * c - b * d, a * d + b * c],
    ]


def verify_pillar_b1() -> dict:
    # 1. Mueller boost identity for s = 1..8
    for s in range(1, 9):
        d = s * s + 4
        delta = QSqrt(Fraction(s, 2), Fraction(1, 2), d)
        require(delta * delta - delta * s - 1 == 0, f"minpoly s={s}")
        G2 = delta * s
        require(delta * delta - 1 == G2, f"sinh2 s={s}")
        require(delta * (G2 - s * s) == s, f"null cone s={s}")

    # 2. Index-3 Gamma_theta integrality over SL(2, Z) ball + SL(2, F_2)
    eta3 = [[1, 0, 0], [0, -1, 0], [0, 0, -1]]
    gens = [[[0, -1], [1, 0]], [[1, 1], [0, 1]], [[1, -1], [0, 1]]]
    seen = {(1, 0, 0, 1): [[1, 0], [0, 1]]}
    front = [[[1, 0], [0, 1]]]
    for _ in range(5):
        nxt = []
        for M in front:
            for g in gens:
                P = mmul(M, g)
                k = (P[0][0], P[0][1], P[1][0], P[1][1])
                if k not in seen:
                    seen[k] = P
                    nxt.append(P)
        front = nxt

    int_cnt = 0
    for (a, b, c, d), M in seen.items():
        rho = mueller21(M)
        require(mmul(mmul(mtr(rho), eta3), rho) == eta3, "O(2,1)")
        is_int = all(x.denominator == 1 for row in rho for x in row)
        require(is_int == ((a + b + c + d) % 2 == 0), "Gamma_theta iff")
        if is_int:
            int_cnt += 1

    # 3. Metallic clock parity dichotomy for s = 1..12
    for s in range(1, 13):
        A = [[s, 1], [1, 0]]
        A2 = mmul(A, A)
        A3 = mmul(A2, A)
        A6 = mmul(A3, A3)
        r1, r2, r3, r6 = mueller21(A), mueller21(A2), mueller21(A3), mueller21(A6)
        i1 = all(x.denominator == 1 for row in r1 for x in row)
        i2 = all(x.denominator == 1 for row in r2 for x in row)
        i3 = all(x.denominator == 1 for row in r3 for x in row)
        i6 = all(x.denominator == 1 for row in r6 for x in row)
        if s % 2 == 0:
            require(i1 and i2, f"even clock s={s}")
        else:
            require((not i1) and (not i2) and i3 and i6, f"odd clock s={s}")
        tr1 = r1[0][0] + r1[1][1] + r1[2][2]
        tr2 = r2[0][0] + r2[1][1] + r2[2][2]
        tr3 = r3[0][0] + r3[1][1] + r3[2][2]
        require(tr1 == s * s + 1, "tr1")
        require(tr2 == s ** 4 + 4 * s * s + 3, "tr2")
        require(tr3 == s ** 6 + 6 * s ** 4 + 9 * s * s + 1, "tr3")
        if s == 1:
            require(tr3 == 17, "golden cube trace 17")

    # 4. Walsh-Hadamard H_4 & Apollonian Vieta reflections in O^+(3,1; Z)
    H4 = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]
    H4i = [[Fraction(H4[i][j], 4) for j in range(4)] for i in range(4)]
    eta4 = [[(1 if i == 0 else -1) if i == j else 0 for j in range(4)] for i in range(4)]
    Q3m = [[-1 if i == j else 1 for j in range(4)] for i in range(4)]
    require(mmul(mmul(mtr(H4), eta4), H4) == [[2 * x for x in row] for row in Q3m], "H4^T eta4 H4 = 2 Q3")
    S_mats = []
    for k in range(4):
        Sk = [[(-1 if j == k else 2) if i == k else (1 if i == j else 0) for j in range(4)] for i in range(4)]
        S_mats.append(Sk)
        Mk = mmul(mmul(H4, Sk), H4i)
        require(all(x.denominator == 1 and int(x) in (-1, 0, 1, 2) for row in Mk for x in row), "Mk int entries")
        require(mmul(mmul(mtr(Mk), eta4), Mk) == eta4, "Mk in O(3,1)")
        require(Mk[0][0] == 2 and mdet(Mk) == -1, "Mk orthochronous reflection")

    # Mod-4 D_4 lattice characterization (16/256)
    im4 = {tuple(x % 4 for x in mvec(H4, b)) for b in itertools.product(range(4), repeat=4)}
    rule4 = {
        (g, b, r, v)
        for g, b, r, v in itertools.product(range(4), repeat=4)
        if g % 2 == b % 2 == r % 2 == v % 2 and (g + b + r + v) % 4 == 0
    }
    require(len(im4) == 16 and im4 == rule4, "H4 D4 mod-4 lattice")

    # Depth-4 Apollonian tree k=1 Gaussian spinor lifts
    root = (-1, 2, 2, 3)
    tree = {root}
    front = [root]
    for _ in range(4):
        nxt = []
        for b in front:
            for Sk in S_mats:
                nb = tuple(mvec(Sk, b))
                if nb not in tree:
                    tree.add(nb)
                    nxt.append(nb)
        front = nxt
    k1_cnt = 0
    for b in tree:
        G, B, R, V = mvec(H4, b)
        require(G > 0 and G * G == B * B + R * R + V * V, "null cone")
        u, v = (G + B) // 2, (G - B) // 2
        r2, v2 = R // 2, V // 2
        lifted = False
        for x0 in range(math.isqrt(u) + 1):
            rem = u - x0 * x0
            x1 = math.isqrt(rem)
            if x1 * x1 == rem:
                for sx0 in ((x0, -x0) if x0 else (0,)):
                    for sx1 in ((x1, -x1) if x1 else (0,)):
                        if u == 0:
                            continue
                        nr, ni = sx0 * r2 - sx1 * v2, sx0 * v2 + sx1 * r2
                        if nr % u == 0 and ni % u == 0:
                            y0, y1 = nr // u, ni // u
                            if y0 * y0 + y1 * y1 == v:
                                lifted = True
                                break
                    if lifted:
                        break
            if lifted:
                break
        require(lifted, f"k=1 lift failed at {b}")
        k1_cnt += 1

    return {
        "apollonian_tree_k1_lifts": k1_cnt,
        "gamma_theta_ball_integral": int_cnt,
        "gamma_theta_ball_total": len(seen),
        "golden_cube_trace": 17,
        "hadamard_mod4_index": 256 // len(im4),
        "passed": True,
    }


def verify_pillar_b2() -> dict:
    # 1. s^2 + 4 non-square for s = 1..500
    for s in range(1, 501):
        d = s * s + 4
        r = math.isqrt(d)
        require(r * r != d, f"square at s={s}")

    # 2. Exact Hopf cap polynomial reduction & positive A(c1, c3) for D = 2, 4, 8
    def cap_poly(D: int):
        m = D // 2
        F = [Fraction(0)] * D
        for k in range(m):
            F[2 * k + 1] = Fraction((-1) ** k * math.comb(m - 1, k), 2 * k + 1)
        F1 = sum(F)
        return [c / (2 * F1) for c in F]

    P2, P4, P8 = cap_poly(2), cap_poly(4), cap_poly(8)
    require(P2 == [0, Fraction(1, 2)], "P2")
    require(P4 == [0, Fraction(3, 4), 0, Fraction(-1, 4)], "P4")
    require(P8 == [0, Fraction(35, 32), 0, Fraction(-35, 32), 0, Fraction(21, 32), 0, Fraction(-5, 32)], "P8")
    for s in range(1, 25):
        u = s * s
        # Verify exact polynomial identity 32*P8(x) = c1*x - c3*x^3 + Q(x)*(x^4 + u*x^2 - u)
        c1 = 35 + 21 * u + 5 * u * u
        c3 = -(35 + 26 * u + 5 * u * u)
        for x in (-2, -1, 0, 1, 2, 3):
            lhs = 35 * x - 35 * x ** 3 + 21 * x ** 5 - 5 * x ** 7
            rhs = c1 * x + c3 * x ** 3 + ((21 + 5 * u) * x - 5 * x ** 3) * (x ** 4 + u * x ** 2 - u)
            require(lhs == rhs, "P8 mod-M identity")
        for (k1, k3) in ((1, 0), (3, -1), (c1, c3)):
            A = k1 * k1 - 2 * u * k1 * k3 + u * (1 + u) * k3 * k3
            require(A > 0, "A > 0")

    # 3. Pythagorean rationality dichotomy on all primitive triples c <= 100
    pyth_cnt = 0
    for m in range(2, 15):
        for n in range(1, m):
            if (m - n) % 2 == 1 and math.gcd(m, n) == 1:
                a, b, c = m * m - n * n, 2 * m * n, m * m + n * n
                if c <= 100:
                    for leg1, leg2 in ((a, b), (b, a)):
                        s = Fraction(leg1 * leg1, leg2 * c)
                        delta = Fraction(c, leg2)
                        x = Fraction(leg1, c)
                        require(delta * delta - s * delta - 1 == 0, "pyth delta")
                        require(x ** 4 + s * s * x * x - s * s == 0, "pyth quartic")
                        pyth_cnt += 1
    I4_345 = Fraction(1, 2) - (Fraction(3, 4) * Fraction(3, 5) - Fraction(1, 4) * Fraction(27, 125))
    require(I4_345 == Fraction(13, 125), "3-4-5 CS4")
    return {
        "disc_nonsquare_checked": 500,
        "pythagorean_witnesses": pyth_cnt,
        "sample_345_cs4": str(I4_345),
        "passed": True,
    }


def qmul(p, q):
    p0, p1, p2, p3 = p
    q0, q1, q2, q3 = q
    return (
        p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3,
        p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
        p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1,
        p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0,
    )


def qconj(p):
    return (p[0], -p[1], -p[2], -p[3])


def omul(x, y):
    a, b, c, d = x[:4], x[4:], y[:4], y[4:]
    ac = qmul(a, c)
    db = qmul(qconj(d), b)
    da = qmul(d, a)
    bc = qmul(b, qconj(c))
    return (
        ac[0] - db[0], ac[1] - db[1], ac[2] - db[2], ac[3] - db[3],
        da[0] + bc[0], da[1] + bc[1], da[2] + bc[2], da[3] + bc[3],
    )


def oconj(x):
    return (x[0], -x[1], -x[2], -x[3], -x[4], -x[5], -x[6], -x[7])


def verify_pillar_b3() -> dict:
    # 1. D = 2 & D = 4 spectra + J_3(H) Freudenthal witness
    c2_unif = 0
    for x0, x1, y0, y1 in itertools.product((-1, 1), repeat=4):
        u, v = x0 * y0 - x1 * y1, x0 * y1 + x1 * y0
        if abs(u) == abs(v):
            c2_unif += 1
    require(c2_unif == 0, "D=2 uniform")

    q4 = list(itertools.product((-1, 1), repeat=4))
    d4_unif, d4_axis = 0, 0
    for p in q4:
        for q in q4:
            prof = tuple(sorted((abs(c) for c in qmul(p, q)), reverse=True))
            if prof == (2, 2, 2, 2):
                d4_unif += 1
            elif prof == (4, 0, 0, 0):
                d4_axis += 1
            else:
                require(False, f"unexpected D=4 profile {prof}")
    require(d4_unif == 128 and d4_axis == 128, "D=4 128:128 split")

    z1, z2, z3 = (1, 1, 1, 1), (-1, -1, -1, -1), (1, 1, 1, 1)
    require(tuple(2 * c for c in z2) == qconj(qmul(z3, z1)), "J3(H) Freudenthal 1")
    require(tuple(2 * c for c in z1) == qconj(qmul(z2, z3)), "J3(H) Freudenthal 2")
    require(tuple(2 * c for c in z3) == qconj(qmul(z1, z2)), "J3(H) Freudenthal 3")

    # 2. D = 8 exhaustive 65,536-pair 16 + 112 + 128 split & H_8 weight enumerator
    o8 = list(itertools.product((-1, 1), repeat=8))
    ones = (1,) * 8
    c_ones = oconj(ones)
    h8_weights = {}
    for x in o8:
        cnt = {8: 0, 4: 0, 6: 0}
        wx = sum(1 for c in x if c == -1)
        for y in o8:
            pr = omul(x, y)
            wy = sum(1 for c in y if c == -1)
            expected_mod4 = 2 if (wx + wy) % 2 == 0 else 0
            require(all(c % 4 == expected_mod4 for c in pr), "oct mod-4 parity")
            mx = max(abs(c) for c in pr)
            require(mx in cnt, f"unexpected oct max {mx}")
            cnt[mx] += 1
            if x == ones and mx == 8:
                hd = sum(1 for a_i, b_i in zip(c_ones, y) if a_i != b_i)
                h8_weights[hd] = h8_weights.get(hd, 0) + 1
        require(cnt == {8: 16, 4: 112, 6: 128}, f"per-x split fail {cnt}")
    require(h8_weights == {0: 1, 4: 14, 8: 1}, "H8 weight enum")

    # 3. Char-2 ramification mod 4 + odd-prime quaternionic Hopf-to-Plucker split
    require(all((a * a + b * b + 1) % 4 != 0 for a in range(4) for b in range(4)), "mod 4 ramified")
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23]
    for p in odd_primes:
        ab = next(((a, b) for a in range(p) for b in range(p) if (a * a + b * b + 1) % p == 0), None)
        require(ab is not None, f"odd prime split {p}")
        a, b = ab

        def phi(q):
            q0, q1, q2, q3 = q
            return [
                [(q0 + a * q1 + b * q3) % p, (b * q1 - q2 - a * q3) % p],
                [(b * q1 + q2 - a * q3) % p, (q0 - a * q1 - b * q3) % p],
            ]

        for k in range(20):
            x = ((k + 1) % p, (2 * k + 3) % p, (3 * k + 1) % p, (5 * k + 2) % p)
            y = ((4 * k + 2) % p, (k + 5) % p, (2 * k + 1) % p, (3 * k + 4) % p)
            X, Y = phi(x), phi(y)
            adjX = [[X[1][1] % p, (-X[0][1]) % p], [(-X[1][0]) % p, X[0][0] % p]]
            XY = [[(X[i][0] * Y[0][j] + X[i][1] * Y[1][j]) % p for j in range(2)] for i in range(2)]
            require(phi(qmul(x, y)) == XY, f"hom p={p}")
            require(phi(qconj(x)) == adjX, f"adj p={p}")
            nx = sum(c * c for c in x) % p
            ny = sum(c * c for c in y) % p
            require((X[0][0] * X[1][1] - X[0][1] * X[1][0]) % p == nx, f"det p={p}")
            G, B = (nx + ny) % p, (nx - ny) % p
            Qmat = [[(2 * (adjX[i][0] * Y[0][j] + adjX[i][1] * Y[1][j])) % p for j in range(2)] for i in range(2)]
            detQ = (Qmat[0][0] * Qmat[1][1] - Qmat[0][1] * Qmat[1][0]) % p
            require((G * G - B * B) % p == detQ, f"Plucker p={p}")

    return {
        "d4_uniform_axis": [d4_unif, d4_axis],
        "d8_pairs_exhausted": 65536,
        "d8_h8_weight_enum": h8_weights,
        "odd_primes_split_verified": odd_primes,
        "passed": True,
    }


def verify_pillar_b4() -> dict:
    # 1. R_c(x) Taylor & Hankel audit
    for c in (Fraction(0), Fraction(1), Fraction(2), Fraction(4)):
        b = [Fraction(1), Fraction(2)]
        for _ in range(10):
            b.append(2 * b[-1] - c * b[-2])
        m = [math.factorial(k) * b[k] for k in range(12)]
        require(m[0] * m[2] - m[1] ** 2 == 4 - 2 * c, "H2_0")
        require(m[1] * m[3] - m[2] ** 2 == 32 - 16 * c - 4 * c * c, "H2_1")
        if c == 1:
            for k in range(12):
                require(b[k] == k + 1 and m[k] == math.factorial(k + 1), "Erlang-2")
            for k in range(1, 7):
                H0 = mdet([[m[i + j] for j in range(k)] for i in range(k)])
                exp0 = 1
                for j in range(k):
                    exp0 *= math.factorial(j) * math.factorial(j + 1)
                require(H0 == exp0, f"H0_{k}")
        elif c == 2:
            require(b[3] == 0 and b[4] == -4, "c=2 break")
        elif c == 4:
            require(b[2] == 0 and b[3] == -8, "c=4 break")

    # 2. Degree-n AM-GM lower envelope & n=2 uniqueness
    for n in range(1, 7):
        r_u = [Fraction(2, n)] * n
        a2_u = 2 + Fraction(1, 2) * sum(r * r for r in r_u)
        require(a2_u == 2 + Fraction(2, n), "a2 floor")
        if n >= 2:
            r_p = [Fraction(2, n) + Fraction(1, 3 * n), Fraction(2, n) - Fraction(1, 3 * n)] + [Fraction(2, n)] * (n - 2)
            for al in (Fraction(1, 3), Fraction(1, 2), Fraction(2)):
                fu = Fraction(1)
                fp = Fraction(1)
                for r in r_u:
                    fu /= (1 + r * al)
                for r in r_p:
                    fp /= (1 + r * al)
                require(fp > fu, "strict lower envelope")

    # 3. Legendre singularity & Relativistic A-B No-Go Triangle
    require(1 - 2 * Fraction(1, 2) == 0 and (1 + Fraction(1, 2)) ** (-2) == Fraction(4, 9), "Legendre")
    for al in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3, 2)):
        mi = (1 + al) ** (-2)
        # R1: A=1, B=(1+al)^(-1)
        A1, B1 = Fraction(1), (1 + al) ** (-1)
        require(B1 * B1 / A1 == mi and (A1 / B1) == 1 + al and A1 / B1 > 1 and A1 == 1, "R1")
        # R2: A=B=(1+al)^(-2)
        A2 = B2 = (1 + al) ** (-2)
        require(B2 * B2 / A2 == mi and A2 / B2 == 1 and A2 < (1 + al) ** (-1), "R2")
        # R3: A=(1+al)^2, B=1
        A3, B3 = (1 + al) ** 2, Fraction(1)
        require(B3 * B3 / A3 == mi and A3 / B3 == (1 + al) ** 2 and A3 > 1, "R3")

    # 4. AQUAL scalar Noether momentum balance witness
    dP_part = Fraction(3) * Fraction(2, 3) * Fraction(-4, 9) * Fraction(9, 4) + Fraction(5) * Fraction(4, 5) * Fraction(-16, 25) * Fraction(1, 4)
    require(dP_part == Fraction(-66, 25), "AQUAL witness")
    return {
        "aqual_witness_dP": str(dP_part),
        "erlang2_hankel_order": 6,
        "legendre_ham_at_half": "4/9",
        "passed": True,
    }


def main() -> int:
    res = {
        "pillar_b1_mueller_apollonian": verify_pillar_b1(),
        "pillar_b2_hopf_nonquant_pyth": verify_pillar_b2(),
        "pillar_b3_hurwitz_j3_plucker": verify_pillar_b3(),
        "pillar_b4_horizon_cm_nogo": verify_pillar_b4(),
    }
    res["all_passed"] = all(v["passed"] for v in res.values())
    res["status"] = "PASS" if res["all_passed"] else "FAIL"
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
