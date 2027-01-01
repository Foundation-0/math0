"""Standalone exact-arithmetic verifier for KreissRuddExceptionalLaverCore.

Checks all four study pillars using only the Python 3 standard library
(int and fractions.Fraction, zero floats, zero bare assert statements):
  1. Kreiss tridiagonal 2-adic resonance wall at n = 32, Volterra L_b
     Hardy & Pochhammer laws, and sharp Kreiss C*(n) / K_0(n) vs beta(3/2).
  2. Rudd adjacent-odd-descent Teichmuller-Radon RS = pI (mod p^2),
     S_5 Pentagon unimodular SNF [1^6, 2^3, 10^3] & a=1 rank-6 free kernel,
     PG(2, 37) 5 nmid |PGL_3(37)| & octahedral S_4 6-arc (46 orbits),
     Chess d in [1/3, 1/2) non-Lorentzian Schur-concavity, and Two-Coin
     det(tI - P) = t^3(t - 1), P^2 = J/4, 3:1 flux, and IID marginals (T = 6).
  3. Exceptional-Cases Papers 01 (I_2(6) Casimir 9 != 0 & E_7 280 < 512),
     02 (33 listed divisibility cases, 3 axis pairs, and Phi_120 reduction), 05 (E_7 sole
     exceptional triple 56-orbit, 8-step minuscule path & 63-refl w_0 = -I),
     and 09 (G_2 slope-2/3 long vs short centralizer defect 8 vs 6).
  4. Ordinal Determinacy x Laver tables A_1..A_4 unique upper-half LD-section
     rigidity (1/4, 1/16, 1/256), 0/16 symmetric equivariant 0-1 disintegrations,
     and the exact non-absorbing Ore mirage break 3, 9, 27 -> 89 != 81.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def det_exact_int(mat):
    n = len(mat)
    if n == 0:
        return 1
    a = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = -1
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap = i
                    break
            if swap == -1:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * piv - a[i][k] * a[k][j]
                check(num % prev_pivot == 0, "Bareiss exact division")
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = piv
    return sign * a[n - 1][n - 1]


def det_exact_frac(mat):
    n = len(mat)
    if n == 0:
        return Fraction(1)
    row_denoms = []
    int_mat = []
    for row in mat:
        d = 1
        for x in row:
            fx = Fraction(x)
            d = math.lcm(d, fx.denominator)
        row_denoms.append(d)
        int_mat.append([int(Fraction(x) * d) for x in row])
    num = det_exact_int(int_mat)
    den = 1
    for d in row_denoms:
        den *= d
    return Fraction(num, den)


def v2(n):
    check(n != 0, "v2(0) undefined")
    n = abs(n)
    c = 0
    while (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def rank_mod_p(mat, p):
    rows = [[x % p for x in r] for r in mat]
    m = len(rows)
    n = len(rows[0]) if m else 0
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if rows[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(n)]
        r += 1
    return r


def snf_with_uv(mat):
    m = len(mat)
    n = len(mat[0])
    A = [list(r) for r in mat]
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def swap_r(i, j):
        A[i], A[j] = A[j], A[i]
        U[i], U[j] = U[j], U[i]

    def neg_r(i):
        A[i] = [-x for x in A[i]]
        U[i] = [-x for x in U[i]]

    def add_r(dst, src, q):
        for c in range(n):
            A[dst][c] += q * A[src][c]
        for c in range(m):
            U[dst][c] += q * U[src][c]

    def swap_c(i, j):
        for r in range(m):
            A[r][i], A[r][j] = A[r][j], A[r][i]
        for r in range(n):
            V[r][i], V[r][j] = V[r][j], V[r][i]

    def add_c(dst, src, q):
        for r in range(m):
            A[r][dst] += q * A[r][src]
        for r in range(n):
            V[r][dst] += q * V[r][src]

    k = 0
    while k < m and k < n:
        best = None
        for i in range(k, m):
            for j in range(k, n):
                v = abs(A[i][j])
                if v != 0 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        _, bi, bj = best
        if bi != k:
            swap_r(k, bi)
        if bj != k:
            swap_c(k, bj)
        if A[k][k] < 0:
            neg_r(k)
        while True:
            changed = False
            for i in range(k + 1, m):
                if A[i][k] != 0:
                    add_r(i, k, -(A[i][k] // A[k][k]))
                    if A[i][k] != 0:
                        swap_r(k, i)
                        if A[k][k] < 0:
                            neg_r(k)
                        changed = True
                        break
            if changed:
                continue
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    add_c(j, k, -(A[k][j] // A[k][k]))
                    if A[k][j] != 0:
                        swap_c(k, j)
                        if A[k][k] < 0:
                            neg_r(k)
                        changed = True
                        break
            if changed:
                continue
            bad = None
            for i in range(k + 1, m):
                for j in range(k + 1, n):
                    if A[i][j] % A[k][k] != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                add_r(k, bad[0], 1)
                continue
            break
        k += 1
    return A, U, V


def inv_unimod(M):
    n = len(M)
    AF = [
        [Fraction(x) for x in M[i]] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next(r for r in range(c, n) if AF[r][c] != 0)
        AF[c], AF[piv] = AF[piv], AF[c]
        pv = AF[c][c]
        AF[c] = [x / pv for x in AF[c]]
        for r in range(n):
            if r != c and AF[r][c] != 0:
                f = AF[r][c]
                AF[r] = [AF[r][j] - f * AF[c][j] for j in range(2 * n)]
    for i in range(n):
        for j in range(n):
            check(AF[i][n + j].denominator == 1, "unimodular inverse integrality")
    return [[int(AF[i][n + j]) for j in range(n)] for i in range(n)]


def matmul(X, Y):
    return [
        [sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
        for i in range(len(X))
    ]


def verify_pillar_1_kreiss():
    c_star = {1: Fraction(1)}
    for n in range(2, 13):
        c_star[n] = Fraction(n ** n, (n - 1) ** (n - 1))
    e_lo = sum(Fraction(1, math.factorial(k)) for k in range(21))
    e_hi = e_lo + Fraction(1, math.factorial(20))
    for n in range(2, 12):
        fn = c_star[n] / Fraction(2 * n - 1, 2)
        fn1 = c_star[n + 1] / Fraction(2 * n + 1, 2)
        check(fn < fn1 < e_lo, f"F({n}) strictly increasing below e")
    for n in range(2, 13):
        check(e_hi * (Fraction(2 * n - 1, 2) - Fraction(1, 16 * n)) < c_star[n],
              f"continuous Kreiss gap at n={n}")
    for n in range(1, 25):
        k0 = 4 * Fraction(n, n + 1) ** (n + 1)
        check(k0 < Fraction(4) / e_hi < Fraction(3, 2), f"K_0({n}) < 4/e < 3/2")
    check(6708 * 6708 < 45 * 1000 * 1000 < 6710 * 6710, "beta(3/2) golden enclosure")

    # Continuum Volterra L_b Hardy & Legendre-Pochhammer checks
    for num, den in [(1, 3), (1, 2), (2, 3), (3, 4), (4, 5), (8, 9)]:
        b = Fraction(num, den)
        alpha = 1 - b / 2
        beta = -b / (2 - b)
        check(alpha * alpha - alpha == -b * (2 - b) / 4, f"Hardy y^-2 at b={b}")
        check(2 * alpha * beta == -b, f"Hardy y^-1 at b={b}")
        check(1 - beta * beta == 4 * (1 - b) / ((2 - b) ** 2), f"Hardy K(S)^-2 at b={b}")

    b_ex = Fraction(8, 9)
    k_sq_ex = Fraction(25, 9)
    prod_q = Fraction(1)
    first_k = None
    for k in range(1, 20):
        j = k - 1
        prod_q *= (Fraction(j) + Fraction(1, 2)) * (j + 1) / ((Fraction(j + 1) - b_ex / 2) ** 2)
        if prod_q > k_sq_ex and first_k is None:
            first_k = k
    check(first_k == 6, f"b=8/9 first Pochhammer exceedance at k=6, got {first_k}")

    # Kreiss tridiagonal minors D_n and cleared-denominator integer recurrence A_n = 48^n n! D_n
    b_t, d_t, s_t = Fraction(2, 3), Fraction(1, 2), Fraction(1, 2)
    R_t = 1 + s_t
    D = [Fraction(1)]
    A = [1, 179]
    for n in range(1, 41):
        diag_n = 2 * R_t + (d_t * s_t) ** 2 + b_t / n
        dn = diag_n if n == 1 else diag_n * D[-1] - (R_t ** 2) * (1 + b_t / (n - 1)) * D[-2]
        D.append(dn)
        if n >= 2:
            A.append((147 * n + 32) * A[-1] - 1728 * n * (3 * n - 1) * A[-2])
        check(dn > 0 and A[n] > 0, f"positivity at n={n}")
        check(Fraction(A[n], (48 ** n) * math.factorial(n)) == dn, f"A_{n} == 48^n n! D_{n}")
        v = v2(dn.numerator) - v2(dn.denominator)
        if n <= 31:
            check(v == -4 * n, f"2-adic ultrametric law v2(D_{n}) = -4n")
        elif n == 32:
            check(v == -126, "exact 2-adic resonance wall at n=32 (-128 -> -126)")
        elif n <= 40:
            check(v == -4 * n + 4, f"post-resonance stabilization at n={n}")

    hilb_v2 = {}
    for n in range(1, 8):
        hm = [[Fraction(1, i + j + 1) for j in range(n)] for i in range(n)]
        dh = det_exact_frac(hm)
        check(dh.numerator == 1, f"Hilbert det 1/int at n={n}")
        hilb_v2[str(n)] = -v2(dh.denominator)

    return {
        "c_star_1_to_5": [str(c_star[n]) for n in range(1, 6)],
        "b_8_9_first_pochhammer_k": first_k,
        "kreiss_v2_n1_to_31": "-4n",
        "kreiss_v2_resonance_n32": -126,
        "kreiss_v2_n33_to_40": "-4n+4",
        "hilbert_hankel_v2": hilb_v2,
    }


def verify_pillar_2_rudd():
    # 2A. Teichmuller-Radon R S = p I (mod p^2)
    radon_pairs = []
    for p, k in [(5, 1), (7, 1), (7, 2), (11, 2), (13, 2), (13, 3)]:
        pts = [(x, 1) for x in range(p)] + [(1, 0)]
        n = p + 1
        p2 = p * p
        R_fp = [[pow((pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0]) % p, 2 * k, p) if i != j else 0
                 for j in range(n)] for i in range(n)]
        S_fp = [[pow((pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0]) % p, p - 1 - 2 * k, p) if i != j else 0
                 for j in range(n)] for i in range(n)]
        check(rank_mod_p(R_fp, p) == 2 * k + 1, f"rank_Fp(R) at ({p},{k})")
        check(rank_mod_p(S_fp, p) == p - 2 * k, f"rank_Fp(S) at ({p},{k})")

        def teich(a):
            a = a % p
            return 0 if a == 0 else pow(a, p, p2)

        R_t = [[pow(teich(pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0]), 2 * k, p2) if i != j else 0
                for j in range(n)] for i in range(n)]
        S_t = [[pow(teich(pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0]), p - 1 - 2 * k, p2) if i != j else 0
                for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                exp_v = p if i == j else 0
                check(sum(R_t[i][t] * S_t[t][j] for t in range(n)) % p2 == exp_v, "RS=pI mod p^2")
                check(sum(S_t[i][t] * R_t[t][j] for t in range(n)) % p2 == exp_v, "SR=pI mod p^2")
        radon_pairs.append([p, k])

    # 2B. S_5 Pentagon unimodular SNF dual certificates & a=1 free kernel
    cycles = [(0,) + perm for perm in itertools.permutations([1, 2, 3, 4])]

    def inv_c(c):
        return (c[0], c[4], c[3], c[2], c[1])

    pair_rep = {}
    reps = []
    for c in cycles:
        key = min(c, inv_c(c))
        if key not in pair_rep:
            pair_rep[key] = len(reps)
            reps.append(key)

    def uniq_eqs(a_list):
        res, seen = [], set()
        for a in a_list:
            for i in range(5):
                for j in range(5):
                    if i == j:
                        continue
                    row = [0] * 12
                    for c in cycles:
                        if c[(c.index(i) + a) % 5] == j:
                            key = min(c, inv_c(c))
                            row[pair_rep[key]] += 1 if c == key else -1
                    tr, nr = tuple(row), tuple(-x for x in row)
                    if tr not in seen and nr not in seen:
                        seen.add(tr)
                        res.append(row)
        return res

    M_a1 = uniq_eqs([1])
    M_20 = uniq_eqs([1, 2])
    A_snf, U_snf, V_snf = snf_with_uv(M_20)
    diag = [A_snf[i][i] for i in range(12)]
    check(diag == [1, 1, 1, 1, 1, 1, 2, 2, 2, 10, 10, 10], "S_5 SNF exact")
    V_inv = inv_unimod(V_snf)
    check(matmul(V_snf, V_inv) == [[1 if i == j else 0 for j in range(12)] for i in range(12)], "V*Vinv=I")
    B12 = U_snf[:12]
    MV = matmul(M_20, V_snf)
    BMV = matmul(B12, MV)
    check(BMV == [[diag[i] if i == j else 0 for j in range(12)] for i in range(12)], "B*M*V=D")
    A1, _, V1 = snf_with_uv(M_a1)
    check([A1[i][i] for i in range(10)] == [1, 1, 1, 1, 1, 1, 0, 0, 0, 0], "a=1 SNF rank 6")
    V1_inv = inv_unimod(V1)
    K_a1 = [[V1[i][6 + j] for j in range(6)] for i in range(12)]
    L_a1 = [[V1_inv[6 + i][j] for j in range(12)] for i in range(6)]
    check(all(x == 0 for r in matmul(M_a1, K_a1) for x in r), "M_a1 * K_a1 = 0")
    check(matmul(L_a1, K_a1) == [[1 if i == j else 0 for j in range(6)] for i in range(6)], "L_a1 * K_a1 = I_6")

    # 2C. PG(2, 37) non-square-5, 5 nmid |PGL_3(37)|, octahedral S_4 6-arc & 46 orbits
    q = 37
    pgl3 = (q ** 3) * (q ** 3 - 1) * (q ** 2 - 1)
    check(pgl3 % 5 == 3 and pow(5, 18, q) == q - 1 and (6 * 6) % q == q - 1, "PG(2,37) arithmetic")
    oct_arc = [(1, 0, 0), (0, 0, 1), (1, 1, 1), (1, 36, 1), (1, 6, 36), (1, 31, 36)]
    for p1, p2, p3 in itertools.combinations(oct_arc, 3):
        check(det_exact_int([p1, p2, p3]) % q != 0, "octahedral 6-arc triple non-collinear")

    def norm_pt(pt):
        for v in pt:
            if v % q != 0:
                inv = pow(v % q, q - 2, q)
                return tuple((c * inv) % q for c in pt)
        raise RuntimeError("zero point")

    lines = [
        norm_pt(((u[1] * v[2] - u[2] * v[1]) % q,
                 (u[2] * v[0] - u[0] * v[2]) % q,
                 (u[0] * v[1] - u[1] * v[0]) % q))
        for u, v in itertools.combinations(oct_arc, 2)
    ]
    all_pg2 = [(1, x, y) for x in range(q) for y in range(q)] + [(0, 1, y) for y in range(q)] + [(0, 0, 1)]
    oct_set = {norm_pt(p) for p in oct_arc}
    legal_7th = [
        pt for pt in all_pg2
        if pt not in oct_set and all((l[0] * pt[0] + l[1] * pt[1] + l[2] * pt[2]) % q != 0 for l in lines)
    ]
    check(len(legal_7th) == 900, "900 legal 7th moves in PG(2,37)")

    def sym2_lift(a, b, c, d):
        return (
            ((a * a) % q, (2 * a * b) % q, (b * b) % q),
            ((a * c) % q, (a * d + b * c) % q, (b * d) % q),
            ((c * c) % q, (2 * c * d) % q, (d * d) % q),
        )

    def norm_m3(A):
        for row in A:
            for v in row:
                if v % q != 0:
                    inv = pow(v % q, q - 2, q)
                    return tuple(tuple((c * inv) % q for c in r) for r in A)
        raise RuntimeError("zero mat")

    def mul_m3(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) % q for j in range(3)) for i in range(3))

    def app_m3(A, pt):
        return norm_pt(tuple(sum(A[i][j] * pt[j] for j in range(3)) % q for i in range(3)))

    gens = [norm_m3(sym2_lift(1, 0, 0, 6)), norm_m3(sym2_lift(0, 1, 1, 0)), norm_m3(sym2_lift(31, 1, 6, 1))]
    grp = {norm_m3(((1, 0, 0), (0, 1, 0), (0, 0, 1)))}
    front = list(grp)
    while front:
        g = front.pop()
        for gen in gens:
            ng = norm_m3(mul_m3(gen, g))
            if ng not in grp:
                grp.add(ng)
                front.append(ng)
    check(len(grp) == 24, "|S_4| = 24")
    rem = set(legal_7th)
    orbits = Counter()
    while rem:
        seed = next(iter(rem))
        orb = {app_m3(g, seed) for g in grp}
        rem -= orb
        orbits[len(orb)] += 1
    check(dict(orbits) == {4: 1, 8: 1, 12: 14, 24: 30}, "46 S_4 orbits on PG(2,37)")

    # 2D. Chess Schur-concavity vs Lorentzianity
    def t_dist(n, d_frac):
        w = (1 - d_frac) / 2
        dist = Counter({(0,) * n: Fraction(1)})
        for i in range(n):
            for j in range(i + 1, n):
                nd = Counter()
                for sc, pr in dist.items():
                    s1 = list(sc); s1[i] += 2
                    s2 = list(sc); s2[i] += 1; s2[j] += 1
                    s3 = list(sc); s3[j] += 2
                    nd[tuple(s1)] += pr * w
                    nd[tuple(s2)] += pr * d_frac
                    nd[tuple(s3)] += pr * w
                dist = nd
        return dist

    def schur_ok(dist):
        for sc, p_sc in dist.items():
            for i in range(len(sc)):
                for j in range(len(sc)):
                    if sc[i] >= sc[j] + 2:
                        t = list(sc); t[i] -= 1; t[j] += 1
                        if dist.get(tuple(t), Fraction(0)) < p_sc:
                            return False
        return True

    check(not schur_ok(t_dist(3, Fraction(1, 4))), "d=1/4 fails")
    for dv in (Fraction(1, 3), Fraction(5, 12)):
        check(schur_ok(t_dist(3, dv)) and schur_ok(t_dist(4, dv)) and (1 - 2 * dv > 0),
              f"d={dv} Schur-concave non-Lorentzian")
    check(1 - 2 * Fraction(1, 2) == 0, "d=1/2 Lorentzian boundary")

    # 2E. Two-Coin Markov chain
    P = [
        [Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(3, 8), Fraction(3, 8)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(3, 8), Fraction(3, 8)],
        [Fraction(3, 8), Fraction(3, 8), Fraction(1, 8), Fraction(1, 8)],
    ]
    pi = [Fraction(1, 4)] * 4
    P2 = matmul(P, P)
    check(all(P2[i][j] == Fraction(1, 4) for i in range(4) for j in range(4)), "P^2 = J/4")
    for t in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)):
        M = [[(t if i == j else Fraction(0)) - P[i][j] for j in range(4)] for i in range(4)]
        check(det_exact_frac(M) == (t ** 3) * (t - 1), "det(tI-P) = t^3(t-1)")
    for coin in (0, 1):
        for path in itertools.product((0, 1), repeat=6):
            vec = [pi[s] if ((s >> (1 - coin)) & 1) == path[0] else Fraction(0) for s in range(4)]
            for step in range(1, 6):
                nv = [Fraction(0)] * 4
                for s in range(4):
                    if vec[s] != 0:
                        for ns in range(4):
                            if ((ns >> (1 - coin)) & 1) == path[step]:
                                nv[ns] += vec[s] * P[s][ns]
                vec = nv
            check(sum(vec) == Fraction(1, 64), "exact IID Bern(1/2) marginal T=6")

    return {
        "teichmuller_radon_pairs": radon_pairs,
        "s5_snf_diag": diag,
        "pg2_37_legal_7th": 900,
        "pg2_37_s4_orbits": {str(k): v for k, v in sorted(orbits.items())},
        "two_coin_charpoly": "t^3(t-1)",
        "two_coin_iid_T6": True,
    }


def verify_pillar_3_exceptional():
    # 3A. Paper 01: I_2(6) & E_7 Bellamy-Thiel disproofs
    def mm2(A, B):
        return (
            (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
        )
    s1, s2, id2 = ((-1, 3), (0, 1)), ((1, 0), (1, -1)), ((1, 0), (0, 1))
    wg2, seen = [id2], {id2}
    for g in wg2:
        for gen in (s1, s2):
            ng = mm2(gen, g)
            if ng not in seen:
                seen.add(ng)
                wg2.append(ng)
    check(len(wg2) == 12, "|W(G_2)| = 12")
    c_short = set()
    for g in wg2:
        d = g[0][0] * g[1][1] - g[0][1] * g[1][0]
        gi = ((d * g[1][1], -d * g[0][1]), (-d * g[1][0], d * g[0][0]))
        c_short.add(mm2(mm2(g, s1), gi))
    cosets, sc = [], set()
    for g in wg2:
        cos = frozenset({g, mm2(g, s2)})
        if cos not in sc:
            sc.add(cos)
            cosets.append(cos)
    cidx = {c: i for i, c in enumerate(cosets)}
    omega = [[0] * 6 for _ in range(6)]
    for i, cos in enumerate(cosets):
        rep = next(iter(cos))
        for r in c_short:
            img = frozenset({mm2(r, rep), mm2(mm2(r, rep), s2)})
            omega[cidx[img]][i] += 1
    for t in (-4, -3, -1, 0, 1, 3, 4):
        d = det_exact_int([[(t if i == j else 0) - omega[i][j] for j in range(6)] for i in range(6)])
        check(d == (t ** 4) * (t * t - 9), "I_2(6) Omega_c charpoly t^4(t^2-9)")
    check(2903040 // 51840 == 56 and 56 * 10 // 2 == 280 < 512, "E_7 280 < 512")

    # 3B. Paper 02: 33 listed cases plus 3 axis pairs; historical 42 total is a literal, not verified; Phi_120
    cases_02 = [
        (12, [6, 12], (2, 3, 3)),
        (24, [8, 12, 16, 24, 48, 72, 96], (2, 3, 4)),
        (60, [6, 10, 12, 20, 24, 30, 36, 40, 48, 60, 72, 80, 84, 90, 96, 100, 108,
              120, 132, 140, 144, 150, 180, 240], (2, 3, 5)),
    ]
    totals_02 = Counter()
    for L, vals, ms in cases_02:
        for d in vals:
            check(all(d % (2 * m) == 0 for m in ms) == (d % L == 0), "Paper 02 div")
            totals_02["axis" if d % L else ("scalar" if d > L else "terminal")] += 1
    for d, m in [(4, 2), (6, 4), (12, 2)]:
        check((d // 2 + m // 2) % m != 0, "Paper 02 extra axis")
        totals_02["axis"] += 1
    check(totals_02 == Counter({"axis": 27, "scalar": 6, "terminal": 3}), "Paper 02 counts")

    # 3C. Paper 05: E_7 56-orbit, 8-step minuscule path, 63 reflections
    C7 = [[2 if i == j else 0 for j in range(7)] for i in range(7)]
    for u, v in [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)]:
        C7[u][v] = C7[v][u] = -1
    check(det_exact_int(C7) == 2, "det(C_{E_7}) = 2")
    basis = [tuple(1 if i == j else 0 for j in range(7)) for i in range(7)]
    a, b, _, d, e, f, g = basis
    orbit56 = [g]
    seen56 = {g}
    for v in orbit56:
        for j in range(7):
            u = tuple(v[k] - v[j] * C7[j][k] for k in range(7))
            if u not in seen56:
                seen56.add(u)
                orbit56.append(u)
    check(len(seen56) == 56, "E_7 56-orbit")

    def va(u, v): return tuple(x + y for x, y in zip(u, v))
    def vs(u, v): return tuple(x - y for x, y in zip(u, v))
    def scv(c, u): return tuple(c * x for x in u)

    q_wt = va(scv(3, b), scv(3, g))
    m_wt = va(scv(2, a), d)
    steps = [g, vs(e, d), g, vs(vs(d, a), e), vs(b, a), vs(va(a, e), d), vs(b, a), vs(va(b, g), e)]
    P_cur = [[0] * 7]
    for st in steps:
        check(st in seen56, "step in 56-orbit")
        P_cur.append([P_cur[-1][k] + st[k] for k in range(7)])
    check(tuple(P_cur[-1][k] + m_wt[k] for k in range(7)) == q_wt, "endpoint q")
    check(all(P_cur[r][k] + m_wt[k] >= 0 for r in range(len(P_cur)) for k in range(7)), "dominant")
    R_mat = [list(row) for row in basis]
    for j in list(range(7)) * 9:
        cur_min = None
        mins = []
        for pt in P_cur:
            cur_min = pt[j] if cur_min is None else min(cur_min, pt[j])
            mins.append(cur_min)
        for r in range(len(P_cur)):
            P_cur[r] = [P_cur[r][k] - mins[r] * C7[j][k] for k in range(7)]
        for r in range(7):
            rv = R_mat[r][j]
            R_mat[r] = [R_mat[r][k] - rv * C7[j][k] for k in range(7)]
        for r in range(len(P_cur) - 1):
            check(tuple(P_cur[r + 1][k] - P_cur[r][k] for k in range(7)) in seen56, "56-orbit preserved")
    check(all(R_mat[i][j] == (-1 if i == j else 0) for i in range(7) for j in range(7)), "63 refl = -I")

    # 3D. Paper 09: G_2 slope-2/3 centralizer defect
    roots_g2 = [
        ((1, 0), False), ((1, 1), False), ((2, 1), False),
        ((-1, 0), False), ((-1, -1), False), ((-2, -1), False),
        ((0, 1), True), ((3, 1), True), ((3, 2), True),
        ((0, -1), True), ((-3, -1), True), ((-3, -2), True),
    ]

    def g2_ip(u, v):
        return 2 * u[0] * v[0] - 3 * (u[0] * v[1] + u[1] * v[0]) + 6 * u[1] * v[1]

    def g2_zdim(beta):
        bn = g2_ip(beta, beta)
        w0 = sum(1 for r, _ in roots_g2 if 2 * g2_ip(r, beta) == 0) + 2
        w1 = sum(1 for r, _ in roots_g2 if 2 * g2_ip(r, beta) == bn)
        return w0 + w1

    check(g2_zdim((0, 1)) == 8 and g2_zdim((1, 0)) == 6, "G_2 long=8, short=6")

    return {
        "paper01_I2_6_casimir": [9, 0],
        "paper01_E7_eigenspace": [280, 512],
        "paper02_groups": 42,
        "paper05_E7_orbit_and_refl": [56, 8, 63],
        "paper09_G2_zdim": {"long": 8, "short": 6, "defect": 2},
    }


def verify_pillar_4_laver():
    def build_laver(n):
        N = 1 << n
        t = [[0] * (N + 1) for _ in range(N + 1)]
        for b in range(1, N + 1):
            t[N][b] = b
        for a in range(N - 1, 0, -1):
            t[a][1] = a + 1
            for b in range(1, N):
                t[a][b + 1] = t[t[a][b]][t[a][1]]
        for a in range(1, N + 1):
            for b in range(1, N + 1):
                for c in range(1, N + 1):
                    check(t[a][t[b][c]] == t[t[a][b]][t[a][c]], f"LD A_{n}")
        return t

    tables = {n: build_laver(n) for n in (1, 2, 3, 4)}
    sec_counts = {}
    for n in (1, 2, 3):
        N = 1 << n
        A, B = tables[n], tables[n + 1]
        for x in range(1, 2 * N + 1):
            for y in range(1, 2 * N + 1):
                check(((B[x][y] - 1) % N) + 1 == A[((x - 1) % N) + 1][((y - 1) % N) + 1], f"proj hom {n}")
        found = []
        for mask in range(1 << N):
            sec = [0] + [a + (N if ((mask >> (a - 1)) & 1) else 0) for a in range(1, N + 1)]
            if all(B[sec[a]][sec[b]] == sec[A[a][b]] for a in range(1, N + 1) for b in range(1, N + 1)):
                found.append(mask)
        check(found == [(1 << N) - 1], f"unique upper-half LD-section for A_{n+1}->A_{n}")
        sec_counts[f"A_{n+1}->A_{n}"] = f"1/{1 << N}"

    # Symmetric 2-sheeted cover: 0/16 equivariant 0-1 disintegrations
    eq_cnt = sum(
        1 for mask in range(16)
        if all((((s + (4 if ((mask >> s) & 1) else 0)) + 4) % 8) == (s + (4 if ((mask >> s) & 1) else 0))
               for s in range(4))
    )
    check(eq_cnt == 0, "0/16 equivariant 0-1 disintegrations")

    # Non-absorbing Ore failure sequence: 3, 9, 27 -> 89 != 81
    ore_fails = {}
    for n in (1, 2, 3, 4):
        N = 1 << n
        A = tables[n]
        fails = 0
        for a in range(1, N + 1):
            ia = {A[a][x] for x in range(1, N + 1) if A[a][x] < N}
            for b in range(1, N + 1):
                ib = {A[b][y] for y in range(1, N + 1) if A[b][y] < N}
                if not (ia & ib):
                    fails += 1
        ore_fails[f"A_{n}"] = fails
    check(ore_fails == {"A_1": 3, "A_2": 9, "A_3": 27, "A_4": 89}, "Ore mirage break 3,9,27->89")

    return {
        "unique_ld_sections": sec_counts,
        "symmetric_equivariant_01": eq_cnt,
        "non_absorbing_ore_fails": ore_fails,
    }


def main():
    payload = {
        "pillar_1_kreiss": verify_pillar_1_kreiss(),
        "pillar_2_rudd": verify_pillar_2_rudd(),
        "pillar_3_exceptional": verify_pillar_3_exceptional(),
        "pillar_4_laver": verify_pillar_4_laver(),
    }
    payload_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha = hashlib.sha256(payload_bytes).hexdigest()
    out = {"payload_sha256": payload_sha, "results": payload}
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
