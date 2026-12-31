#!/usr/bin/env python3
"""Independent exact-arithmetic verifier.

Verifies the lower-Hessenberg tilted lattice M_m^(R), its determinant,
minimum, cyclic quotient, exponent obstruction, rank cyclic peak family,
the post-tiling torus drop, and the radical-free rational Sturm
stability certificate for cubic 3-lens cells.

Zero floats. Zero bare asserts. All arithmetic is exact integer or
fractions.Fraction. Run identically under:
  python3 -I -B verify_independent.py
  python3 -I -O -B verify_independent.py
  python3 -I -B -W error verify_independent.py
"""

import ast
import itertools
import math
import sys
from fractions import Fraction as F


class CheckFailure(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise CheckFailure(msg)


# --------------------------------------------------------------------------
# Integer helpers and matrices
# --------------------------------------------------------------------------

def cent(a, n):
    r = a % n
    return r if r <= n - r else n - r


def hess_entry(R, m, i, j):
    if j == i + 1:
        return 1
    if j <= i:
        return ((-1) ** (i - j)) * (m ** (R - (i - j)))
    return 0


def hess_matrix(R, m):
    d = R + 1
    return [[hess_entry(R, m, i, j) for j in range(d)] for i in range(d)]


def bareiss_det(A):
    n = len(A)
    if n == 0:
        return 1
    a = [row[:] for row in A]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                need(num % prev == 0, "bareiss divisibility")
                a[i][j] = num // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def adjugate(A):
    n = len(A)
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [[A[u][v] for v in range(n) if v != j]
                     for u in range(n) if u != i]
            adj[j][i] = ((-1) ** (i + j)) * bareiss_det(minor)
    return adj


def matmul(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)]
            for i in range(n)]


def rowmul(vec, A):
    d = len(A)
    return [sum(vec[i] * A[i][j] for i in range(d)) for j in range(d)]


def dotp(x, y):
    return sum(x[i] * y[i] for i in range(len(x)))


def g_vec(R, m):
    d = R + 1
    n = m ** (R + 1) + 1
    out = [1]
    for j in range(1, d):
        out.append(((-1) ** j) * (m ** (R + 1 - j)) * (n ** (j - 1)))
    return out


# --------------------------------------------------------------------------
# Polynomial arithmetic over Fraction
# --------------------------------------------------------------------------

def ptrim(p):
    q = list(p)
    while q and q[-1] == 0:
        q.pop()
    return q


def padd(a, b):
    r = [F(0)] * max(len(a), len(b))
    for i in range(len(a)):
        r[i] += a[i]
    for i in range(len(b)):
        r[i] += b[i]
    return ptrim(r)


def psub(a, b):
    return padd(a, [-x for x in b])


def pmul(a, b):
    if not a or not b:
        return []
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return ptrim(r)


def pscale(a, c):
    return ptrim([x * F(c) for x in a])


def pderiv(a):
    return ptrim([a[i] * i for i in range(1, len(a))])


def peval(a, x):
    r = F(0)
    for c in reversed(a):
        r = r * x + c
    return r


def pdivmod(a, b):
    a = ptrim(a)
    b = ptrim(b)
    if not b:
        raise ZeroDivisionError("poly division by zero")
    q = [F(0)] * max(0, len(a) - len(b) + 1)
    r = list(a)
    while r and len(r) >= len(b):
        d = len(r) - len(b)
        c = r[-1] / b[-1]
        q[d] = c
        for i in range(len(b)):
            r[d + i] -= c * b[i]
        r = ptrim(r)
    return ptrim(q), ptrim(r)


def pgcd(a, b):
    a = ptrim(a)
    b = ptrim(b)
    while b:
        _, r = pdivmod(a, b)
        a, b = b, r
    if a:
        lc = a[-1]
        a = [x / lc for x in a]
    return ptrim(a)


def odd_part(a):
    a = ptrim(a)
    if len(a) <= 1:
        return [F(1)] if a else []
    g = pgcd(a, pderiv(a))
    f, _ = pdivmod(a, g)
    v = odd_part(g)
    h = pgcd(f, v)
    fh, _ = pdivmod(f, h)
    vh, _ = pdivmod(v, h)
    u = pmul(fh, vh)
    if u:
        lc = u[-1]
        u = [x / lc for x in u]
    return ptrim(u)


def div_by_root(p, r):
    q = [F(0)] * max(0, len(p) - 1)
    rem = list(p)
    for i in range(len(rem) - 1, 0, -1):
        c = rem[i]
        q[i - 1] = c
        rem[i - 1] += c * r
    need(rem[0] == 0, "exact linear factor division")
    return ptrim(q)


def sturm_chain(p):
    p = ptrim(p)
    if not p:
        return []
    ch = [p, pderiv(p)]
    while ch[-1] and len(ch[-1]) > 1:
        _, r = pdivmod(ch[-2], ch[-1])
        if not r:
            break
        ch.append(pscale(r, -1))
        if len(ch[-1]) <= 1:
            break
    return ch


def sign_at(p, x):
    v = peval(p, x)
    return (v > 0) - (v < 0)


def variations(chain, x):
    signs = [sign_at(p, x) for p in chain]
    signs = [s for s in signs if s != 0]
    return sum(1 for i in range(len(signs) - 1)
               if signs[i] * signs[i + 1] < 0)


def interior_root_count(p, a, b):
    p = ptrim(p)
    if len(p) <= 1:
        return 0
    ch = sturm_chain(p)
    return variations(ch, a) - variations(ch, b)


def strip_endpoint_factors(p, a, b):
    q = ptrim(p)
    while q and peval(q, a) == 0:
        q = div_by_root(q, a)
    while q and peval(q, b) == 0:
        q = pscale(div_by_root(q, b), -1)
    return q


def nonnegative_on(p, a, b):
    a = F(a)
    b = F(b)
    p = ptrim(p)
    if not p:
        return True
    if a == b:
        return peval(p, a) >= 0
    q = strip_endpoint_factors(p, a, b)
    if not q:
        return True
    if peval(q, a) <= 0 or peval(q, b) <= 0:
        return False
    u = odd_part(q)
    if len(u) <= 1:
        return True
    return interior_root_count(u, a, b) == 0


def stable_on(T, a, b):
    up = padd([F(2)], [-c for c in T])
    lo = padd([F(2)], T)
    return nonnegative_on(up, a, b) and nonnegative_on(lo, a, b)


def compose_affine(p, a, b):
    lin = [F(a), F(b) - F(a)]
    res = [F(0)]
    for c in reversed(p):
        res = padd(pmul(res, lin), [F(c)])
    return ptrim(res)


def power_to_bernstein(q):
    q = ptrim(q)
    deg = max(0, len(q) - 1)
    out = []
    for k in range(deg + 1):
        s = F(0)
        for j in range(k + 1):
            if j < len(q):
                s += q[j] * F(math.comb(k, j), math.comb(deg, j))
        out.append(s)
    return out


# --------------------------------------------------------------------------
# Verification sections
# --------------------------------------------------------------------------

def sec_entry_identity(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        d = R + 1
        for m in range(2, mmax + 1):
            n = m ** (R + 1) + 1
            for i in range(1, d):
                for j in range(d):
                    lhs = hess_entry(R, m, i - 1, j) + m * hess_entry(R, m, i, j)
                    if j == i:
                        rhs = n
                    elif j == i + 1:
                        rhs = m
                    else:
                        rhs = 0
                    need(lhs == rhs, "entry identity")
                    cnt += 1
    return cnt


def sec_bidiagonal(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        d = R + 1
        for m in range(2, mmax + 1):
            n = m ** (R + 1) + 1
            q = m ** R
            E = [[0] * d for _ in range(d)]
            E[0][0] = 1
            for i in range(1, d):
                E[i][i - 1] = 1
                E[i][i] = m
            need(bareiss_det(E) == m ** R, "det E")
            cnt += 1
            M = hess_matrix(R, m)
            P = matmul(E, M)
            for j in range(d):
                exp = q if j == 0 else (1 if j == 1 else 0)
                need(P[0][j] == exp, "row 0 of E M")
                cnt += 1
            for i in range(1, d):
                for j in range(d):
                    if j == i:
                        exp = n
                    elif j == i + 1:
                        exp = m
                    else:
                        exp = 0
                    need(P[i][j] == exp, "bidiagonal E M")
                    cnt += 1
            need(bareiss_det(P) == q * (n ** R), "det E M")
            cnt += 1
            need(bareiss_det(M) == n ** R, "det M")
            cnt += 1
    return cnt


def sec_determinants(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        d = R + 1
        for m in range(2, mmax + 1):
            n = m ** (R + 1) + 1
            M = hess_matrix(R, m)
            minors = []
            for k in range(1, d + 1):
                sub = [[M[i][j] for j in range(k)] for i in range(k)]
                dk = bareiss_det(sub)
                minors.append(dk)
                need(dk == (m ** (d - k)) * (n ** (k - 1)),
                     "leading minor closed form")
                cnt += 1
            for k in range(1, d):
                need(m * minors[k] == n * minors[k - 1], "minor recursion")
                cnt += 1
            corner = [[M[i][j] for j in range(1, d)] for i in range(R)]
            need(bareiss_det(corner) == 1, "corner minor")
            cnt += 1
            adj = adjugate(M)
            need(adj[0][R] == ((-1) ** R), "adj corner entry")
            cnt += 1
    return cnt


def sec_adjugate_and_min(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        d = R + 1
        for m in range(2, mmax + 1):
            q = m ** R
            n = m ** (R + 1) + 1
            N = n ** R
            M = hess_matrix(R, m)
            adj = adjugate(M)
            prod = matmul(M, adj)
            for i in range(d):
                for j in range(d):
                    need(prod[i][j] == (N if i == j else 0),
                         "M adj(M) = det I")
                    cnt += 1
            bound = max(((q - 1) * sum(abs(adj[i][j]) for i in range(d))) // N
                        for j in range(d))
            need(bound <= 1, "adjugate coefficient bound <= 1")
            cnt += 1
            row0 = M[0]
            need(max(abs(x) for x in row0) == q, "row0 attains q")
            need(row0[0] == q, "row0 diagonal q")
            cnt += 2
            if bound == 0:
                cnt += 1
            else:
                for c in itertools.product(range(-bound, bound + 1), repeat=d):
                    if not any(c):
                        continue
                    v = rowmul(list(c), M)
                    need(max(abs(x) for x in v) >= q,
                         "no short nonzero lattice vector")
                    cnt += 1
    return cnt


def sec_cyclic_quotient(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        d = R + 1
        for m in range(2, mmax + 1):
            q = m ** R
            n = m ** (R + 1) + 1
            N = n ** R
            M = hess_matrix(R, m)
            g = g_vec(R, m)
            adj = adjugate(M)
            sign = (-1) ** R
            for j in range(d):
                need(g[j] == sign * adj[j][R], "g equals signed adj column")
                cnt += 1
            for i in range(d):
                val = sum(M[i][j] * g[j] for j in range(d))
                exp = sign * N if i == R else 0
                need(val == exp, "row orthogonality to g")
                cnt += 1
            # elimination algorithm on basis vectors and rows
            test_vectors = []
            for i in range(d):
                e = [0] * d
                e[i] = 1
                test_vectors.append(e)
            for i in range(d):
                test_vectors.append(M[i][:])
            for t in range(1, 4):
                test_vectors.append([((t + 3) ** (j + 1)) % 7 - 3 for j in range(d)])
            for x in test_vectors:
                y = x[:]
                for j in range(R, 0, -1):
                    c = y[j]
                    rowj = M[j - 1]
                    for k in range(d):
                        y[k] -= c * rowj[k]
                need(all(y[j] == 0 for j in range(1, d)),
                     "elimination clears positive coordinates")
                need(y[0] == dotp(x, g), "elimination leaves dot(x,g) e0")
                cnt += 2
            # N e0 in the lattice
            last = M[R][:]
            for j in range(R, 0, -1):
                c = last[j]
                rowj = M[j - 1]
                for k in range(d):
                    last[k] -= c * rowj[k]
            need(all(last[j] == 0 for j in range(1, d))
                 and abs(last[0]) == N, "N e0 in lattice")
            cnt += 1
            for i in range(d):
                period = N // math.gcd(N, g[i])
                exp = n ** (R if i == 0 else d - i)
                need(period == exp, "axis period")
                cnt += 1
            need(min(n ** (R if i == 0 else d - i) for i in range(d)) == n
                 and n > q, "shortest axis period exceeds q")
            cnt += 1
    return cnt


def sec_exponent(Rmax, mmax):
    cnt = 0
    for m in range(2, mmax + 1):
        R = 1
        d = 2
        n = m ** 2 + 1
        N = n
        M = hess_matrix(R, m)
        adj = adjugate(M)
        for i in range(d):
            for j in range(d):
                need((n * adj[i][j]) % N == 0, "R=1 n M^-1 integral")
                cnt += 1
    for R in range(2, Rmax + 1):
        for m in range(2, mmax + 1):
            n = m ** (R + 1) + 1
            N = n ** R
            M = hess_matrix(R, m)
            adj = adjugate(M)
            need(adj[0][R] == ((-1) ** R), "adj[0][R] sign")
            cnt += 1
            need((n * adj[0][R]) % N != 0, "n M^-1 not integral")
            cnt += 1
    return cnt


def sec_peak(Rmax, mmax):
    cnt = 0
    for R in range(1, Rmax + 1):
        for m in range(2, mmax + 1):
            q = m ** R
            n = m ** (R + 1) + 1
            N = n ** R
            need(q ** (R + 2) > N, "peak upper")
            need(q ** (R + 1) <= N, "peak lower")
            need((m - 1) * (m ** (R + 1)) > 1, "volume gap")
            cnt += 3
    return cnt


def exact_mu(n, R):
    d = R + 1
    cnrow = [cent(x, n) for x in range(n)]
    best = -1
    arg = None
    for c in itertools.product(range(n), repeat=d):
        if not any(c):
            continue
        mn = n
        for t in range(1, n):
            mx = 0
            for x in c:
                v = cnrow[(t * x) % n]
                if v > mx:
                    mx = v
            if mx < mn:
                mn = mx
            if mn == 0:
                break
        if mn > best:
            best = mn
            arg = c
    return best, arg


def drop_exists_all_primitive(n, R, q):
    d = R + 1
    cnrow = [cent(x, n) for x in range(n)]
    centros = 0
    prim = 0
    for c in itertools.product(range(n), repeat=d):
        if not any(c):
            continue
        g = n
        for x in c:
            g = math.gcd(g, x)
        if g != 1:
            continue
        prim += 1
        ok = False
        for t in range(1, n):
            mx = 0
            for x in c:
                v = cnrow[(t * x) % n]
                if v > mx:
                    mx = v
                if mx >= q:
                    break
            if mx < q:
                ok = True
                break
        if not ok:
            centros += 1
    return prim, centros


def sec_torus(Rmax, mmax):
    cnt = 0
    # exact small mu values
    for (n, R, expected) in [(9, 2, 3), (28, 2, 8), (17, 3, 7)]:
        val, _arg = exact_mu(n, R)
        need(val == expected, "exact mu value")
        cnt += 1
    # exhaustive drop existence for R=2, m=2..5 and R=3, m=2
    for (R, m) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2)]:
        n = m ** (R + 1) + 1
        q = m ** R
        prim, centros = drop_exists_all_primitive(n, R, q)
        need(centros == 0, "exhaustive drop for primitive vectors")
        need(prim > 0, "primitive vectors present")
        cnt += 2
    # canonical generator witness for R=2..5, m=2..10
    for R in range(2, Rmax + 1):
        for m in range(2, mmax + 1):
            n = m ** (R + 1) + 1
            q = m ** R
            t = q - m + 1
            c = [pow(m, j, n) for j in range(R + 1)]
            norm = max(cent(t * x, n) for x in c)
            need(norm == q - m + 1, "canonical witness exact norm")
            need(norm < q, "canonical witness drops")
            cnt += 2
    # m=2 pigeonhole structure for R=2..8
    for R in range(2, 9):
        n = 2 ** (R + 1) + 1
        q = 2 ** R
        need(R + 1 < q, "pigeonhole count inequality")
        need(n % 2 == 1 and math.gcd(q, n) == 1, "unit target gap")
        cnt += 2
        if R <= 6:
            for c in range(1, n):
                if math.gcd(c, n) != 1:
                    hits_any = sum(1 for j in range(1, n)
                                   if cent(j * c, n) == q)
                    need(hits_any == 0, "non-unit never hits q")
                    cnt += 1
                else:
                    hits = sum(1 for j in range(1, q + 1)
                               if cent(j * c, n) == q)
                    need(hits <= 1, "unit hits at most once in [1,q]")
                    cnt += 1
    # even-R divisor ceiling (d=3)
    for R in (2, 4, 6):
        n = 2 ** (R + 1) + 1
        q = 2 ** R
        d = R + 1
        need(n % 3 == 0, "3 divides n for even R")
        cnt += 1
        mu3 = -1
        for c in itertools.product(range(3), repeat=d):
            if not any(c):
                continue
            mn = 3
            for t in (1, 2):
                mx = max(cent(t * x, 3) for x in c)
                mn = min(mn, mx)
            mu3 = max(mu3, mn)
        need(mu3 == 1, "mu(3,R,R+1) = 1")
        cnt += 1
        need((n // 3) * mu3 < q, "divisor ceiling strictly below q")
        cnt += 1
    return cnt


def sec_cubic():
    cnt = 0
    T = [F(1), F(-5), F(6), F(-2)]           # 1 - 5s + 6s^2 - 2s^3
    Tx = [F(0), F(1), F(0), F(-2)]           # x - 2x^3 in shifted variable
    # factorization T(s) = (s-1)(1-2(s-1)^2)
    for a in range(-4, 6):
        for b in range(1, 5):
            s = F(a, b)
            x = s - 1
            need(peval(T, s) == x * (1 - 2 * x * x), "cubic factorization")
            cnt += 1
    # global bound |T| <= 1 on [-1,1] in x, hence |T| <= 1 on [0,2]
    need(nonnegative_on(padd([F(1)], [-c for c in Tx]), F(-1), F(1)),
         "1 - Tx nonnegative on [-1,1]")
    need(nonnegative_on(padd([F(1)], Tx), F(-1), F(1)),
         "1 + Tx nonnegative on [-1,1]")
    cnt += 2
    need(peval(Tx, F(-1)) == 1 and peval(Tx, F(1)) == -1, "endpoint extrema")
    cnt += 1
    # stability of T on [0,2] and Bernstein coefficients
    need(stable_on(T, 0, 2), "T stable on [0,2]")
    cnt += 1
    q2 = compose_affine(T, 0, 2)
    bern = power_to_bernstein(q2)
    need(bern == [F(1), F(-7, 3), F(7, 3), F(-1)], "Bernstein coefficients")
    need([3 * b for b in bern] == [F(3), F(-7), F(7), F(-3)],
         "scaled Bernstein coefficients")
    cnt += 2
    need(any(b < F(-2) or b > F(2) for b in bern), "Bernstein box fails")
    cnt += 1
    # power-to-Bernstein reconstruction identity
    for a in range(0, 7):
        t = F(a, 6)
        val = peval(q2, t)
        b0 = (1 - t) ** 3
        b1 = 3 * t * (1 - t) ** 2
        b2 = 3 * t * t * (1 - t)
        b3 = t ** 3
        rec = bern[0] * b0 + bern[1] * b1 + bern[2] * b2 + bern[3] * b3
        need(val == rec, "Bernstein reconstruction")
        cnt += 1
    # trace from explicit SL2(Z) matrices
    H = lambda s: [[F(1), F(0)], [F(s), F(1)]]
    def tr_prod(A, B, C, s):
        P = H(s)
        for X in (A, H(-s), B, H(s), C):
            P = matmul(P, X)
        return P[0][0] + P[1][1]
    def det2(A):
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]
    A = [[F(1), F(1)], [F(0), F(1)]]
    B = [[F(-2), F(1)], [F(-1), F(0)]]
    C = [[F(-1), F(2)], [F(0), F(-1)]]
    for X in (A, B, C):
        need(det2(X) == 1, "unimodular constant")
        cnt += 1
    for s in (F(-1), F(0), F(1, 2), F(1), F(2)):
        need(tr_prod(A, B, C, s) == peval(T, s), "trace equals cubic")
        cnt += 1
    # explicit signed Sturm chains as polynomial identities
    e = 1
    P = [F(2), F(-1), F(0), F(2)]
    D = [F(-1), F(0), F(6)]
    L = [F(-3), F(1)]
    K = -53
    need(pscale(P, 3) == psub(pmul([F(0), F(1)], D), pscale(L, 2)),
         "chain1 first identity")
    need(D == psub(pmul([F(18 * e), F(6)], L), [F(K)]),
         "chain1 second identity")
    e = -1
    P2 = [F(2), F(1), F(0), F(-2)]
    D2 = [F(1), F(0), F(-6)]
    L2 = [F(-3), F(-1)]
    K2 = 53
    need(pscale(P2, 3) == psub(pmul([F(0), F(1)], D2), pscale(L2, 2)),
         "chain2 first identity")
    need(D2 == psub(pmul([F(18 * e), F(6)], L2), [F(K2)]),
         "chain2 second identity")
    cnt += 4
    # endpoint variation counts equal => zero interior roots
    for (P_, D_, L_, K_) in (
        ([F(2), F(-1), F(0), F(2)], [F(-1), F(0), F(6)], [F(-3), F(1)], -53),
        ([F(2), F(1), F(0), F(-2)], [F(1), F(0), F(-6)], [F(-3), F(-1)], 53),
    ):
        ch = [P_, D_, L_, [F(K_)]]
        need(variations(ch, F(-1)) == variations(ch, F(1)),
             "signed chain variations equal")
        cnt += 1
        need(peval(P_, F(-1)) > 0 and peval(P_, F(1)) > 0,
             "signed chain endpoint positivity")
        cnt += 1
    # unstable witnesses
    T1 = [F(-1), F(9), F(0), F(-2)]
    A1 = [[F(1), F(2)], [F(0), F(1)]]
    B1 = [[F(-1), F(-1)], [F(-1), F(-2)]]
    C1 = [[F(-1), F(-1)], [F(1), F(0)]]
    for X in (A1, B1, C1):
        need(det2(X) == 1, "unimodular constant T1")
        cnt += 1
    for s in (F(-1), F(0), F(1, 2), F(1), F(2)):
        need(tr_prod(A1, B1, C1, s) == peval(T1, s), "trace equals T1")
        cnt += 1
    need(not stable_on(T1, 0, 2), "T1 rejected")
    need(peval(T1, F(1)) > 2, "T1 interior exceeds 2")
    need(abs(peval(T1, F(0))) < 2 and abs(peval(T1, F(2))) < 2,
         "T1 endpoints under 2")
    cnt += 3
    T2 = [F(2), F(3), F(-2), F(-1)]
    need(not stable_on(T2, 0, 1), "T2 rejected")
    need(peval(T2, F(0)) == 2 and peval(T2, F(1)) == 2, "T2 endpoint values")
    need(peval(T2, F(1, 2)) > 2, "T2 interior exceeds 2")
    cnt += 3
    # irrational turning points (discriminants not perfect squares)
    for (d2, d1, d0) in ((-6, 12, -5), (-6, 0, 9), (-3, -4, 3)):
        disc = d1 * d1 - 4 * d2 * d0
        need(disc > 0 and math.isqrt(disc) ** 2 != disc,
             "irrational turning points")
        cnt += 1
    # general rational Sturm criterion on synthetic polynomials
    need(nonnegative_on(pmul([F(-1, 2), F(1)], [F(-1, 2), F(1)]), F(0), F(1)),
         "double root accepted")
    cnt += 1
    need(not nonnegative_on(pmul([F(-1, 2), F(1)], [F(-3, 4), F(1)]),
                            F(0), F(1)),
         "two simple interior roots rejected")
    cnt += 1
    need(nonnegative_on(pmul(pmul([F(0), F(1)], [F(1), F(-1)]),
                             [F(2), F(1)]), F(0), F(1)),
         "endpoint zeros stripped accepted")
    cnt += 1
    need(not nonnegative_on(pmul([F(-1)], pmul([F(-1, 2), F(1)],
                                               [F(-1, 2), F(1)])), F(0), F(1)),
         "negative double root rejected")
    cnt += 1
    return cnt


def sec_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    floats = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        if isinstance(node, ast.Assert):
            asserts += 1
    need(floats == 0, "no float literals")
    need(asserts == 0, "no bare assert statements")
    return 1


def main():
    sections = []

    def run(name, fn, *args):
        c = fn(*args)
        sections.append((name, c))
        print(name + ": " + str(c) + " checks PASS")
        return c

    print("=== Independent Exact Verification ===")
    print("Exact integer/Fraction arithmetic. Zero floats. Zero bare asserts.")
    print()
    total = 0
    total += run("entry_identity", sec_entry_identity, 6, 10)
    total += run("bidiagonal_reduction", sec_bidiagonal, 5, 8)
    total += run("determinants_and_corner", sec_determinants, 6, 10)
    total += run("adjugate_and_minimum", sec_adjugate_and_min, 5, 7)
    total += run("cyclic_quotient", sec_cyclic_quotient, 5, 8)
    total += run("exponent_obstruction", sec_exponent, 6, 10)
    total += run("rank_cyclic_peak", sec_peak, 6, 10)
    total += run("torus_drop", sec_torus, 5, 10)
    total += run("cubic_sturm", sec_cubic)
    total += run("ast_audit", sec_ast_audit)
    print()
    print("TOTAL: " + str(total) + " checks PASS")
    print("ALL INDEPENDENT CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except CheckFailure as exc:
        print("VERIFICATION FAILED: " + str(exc), file=sys.stderr)
        sys.exit(1)
