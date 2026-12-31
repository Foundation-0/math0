#!/usr/bin/env python3
"""Exact checks for MANUSCRIPT.md: cubic norms, the Hodge index theorem, relative position.

Integers and fractions only, standard library only. Usage:
    verify_hodge_motives_bridge.py [--jobs N] [--group NAME]      1 <= N <= 4
Exit codes: 0 all checks pass, 1 a check fails, 2 usage error.
"""
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt

HALF = Fraction(1, 2)


# ---------------------------------------------------------------- exact linear algebra
def echelon(rows):
    """Row echelon form over Q by sparse elimination: {pivot column: row as a dict}."""
    piv = {}
    for r in rows:
        v = {j: Fraction(x) for j, x in enumerate(r) if x}
        while v:
            j = min(v)
            if j not in piv:
                c = v[j]
                piv[j] = {k: Fraction(x, c) for k, x in v.items()}
                break
            c = v[j]
            for k, x in piv[j].items():
                y = v.get(k, 0) - c * x
                if y:
                    v[k] = y
                else:
                    v.pop(k, None)
    return piv


def rank(rows):
    return len(echelon(rows))


def sparse_meet(U1, U2, n):
    """Basis of the intersection of two row spaces in Q^n (Zassenhaus)."""
    piv = echelon([list(u) + list(u) for u in U1] + [list(w) + [0] * n for w in U2])
    return [[r.get(n + k, 0) for k in range(n)] for j, r in piv.items() if j >= n]


def nullspace(rows, n):
    """Basis of {x in Q^n : row.x = 0 for all rows}."""
    m = [[Fraction(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        t = m[r][c]
        m[r] = [Fraction(x, t) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    out = []
    for c in range(n):
        if c not in piv:
            v = [Fraction(0)] * n
            v[c] = Fraction(1)
            for i, p in enumerate(piv):
                v[p] = -m[i][c]
            out.append(v)
    return out


def inertia(mat):
    """(positive, negative, zero) inertia of a symmetric rational matrix (Sylvester)."""
    m = [[Fraction(x) for x in r] for r in mat]
    pos = neg = 0
    while m:
        n = len(m)
        p = next((i for i in range(n) if m[i][i]), None)
        if p is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if m[i][j]), None)
            if pair is None:
                return pos, neg, n
            i, j = pair                                  # basis change e_i -> e_i + e_j
            m[i] = [x + y for x, y in zip(m[i], m[j])]
            for row in m:
                row[i] += row[j]
            p = i
        d = m[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        keep = [i for i in range(n) if i != p]
        m = [[m[i][j] - Fraction(m[i][p] * m[p][j], d) for j in keep] for i in keep]
    return pos, neg, 0


def det(mat):
    m = [[Fraction(x) for x in r] for r in mat]
    n, out = len(m), Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for i in range(c + 1, n):
            f = Fraction(m[i][c], m[c][c])
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return out


def crank(vectors):
    """Complex rank of vectors given as (real part, imaginary part), by realification."""
    rows = []
    for a, b in vectors:
        rows.append(list(a) + list(b))
        rows.append([-x for x in b] + list(a))
    r = rank(rows)
    if r % 2:
        raise ValueError("odd real rank")
    return r // 2


# ---------------------------------------------------------------- octonions
def table_from_fano():
    """Structure constants from the oriented lines of the Fano plane."""
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)):
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y], t[y][x] = (1, z), (-1, z)
    return t


FANO = table_from_fano()


def omul(x, y):
    out = [0] * 8
    for i, a in enumerate(x):
        if a:
            row = FANO[i]
            for j, b in enumerate(y):
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out


def omul_c3(x, y):
    """The corpus law on C + C^3: (a,z)(b,w) = (ab - sum z conj w, a w + conj(b) z + conj(z x w))."""
    def cm(p, q):
        return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])

    def cj(p):
        return (p[0], -p[1])

    def split(t):
        return (t[0], t[1]), [(t[2], t[3]), (t[4], t[5]), (t[6], -t[7])]
    (a, z), (b, w) = split(x), split(y)
    h = cm(a, b)
    for p, q in zip(z, w):
        u = cm(p, cj(q))
        h = (h[0] - u[0], h[1] - u[1])
    vec = []
    for k in range(3):
        p, q = (k + 1) % 3, (k + 2) % 3
        u, v = cm(z[p], w[q]), cm(z[q], w[p])
        cr = cj((u[0] - v[0], u[1] - v[1]))
        s, t = cm(a, w[k]), cm(cj(b), z[k])
        vec.append((s[0] + t[0] + cr[0], s[1] + t[1] + cr[1]))
    return [h[0], h[1], vec[0][0], vec[0][1], vec[1][0], vec[1][1], vec[2][0], -vec[2][1]]


def omul_cd(x, y):
    """Cayley-Dickson doubling (a,b)(c,d) = (ac - conj(d) b, da + b conj(c)), from the reals up."""
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]

    def cj(u):
        return [u[0]] + [-t for t in u[1:]]
    return ([p - q for p, q in zip(omul_cd(a, c), omul_cd(cj(d), b))] + [p + q for p, q in zip(omul_cd(d, a), omul_cd(b, cj(c)))])


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def unit(k):
    return [1 if i == k else 0 for i in range(8)]


# ---------------------------------------------------------------- the algebra J = J3(O): (d1,d2,d3,x1,x2,x3)
def mk(d, x1=None, x2=None, x3=None):
    z = [0] * 8
    return list(d) + list(x1 or z) + list(x2 or z) + list(x3 or z)


def slots(X):
    return X[:3], [X[3:11], X[11:19], X[19:27]]


ONE = mk((1, 1, 1))


def basis(a=8):
    """Coordinate basis of J3 of the composition algebra of dimension a = 1, 2, 4, 8."""
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        v = [0] * 27
        v[i] = 1
        out.append(v)
    return out


def add(*vs):
    return [sum(c) for c in zip(*vs)]


def scale(c, X):
    return [c * t for t in X]


def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def tr(X):
    return X[0] + X[1] + X[2]


def T(X, Y):
    """Trace form tr(X o Y)."""
    return sum(a * b for a, b in zip(X[:3], Y[:3])) + 2 * sum(a * b for a, b in zip(X[3:], Y[3:]))


def jordan(X, Y):
    """X o Y = (XY + YX)/2 from the matrix entries."""
    d, x = slots(X)
    e, y = slots(Y)
    diag = [d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
            for i in range(3)]
    out = list(diag)
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        u, v = oconj(omul(y[j], x[k])), oconj(omul(x[j], y[k]))
        out += [HALF * ((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t]) for t in range(8)]
    return out


def matrix(X):
    """The Hermitian 3x3 matrix of X: slot x1 sits at 23, x2 at 31, x3 at 12."""
    d, x = slots(X)
    m = [[[d[i] if i == j and k == 0 else 0 for k in range(8)] for j in range(3)] for i in range(3)]
    for s, (i, j) in enumerate(((1, 2), (2, 0), (0, 1))):
        m[i][j], m[j][i] = list(x[s]), oconj(x[s])
    return m


def matrix_jordan(X, Y):
    """(XY + YX)/2 by full matrix multiplication, as a 3x3 array of octonions."""
    p, q = matrix(X), matrix(Y)
    return [[[HALF * sum(omul(p[i][k], q[k][j])[t] + omul(q[i][k], p[k][j])[t] for k in range(3)) for t in range(8)]
             for j in range(3)] for i in range(3)]


def norm(X):
    """The cubic norm N = det."""
    d, x = slots(X)
    return (d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3))
            + 2 * omul(omul(x[0], x[1]), x[2])[0])


def sharp(X):
    """The adjoint X#, quadratic."""
    d, x = slots(X)
    out = [d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i]) for i in range(3)]
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        out += [u[t] - d[i] * x[i][t] for t in range(8)]
    return out


def cross(X, Y):
    """X x Y = (X+Y)# - X# - Y#: the cup product H^2 x H^2 -> H^4 = dual of H^2."""
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    """The symmetric trilinear form with cup3(X,X,X) = 6 N(X)."""
    return T(cross(X, Y), Z)


def U(X, Y):
    XY = jordan(X, Y)
    return sub(scale(2, jordan(X, XY)), jordan(jordan(X, X), Y))


def hess(E, bas):
    """Matrix of (X,Y) -> cup3(E,X,Y)."""
    cols = [cross(E, b) for b in bas]
    return [[T(c, b) for b in bas] for c in cols]


def rnd(rng, a=8, h=2):
    X = [0] * 27
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(a)]:
        X[i] = rng.randint(-h, h)
    return X


def invertible(rng, a=8):
    while True:
        X = rnd(rng, a, 1)
        if norm(X):
            return X


# ---------------------------------------------------------------- group cubic: Jordan product = cup product + inverse Lefschetz
def lefschetz_inverse(E, Z):
    """The class Y in H^2 with E x Y = Z, for Z in H^4. Here Y = T(Z,E)E/(2N) - U_E Z / N."""
    n = norm(E)
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))


def hodge_product(E, X, Y):
    """Product on H^2 built from cup products, integration and the inverse Lefschetz map of E only (Theorem 1)."""
    v = cup3(E, E, E)
    tx, ty = Fraction(3 * cup3(E, E, X), v), Fraction(3 * cup3(E, E, Y), v)
    star = lefschetz_inverse(E, cross(X, Y))
    c = Fraction(3 * cup3(E, X, Y), 2 * v)
    return sub(scale(HALF, sub(add(scale(tx, Y), scale(ty, X)), star)), scale(c, E))


def g_cubic(ck):
    rng = random.Random(11)
    ck("octonion law from the Fano plane = law on C + C^3",
       [omul(unit(i), unit(j)) == omul_c3(unit(i), unit(j)) for i in range(8) for j in range(8)])
    ck("octonion law from the Fano plane = Cayley-Dickson doubling",
       [omul(unit(i), unit(j)) == omul_cd(unit(i), unit(j)) for i in range(8) for j in range(8)])
    prod = [[omul(unit(i), unit(j)) for j in range(8)] for i in range(8)]
    ck("composition law, polarised on the basis",
       [odot(prod[a][b], prod[c][d]) + odot(prod[a][d], prod[c][b]) == 2 * (a == c) * (b == d)
        for a, b, c, d in product(range(8), repeat=4)])
    S = [rnd(rng) for _ in range(6)]
    ck("adjoint identity X## = N(X) X", [sharp(sharp(X)) == scale(norm(X), X) for X in S])
    ck("T(X#,X) = 3N(X)", [T(sharp(X), X) == 3 * norm(X) for X in S])
    ck("cup cube is 6N", [cup3(X, X, X) == 6 * norm(X) for X in S])
    ck("U_X Y = T(X,Y)X - X# x Y",
       [U(X, Y) == sub(scale(T(X, Y), X), cross(sharp(X), Y)) for X, Y in zip(S, S[1:])])
    B = basis()
    ck("slots 23, 31, 12: the component product is the matrix product",
       [matrix(jordan(X, Y)) == matrix_jordan(X, Y) for X, Y in combinations_with_replacement(B, 2)])
    ck("inverse Lefschetz at the unit, all basis classes", [cross(ONE, lefschetz_inverse(ONE, b)) == b for b in B])
    ck("Jordan product = cup product + inverse Lefschetz, all 378 basis pairs",
       [hodge_product(ONE, X, Y) == jordan(X, Y) for X, Y in combinations_with_replacement(B, 2)])
    P = invertible(rng)
    E = U(P, ONE)
    ck("inverse Lefschetz at a second polarisation", [cross(E, lefschetz_inverse(E, b)) == b for b in B])
    ck("second polarisation: the product is transported by U_P",
       [hodge_product(E, U(P, X), U(P, Y)) == U(P, jordan(X, Y)) for X, Y in ((S[0], S[1]), (S[2], S[3]), (S[4], S[4]))])


# ---------------------------------------------------------------- group index: signatures
def koecher(E, bas):
    """g_E = -D^2 log|N| at E, from the 2-jet of N."""
    n = norm(E)
    lin = [Fraction(T(sharp(E), b), n) for b in bas]
    h = hess(E, bas)
    return [[lin[i] * lin[j] - Fraction(h[i][j], n) for j in range(len(bas))] for i in range(len(bas))]


def second_difference(f, E, u, v):
    """D^2 f(E)(u,v), exact for a cubic f: the central mixed difference has no higher term."""
    def at(p, q):
        return f([e + p * x + q * y for e, x, y in zip(E, u, v)])
    return Fraction(at(1, 1) - at(1, -1) - at(-1, 1) + at(-1, -1), 4)


def koecher_by_differences(E, u, v):
    """-D^2 log|N| at E on (u,v) from values of N only."""
    def first(w):
        return Fraction(norm(add(E, w)) - norm(sub(E, w)), 2) - norm(w)
    n = norm(E)
    return Fraction(first(u) * first(v), n * n) - Fraction(second_difference(norm, E, u, v), n)


def split_hessian_at_one():
    """Hessian at 1 of the norm of J3(split octonions): diagonal part and minus twice the norm form of signature (4,4)."""
    m = [[0] * 27 for _ in range(27)]
    for i in range(3):
        for j in range(3):
            m[i][j] = int(i != j)
    for s in range(3):
        for k in range(8):
            m[3 + 8 * s + k][3 + 8 * s + k] = -2 if k < 4 else 2
    return m


def g_index(ck):
    rng = random.Random(12)
    dims = (1, 2, 4, 8)
    ck("Hodge index at the unit: (1, 2+3a)",
       [inertia(hess(ONE, basis(a))) == (1, 2 + 3 * a, 0) for a in dims])
    pts = [U(invertible(rng), ONE) for _ in range(2)]
    ck("Hodge index at points P^2 of the cone", [norm(E) > 0 and inertia(hess(E, basis())) == (1, 26, 0) for E in pts])
    D = {1: mk((3, 0, 0)), 2: mk((2, -5, 0)), 3: mk((1, 2, -3))}
    want = {1: lambda a: 2 + a, 2: lambda a: 2 + 2 * a, 3: lambda a: 3 + 3 * a}
    ck("rank of the Hessian at rank 1, 2, 3 elements",
       [rank(hess(D[r], basis(a))) == want[r](a) for r in D for a in dims])
    p = [rng.randint(-2, 2) for _ in range(8)]
    q = [rng.randint(-2, 2) for _ in range(8)]
    E1 = mk((1, odot(q, q), odot(p, p)), oconj(omul(p, q)), p, q)
    ck("dense rank-one element: E#=0 and Hessian rank 10",
       [sharp(E1) == [0] * 27, any(E1[3:]), rank(hess(E1, basis())) == 10])
    ck("the other component with N>0 has index (1+2a, 2+a)",
       [norm(mk((1, -1, -1))) > 0 and inertia(hess(mk((1, -1, -1)), basis(a))) == (1 + 2 * a, 2 + a, 0) for a in dims])
    ck("split form: index (13,14) at the unit", [inertia(split_hessian_at_one()) == (13, 14, 0)])
    P, S1, S2 = invertible(rng), invertible(rng), invertible(rng)
    E, B = U(P, ONE), basis()
    Pi = scale(Fraction(1, norm(P)), sharp(P))
    img = [U(Pi, b) for b in B]
    g = koecher(E, B)
    dense = next(X for X in iter(lambda: rnd(rng), None) if norm(X) < 0)
    pick = [B[0], B[1], B[4], B[13], B[25], ONE, S1, S2]
    ck("-D^2 log|N| = values of N by central differences, on both sides of N = 0",
       [koecher(Z, [u, v])[0][1] == koecher_by_differences(Z, u, v) for Z in (E, dense) for u in pick for v in pick])
    ck("at -1 the metric is positive and the cup form has reversed index (26,1)",
       [inertia(koecher(scale(-1, ONE), B)) == (27, 0, 0), inertia(hess(scale(-1, ONE), B)) == (26, 1, 0)])
    ck("-D^2 log|N| at P^2 is the trace form pulled back by U_P^{-1}",
       [g[i][j] == T(img[i], img[j]) for i in range(27) for j in range(27)])
    ck("-D^2 log|N|: (27,0) on the cone, (11,16) at diag(1,-1,-1)",
       [inertia(koecher(ONE, B)) == (27, 0, 0), inertia(koecher(mk((1, -1, -1)), B)) == (11, 16, 0)])
    neg, real = mk((1, -1, -1)), basis(1)
    ck("J3(R) at diag(1,-1,-1): index (3,3), metric (4,2); on diagonal matrices the metric stays definite",
       [inertia(hess(neg, real)) == (3, 3, 0), inertia(koecher(neg, real)) == (4, 2, 0), inertia(koecher(neg, real[:3])) == (3, 0, 0)])


# ---------------------------------------------------------------- group glennie
def triple(X, Y, Z, mul):
    """{X,Y,Z} = 2((XoY)oZ + (ZoY)oX - (XoZ)oY)."""
    a, b, c = mul(mul(X, Y), Z), mul(mul(Z, Y), X), mul(mul(X, Z), Y)
    return scale(2, sub(add(a, b), c))


def H8(X, Y, Z, mul, quad):
    XY = mul(X, Y)
    return sub(triple(quad(X, quad(Y, Z)), Z, XY, mul), quad(X, quad(Y, quad(Z, XY))))


def G8(A, B, C, mul=jordan, quad=U):
    return sub(H8(A, B, C, mul, quad), H8(B, A, C, mul, quad))


def H9(X, Y, Z, mul, quad, tri):
    """2 (U_X Z) o ({Y, U_Z Y^2, X}) - U_X U_Z {X, U_Y Z, Y}, with {X,Z,Y} = U_{X,Y} Z."""
    return mul(quad(X, Z), tri(Y, quad(Z, mul(Y, Y)), X)), quad(X, quad(Z, tri(X, quad(Y, Z), Y)))


def G9(A, B, C):
    def tri(X, Y, Z):
        return triple(X, Y, Z, jordan)
    (p, q), (r, s) = H9(A, B, C, jordan, U, tri), H9(B, A, C, jordan, U, tri)
    return sub(sub(scale(2, p), q), sub(scale(2, r), s))


def Q8(A, B, C):
    return T(G8(A, B, C), C) * Fraction(1, 3)


def word_mul(p, q):
    out = {}
    for u, a in p.items():
        for v, b in q.items():
            out[u + v] = out.get(u + v, 0) + a * b
    return {w: c for w, c in out.items() if c}


def word_lin(*terms):
    out = {}
    for c, p in terms:
        for w, x in p.items():
            out[w] = out.get(w, 0) + c * x
    return {w: x for w, x in out.items() if x}


def free_g8():
    """H8, G8, H9, G9 in the free associative ring, from the same Jordan formulas."""
    def mul(p, q):
        return word_lin((HALF, word_mul(p, q)), (HALF, word_mul(q, p)))

    def quad(p, q):
        return word_mul(word_mul(p, q), p)

    def tri(p, q, r):
        return word_lin((1, word_mul(word_mul(p, q), r)), (1, word_mul(word_mul(r, q), p)))

    def h8(x, y, z):
        xy = mul(x, y)
        return word_lin((1, tri(quad(x, quad(y, z)), z, xy)), (-1, quad(x, quad(y, quad(z, xy)))))

    def h9(x, y, z):
        p, q = H9(x, y, z, mul, quad, tri)
        return word_lin((2, p), (-1, q))
    x, y, z = {"x": Fraction(1)}, {"y": Fraction(1)}, {"z": Fraction(1)}
    return (h8(x, y, z), word_lin((1, h8(x, y, z)), (-1, h8(y, x, z))),
            h9(x, y, z), word_lin((1, h9(x, y, z)), (-1, h9(y, x, z))))


def hodge_gram(E, Xs):
    """Minus the Hodge-Riemann form on E-primitive parts, from the 2-jet of N at E alone."""
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v) for j in range(len(Xs))]
            for i in range(len(Xs))]


def glennie_bound(E, A, B, C):
    return det(hodge_gram(E, [A, B])) * det(hodge_gram(E, [A, B, C])) ** 2 * Fraction(1, 2592)


def isotope(E):
    """Product and U-operator of the isotope with unit E."""
    def quad(X, Y):
        return U(X, U(Ei, Y))
    Ei = scale(Fraction(1, norm(E)), sharp(E))
    return lambda X, Y: hodge_product(E, X, Y), quad


def g_glennie(ck):
    rng = random.Random(13)
    h, g, h9, g9 = free_g8()
    ck("free ring: H8 = (xyzyxzxy + yxzxyzyx)/2 and G8 = 0",
       [h == {"xyzyxzxy": HALF, "yxzxyzyx": HALF}, g == {}])
    ck("free ring: H9 = xzxxzyyzy + yzyyzxxzx and G9 = 0", [h9 == {"xzxxzyyzy": 1, "yzyyzxxzx": 1}, g9 == {}])
    e = unit
    A, B, C = mk((0, 0, 0), e(0), e(0), e(1)), mk((0, 0, 0), e(2), e(4), e(7)), mk((1, 0, -1))
    G = G8(A, B, C)
    ck("exceptional triple: Q8 = -4 and |G8|^2 = 72", [Q8(A, B, C) == -4, T(G, G) == 72])
    minus = scale(-1, e(1))
    A2, B2 = mk((0, 0, 0), e(0), e(0), e(3)), mk((0, 0, 0), e(1), e(2), minus)
    ck("special triple in J3(H): G8 = 0", [G8(A2, B2, C) == [0] * 27])
    V, V2 = [ONE, A, B, C], [ONE, A2, B2, C]
    ck("the 20 intersection numbers of the two triples agree",
       [cup3(V[i], V[j], V[k]) == cup3(V2[i], V2[j], V2[k]) for i, j, k in combinations_with_replacement(range(4), 3)])
    ck("G8 vanishes on J3(H), not on J3(O), dense triples",
       [G8(rnd(rng, 4), rnd(rng, 4), rnd(rng, 4)) == [0] * 27, any(G8(rnd(rng), rnd(rng), rnd(rng)))])
    ck("G9 vanishes on J3(H), not on J3(O), dense triples",
       [G9(rnd(rng, 4), rnd(rng, 4), rnd(rng, 4)) == [0] * 27, any(G9(rnd(rng), rnd(rng), rnd(rng)))])
    ck("Hodge form of the bound: equality at the unit", [glennie_bound(ONE, A, B, C) == 72])
    P = invertible(rng)
    E = U(P, ONE)
    mul, quad = isotope(E)
    tA, tB, tC = U(P, A), U(P, B), U(P, C)
    GE = G8(tA, tB, tC, mul, quad)
    n, h = norm(E), cup3
    size = Fraction(T(sharp(E), GE), n) ** 2 - Fraction(h(E, GE, GE), n)
    ck("second polarisation: |G8|^2 = 72 = bound, from the 2-jet of N", [size == 72, glennie_bound(E, tA, tB, tC) == 72])
    ck("the second polarisation is not proportional to the unit", [E != scale(E[0], ONE)])
    sam = [(rnd(rng), rnd(rng), rnd(rng)) for _ in range(3)]
    ck("the primitive Gram matrix ignores multiples of the polarisation",
       [hodge_gram(E, [add(X, scale(c, E)), Y]) == hodge_gram(E, [X, Y]) for (X, Y, _), c in zip(sam, (1, -2, 5))])
    ck("the bound on dense triples", [0 < T(G8(*s), G8(*s)) <= glennie_bound(ONE, *s) for s in sam])


# ---------------------------------------------------------------- group minimal: low-rank classes and nefness of K
def hess_poly(cub, E, n):
    """Second derivative matrix at E of a cubic given as {sorted index triple: value of the trilinear form}."""
    return [[sum(cub.get(tuple(sorted((i, j, k))), 0) * E[k] for k in range(n)) for j in range(n)] for i in range(n)]


def hess_lq(l, q, E):
    """Second derivative matrix at E of the cubic l(x) q(x), q(x) = x^t q x."""
    n = len(l)
    lE = sum(a * b for a, b in zip(l, E))
    qE = [2 * sum(q[i][j] * E[j] for j in range(n)) for i in range(n)]
    return [[l[i] * qE[j] + l[j] * qE[i] + 2 * lE * q[i][j] for j in range(n)] for i in range(n)]


def g_minimal(ck):
    rng = random.Random(14)
    res, dif, sym = [], [], []
    for _ in range(6):                                  # l*q at a zero E of l
        n = 5
        l = [1] + [rng.randint(-3, 3) for _ in range(n - 1)]
        q = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                q[i][j] = q[j][i] = rng.randint(-3, 3)
        E = [0] + [rng.randint(-3, 3) for _ in range(n - 1)]
        E[0] = -sum(a * b for a, b in zip(l[1:], E[1:]))
        off = [E[0] + 1] + E[1:]
        res.append(odot(l, E) == 0 and odot(l, off) == 1 and rank(hess_lq(l, q, E)) <= 2)

        def cubic(x):
            return odot(l, x) * sum(x[i] * q[i][j] * x[j] for i in range(n) for j in range(n))
        for pt in (E, off, scale(-1, off), scale(2, off)):     # l = 0, 1, -1, 2: a power of l(E) is not l(E)
            H = hess_lq(l, q, pt)
            sym.append(all(H[i][j] == H[j][i] for i in range(n) for j in range(n)))
            dif += [H[i][j] == second_difference(cubic, pt, eye(n)[i], eye(n)[j]) for i in range(n) for j in range(n)]
    dif.append(hess_lq([1, 0], eye(2), [2, 0]) == [[12, 0], [0, 4]])       # x(x^2 + y^2) at (2,0)
    ck("the Hessian of l*q equals the central differences of l*q, on and off l = 0", dif)
    ck("the Hessian of l*q is symmetric", sym)
    ck("a cubic l*q has Hessian rank <= 2 on l = 0", res)
    # blow-ups of P^3: basis h, e. Point: e^3 = 1. Line: h e^2 = -1, e^3 = -deg(normal bundle) = -2.
    pt, line = {(0, 0, 0): 1, (1, 1, 1): 1}, {(0, 0, 0): 1, (0, 1, 1): -1, (1, 1, 1): -2}
    ck("exceptional divisors have Hessian rank 1 and 2",
       [rank(hess_poly(pt, [0, 1], 2)) == 1, rank(hess_poly(line, [0, 1], 2)) == 2])
    # K = -4h + c e with c = 2 (point), 1 (line); -K^3 = 56 and 54
    K3 = [sum(cub.get(tuple(sorted(t)), 0) * K[t[0]] * K[t[1]] * K[t[2]] for t in product(range(2), repeat=3))
          for cub, K in ((pt, (-4, 2)), (line, (-4, 1)))]
    ck("controls: K^3 of the two blow-ups", [K3 == [-56, -54]])
    p13 = {(0, 1, 2): 1}
    ck("(P^1)^3: minimal rank 2, so the threshold 3 is sharp",
       [min(rank(hess_poly(p13, E, 3)) for E in product((-1, 0, 1, 2), repeat=3) if any(E)) == 2])
    ck("minimal Hessian rank on J3(K) is a+2 >= 3",
       [min(rank(hess(mk(d), basis(a))) for d in ((1, 0, 0), (0, 4, 0), (1, 1, 0), (0, 1, -1), (1, 1, 1), (1, 1, -1))) == a + 2
        and a + 2 >= 3 for a in (1, 2, 4, 8)])
    b2 = sum(1 for _ in combinations(range(6), 2))
    rho = {a: len(basis(a)) for a in (1, 2, 4, 8)}
    ck("Picard numbers 6, 9, 15 fit an abelian threefold, 27 exceeds b_2 = 15",
       [rho == {1: 6, 2: 9, 4: 15, 8: 27}, b2 == 15, rho[4] <= b2 < rho[8]])
    # numerical dimension of K = rank of the element: K^2 = 0 iff K# = 0
    ck("K, K^2, K^3 nonzero up to the Jordan rank",
       [[any(X), any(sharp(X)), norm(X) != 0] == [r > 0, r > 1, r > 2]
        for r, X in enumerate((mk((0, 0, 0)), mk((2, 0, 0)), mk((1, 3, 0)), mk((1, 2, 5))))])


def content(v):
    return gcd(*v)


def g_fibres(ck):
    """The quadratic families of rank-one classes used against a full nef cone (Theorem 4)."""
    rng = random.Random(19)
    P = mk((1, 1, 1), unit(1), [0] * 8, unit(4))         # moves the coordinate frame; norm -1
    res, dims, fam, cont, grow, pair, seen = [], [], [], [], [], [], set()
    for s, move in ((1, lambda X: X), (1, lambda X: [int(t) for t in U(P, X)]), (6, lambda X: X)):
        f1, f2 = scale(s, move(mk((1, 0, 0)))), move(mk((0, 1, 0)))
        B = basis()
        rows = [[cross(f, b)[r] for b in B] for f in (f1, f2) for r in range(27)]
        dims.append(len(nullspace(rows, 27)) == 8)
        e = cross(f1, f2)
        for _ in range(4):
            x = [rng.randint(-2, 2) for _ in range(7)] + [1]
            w, q = scale(s, move(mk((0, 0, 0), None, None, x))), s * odot(x, x)
            res.append(not any(cross(f1, w)) and not any(cross(f2, w)) and cross(w, w) == scale(-2 * q, e))
            c2 = [rng.randint(0, 9) for _ in range(27)]
            v1, v2 = odot(c2, f1), odot(c2, f2)
            # an integral form that is nonzero on f1 and zero on f2 and w
            form = next(l for l in nullspace([f2, w], 27) if odot(l, f1))
            den = 1
            for t in form:
                den = den * t.denominator // gcd(den, t.denominator)
            form = [int(t * den) for t in form]
            for m in (1, 2, 7, 30):
                fp, fm = add(f1, scale(m, w), scale(m * m * q, f2)), add(f1, scale(-m, w), scale(m * m * q, f2))
                fam.append(any(fp) and not any(sharp(fp)) and not any(sharp(fm)))
                cont.append(odot(form, fp) == odot(form, fm) == odot(form, f1) != 0 and odot(form, f1) % content(fp) == 0)
                seen.add(content(fp))
                grow.append(odot(c2, fp) + odot(c2, fm) == 2 * v1 + 2 * m * m * q * v2)
                pair.append(T(add(fp, fm), U(P, ONE)) > 0)
    ck("the classes killed by f1 and f2 form a space of dimension 8", dims)
    ck("f1 w = f2 w = 0 and w^2 = -2q(w) f1 f2", res)
    ck("f1 + m w + m^2 q f2 has square zero", fam)
    ck("its divisibility is bounded by an integral form", cont + [max(seen) >= 6])
    ck("a linear form grows quadratically along the family", grow)
    ck("the family stays on the side of the positive cone", pair)


# ---------------------------------------------------------------- group lines: equiangular lines and the Hodge index theorem
def mixed(mats, d):
    """D_1 ... D_d on NS(E^d) = Sym_d: polarisation of d! det, by inclusion-exclusion."""
    s = 0
    for r in range(1, d + 1):
        for c in combinations(range(d), r):
            m = [[sum(mats[k][i][j] for k in c) for j in range(d)] for i in range(d)]
            s += (-1) ** (d - r) * det(m)
    return s


def fact(n):
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


def outer(x):
    return [[a * b for b in x] for a in x]


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def index_det(n, d, a):
    """Gram determinant of L and F = sum f_i on E^d for n lines at cosine 1/a, up to the factor ((d-2)!)^2."""
    LL, LF = d * (d - 1), n * (d - 1)
    FF = n * (n - 1) * (1 - Fraction(1, a * a))
    return LL * FF - LF * LF


def relative_bound(d, a):
    return Fraction(d * (a * a - 1), a * a - d)


def g_lines(ck):
    rng = random.Random(15)
    res, res4 = [], []
    for d in (3, 4, 5):
        x, y = ([rng.randint(-3, 3) for _ in range(d)] for _ in range(2))
        gram = odot(x, x) * odot(y, y) - odot(x, y) ** 2
        res += [mixed([outer(x), outer(y)] + [eye(d)] * (d - 2), d) == fact(d - 2) * gram,
                mixed([outer(x)] + [eye(d)] * (d - 1), d) == fact(d - 1) * odot(x, x),
                mixed([outer(x), outer(x)] + [eye(d)] * (d - 2), d) == 0]
    ck("intersection numbers f_x f_y L^(d-2) and f_x L^(d-1) on E^d", res)
    for d in (4, 5):
        vs = [[rng.randint(-2, 2) for _ in range(d)] for _ in range(4)]
        res4.append(mixed([outer(v) for v in vs] + [eye(d)] * (d - 4), d) == fact(d - 4) * det([[odot(u, v) for v in vs] for u in vs]))
    ck("fourfold numbers are Gram determinants", res4)
    grid = [(n, d, a) for a in (3, 5, 7) for d in range(2, a * a) for n in range(2, 4 * a * a, 3)]
    ck("the index inequality is the relative bound",
       [(index_det(n, d, a) <= 0) == (n <= relative_bound(d, a)) for n, d, a in grid])
    ck("equality only at n = R", [(index_det(relative_bound(d, 7), d, 7) == 0) for d in range(14, 41)])
    plane = [[Fraction(2, 5) * (1 if i == j else -HALF) for j in range(3)] for i in range(3)]
    ck("unit vectors are needed: three rescaled planar directions violate R = 48/23",
       [inertia(plane) == (2, 0, 1), {abs(plane[i][j]) for i in range(3) for j in range(i)} == {Fraction(1, 5)}, relative_bound(2, 5) == Fraction(48, 23), 3 > relative_bound(2, 5)])
    # 28 lines in dimension 7 at cosine 1/3: permutations of (3,3,-1^6) in the hyperplane sum = 0 of R^8
    L28 = [[3 if k in p else -1 for k in range(8)] for p in combinations(range(8), 2)]
    F = [outer(v) for v in L28]
    tot = [[sum(m[i][j] for m in F) for j in range(8)] for i in range(8)]
    ck("28 lines at cosine 1/3: angles, independence, sum proportional to L",
       [all(odot(u, v) ** 2 == 64 and odot(u, u) == 24 for u, v in combinations(L28, 2)),
        rank([[x for r in m for x in r] for m in F]) == 28,
        tot == [[96 * (i == j) - 12 for j in range(8)] for i in range(8)], relative_bound(7, 3) == 28])
    # Hodge-Riemann kernel for a pointed polarisation L_z = I + s zz^T on E^4 is positive semidefinite
    d, z, ys = 4, [1, 2, 0, -1], [[rng.randint(-2, 2) for _ in range(4)] for _ in range(6)]
    Lz = [[int(i == j) + 2 * z[i] * z[j] for j in range(d)] for i in range(d)]
    top = mixed([Lz] * d, d)
    one = [mixed([outer(y)] + [Lz] * (d - 1), d) for y in ys]
    ker = [[one[i] * one[j] - top * mixed([outer(ys[i]), outer(ys[j]), Lz, Lz], d) for j in range(6)] for i in range(6)]
    ck("pointed Hodge-Riemann kernel is positive semidefinite", [inertia(ker)[1] == 0 and inertia(ker)[0] > 0])
    # reversed Cauchy-Schwarz, random classes
    rr = []
    for _ in range(5):
        S = [[rng.randint(-2, 2) for _ in range(3)] for _ in range(3)]
        S = [[S[i][j] + S[j][i] for j in range(3)] for i in range(3)]
        rr.append(mixed([S, eye(3), eye(3)], 3) ** 2 >= mixed([S, S, eye(3)], 3) * mixed([eye(3)] * 3, 3))
    rr.append(mixed([eye(3)] * 3, 3) ** 2 == mixed([eye(3)] * 3, 3) * mixed([eye(3)] * 3, 3) == 36)
    ck("Hodge index inequality on E^3, random symmetric classes and equality at L", rr)


# ---------------------------------------------------------------- group feasible: all-degree optimum of the three-point programme
# Bivariate integer polynomials {(i, j): c} in x, z >= 0, where a = 5 + x and d = (a + z(a^2-2))/(1+z) runs through [a, a^2-2).
def bsum(*ps):
    out = {}
    for p in ps:
        for k, c in p.items():
            out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def bmul(*ps):
    out = {(0, 0): 1}
    for p in ps:
        n = {}
        for (i, j), a in out.items():
            for (k, l), b in p.items():
                n[i + k, j + l] = n.get((i + k, j + l), 0) + a * b
        out = {k: c for k, c in n.items() if c}
    return out


def bcon(c):
    return {(0, 0): c}


def bval(p, x, z):
    return sum(c * x ** i * z ** j for (i, j), c in p.items())


BA = {(0, 0): 5, (1, 0): 1}                              # a
BZ = {(0, 0): 1, (0, 1): 1}                              # 1 + z
BD = bsum(BA, bmul({(0, 1): 1}, bsum(bmul(BA, BA), bcon(-2))))     # d (1+z)
BV = bsum(bmul(BA, BA, BZ), bmul(bcon(-1), BD))          # (a^2 - d)(1+z)
BM = bmul(BA, BA, bsum(BD, bmul(bcon(-1), BZ)))          # (R-1)(a^2 - d)(1+z)
BP = bsum(BM, bmul(bcon(-1), BA, BV))                    # p = (a+1) BP / (2a BV)
BQ = bsum(BM, bmul(BA, BV))                              # q = (a-1) BQ / (2a BV)


def odd_factorial(j):
    """(2j-1)!!"""
    out = 1
    for i in range(1, j + 1):
        out *= 2 * i - 1
    return out


def rising(H, lo, hi):
    """prod over lo <= l < hi of (h-1+2l)(1+z), where H = (h-1)(1+z)."""
    return bmul(*[bsum(H, bmul(bcon(2 * l), BZ)) for l in range(lo, hi)])


def zonal_cleared(k, sign, u, H):
    """u^k rising(H, 0, k//2) P_k^h(sign/u), from P_k(t) = E (t + i sqrt(1-t^2) V)^k."""
    n, w = k // 2, bsum(bmul(u, u), bcon(-1))
    return bsum(*[bmul(bcon(comb(k, 2 * j) * (-1) ** j * sign ** k * odd_factorial(j)), *[w] * j, *[BZ] * j, rising(H, j, n)) for j in range(n + 1)])


def envelope_cleared(u, H):
    """u^6 rising(H, 0, 3) E(t^2 + (1-t^2)V^2)^3 at t = 1/u; bounds |P_k| for all k >= 6."""
    w = bsum(bmul(u, u), bcon(-1))
    return bsum(*[bmul(bcon(comb(3, j) * odd_factorial(j)), *[w] * j, *[BZ] * j, rising(H, j, 3)) for j in range(4)])


def certificate(kind, k):
    """Cleared left side of the degree k test at size R; k = 6 stands for all k >= 6. Returns (polynomial, clearing factor)."""
    if kind == "transverse":                             # 1 + p P_k(1/(a+1)) + q P_k(-1/(a-1)) in dimension d-1
        c, u, v = BA, bsum(BA, bcon(1)), bsum(BA, bcon(-1))
        H = bsum(BD, bmul(bcon(-2), BZ))
        p, q = bmul(BP, u), bmul(BQ, v)
    else:                                                # 1 + (R-1)(P_k(1/a) + P_k(-1/a))/2 in dimension d
        c, u, v, p, q = bcon(1), BA, BA, BM, BM
        H = bsum(BD, bmul(bcon(-1), BZ))
    n = min(k // 2, 3)
    clear = bmul(bcon(2), c, BV, *[u] * k, *[v] * k, rising(H, 0, n))
    if k == 6:
        return bsum(clear, bmul(bcon(-1), p, *[v] * 6, envelope_cleared(u, H)), bmul(bcon(-1), q, *[u] * 6, envelope_cleared(v, H))), clear
    return bsum(clear, bmul(p, *[v] * k, zonal_cleared(k, 1, u, H)), bmul(q, *[u] * k, zonal_cleared(k, -1, v, H))), clear


def zonal(h, top, t):
    """P_0^h(t), ..., P_top^h(t) with P_k(1) = 1, by the three-term recurrence."""
    p = [Fraction(1), Fraction(t)]
    for k in range(2, top + 1):
        p.append(((2 * k + h - 4) * t * p[-1] - (k - 1) * p[-2]) * Fraction(1, k + h - 3))
    return p


def envelope(h, t):
    """E(t^2 + (1-t^2)V^2)^3 for a coordinate V of a uniform point of the unit sphere of R^(h-1)."""
    out, mom = Fraction(0), Fraction(1)
    for j in range(4):
        out += comb(3, j) * t ** (6 - 2 * j) * (1 - t * t) ** j * mom
        mom *= Fraction(2 * j + 1, h - 1 + 2 * j)
    return out


def optimal_split(d, a):
    """(m, p, q) at size R: m = R-1 neighbours, and p, q neighbours of a neighbour with positive, negative triple product."""
    m = relative_bound(d, a) - 1
    return m, (m - a) * (a + 1) * Fraction(1, 2 * a), (m + a) * (a - 1) * Fraction(1, 2 * a)


def g_feasible(ck):
    grid = [(n, d, a) for a in (5, 7) for d in range(a, a * a - 1) for n in range(2, 3 * a * a, 5)]
    ck("the degree-two test 1 + (n-1)P_2(1/a) >= 0 is the index inequality",
       [(1 + (n - 1) * zonal(d, 2, Fraction(1, a))[2] >= 0) == (index_det(n, d, a) <= 0) for n, d, a in grid]
       + [1 + optimal_split(d, a)[0] * zonal(d, 2, Fraction(1, a))[2] == 0 == index_det(relative_bound(d, a), d, a) for a in (5, 7) for d in range(a, a * a - 1)])
    ck("the kernel of the index inequality is (d-2)! d! (d-1)/d times P_2^d",
       [(fact(d - 1) ** 2 - fact(d - 2) * fact(d) * (1 - t * t)) * d == fact(d - 2) * fact(d) * (d - 1) * zonal(d, 2, t)[2]
        for d in (5, 8, 13) for t in (0, 1, Fraction(1, 7), Fraction(-2, 5))])
    ck("the split at size R: p, q >= 0 and p + q = R - 2, for all a >= 5 and a <= d <= a^2-2",
       [min(f.values()) > 0 for f in (BP, BQ, BV, BM)]
       + [bsum(bmul(bsum(BA, bcon(1)), BP), bmul(bsum(BA, bcon(-1)), BQ), bmul(bcon(-2), BA, BM), bmul(bcon(2), BA, BV)) == {}])
    certs = {(kind, k): certificate(kind, k) for kind in ("transverse", "pair") for k in range(1, 7)}
    ck("transverse tests of degree 1..5 and the envelope for all degrees >= 6: no negative coefficient",
       [all(c > 0 for c in certs["transverse", k][0].values()) for k in range(1, 7)]
       + [[len(certs["transverse", k][0]) for k in range(1, 7)] == [0, 0, 23, 45, 67, 102]])
    ck("pair tests of degree 1..5 and the envelope for all degrees >= 6: no negative coefficient",
       [all(c > 0 for c in certs["pair", k][0].values()) for k in range(1, 7)]
       + [[len(certs["pair", k][0]) for k in range(1, 7)] == [8, 0, 30, 42, 63, 97]])
    ck("the clearing factors are positive", [min(f.values()) > 0 for _, f in certs.values()])
    res = []
    for d, a in ((5, 5), (9, 5), (14, 7), (30, 7), (40, 7), (23, Fraction(11, 2)), (61, 9)):
        m, p, q = optimal_split(d, a)
        x, z = a - 5, Fraction(d - a, a * a - 2 - d)
        for kind, h, (r, wr), (s, ws) in (("transverse", d - 1, (Fraction(1, a + 1), p), (Fraction(-1, a - 1), q)),
                                          ("pair", d, (Fraction(1, a), m * HALF), (Fraction(-1, a), m * HALF))):
            one, two = zonal(h, 5, r), zonal(h, 5, s)
            want = [1 + wr * one[k] + ws * two[k] for k in range(1, 6)] + [1 - wr * envelope(h, r) - ws * envelope(h, s)]
            for k in range(1, 7):
                poly, clear = certs[kind, k]
                res.append(bval(poly, x, z) == want[k - 1] * bval(clear, x, z) and want[k - 1] >= 0)
    ck("the cleared polynomials agree with the three-term recurrence at sample points", res)
    ck("the envelope bounds |P_k| for 6 <= k <= 24 and is attained in the limit t = 1",
       [abs(v) <= envelope(h, t) for h in (4, 9, 29) for t in (Fraction(1, 8), Fraction(-1, 6), Fraction(3, 5)) for v in zonal(h, 24, t)[6:]]
       + [envelope(h, 1) == 1 for h in (4, 9)] + [envelope(h, 0) == Fraction(15, (h - 1) * (h + 1) * (h + 3)) for h in (4, 9)])
    ck("transverse cosines: (+-1/a - 1/a^2)/(1 - 1/a^2) = 1/(a+1), -1/(a-1)",
       [Fraction(s * a - 1, a * a - 1) == Fraction(s, a + s) for a in (5, 7, 9, 11) for s in (1, -1)])
    direct = []
    for d in range(14, 41):
        m, p, q = optimal_split(d, 7)
        u, v, w = zonal(d - 1, 30, Fraction(1, 8)), zonal(d - 1, 30, Fraction(-1, 6)), zonal(d, 30, Fraction(1, 7))
        one, two = [1 + p * x + q * y for x, y in zip(u, v)], [1 + m * x for x in w]
        direct.append(p + q == m - 1 and one[1] == one[2] == 0 == two[2] and min(one[3:]) > 0 and min(two[4::2]) > 0)
    ck("a = 7, 14 <= d <= 40: the tests of degree 1..30 evaluated directly at size R; degrees 1, 2 and pair degree 2 are tight", direct)


# ---------------------------------------------------------------- groups parity and table: at most U(d) lines at cosine 1/7 in dimension d
# S is a Seidel matrix with S + 7I >= 0 of rank d; nu runs through the positive eigenvalues of (S+7I)/2, x = nu - m, c = 2m - 7.
UPPER = (18, 21, 23, 25, 27, 29, 32, 36, 38, 41, 45, 50, 53, 58, 64, 68, 74, 81, 89, 98, 108, 120, 131, 148, 164, 186, 212)
ROUTE = {14: "trace", 19: "rank", 20: "defect", 22: "defect", 23: "rank", 24: "defect", 26: "defect", 29: "trace", 30: "subset",
         31: "zero", 32: "rank", 33: "defect", 36: "unit", 38: "residue", 39: "defect", 40: "defect"}


LIMIT = 6                                                # largest defect searched; a larger one never excludes anything
SPECTRA = {}                                             # computed once per process


def newton(p, top):
    """Power sums s_0..s_top of the roots of p, coefficients from the top degree down."""
    g = len(p) - 1
    e = [Fraction((-1) ** i * p[i], p[0]) if i <= g else Fraction(0) for i in range(top + 1)]
    s = [Fraction(g)]
    for k in range(1, top + 1):
        s.append(sum((-1) ** (i - 1) * e[i] * s[k - i] for i in range(1, k)) + (-1) ** (k - 1) * k * e[k])
    return s


def real_rooted(p):
    """All roots real iff the Hankel matrix of power sums is positive semidefinite (Hermite). Integers only: p is replaced
    by the monic polynomial with roots p[0] x, and the elimination is fraction-free (Bareiss)."""
    g = len(p) - 1
    q = [1] + [p[j] * p[0] ** (j - 1) for j in range(1, g + 1)]
    s = [g]
    for k in range(1, 2 * g - 1):
        s.append(-(k * q[k] if k <= g else 0) - sum(q[i] * s[k - i] for i in range(1, min(k - 1, g) + 1)))
    h, last = [[s[i + j] for j in range(g)] for i in range(g)] if g else [], 1
    while h:
        top = h[0]
        if top[0] < 0 or top[0] == 0 and any(top):
            return False
        if top[0]:
            h = [[(top[0] * x - r[0] * y) // last for x, y in zip(r[1:], top[1:])] for r in h[1:]]
            last = top[0]
        else:
            h = [r[1:] for r in h[1:]]
    return True


def values(p, f):
    """Coefficients e_0..e_g of prod (Z + f(x)) over the roots x of p; f is a list of coefficients from degree 0 up."""
    g = len(p) - 1
    s, w, mom = newton(p, g * (len(f) - 1)), [Fraction(1)], [Fraction(g)]
    for _ in range(g):
        w = pmul(w, f)
        mom.append(sum(c * s[j] for j, c in enumerate(w)))
    e = [Fraction(1)]
    for k in range(1, g + 1):
        e.append(sum((-1) ** (i - 1) * e[k - i] * mom[i] for i in range(1, k + 1)) * Fraction(1, k))
    return e


def positive_on(p, f):
    """f > 0 at every root of p (real roots): all coefficients of prod (Z + f(x)) are positive."""
    return all(c > 0 for c in values(p, f))


def negatives(p, f):
    """Number of roots x of p with f(x) < 0: sign changes of prod (Z + f(x)), exact since all its roots are real."""
    s = [c for c in values(p, f) if c]
    return sum(1 for a, b in zip(s, s[1:]) if a * b < 0)


def coefficient_bound(l, g, j, square):
    """Maclaurin: |e_j| <= C(g,j) (square/g)^(j/2) for g reals with sum of squares `square`. Returns the floor of l times this."""
    b = (l * comb(g, j)) ** 2 * Fraction(square, g) ** j
    return isqrt(b.numerator // b.denominator)


def exceptional(l, delta):
    """All integral polynomials l prod (X - x) with real roots x other than 0, 1 and sum of x(x-1) = delta, l = 1 or 2.
    The degree g is at most delta (l = 1) or delta + 7/5 (l = 2); for l = 2 the sum of the roots is half-odd."""
    top = (delta if l == 1 else delta + Fraction(7, 5)) // 1
    out = [(1,)] if l == 1 and delta == 0 else []
    for g in range(1, top + 1):
        for s in range(-l * (top + 2), l * (g + top + 2) + 1):
            t = Fraction(s, l)
            square = delta + t                           # sum of the x^2
            if not -delta < t < g + delta or l == 2 and s % 2 == 0 or g * square < t * t:
                continue
            e2 = l * (t * t - square) * HALF
            if e2.denominator != 1 or g == 1 and e2:
                continue
            layer = [(l, -s)] if g == 1 else [(l, -s, int(e2))]
            for j in range(3, g + 1):                    # derivatives of real-rooted polynomials are real-rooted
                box = coefficient_bound(l, g, j, square)
                layer = [r + (c,) for r in layer for c in range(-box, box + 1)
                         if real_rooted([y * comb(g - i, j - i) for i, y in enumerate(r + (c,))])]
            out += [r for r in layer if r[-1] and sum(r) and real_rooted(r)]
    return out


def spectra(n, d):
    """(m, delta, [(exceptional factor, multiplicity of x = 0, multiplicity of x = 1)]) for n lines spanning dimension d."""
    if (n, d) in SPECTRA:
        return SPECTRA[n, d]
    m = 7 * n // (2 * d)
    total = Fraction(7 * n, 2) - d * m
    delta = Fraction(n * (n + 48), 4) - (2 * m + 1) * Fraction(7 * n, 2) + d * m * (m + 1)
    out = []                                             # stays empty, meaning "not searched", if delta > LIMIT
    for p in exceptional(1 + n % 2, delta) if delta <= LIMIT else []:
        g = len(p) - 1
        ones = total + (Fraction(p[1], p[0]) if g else 0)
        if ones.denominator == 1 and 0 <= ones <= d - g:
            out.append((p, d - g - int(ones), int(ones)))
    SPECTRA[n, d] = m, delta, out
    return SPECTRA[n, d]


def trace(sp, f):
    """Sum of f(x) over the d positive eigenvalues."""
    p, zeros, ones = sp
    s = newton(p, len(f) - 1)
    return sum(c * s[j] for j, c in enumerate(f)) + zeros * f[0] + ones * sum(f)


def forms(m):
    """Eigenvalues as polynomials in x of M0 = (S+7)(S-c), M1 = (S+7)(c+2-S), Q = (S+7)(S-c)(S-c-2)."""
    nu = [m, 1]
    return pmul([4], pmul(nu, [0, 1])), pmul([4], pmul(nu, [1, -1])), pmul([8], pmul(nu, [0, -1, 1]))


def diagonals(n, m):
    """Constant diagonals of M0 and M1."""
    k0 = n - 1 - 7 * (2 * m - 7)
    return k0, 14 - k0


def by_trace(n, m, sp):
    """n odd: Q has odd diagonal. If Q or -Q is positive semidefinite then |tr Q| >= n. Returns (excluded, tr Q)."""
    q = forms(m)[2]
    t, k = trace(sp, q), negatives(sp[0], q)
    return n % 2 == 1 and k in (0, len(sp[0]) - 1) and abs(t) < n, t


def by_rank(n, m, sp):
    """n = 2 mod 4, no exceptional x: F = M_j/2 with odd diagonal g and rank r needs r(n+g^2-1) <= g^2 n. Returns (excluded, sides)."""
    p, zeros, ones = sp
    k0, k1 = diagonals(n, m)
    for diag, r in ((k0 // 2, ones), (k1 // 2, zeros)):
        if diag % 2 and r and len(p) == 1 and n % 4 == 2:
            return r * (n + diag * diag - 1) > diag * diag * n, (r * (n + diag * diag - 1), diag * diag * n)
    return False, None


def by_unit(n, m, sp):
    """M1/2 has diagonal 1 (so n is even): its trace of squares is at least n^2/2. Returns (excluded, (twice the trace, n^2))."""
    f = pmul([HALF], forms(m)[1])
    sides = 2 * trace(sp, pmul(f, f)), n * n
    return diagonals(n, m)[1] == 2 and sides[0] < sides[1], sides


def by_residue(n, m, sp, j):
    """M_j has diagonal 3 (so n is odd): then 3n^2 + 2n min M_j <= tr M_j^2. Returns (excluded, slack), slack = (3n^2 - tr M_j^2)/(2n)."""
    f = forms(m)[j]
    slack = (3 * n * n - trace(sp, pmul(f, f))) * Fraction(1, 2 * n)
    return diagonals(n, m)[j] == 3 and slack > 0 and positive_on(sp[0], [f[0] + slack] + f[1:]), slack


def by_zero_set(n, m, sp):
    """M0/2 has diagonal 2 (so n is even), Q >= 0, tr Q/4 < n: the zero diagonal entries of Q.
    Returns (excluded, (least margin, number of profiles, tr Q/4, multiplicity of x = 1, twice the row norm))."""
    p, _, ones = sp
    q = forms(m)[2]
    tau, theta, c = trace(sp, q) * Fraction(1, 4), 2 * m + 2, 2 * m - 7
    room = 2 * theta - 4                                 # squared norm of a row of M0/2 off the diagonal
    margins = [2 * n - k - tau - 2 * ones * (1 + Fraction(w, 4)) for k in range(0, room + 1, 2) for w in range(0, room + 1, 4)
               if room - w >= k and (room - w - k) % 8 == 0 and 2 * (room - w) + w >= 4 * (c + 2)]
    ok = diagonals(n, m)[0] == 4 and negatives(p, q) == 0 and tau < n
    return ok and min(margins) > 0, (min(margins), len(margins), tau, ones, 2 * room)


def root_window(p):
    """(all roots <= 5/2, no root in [1, 5/4]) for real-rooted p."""
    return all(c >= 0 for c in values(p, [Fraction(5, 2), -1])), positive_on(p, pmul([-1, 1], [Fraction(-5, 4), 1]))


def by_subset(n, m, sp):
    """n = 75, d = 30 (Proposition A.4). Returns (excluded, residue of the diagonal of Q mod 8, k, tr Q, margin)."""
    p, q = sp[0], forms(m)[2]
    t, k = trace(sp, q), negatives(p, q)
    residue = 3 * t % 8
    if residue not in (1, 5):                            # Q has odd diagonal only for odd n
        return False, residue, k, t, 0
    if residue == 5:
        margin = 5 * n - 8 * max(0, 6 * k - 1) - t
        if margin > 0:
            return True, 5, k, t, margin
        top = values(p, pmul(q, [4, -12, 4]))            # Q(4X^2-12X+4) has odd positive diagonal, so trace >= n
        return abs(top[1]) < n and not any(top[2:]), 5, k, t, n - abs(top[1])
    size = -((t - 9 * n) // 8)                           # at least this many diagonal entries equal 1
    margin = min(Fraction(6, 5) * w * w - (40 + Fraction(72 * k, 5)) * w - 90 * k for w in range(min(size, n), n + 1))
    return margin > 0 and root_window(p) == (True, True), 1, k, t, margin


def excluded(n, d, route):
    """True if the route shows that n lines at cosine 1/7 do not exist in dimension d."""
    if n <= relative_bound(d - 1, 7):                    # otherwise n lines span dimension d, by the relative bound below d
        return False
    m, delta, sps = spectra(n, d)
    if delta > LIMIT:
        return False
    if route == "defect":
        return not sps
    test = {"trace": by_trace, "rank": by_rank, "unit": by_unit, "zero": by_zero_set, "subset": by_subset,
            "residue": lambda n, m, sp: by_residue(n, m, sp, 0)}[route]
    return bool(sps) and all(test(n, m, sp)[0] for sp in sps)


def seidel(rng, n):
    s = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            s[i][j] = s[j][i] = rng.choice((1, -1))
    return s


def mat(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in a]


def shift(s, k):
    return [[x + k * (i == j) for j, x in enumerate(r)] for i, r in enumerate(s)]


def char_poly(a):
    """Characteristic polynomial from the traces of powers, coefficients from the top degree down."""
    n, b, mom = len(a), eye(len(a)), []
    for _ in range(n):
        b = mat(b, a)
        mom.append(sum(b[i][i] for i in range(n)))
    c = [Fraction(1)]
    for k in range(1, n + 1):
        c.append(-sum(c[k - i] * mom[i - 1] for i in range(1, k + 1)) * Fraction(1, k))
    return c


def g_parity(ck):
    """Congruences for arbitrary Seidel matrices, and the finite lists."""
    rng = random.Random(21)
    integral, mod4, mod8, cls, cubic = [], [], [], [], []
    for n in (5, 6, 7, 8, 9, 10, 5, 6, 7, 8, 9, 10):
        s = seidel(rng, n)
        chi = char_poly([[HALF * x for x in r] for r in shift(s, 7)])
        integral.append(all((x * (1 + n % 2)).denominator == 1 for x in chi))
        low = [sum(1 for x in r if x == -1) % 2 for r in s]
        if n % 2:                                        # switch the vertices of odd degree: all degrees become even
            s = [[x * (-1) ** (low[i] + low[j]) for j, x in enumerate(r)] for i, r in enumerate(s)]
            low = [sum(1 for x in r if x == -1) % 2 for r in s]
        for c in (3, 9, 23):
            m0, m1 = mat(shift(s, 7), shift(s, -c)), mat(shift(s, 7), shift([[-x for x in r] for r in s], c + 2))
            q = mat(m0, shift(s, -c - 2))
            cubic.append(q == [[-x for x in r] for r in mat(shift(s, -c), m1)])
            k0 = n - 1 - 7 * c
            diag = [m0[i][i] == k0 and m1[i][i] == 14 - k0 for i in range(n)]
            if n % 2:
                mod4.append(not any(low) and all(diag) and all((m0[i][j] - k0) % 4 == 0 == (m1[i][j] - 14 + k0) % 4 for i in range(n) for j in range(n)))
                mod8.append(all(q[i][j] % 2 == 1 for i in range(n) for j in range(n)) and len({q[i][i] % 8 for i in range(n)}) == 1
                            and q[0][0] % 8 == n * sum(q[i][i] for i in range(n)) % 8)
            else:
                cls.append(sum(low) % 2 == 0 and all(diag) and all(x % 2 == 0 for r in m0 + m1 for x in r)
                           and all((m0[i][j] // 2 - k0 // 2 - low[i] - low[j]) % 2 == 0 for i in range(n) for j in range(n))
                           and all((m1[i][j] // 2 - (14 - k0) // 2 - low[i] - low[j]) % 2 == 0 for i in range(n) for j in range(n))
                           and all(q[i][i] % 4 == 0 for i in range(n)) and len({(q[i][i] // 4 + low[i]) % 2 for i in range(n)}) == 1)
    ck("the characteristic polynomial of (S+7I)/2 is integral for even order, half-integral for odd order", integral)
    ck("odd order, even degrees: M0 and M1 are congruent to a constant matrix mod 4", mod4)
    ck("Q = (S+7)(S-c)(S-c-2) equals -(S-c)M1 in every entry", cubic)
    ck("odd order: Q is odd, its diagonal is constant mod 8 and equals n tr Q mod 8", mod8)
    ck("even order: M0/2, M1/2 are integral with parity given by the two classes, and so is the diagonal of Q/4", cls)
    ck("the exponential bound e^(7/5) > 4 used for the degree", [sum(Fraction(7, 5) ** k * Fraction(1, fact(k)) for k in range(6)) > 4])
    ck("root tools: real roots, positivity and sign counts",
       [real_rooted((1, 0, -2)), not real_rooted((1, 0, 2)), real_rooted((1, -3, 3, -1)), not real_rooted((1, 0, 0, -1)), values((1, -3, 2), [0, 1]) == [1, 3, 2],
        values((1, -3, 2), [0, 0, 1]) == [1, 5, 4], positive_on((1, -3, 2), [0, 1]), not positive_on((1, -3, 2), [-1, 1]), negatives((1, -1, -6), [0, 1]) == 1,
        negatives((1, 6, 11, 6), [0, 1]) == 3, newton((1, -3, 2), 4) == [2, 3, 5, 9, 17]])
    small = {(l, dl): exceptional(l, dl) for l, dl in ((1, Fraction(0)), (1, Fraction(2)), (1, Fraction(4)), (2, Fraction(-1, 4)), (2, Fraction(3, 4)), (2, Fraction(7, 4)), (2, Fraction(11, 4)))}
    ck("lists of small defect: 1, 3, 12 factors for even order, 1, 2, 5, 12 for odd order", [[len(v) for v in small.values()] == [1, 3, 12, 1, 2, 5, 12]])
    ck("the lists of defect 2, -1/4 and 3/4 in full",
       [set(small[1, 2]) == {(1, 1), (1, -2), (1, -1, -1)}, small[2, Fraction(-1, 4)] == [(2, -1)], set(small[2, Fraction(3, 4)]) == {(2, 1), (2, -3)}])
    ck("the coefficient bound is attained by equal roots",
       [coefficient_bound(l, g, j, g * r * r) == l * comb(g, j) * r ** j for l in (1, 2) for g in (3, 4, 5) for j in range(3, g + 1) for r in (1, 2, 3)])
    ck("root window: x <= 5/2 and no x in [1, 5/4]",
       [root_window(p) == w for p, w in (((2, -5), (True, True)), ((2, -7, 5, -1), (False, True)), ((8, -9), (True, False)), ((1, 3), (True, True)), ((4, -5), (True, False)))])
    brute = {(1, b, c) for b in range(-9, 10) for c in range(-30, 31) if b * b - 4 * c >= 0 and c and 1 + b + c and b * b - 2 * c + b == 4}
    ck("defect 4, degree 2: the list equals a direct search over all quadratics", [{p for p in small[1, 4] if len(p) == 3} == brute, len(brute) == 7])


def quadratic_system(bits, odd_only, extra):
    """Sign matrix 2q(x+y)-1 on bit vectors, q = x0x1 + x2x3 + ... (+ x0 + x1 if extra), on all points or on q = 1."""
    def q(x):
        b = [x >> i & 1 for i in range(bits)]
        return (sum(b[i] * b[i + 1] for i in range(0, bits, 2)) + (b[0] + b[1] if extra else 0)) % 2
    pts = [x for x in range(2 ** bits) if q(x) or not odd_only]
    return [[0 if x == y else 2 * q(x ^ y) - 1 for y in pts] for x in pts]


def paley_system():
    """Conference matrix of order 50 from the squares of F_49 = F_7(i)."""
    pts = [(a, b) for a in range(7) for b in range(7)]
    squares = {((a * a - b * b) % 7, 2 * a * b % 7) for a, b in pts}

    def chi(u, v):
        w = ((u[0] - v[0]) % 7, (u[1] - v[1]) % 7)
        return 0 if w == (0, 0) else 1 if w in squares else -1
    return [[0] + [1] * 49] + [[1] + [chi(u, v) for v in pts] for u in pts]


def g_table(ck):
    """The upper table at cosine 1/7: every entry is recomputed from its certificate."""
    dims = range(14, 41)
    floor = {d: relative_bound(d, 7) // 1 for d in dims}
    sp = {d: spectra(floor[d], d) for d in ROUTE}
    ck("defects and numbers of spectra", [
        {d: v[1] for d, v in sp.items() if not v[2]} == {20: Fraction(-9, 4), 22: Fraction(-9, 4), 24: -4, 26: -2, 33: Fraction(-33, 4), 39: Fraction(-17, 4), 40: Fraction(-21, 4)},
        {d: (v[0], v[1], len(v[2])) for d, v in sp.items() if v[2]} == {
            14: (4, Fraction(-1, 4), 1), 19: (5, 0, 1), 23: (6, 0, 1), 29: (8, Fraction(3, 4), 2), 30: (8, Fraction(15, 4), 32),
            31: (9, 2, 3), 32: (9, 0, 1), 36: (12, 6, 44), 38: (15, Fraction(15, 4), 32)}])
    ck("each spectrum has the traces of S and S^2",
       [trace(s, [2 * m - 7, 2]) == 7 * (floor[d] - d) and trace(s, pmul([2 * m - 7, 2], [2 * m - 7, 2])) == floor[d] * (floor[d] - 1) - 49 * (floor[d] - d)
        and s[1] + s[2] + len(s[0]) - 1 == d for d, (m, _, v) in sp.items() for s in v])
    ck("trace route: tr Q = -9 against 19 and 45, 57 against 69",
       [sorted(by_trace(floor[d], sp[d][0], s)[1] for s in sp[d][2]) == w for d, w in ((14, [-9]), (29, [45, 57]))]
       + [not any(by_trace(75, 8, s)[0] for s in sp[30][2]), by_trace(42, 6, sp[23][2][0]) == (False, 0)])
    ck("rank route: 342 > 270, 450 > 378, 450 > 90, and equality for the 50 lines in dimension 25",
       [by_rank(floor[d], sp[d][0], sp[d][2][0]) == (True, w) for d, w in ((19, (342, 270)), (23, (450, 378)), (32, (450, 90)))]
       + [by_rank(50, spectra(50, 25)[0], spectra(50, 25)[2][0]) == (False, (2450, 2450))])
    ck("unit route: the largest trace of squares is 8208, below 132^2/2 = 8712",
       [max(by_unit(132, 12, s)[1] for s in sp[36][2]) == (2 * 8208, 2 * 8712), not by_unit(132, 13, sp[36][2][0])[0], not by_unit(82, 9, sp[31][2][0])[0]])
    ck("zero-set route: margins 8, 32, 26 over 24 profiles", [sorted(by_zero_set(82, 9, s)[1] for s in sp[31][2]) == [(8, 24, 32, 9, 72), (26, 24, 38, 7, 72), (32, 24, 44, 6, 72)]])
    slack = [by_residue(165, 15, s, 0) for s in sp[38][2]]
    ck("residue route: all 32 spectra at n = 165, but only 18 of 32 at n = 75",
       [all(x for x, _ in slack), min(y for _, y in slack) == Fraction(14869, 165), sum(1 for s in sp[30][2] if by_residue(75, 8, s, 1)[0]) == 18,
        not any(by_residue(75, 8, s, 0)[0] for s in sp[30][2])])
    rows = {}
    for s in sp[30][2]:
        ok, res, k, t, margin = by_subset(75, 8, s)
        a, b, c, e = rows.get((res, k), (0, 0, 10 ** 6, True))
        rows[res, k] = (a + 1, max(b, t), min(c, margin), e and ok)
    ck("subset route at n = 75: residue, k, number of spectra, largest trace, least margin",
       [rows == {(1, 0): (8, 315, 630, True), (1, 1): (6, 291, Fraction(318, 5), True), (5, 0): (4, 303, 72, True), (5, 1): (10, 303, 32, True), (5, 2): (4, 327, 8, True)},
        [s[0] for s in sp[30][2] if trace(s, forms(8)[2]) == 327] == [(2, -7, 5, -1)],
        values((2, -7, 5, -1), pmul(forms(8)[2], [4, -12, 4])) == [1, 17, 0, 0],
        all(root_window(s[0]) == (True, True) for s in sp[30][2] if 3 * trace(s, forms(8)[2]) % 8 == 1)])
    x = [[Fraction(i), Fraction(1, 2), Fraction(-3, 7)][i % 3] for i in range(6)]
    f = [[sum(c * y ** j for j, c in enumerate(g)) for g in forms(8)] for y in x]
    ck("the identities M1^2 = 32 M1 + (14+2x)Q and Q + (S+7) = (S+7)(2x-1)^2",
       [b * b == 32 * b + (14 + 2 * y) * q and q + 2 * (8 + y) == 2 * (8 + y) * (2 * y - 1) ** 2 and a + b == 4 * (8 + y) for y, (a, b, q) in zip(x, f)])
    derived = [floor[d] - excluded(floor[d], d, ROUTE[d]) if d in ROUTE else floor[d] for d in dims]
    ck(f"every entry of the upper table is derived: {' '.join(str(u) for u in UPPER)}", [len(UPPER) == 27] + [u == v for u, v in zip(UPPER, derived)])
    gap = [d for d, u in zip(dims, UPPER) if floor[d] > u]
    ck("the table is below the floor of R in exactly 16 dimensions, 74 against 75 at d = 30",
       [gap == [14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40], len(gap) == 16, relative_bound(30, 7) == Fraction(1440, 19),
        floor[30] == 75, UPPER[30 - 14] == 74, all(floor[d] - u in (0, 1) for d, u in zip(dims, UPPER))])
    real = {21: quadratic_system(6, True, True), 25: paley_system(), 28: quadratic_system(6, False, False), 35: quadratic_system(8, True, False)}
    res = []
    for d, s in real.items():
        n, c = len(s), Fraction(len(s) - 1, 7)
        sq = mat(s, s)
        res.append(n == relative_bound(d, 7) == UPPER[d - 14] and all(s[i][j] == s[j][i] and abs(s[i][j]) == (i != j) for i in range(n) for j in range(n))
                   and all(sq[i][j] == (c - 7) * s[i][j] + 7 * c * (i == j) for i in range(n) for j in range(n)) and 7 * n == (7 + c) * d)
    ck("the floor of R is attained in dimensions 21, 25, 28, 35", res)
    ck("a defect above the search limit excludes nothing", [spectra(27, 18)[1] == Fraction(27, 4), LIMIT == 6] + [not excluded(27, 18, r) for r in set(ROUTE.values())])
    ck("no route excludes these four systems", [not excluded(len(s), d, r) for d, s in real.items() for r in set(ROUTE.values())])


# ---------------------------------------------------------------- group pos: relative position of two filtrations
def meet_dim(U1, U2):
    return rank(U1) + rank(U2) - rank(U1 + U2)


def table(P, Q, dim=meet_dim):
    """m_ij = d_ij - d_(i+1)j - d_i(j+1) + d_(i+1)(j+1) for two decreasing filtrations (lists of spanning sets)."""
    P, Q = P + [[]], Q + [[]]
    d = [[dim(p, q) for q in Q] for p in P]
    return {(i, j): d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]
            for i in range(len(P) - 1) for j in range(len(Q) - 1)
            if d[i][j] - d[i + 1][j] - d[i][j + 1] + d[i + 1][j + 1]}


def pos(P, Q, dim=meet_dim):
    return sorted(j - i for (i, j), m in table(P, Q, dim).items() for _ in range(m))


def flag(vecs, wts):
    return [[v for v, w in zip(vecs, wts) if w >= j] for j in range(max(wts) + 1)]


def meet(U1, U2, n):
    """Basis of the intersection of two row spaces."""
    if not U1 or not U2:
        return []
    k = nullspace([[u[c] for u in U1] + [-u[c] for u in U2] for c in range(n)], len(U1) + len(U2))
    return [[sum(t[i] * U1[i][c] for i in range(len(U1))) for c in range(n)] for t in k]


def rand_basis(rng, n):
    while True:
        g = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(n)]
        if det(g):
            return g


def contained(U1, U2):
    return rank(U1 + U2) == rank(U2)


def cmeet(U1, U2):
    return crank(U1) + crank(U2) - crank(U1 + U2)


def g_pos(ck):
    rng = random.Random(16)
    n, gr, split, deg, anti, trans, hits, same = 4, [], [], [], [], [], set(), []
    for _ in range(25):
        P = flag(rand_basis(rng, n), [0] + [rng.randint(0, 3) for _ in range(n - 1)])
        Q = flag(rand_basis(rng, n), [0] + [rng.randint(0, 3) for _ in range(n - 1)])
        m = table(P, Q)
        for i in range(len(P)):
            for j in range(len(Q)):
                p1, q1 = (P + [[]])[i + 1], (Q + [[]])[j + 1]
                a = rank(meet(P[i], Q[j], n) + p1) - rank(meet(P[i], q1, n) + p1)
                gr.append(a == m.get((i, j), 0))
        w = pos(P, Q)
        deg.append(sum(w) == sum(rank(q) for q in Q[1:]) - sum(rank(p) for p in P[1:]))
        anti.append(pos(Q, P) == sorted(-x for x in w))
        # the same flag P from other spanning vectors, and the flag Q: position 0 means equality
        alt = [[add(v, p[0]) if k else v for k, v in enumerate(p)] for p in P]
        same += [pos(P, alt) == [0] * n, (w == [0] * n) == (len(P) == len(Q) and all(contained(p, q) and contained(q, p) for p, q in zip(P, Q)))]
        for r in range(4):
            lhs = all(contained(P[j + r], Q[j]) for j in range(len(P) - r) if j < len(Q)) and len(P) - r <= len(Q)
            trans.append(lhs == (min(w) >= -r))
            hits.add(lhs)
    ck("m_ij = dim gr_P^i gr_Q^j", gr)
    ck("sum of pos = degree difference", deg)
    ck("pos(Q,P) = -pos(P,Q)", anti)
    ck("min pos >= -r iff P^(j+r) lies in Q^j", trans + [hits == {True, False}])
    ck("position 0 means equal filtrations", same)
    for _ in range(10):
        g = rand_basis(rng, n)
        a, b = [0] + [rng.randint(0, 3) for _ in range(3)], [rng.randint(0, 3) for _ in range(3)] + [0]
        split.append(pos(flag(g, a), flag(g, b)) == sorted(y - x for x, y in zip(a, b)))
    ck("common splitting: pos is the difference of weights", split)
    # Sym^2 of the standard rank 2 variation: F^2 = <x^2>, F^1 = <x^2, xy>; N: x -> y, y -> 0
    F = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0]], [[1, 0, 0]]]

    def act(z, v):                                       # exp(zN) on (x^2, xy, y^2)
        return [v[0], v[1] + 2 * z * v[0], v[2] + z * v[1] + z * z * v[0]]

    def nil(v):
        return [0, 2 * v[0], v[1]]
    def series(z, v):                                    # v + z N v + z^2 N^2 v / 2, N^3 = 0
        w = nil(v)
        return add(v, scale(z, w), scale(HALF * z * z, nil(w)))
    zs = (1, -2, Fraction(1, 7), Fraction(-3, 2))
    vs = eye(3) + [[2, 0, 0], [-1, 0, 0], [0, 2, 0], [0, 0, -3], [2, -3, 5], [Fraction(-1, 2), 4, 1]]
    ck("exp(zN) = 1 + zN + z^2 N^2/2 on the basis and on scaled and mixed vectors, N^2 != 0, and exp(yN) exp(zN) = exp((y+z)N)",
       [nil(nil([1, 0, 0])) == [0, 0, 2], nil(nil(nil([1, 0, 0]))) == [0, 0, 0]]
       + [act(1, [2, 0, 0]) == [2, 4, 2]] + [act(z, v) == series(z, v) for z in zs for v in vs]
       + [act(y, act(z, v)) == act(y + z, v) for y in zs for z in zs for v in vs])
    inf = all(contained([nil(v) for v in F[p]], F[p - 1]) for p in (1, 2))
    ck("Sym^2: infinitesimally transversal, but finite transport has pos {-2,0,2}",
       [inf] + [pos(F, [[act(z, v) for v in f] for f in F]) == [-2, 0, 2] for z in (1, Fraction(1, 7), -3)])
    # the Hodge array is not determined by pos(F,W): (0,3)+(3,0) against (1,1)+(2,2). W^j = W_(6-j) here, W^j = W_(-j) in the
    # text: the values are 6-k-p here and -k-p there
    H1, H2 = [(0, 3), (3, 0)], [(1, 1), (2, 2)]

    def pFW(H):                                          # split structure: p-weight p, decreasing W-index 6-k
        g = eye(len(H))
        return pos(flag(g, [p for p, _ in H]), flag(g, [6 - p - q for p, q in H]))
    ck("two Hodge arrays with the same pos(F,W)", [pFW(H1) == pFW(H2) == [0, 3], sorted(H1) != sorted(H2)])
    # extensions of Q(0) by Q(1): W_-2 = <e1>, F^0 = <e2 + t e1>. Decreasing indices: F^-1 = all, F^0; W^0 = all, W^2 = <e1>.
    full = [((1, 0), (0, 0)), ((0, 1), (0, 0))]
    e1 = [((1, 0), (0, 0))]

    def ext(re, im):
        Fp, Fm, W = [full, [((re, 1), (im, 0))]], [full, [((re, 1), (-im, 0))]], [full, e1, e1]
        return [table(Fp, W, cmeet), table(Fm, W, cmeet), table(Fp, Fm, cmeet)]
    base = ext(0, 1)
    ck("extension family: the three pairwise positions are constant off the real axis",
       [ext(r, i) == base for r, i in ((1, 1), (Fraction(1, 3), 5), (-2, Fraction(-1, 2)))])
    ck("on the real axis F = conj F, so pos(F, conj F) sees only the real splitting",
       [ext(0, 0)[2] == {(0, 0): 1, (1, 1): 1}, base[2] == {(0, 1): 1, (1, 0): 1}, ext(0, 0) == ext(Fraction(1, 2), 0)])
    # chains 0 = P_0, ..., P_m = 0: this tests telescoping only
    ch = []
    for _ in range(4):
        c = [flag(eye(n), [0] * n)]
        c += [flag(rand_basis(rng, n), [0] + [rng.randint(0, 2) for _ in range(n - 1)]) for _ in range(3)] + [c[0]]
        ch.append(sum(sum(pos(p, q)) for p, q in zip(c, c[1:])) == 0)
    ck("closed chains have total degree 0", ch)
    # trivial legs alone do not force T = 0: a constant nonzero filtration has only trivial positions
    zero, const = flag(eye(n), [0] * n), flag(rand_basis(rng, n), [0, 1, 1, 2])

    def constant_value(chain):                           # the common value of a chain without genuine jumps, else None
        return chain[0] if all(pos(p, q) == [0] * n for p, q in zip(chain, chain[1:])) else None
    ck("a chain without jumps is constant; it is 0 only if its base value is 0",
       [constant_value([const] * 4) == const, pos(zero, const) == [0, 1, 1, 2], constant_value([zero] * 4) == zero,
        constant_value([zero, const, const, zero]) is None])
    line = flag(eye(3), [1, 0, 0])
    lam = pos(flag(eye(3), [0, 0, 0]), line)
    ck("the simplest leg type (1,0,0) is not symmetric, so it is no pos(F, conj F)",
       [lam == [0, 0, 1], sorted(-x for x in lam) != lam])
    # similitudes: definite form forces |eigenvalue|^2 = q, the hyperbolic plane does not
    q = 5
    S, f = [[0, 1], [1, 0]], [[1, 0], [0, q]]
    R, h = eye(2), [[1, -2], [2, 1]]

    def pull(g, s):
        return [[sum(g[a][i] * s[a][b] * g[b][j] for a in range(2) for b in range(2)) for j in range(2)] for i in range(2)]
    trh = h[0][0] + h[1][1]
    ck("similitudes of factor q: hyperbolic plane has eigenvalues 1 and q, definite plane has |x|^2 = q",
       [pull(f, S) == [[q * x for x in r] for r in S], f[0][0] ** 2 != q, inertia(S) == (1, 1, 0),
        pull(h, R) == [[q * x for x in r] for r in R], trh * trh - 4 * det(h) < 0, det(h) == q])
    ck("the similitude hypothesis is needed: the identity preserves every structure and scales S by 1, not q",
       [pull(eye(2), s) == s and pull(eye(2), s) != [[q * x for x in r] for r in s] for s in (R, S)])


# ---------------------------------------------------------------- group cusps: the 56-dimensional algebra 1 + J + J* + 1
def mult(E, v):
    """Multiplication by the class E on H = A^0 + A^1 + A^2 + A^3."""
    a, X, Z = v[0], v[1:28], v[28:55]
    return [0] + scale(a, E) + cross(E, X) + [T(E, Z)]


def expi(B, v):
    """exp(iB) v as (real, imaginary)."""
    b1 = mult(B, v)
    b2 = mult(B, b1)
    b3 = mult(B, b2)
    return [x - HALF * y for x, y in zip(v, b2)], [x - Fraction(y, 6) for x, y in zip(b1, b3)]


def std(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


OFF = {3: 1, 2: 28, 1: 55, 0: 56}                        # F_0^p is spanned by the classes of degree <= 3-p


def hodge_flag(B, sign=1):
    vs = []
    for v in std(56):
        a, b = expi(B, v)
        vs.append((a, scale(sign, b)))
    return [vs[:OFF[p]] for p in range(4)]


def weight_filtration(E):
    """W_l = sum_j N^j ker N^(2j+l+1) for N = multiplication by E, l = -3..3. Returns spanning sets, l increasing."""
    I = std(56)
    images = [I]
    for _ in range(7):
        images.append([mult(E, v) for v in images[-1]])

    def ker(k):
        if k > 6:
            return I
        m = images[k]
        return nullspace([[m[c][r] for c in range(56)] for r in range(56) if any(m[c][r] for c in range(56))], 56)
    kers = {k: ker(k) for k in range(1, 5)}
    out = []
    for l in range(-3, 4):
        span = []
        for j in range(max(0, -l), 4):
            vs = kers[min(2 * j + l + 1, 4)]
            for _ in range(j):
                vs = [mult(E, v) for v in vs]
            span += [v for v in vs if any(v)]
        out.append(span)
    return out, [rank(m) for m in images[1:4]]


def hodge_numbers(E, B):
    """h^{p,q} = second difference of dim F^p meet W_k, F = exp(iB)F_0, W centred at 3."""
    W, _ = weight_filtration(E)
    F = hodge_flag(B)
    z = [0] * 56
    Wd = [[(v, z) for v in w] for w in reversed(W)]      # decreasing: index j <-> weight k = 6 - j
    t = table(F, Wd, cmeet)
    return {(p, 6 - j - p): m for (p, j), m in t.items()}


def hermitian(B):
    """Matrix of -i S(u, conj v) on exp(iB)(A^0 + A^1), S(x,y) = sum (-1)^deg(x) x y. Returns (real, imaginary)."""
    vs = [expi(B, v) for v in std(56)[:28]]

    def S(x, y):
        return x[0] * y[55] - T(x[1:28], y[28:55]) + T(x[28:55], y[1:28]) - x[55] * y[0]
    re, im = [], []
    for a, b in vs:
        # S(a+ib, c-id) = S(a,c)+S(b,d) + i(S(b,c)-S(a,d)); times -i
        re.append([S(b, c) - S(a, d) for c, d in vs])
        im.append([-S(a, c) - S(b, d) for c, d in vs])
    return re, im


def g_cusp_algebra(ck):
    rng = random.Random(17)
    E, G = rnd(rng), rnd(rng)
    I = std(56)
    ck("multiplications commute on 1+J+J*+1", [mult(E, mult(G, v)) == mult(G, mult(E, v)) for v in I])
    dia = [mk((1, 0, 0)), mk((1, 1, 0)), ONE]
    ck("ranks of N, N^2, N^3 at the three boundary types",
       [[weight_filtration(e)[1] for e in dia] == [[12, 0, 0], [20, 2, 0], [29, 2, 1]]])


def g_opposed(ck):
    dia = [mk((1, 0, 0)), mk((1, 1, 0)), ONE]
    opp = {(3, 0): 1, (2, 1): 27, (1, 2): 27, (0, 3): 1}
    neg = mk((1, -1, -1))
    ck("pos(F, conj F) is the Hodge diamond at a polarised point", [table(hodge_flag(ONE), hodge_flag(ONE, -1), cmeet) == opp])
    ck("pos(F, conj F) is the same at a point that is not polarised",
       [table(hodge_flag(neg), hodge_flag(neg, -1), cmeet) == opp])
    ck("opposition fails when N(B) = 0", [table(hodge_flag(dia[1]), hodge_flag(dia[1], -1), cmeet) != opp])


def g_metric(ck):
    rng = random.Random(18)
    neg = mk((1, -1, -1))
    sig = []
    for B, want in ((ONE, (1, 27)), (neg, (17, 11))):
        re, im = hermitian(B)
        m = [re[i] + [-x for x in im[i]] for i in range(28)] + [im[i] + re[i] for i in range(28)]
        p, q, z = inertia(m)
        sig.append((p, q, z) == (2 * want[0], 2 * want[1], 0))
    ck("Hodge-Riemann form on F^2: (1,27) in the cone, (17,11) outside", sig)
    B = U(invertible(rng), ONE)
    re, im = hermitian(B)
    n, bas = norm(B), basis()
    g = koecher(B, bas)
    schur = [[re[i][j] - Fraction(re[i][0] * re[0][j] + im[i][0] * im[j][0], re[0][0]) for j in range(1, 28)] for i in range(1, 28)]
    ck("Hodge metric: 8N on H^(3,0) and -2N g_B on H^(2,1)",
       [re[0][0] == 8 * n] + [schur[i][j] == -2 * n * g[i][j] for i in range(27) for j in range(27)])


def graded_pure(E, B):
    """For each weight k: is F^p gr_k + conj F^(k+1-p) gr_k = gr_k a direct sum for all p?"""
    W, _ = weight_filtration(E)
    F, z = hodge_flag(B), [0] * 56

    def real(vs):                                        # complex span as a real subspace of Q^112
        return [r for a, b in vs for r in (list(a) + list(b), [-x for x in b] + list(a))]
    FR = [real(f) for f in F]
    WR = [real([(v, z) for v in w]) for w in W]
    out = []
    for k in range(7):
        low = WR[k - 1] if k else []
        lo, hi = rank(low), rank(WR[k])
        if lo == hi:
            continue
        G = {p: sparse_meet(FR[p], WR[k], 112) if p < 4 else [] for p in range(max(0, k - 3), 4)}
        for p in range(max(1, k - 2), min(3, k) + 1):
            bar = [r[:56] + [-x for x in r[56:]] for r in G[k + 1 - p]] if k + 1 - p < 4 else []
            both = rank(G[p] + bar + low)
            out.append(both == hi and rank(G[p] + low) + rank(bar + low) - lo == hi)
    return out


DIAMONDS = {
    1: {(3, 1): 1, (2, 2): 10, (1, 3): 1, (2, 1): 16, (1, 2): 16, (2, 0): 1, (1, 1): 10, (0, 2): 1},
    2: {(3, 2): 1, (2, 3): 1, (2, 2): 16, (2, 1): 10, (1, 2): 10, (1, 1): 16, (1, 0): 1, (0, 1): 1},
    3: {(3, 3): 1, (2, 2): 27, (1, 1): 27, (0, 0): 1},
}


def cusp(ck, r):
    E = mk([1] * r + [0] * (3 - r))
    h = hodge_numbers(E, ONE)
    ck(f"limit Hodge numbers at a rank {r} boundary class", [h == DIAMONDS[r]])
    ck(f"rank {r}: the graded pieces are pure Hodge structures of weight k", graded_pure(E, ONE))
    if r == 1:
        zero = mk((0, 0, 0))
        ck("rank 1: pos(F,W) is the same at B = 0, where the graded pieces are not pure",
           [hodge_numbers(E, zero) == h, not all(graded_pure(E, zero))])
    ck(f"rank {r}: symmetry and Hodge numbers (1,27,27,1) of the limit",
       [all(h.get((q, p)) == m for (p, q), m in h.items()),
        [sum(m for (p, _), m in h.items() if p == s) for s in range(4)] == [1, 27, 27, 1]])


# ---------------------------------------------------------------- group cayley: E6/P1, F4/P4 and the affine quadric-like orbit
CARTAN_E6 = ((2, 0, -1, 0, 0, 0), (0, 2, 0, -1, 0, 0), (-1, 0, 2, -1, 0, 0),
             (0, -1, -1, 2, -1, 0), (0, 0, 0, -1, 2, -1), (0, 0, 0, 0, -1, 2))


def minuscule27():
    """Weights of the 27 with codimension, and the covering relations given by simple roots."""
    top = (1, 0, 0, 0, 0, 0)
    level, edges, todo = {top: 0}, {}, [top]
    while todo:
        w = todo.pop(0)
        edges[w] = []
        for i in range(6):
            if w[i] > 0:
                v = tuple(a - b for a, b in zip(w, CARTAN_E6[i]))
                edges[w].append(v)
                if v not in level:
                    level[v] = level[w] + 1
                    todo.append(v)
    return level, edges


def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def psub(p, q):
    n = max(len(p), len(q))
    out = [a - b for a, b in zip(p + [0] * (n - len(p)), q + [0] * (n - len(q)))]
    while out and not out[-1]:
        out.pop()
    return out


ROST3 = [1, 0, 0, 0, 1, 0, 0, 0, 1]                      # 1 + t^4 + t^8


def split_octonions_f2():
    """Multiplication and norm of the split octonions over F_2, by doubling M_2(F_2); elements are 8-bit integers."""
    def mm(a, b):
        a0, a1, a2, a3 = (a >> k & 1 for k in range(4))
        b0, b1, b2, b3 = (b >> k & 1 for k in range(4))
        return (a0 & b0 ^ a1 & b2) | (a0 & b1 ^ a1 & b3) << 1 | (a2 & b0 ^ a3 & b2) << 2 | (a2 & b1 ^ a3 & b3) << 3

    def adj(a):
        return (a >> 3 & 1) | (a & 2) | (a & 4) | (a & 1) << 3

    def dt(a):
        return (a & a >> 3 ^ a >> 1 & a >> 2) & 1
    M = [[mm(a, b) for b in range(16)] for a in range(16)]
    J = [adj(a) for a in range(16)]
    mul = [[0] * 256 for _ in range(256)]
    for x in range(256):
        a, b = x & 15, x >> 4
        for y in range(256):
            c, d = y & 15, y >> 4
            mul[x][y] = M[a][c] ^ M[J[d]][b] | (M[d][a] ^ M[b][J[c]]) << 4
    con = [J[x & 15] | (x >> 4) << 4 for x in range(256)]
    nrm = [dt(x & 15) ^ dt(x >> 4) for x in range(256)]
    return mul, con, nrm


def count_rank_one_f2():
    """Numbers of nonzero X in J3(split O) over F_2 with X# = 0, by trace."""
    mul, con, nrm = split_octonions_f2()
    if any(nrm[mul[x][y]] != nrm[x] & nrm[y] for x in range(256) for y in range(0, 256, 5)):
        return None
    by = [0, 0]
    for x2 in range(256):                                # d1 = 1 determines d2, d3, x1
        for x3 in range(256):
            d2, d3, x1 = nrm[x3], nrm[x2], con[mul[x2][x3]]
            if d2 & d3 == nrm[x1] and con[mul[x3][x1]] == (x2 if d2 else 0) and con[mul[x1][x2]] == (x3 if d3 else 0):
                by[1 ^ d2 ^ d3] += 1
    null = [x for x in range(256) if not nrm[x]]
    for x2 in null:                                      # d1 = 0
        for x3 in null:
            if mul[x2][x3]:
                continue
            for x1 in range(256):
                p, q = con[mul[x3][x1]], con[mul[x1][x2]]
                for d2 in (0, 1):
                    if p != (x2 if d2 else 0):
                        continue
                    for d3 in (0, 1):
                        if d2 & d3 == nrm[x1] and q == (x3 if d3 else 0) and (x1 or x2 or x3 or d2 or d3):
                            by[d2 ^ d3] += 1
    return by


def g_cayley(ck):
    level, edges = minuscule27()
    dim = 16
    ws = {k: sorted(w for w in level if level[w] == k) for k in range(dim + 1)}
    b = [len(ws[k]) for k in range(dim + 1)]
    ck("27 weights and Betti numbers of E6/P1", [len(level) == 27, b == [1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 1]])
    ck("Poincare polynomial (1+t^4+t^8)(1+...+t^8)", [pmul(ROST3, [1] * 9) == b])

    def dual(w):                                         # longest Weyl element: minus the diagram automorphism
        return (-w[5], -w[1], -w[4], -w[3], -w[2], -w[0])

    def hpow(c, k):
        for _ in range(k):
            n = {}
            for w, x in c.items():
                for v in edges[w]:
                    n[v] = n.get(v, 0) + x
            c = n
        return c
    ck("duality reverses codimension", [level[dual(w)] == dim - level[w] for w in level])
    top = ws[dim][0]
    ck("degree of the Cayley plane is 78", [hpow({ws[0][0]: 1}, dim) == {top: 78}])
    ck("h is self-adjoint for the duality", [(v in edges[w]) == (dual(w) in edges[dual(v)]) for w in level for v in level])
    forms = []
    for k in range(9):
        cols = [hpow({w: 1}, dim - 2 * k) for w in ws[k]]
        forms.append([[c.get(dual(v), 0) for v in ws[k]] for c in cols])
    prim = [b[k] - (b[k - 1] if k else 0) for k in range(9)]
    ck("primitive classes only in degrees 0, 4, 8", [prim == ROST3])
    ck("Hodge-Riemann: every form a h^(16-2k) b is positive definite", [inertia(f) == (b[k], 0, 0) for k, f in enumerate(forms)])
    # smooth hyperplane section F4/P4 (dimension 15) by the Lefschetz theorem and duality
    y = b[:8] + b[:8][::-1]
    ck("hyperplane section: 24 classes, (1+t^4+t^8)(1+...+t^7)", [sum(y) == 24, pmul(ROST3, [1] * 8) == y])
    ck("P(E6/P1) - t P(F4/P4) = 1+t^4+t^8", [psub(b, [0] + y) == ROST3])
    aff = psub(b, y)                                     # classes in L: [X] - [Y]
    ck("[E6/P1] - [F4/P4] = L^8(1+L^4+L^8)", [aff == [0] * 8 + ROST3])

    def order(degs, npos):
        p = [0] * npos + [1]
        for d in degs:
            p = pmul(p, [-1] + [0] * (d - 1) + [1])
        return p
    ck("|F4(q)| = q^8(q^8+q^4+1) |Spin9(q)|", [order((2, 6, 8, 12), 24) == pmul(aff, order((2, 4, 6, 8), 16))])


def g_count(ck):
    q = 2
    by = count_rank_one_f2()
    ck("F_2: rank-one elements of trace 1 number q^8(q^8+q^4+1)", [by is not None and by[1] == q ** 8 * (q ** 8 + q ** 4 + 1)])
    ck("F_2: projective count of the Cayley plane",
       [by is not None and sum(by) == (q ** 8 + q ** 4 + 1) * (q ** 9 - 1), (q ** 8 + q ** 4 + 1) * (q ** 9 - 1) == 139503])


# ---------------------------------------------------------------- driver
GROUPS = {
    "cubic": g_cubic, "index": g_index, "glennie": g_glennie, "minimal": g_minimal, "fibres": g_fibres, "lines": g_lines,
    "feasible": g_feasible, "parity": g_parity, "table": g_table, "pos": g_pos,
    "cuspalg": g_cusp_algebra, "opposed": g_opposed, "metric": g_metric, "cusp1": lambda ck: cusp(ck, 1), "cusp2": lambda ck: cusp(ck, 2), "cusp3": lambda ck: cusp(ck, 3),
    "cayley": g_cayley, "count": g_count,
}


def run_group(name):
    """List of (check, number of items, passed). An exception is recorded as a failed check."""
    out = []

    def ck(label, items):
        items = list(items)
        out.append((label, len(items), bool(items) and all(x is True for x in items)))
    try:
        GROUPS[name](ck)
    except Exception as err:                             # reported as a failure, never ignored
        out.append((f"exception {type(err).__name__}", 1, False))
    return out


def parse(argv):
    jobs, group, i = 4, None, 0
    while i < len(argv):
        if argv[i] == "--jobs" and i + 1 < len(argv) and argv[i + 1] in ("1", "2", "3", "4"):
            jobs = int(argv[i + 1])
        elif argv[i] == "--group" and i + 1 < len(argv) and argv[i + 1] in GROUPS:
            group = argv[i + 1]
        else:
            print("usage: verify_hodge_motives_bridge.py [--jobs 1..4] [--group NAME]", file=sys.stderr)
            raise SystemExit(2)
        i += 2
    return jobs, group


def main():
    jobs, group = parse(sys.argv[1:])
    names = [group] if group else list(GROUPS)
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        results = list(ex.map(run_group, names))
    bad = checks = items = 0
    for name, res in zip(names, results):
        for label, n, ok in res:
            print(f"{'ok  ' if ok else 'FAIL'} {name}: {label} [{n}]")
            bad += not ok
            checks += 1
            items += n
    print(f"{'PASS' if not bad else 'FAIL'}: {checks - bad}/{checks} checks, {items} items, {len(names)} groups")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
