#!/usr/bin/env python3
"""Exploratory: Strike #3 - do cubic + inverse-Lefschetz (star) numbers determine Q8^2?
Exact J3(O) arithmetic over Q. Stdlib only."""
import sys
from math import lcm
from fractions import Fraction
from itertools import combinations_with_replacement, product
import random

HALF = Fraction(1, 2)

# ---------------- octonions (Fano plane)
def table_from_fano():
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

def oconj(x):
    return [x[0]] + [-t for t in x[1:]]

def odot(x, y):
    return sum(a * b for a, b in zip(x, y))

def unit(k):
    return [Fraction(1 if i == k else 0) for i in range(8)]

# ---------------- J3(O): element = [d1,d2,d3, x1(8), x2(8), x3(8)]
def mk(d, x1=None, x2=None, x3=None):
    z = [Fraction(0)] * 8
    return [Fraction(t) for t in d] + list(x1 or z) + list(x2 or z) + list(x3 or z)

def slots(X):
    return X[:3], [X[3:11], X[11:19], X[19:27]]

ONE = mk((1, 1, 1))

def add(*vs):
    return [sum(c) for c in zip(*vs)]

def scale(c, X):
    return [c * t for t in X]

def sub(X, Y):
    return [a - b for a, b in zip(X, Y)]

def tr(X):
    return X[0] + X[1] + X[2]

def T(X, Y):
    return sum(a * b for a, b in zip(X[:3], Y[:3])) + 2 * sum(a * b for a, b in zip(X[3:], Y[3:]))

def jordan_twice(X, Y):
    d, x = slots(X)
    e, y = slots(Y)
    diag = [d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
            for i in range(3)]
    out = [2 * a for a in diag]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        u, v = oconj(omul(y[j], x[k])), oconj(omul(x[j], y[k]))
        out += [((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t]) for t in range(8)]
    return out

def jordan(X, Y):
    return scale(HALF, jordan_twice(X, Y))

def norm(X):
    d, x = slots(X)
    return (d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3))
            + 2 * omul(omul(x[0], x[1]), x[2])[0])

def sharp(X):
    d, x = slots(X)
    out = [d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i]) for i in range(3)]
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        out += [u[t] - d[i] * x[i][t] for t in range(8)]
    return out

def cross(X, Y):
    return sub(sub(sharp(add(X, Y)), sharp(X)), sharp(Y))

def cup3(X, Y, Z):
    return T(cross(X, Y), Z)

def U(X, Y, mul=jordan):
    XY = mul(X, Y)
    return sub(scale(2, mul(X, XY)), mul(mul(X, X), Y))

def triple(X, Y, Z, mul=jordan):
    a, b, c = mul(mul(X, Y), Z), mul(mul(Z, Y), X), mul(mul(X, Z), Y)
    return scale(2, sub(add(a, b), c))

def H8(X, Y, Z, mul=jordan):
    XY = mul(X, Y)
    lhs = triple(U(X, U(Y, Z, mul), mul), Z, XY, mul)
    rhs = U(X, U(Y, U(Z, XY, mul), mul), mul)
    return sub(lhs, rhs)

def G8(A, B, C):
    return sub(H8(A, B, C), H8(B, A, C))

def integral_coordinates(X):
    """Clear denominators and return the integer vector and its scale."""
    d = lcm(*(a.denominator for a in X))
    return [a.numerator * (d // a.denominator) for a in X], d


def Q8(A, B, C):
    a, da = integral_coordinates(A)
    b, db = integral_coordinates(B)
    c, dc = integral_coordinates(C)
    # Each H8 term has seven products, and Q8 has multidegree (3,3,3).
    G = sub(H8(a, b, c, jordan_twice), H8(b, a, c, jordan_twice))
    return Fraction(T(G, c), 3 * 2 ** 7 * (da * db * dc) ** 3)


def lefschetz_inverse(E, Z):
    n = norm(E)
    return sub(scale(Fraction(T(Z, E), 2 * n), E), scale(Fraction(1, n), U(E, Z)))

def star(X, Y):
    """X star Y = L_1^{-1}(X . Y) = L_1^{-1}(X x Y)."""
    return lefschetz_inverse(ONE, cross(X, Y))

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

def hodge_gram(E, Xs):
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v)
             for j in range(len(Xs))] for i in range(len(Xs))]

def glennie_bound(E, A, B, C):
    return det(hodge_gram(E, [A, B])) * det(hodge_gram(E, [A, B, C])) ** 2 * Fraction(1, 2592)

# ---------------- witness triples (companion study A Thm 5b)
e = unit
A1 = mk((0, 0, 0), e(0), e(0), e(1))          # (0 | 1,1,e1)
B1 = mk((0, 0, 0), e(2), e(4), e(7))          # (0 | e2,e4,e7)
C1 = mk((1, 0, -1))                            # diag(1,0,-1)
A2 = mk((0, 0, 0), e(0), e(0), e(3))          # (0 | 1,1,e3)   in J3(H)
B2 = mk((0, 0, 0), e(1), e(2), scale(-1, e(1)))  # (0 | e1,e2,-e1)

def dataset(A, B, C):
    """The 84 triple numbers of {1,A,B,C,A*B,B*C,C*A} (star = inverse Lefschetz at 1)."""
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    return tuple(cup3(V[i], V[j], V[k])
                 for i, j, k in combinations_with_replacement(range(7), 3))

def dataset20(A, B, C):
    V = [ONE, A, B, C]
    return tuple(cup3(V[i], V[j], V[k])
                 for i, j, k in combinations_with_replacement(range(4), 3))

def dataset20star(A, B, C):
    """Alternative reading: 20 numbers of {1,A,B,C} + 20 numbers of {1,A*B,B*C,C*A}."""
    V = [ONE, star(A, B), star(B, C), star(C, A)]
    return tuple(cup3(V[i], V[j], V[k])
                 for i, j, k in combinations_with_replacement(range(4), 3))

if __name__ == "__main__":
    print("=== witness triples ===")
    for nm, (A, B, C) in (("T1 exceptional", (A1, B1, C1)), ("T2 special", (A2, B2, C1))):
        G = G8(A, B, C)
        print(nm, "Q8 =", Q8(A, B, C), " |G8|^2 =", T(G, G), " bound =", glennie_bound(ONE, A, B, C))

    d1, d2 = dataset(A1, B1, C1), dataset(A2, B2, C1)
    print("20 numbers equal:", dataset20(A1, B1, C1) == dataset20(A2, B2, C1))
    print("20+20star equal:", dataset20(A1, B1, C1) + dataset20star(A1, B1, C1)
          == dataset20(A2, B2, C1) + dataset20star(A2, B2, C1))
    print("84 dataset equal:", d1 == d2)
    if d1 != d2:
        diffs = [(i, a, b) for i, (a, b) in enumerate(zip(d1, d2)) if a != b]
        print("num differing entries:", len(diffs), "of 84")
        for i, a, b in diffs[:12]:
            print("  idx", i, "T1:", a, "T2:", b)
    print("Q8^2: T1 =", Q8(A1, B1, C1) ** 2, " T2 =", Q8(A2, B2, C1) ** 2)
