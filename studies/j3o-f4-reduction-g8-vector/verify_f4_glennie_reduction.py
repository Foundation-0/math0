#!/usr/bin/env python3
"""Exact checks for MANUSCRIPT.md (F4 reduction, full-vector Glennie bound, collisions, transfers).

Standard library only; integers, rationals, Q(sqrt2,sqrt3) and sparse integer polynomials.
Usage: verify_f4_glennie_reduction.py [--only GROUP] [--jobs N] [--list]
Exit codes: 0 all checks pass, 1 a check fails, 2 usage error.
A failure line says "assertion" if a stated condition is false and "exception" for any other error.
Scale: names ending in 128 return 128 times the quantity in the text, assoc4 returns 4 times it.
"""
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, permutations, product
from math import comb

# ---------------------------------------------------------------- framework
CHECKS = []


class Bad(Exception):
    pass


def need(cond, msg="condition is false"):
    if not cond:
        raise Bad(msg)


def settle(got, items):
    if got != items:
        raise Bad(f"visited {got} items, expected {items}")


def check(group, name, items):
    def deco(fn):
        CHECKS.append((group, name, items, fn))
        return fn
    return deco


def cached(fn):
    memo = {}

    def wrapper(*a):
        if a not in memo:
            memo[a] = fn(*a)
        return memo[a]
    return wrapper


# ---------------------------------------------------------------- polynomials
# A monomial is an integer: bits 0-1 hold the exponent of the imaginary unit, then 5 bits a variable.
WIDTH = 5
BASE = ("c1 c2 c3 d1 d2 d3 s t u v b1 b2 b3 w1x w1y w2x w2y w3x w3y").split()
TRI = "p qx qy xx xy r yx yy my mx".split()
INV = "g11 g22 g33 g21r g21i g31r g31i g32r g32i dr di".split()
FULL = [f"z{i}{k}" for i in "123" for k in "234567"]
EXTRA = [f"{a}{i}" for a in "xyzq" for i in range(8)] + "tau sig rho k nA nB nC D2 P E".split()
RAW = [f"{a}{i}" for a in "ABC" for i in range(27)]
NAMES = BASE + TRI + INV + EXTRA + FULL
SLOT = {n: 2 + WIDTH * i for i, n in enumerate(NAMES)}
SLOT.update({n: SLOT[TRI[0]] + WIDTH * i for i, n in enumerate(FULL)})  # never mixed with TRI or INV
SLOT.update({n: 2 + WIDTH * i for i, n in enumerate(RAW)})  # the raw ring is used on its own


class Poly:
    __slots__ = ("d",)

    def __init__(self, d):
        self.d = d

    def __bool__(self):
        return bool(self.d)

    def __len__(self):
        return len(self.d)

    def __eq__(self, o):
        return self.d == lift(o).d

    __hash__ = None

    def __add__(self, o):
        a, b = self.d, lift(o).d
        if len(a) < len(b):
            a, b = b, a
        d = dict(a)
        for m, c in b.items():
            v = d.get(m, 0) + c
            if v:
                d[m] = v
            else:
                del d[m]
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.d.items()})

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) - self

    def __mul__(self, o):
        if isinstance(o, (int, Fr)):
            return Poly({m: c * o for m, c in self.d.items()}) if o else Poly({})
        a, b = self.d, o.d
        if len(a) > len(b):
            a, b = b, a
        d = defaultdict(int)
        items = list(b.items())
        for m, c in a.items():
            for n, e in items:
                d[m + n] += c * e
        return Poly({m: c for m, c in d.items() if c})

    __rmul__ = __mul__

    def __pow__(self, n):
        r = ONE
        for _ in range(n):
            r = r * self
        return r


def lift(x):
    return x if isinstance(x, Poly) else Poly({0: x} if x else {})


def var(n):
    return Poly({1 << SLOT[n]: 1})


ONE = Poly({0: 1})
NIL = Poly({})
V = {n: var(n) for n in NAMES}


def exponent(m, n):
    return (m >> SLOT[n]) & 31


def degree(p, names):
    return max(sum(exponent(m, n) for n in names) for m in p.d)


def low_degree(p, names):
    need(bool(p), "the zero polynomial has no lowest order")
    return min(sum(exponent(m, n) for n in names) for m in p.d)


def used(p, names):
    acc = 0
    for m in p.d:
        acc |= m
    return [n for n in names if exponent(acc, n)]


def evaluate(p, val):
    tot = 0
    for m, c in p.d.items():
        for n, x in val.items():
            e = exponent(m, n)
            if e:
                c = c * x ** e
        tot += c
    return tot


def partial(p, n):
    s = SLOT[n]
    out = {}
    for m, c in p.d.items():
        e = (m >> s) & 31
        if e:
            out[m - (1 << s)] = c * e
    return Poly(out)


def norm_poly(x):
    """<x,x> of a 27-vector of polynomials, accumulated in place."""
    d = defaultdict(int)
    for i, p in enumerate(x):
        w = 1 if i < 3 else 2
        it = list(p.d.items())
        while it:
            m, c = it.pop()
            d[m + m] += w * c * c
            f = 2 * w * c
            for n, e in it:
                d[m + n] += f * e
    return Poly({m: c for m, c in d.items() if c})


# ---------------------------------------------------------------- Q(sqrt2, sqrt3)
class Surd:
    """a + b sqrt2 + c sqrt3 + d sqrt6 with rational coefficients."""
    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.v = (a, b, c, d)

    @staticmethod
    def of(x):
        return x if isinstance(x, Surd) else Surd(x)

    def __bool__(self):
        return any(self.v)

    def __eq__(self, o):
        return self.v == Surd.of(o).v

    __hash__ = None

    def __add__(self, o):
        return Surd(*[p + q for p, q in zip(self.v, Surd.of(o).v)])

    __radd__ = __add__

    def __neg__(self):
        return Surd(*[-p for p in self.v])

    def __sub__(self, o):
        return self + (-Surd.of(o))

    def __rsub__(self, o):
        return Surd.of(o) - self

    def __mul__(self, o):
        a, b, c, d = self.v
        e, f, g, h = Surd.of(o).v
        return Surd(a * e + 2 * b * f + 3 * c * g + 6 * d * h, a * f + b * e + 3 * (c * h + d * g),
                    a * g + c * e + 2 * (b * h + d * f), a * h + d * e + b * g + c * f)

    __rmul__ = __mul__


R3INV = Surd(0, 0, Fr(1, 3))        # 1/sqrt3
R6INV = Surd(0, 0, 0, Fr(1, 6))     # 1/sqrt6

# ---------------------------------------------------------------- main evaluator
# O = C + C^3 with (a,z)(b,w) = (ab - z.conj(w), a w + conj(b) z + conj(z x w)),
# C = R + R e1 and z = (t2 + i t3, t4 + i t5, t6 - i t7).


def to_c(x):
    return (x[0], x[1]), [(x[2], x[3]), (x[4], x[5]), (x[6], -x[7])]


def from_c(a, z):
    return [a[0], a[1], z[0][0], z[0][1], z[1][0], z[1][1], z[2][0], -z[2][1]]


def cadd(p, q):
    return (p[0] + q[0], p[1] + q[1])


def csub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def cmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def conj(p):
    return (p[0], -p[1])


def cross(z, w):
    return [csub(cmul(z[(i + 1) % 3], w[(i + 2) % 3]), cmul(z[(i + 2) % 3], w[(i + 1) % 3])) for i in range(3)]


def omul_complex(x, y):
    (a, z), (b, w) = to_c(x), to_c(y)
    h = (0, 0)
    for p, q in zip(z, w):
        h = cadd(h, cmul(p, conj(q)))
    k = cross(z, w)
    return from_c(csub(cmul(a, b), h), [cadd(cadd(cmul(a, w[i]), cmul(conj(b), z[i])), conj(k[i])) for i in range(3)])


def unit(i, n=8):
    return [1 if j == i else 0 for j in range(n)]


def _table():
    tab = []
    for i in range(8):
        row = []
        for j in range(8):
            p = omul_complex(unit(i), unit(j))
            k = next(a for a in range(8) if p[a])
            row.append((p[k], k))
        tab.append(row)
    return tab


TABLE = _table()


def omul(x, y):
    z = [0] * 8
    for i in range(8):
        a = x[i]
        if a:
            row = TABLE[i]
            for j in range(8):
                b = y[j]
                if b:
                    s, k = row[j]
                    z[k] = z[k] + a * b if s > 0 else z[k] - a * b
    return z


def ocon(x):
    return [x[0]] + [-a for a in x[1:]]


def add(*xs):
    out = list(xs[0])
    for x in xs[1:]:
        out = [a + b for a, b in zip(out, x)]
    return out


def sub(x, y):
    return [a - b for a, b in zip(x, y)]


def scal(c, x):
    return [a * c for a in x]


def slots(x):
    return [x[3:11], x[11:19], x[19:27]]


def P(X, Y):
    """2 X o Y on 27-vectors (d1,d2,d3 | X23 | X31 | X12)."""
    a, b = X[:3], Y[:3]
    x, y = slots(X), slots(Y)
    dot = []
    for i in range(3):
        t = 0
        for p, q in zip(x[i], y[i]):
            if p and q:
                t = t + p * q
        dot.append(t)
    out = [(a[i] * b[i] + dot[(i + 1) % 3] + dot[(i + 2) % 3]) * 2 for i in range(3)]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        w = ocon(add(omul(x[j], y[k]), omul(y[j], x[k])))
        sa, sb = a[j] + a[k], b[j] + b[k]
        out += [sa * q + sb * p + r for p, q, r in zip(x[i], y[i], w)]
    return out


def ip(X, Y):
    t = 0
    for i in range(27):
        if X[i] and Y[i]:
            t = t + X[i] * Y[i] * (1 if i < 3 else 2)
    return t


def nsq(X):
    return ip(X, X)


def U4(x, y):
    return sub(scal(2, P(x, P(x, y))), P(P(x, x), y))


def T2(x, z, y):
    """2 U_{x,z} y."""
    return sub(add(P(x, P(z, y)), P(z, P(x, y))), P(P(x, z), y))


def H8_128(x, y, z):
    w, m = U4(x, U4(y, z)), P(x, y)
    trip = sub(add(P(P(w, z), m), P(P(m, z), w)), P(P(w, m), z))
    return sub(scal(2, trip), U4(x, U4(y, U4(z, m))))


def G8_128(a, b, c):
    return sub(H8_128(a, b, c), H8_128(b, a, c))


def Q8_128(a, b, c):
    w = U4(c, P(a, b))
    return ip(c, sub(U4(b, U4(a, w)), U4(a, U4(b, w))))


def H9_128(x, y, z):
    return sub(scal(2, P(U4(x, z), T2(y, x, U4(z, P(y, y))))), U4(x, U4(z, T2(x, y, U4(y, z)))))


def G9_128(a, b, c):
    return sub(H9_128(a, b, c), H9_128(b, a, c))


def assoc4(a, b, c):
    """4((a o b) o c - a o (b o c))."""
    return sub(P(P(a, b), c), P(a, P(b, c)))


def comm4(a, c, x):
    """4 [L_a, L_c] x."""
    return sub(P(a, P(c, x)), P(c, P(a, x)))


def el(d, x1=0, x2=0, x3=0):
    out = list(d)
    for x in (x1, x2, x3):
        x = x if isinstance(x, dict) else {0: x}
        out += [x.get(i, 0) for i in range(8)]
    return out


def dg(*c):
    return el(c)


ID = dg(1, 1, 1)
BASIS = [unit(i, 27) for i in range(27)]
CAN_A, CAN_C = el((0, 0, 0), 1, 1, {1: 1}), dg(1, 0, -1)
CTRL1 = el((0, 0, 0), {2: 1}, {4: 1}, {7: 1})
CTRL2 = el((0, 0, 0), {0: 1, 2: 1}, {0: 1, 4: 1}, {0: 1, 6: 1})


def rnd(seed, lo=-3, hi=3):
    r = random.Random(seed)
    return lambda: [r.randint(lo, hi) for _ in range(27)]


def traceless(X):
    """3 times the traceless part."""
    t = X[0] + X[1] + X[2]
    return [3 * X[i] - t for i in range(3)] + [3 * a for a in X[3:]]


# ---------------------------------------------------------------- independent oracle
FANO = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7), (1, 7, 6), (2, 5, 7), (3, 6, 5)]


def fano_unit(i, j):
    if i == 0 or j == 0:
        return 1, i + j
    if i == j:
        return -1, 0
    for line in FANO:
        if i in line and j in line:
            k = next(a for a in line if a not in (i, j))
            return (1 if (line.index(j) - line.index(i)) % 3 == 1 else -1), k
    raise Bad("the Fano table is incomplete")


class Oracle:
    """Honest 3x3 octonion matrices with X o Y = (XY + YX)/2; shares no algebra with P, U4, ..."""

    def __init__(self):
        self.tab = {(i, j): fano_unit(i, j) for i in range(8) for j in range(8)}

    def mul(self, x, y):
        z = {}
        for i, a in x.items():
            for j, b in y.items():
                s, k = self.tab[i, j]
                z[k] = z.get(k, 0) + s * (a * b)
        return {k: c for k, c in z.items() if c}

    @staticmethod
    def plus(x, y, c=1):
        z = dict(x)
        for k, b in y.items():
            z[k] = z.get(k, 0) + c * b
        return {k: a for k, a in z.items() if a}

    def mat(self, X):
        x = [{k: a for k, a in enumerate(s) if a} for s in slots(X)]
        bar = [{k: (a if k == 0 else -a) for k, a in s.items()} for s in x]
        d = [{0: a} if a else {} for a in X[:3]]
        return [[d[0], x[2], bar[1]], [bar[2], d[1], x[0]], [x[1], bar[0], d[2]]]

    def vec(self, M):
        out = [M[i][i].get(0, 0) for i in range(3)]
        for i, j in ((1, 2), (2, 0), (0, 1)):
            out += [M[i][j].get(k, 0) for k in range(8)]
        return out

    def lin(self, X, Y, c=1):
        return [[self.plus(X[i][j], Y[i][j], c) for j in range(3)] for i in range(3)]

    def times(self, c, X):
        return [[{k: c * a for k, a in e.items()} for e in row] for row in X]

    def mm(self, X, Y):
        out = [[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    out[i][j] = self.plus(out[i][j], self.mul(X[i][k], Y[k][j]))
        return out

    def jor(self, X, Y):
        return self.times(Fr(1, 2), self.lin(self.mm(X, Y), self.mm(Y, X)))

    def tr(self, X, Y):
        M = self.jor(X, Y)
        return M[0][0].get(0, 0) + M[1][1].get(0, 0) + M[2][2].get(0, 0)

    def u(self, X, Y):
        return self.lin(self.times(2, self.jor(X, self.jor(X, Y))), self.jor(self.jor(X, X), Y), -1)

    def trip(self, X, Y, Z):
        a = self.lin(self.jor(self.jor(X, Y), Z), self.jor(self.jor(Z, Y), X))
        return self.times(2, self.lin(a, self.jor(self.jor(X, Z), Y), -1))

    def h8(self, X, Y, Z):
        m = self.jor(X, Y)
        return self.lin(self.trip(self.u(X, self.u(Y, Z)), Z, m), self.u(X, self.u(Y, self.u(Z, m))), -1)

    def g8(self, A, B, C):
        return self.lin(self.h8(A, B, C), self.h8(B, A, C), -1)

    def q8(self, A, B, C):
        w = self.u(C, self.jor(A, B))
        return self.tr(C, self.lin(self.u(B, self.u(A, w)), self.u(A, self.u(B, w)), -1))

    def upol(self, X, Z, Y):
        s = self.lin(X, Z)
        return self.lin(self.lin(self.u(s, Y), self.u(X, Y), -1), self.u(Z, Y), -1)

    def h9(self, X, Y, Z):
        a = self.times(2, self.jor(self.u(X, Z), self.upol(Y, X, self.u(Z, self.jor(Y, Y)))))
        return self.lin(a, self.u(X, self.u(Z, self.upol(X, Y, self.u(Y, Z)))), -1)

    def g9(self, A, B, C):
        return self.lin(self.h9(A, B, C), self.h9(B, A, C), -1)

    def assoc(self, A, B, C):
        return self.lin(self.jor(self.jor(A, B), C), self.jor(A, self.jor(B, C)), -1)


@check("O", "guards_reject_false_conditions_and_wrong_counts", 2)
def _():
    hits = 0
    for guard, args in ((need, (False,)), (settle, (1, 2))):
        try:
            guard(*args)
        except Bad:
            hits += 1
    if hits != 2:  # raised directly: the guards themselves are under test
        raise Bad("a guard accepts a false condition")
    return hits


@check("O", "octonion_tables_agree_and_compose", 65)
def _():
    n = 0
    for i in range(8):
        for j in range(8):
            need(fano_unit(i, j) == TABLE[i][j], f"e{i}e{j}")
            n += 1
    x, y = [V[f"x{i}"] for i in range(8)], [V[f"y{i}"] for i in range(8)]
    sq = lambda z: sum((a * a for a in z), NIL)
    need(sq(omul(x, y)) == sq(x) * sq(y), "|xy| = |x||y|")
    return n + 1


@check("O", "jordan_product_equals_matrix_oracle", 378)
def _():
    o, n = Oracle(), 0
    M = [o.mat(b) for b in BASIS]
    for i in range(27):
        for j in range(i, 27):
            need(scal(2, o.vec(o.jor(M[i], M[j]))) == P(BASIS[i], BASIS[j]))
            need(o.tr(M[i], M[j]) == ip(BASIS[i], BASIS[j]))
            n += 1
    return n


@check("O", "identities_equal_oracle_on_dense_triples", 8)
def _():
    o, r, n = Oracle(), rnd(11, -2, 2), 0
    for _k in range(2):
        A, B, C = r(), r(), r()
        a, b, c = o.mat(A), o.mat(B), o.mat(C)
        need(scal(128, o.vec(o.g8(a, b, c))) == G8_128(A, B, C), "G8")
        need(scal(128, o.vec(o.g9(a, b, c))) == G9_128(A, B, C), "G9")
        need(128 * o.q8(a, b, c) == Q8_128(A, B, C), "Q8")
        need(scal(4, o.vec(o.assoc(a, b, c))) == assoc4(A, B, C), "associator")
        n += 4
    return n


@check("O", "polynomial_powers_equal_binomial_expansions", 13)
def _():
    x, y = V["s"], V["t"]
    for n in range(13):
        want = Poly({(i << SLOT["s"]) + ((n - i) << SLOT["t"]): comb(n, i) for i in range(n + 1)})
        need((x + y) ** n == want, f"power {n}")
    return 13


@check("O", "polarised_U_and_three_forms_of_Q8", 6)
def _():
    r, n = rnd(12), 0
    for _k in range(2):
        A, B, C = r(), r(), r()
        need(sub(sub(U4(add(A, B), C), U4(A, C)), U4(B, C)) == scal(2, T2(A, B, C)), "U_{X,Y} = U_{X+Y} - U_X - U_Y")
        q = Q8_128(A, B, C)
        need(ip(sub(U4(A, U4(B, C)), U4(B, U4(A, C))), U4(C, P(A, B))) == q, "<[U_A,U_B]C, U_C(A o B)>")
        need(ip(G8_128(A, B, C), C) == 3 * q != 0, "one third of <G8,C>")
        n += 3
    return n


@check("O", "worker_count_parser", 10)
def _():
    n = 0
    for text in ("\u00b2", "\u0663", "0", "-1", "", "x", "1.5", "9" * 5000):
        try:
            got = positive(text)
        except ValueError:
            got = "ValueError"
        need(got is None, f"accepted or raised for {text[:8]!a}")
        n += 1
    need(positive("1") == 1 and positive("12") == 12, "valid counts")
    return n + 2


def control(B, sa, sb, q, n2):
    o = Oracle()
    a, b, c = o.mat(scal(sa, CAN_A)), o.mat(scal(sb, B)), o.mat(CAN_C)
    g = o.g8(a, b, c)
    need(o.q8(a, b, c) == q, "Q8")
    need(o.tr(g, g) == n2, "norm of G8")
    need(o.tr(g, c) == 3 * q, "<G8,C> = 3 Q8")
    return 3


@check("N", "control_1_unnormalised_Q_-4_norm_72", 3)
def _():
    return control(CTRL1, 1, 1, -4, 72)


@check("N", "control_1_normalised_Q_-4/27_norm_8/81", 3)
def _():
    return control(CTRL1, R3INV, R3INV, Fr(-4, 27), Fr(8, 81))


@check("N", "control_2_unnormalised_Q_0_norm_40", 3)
def _():
    return control(CTRL2, 1, 1, 0, 40)


@check("N", "control_2_normalised_Q_0_norm_5/729", 3)
def _():
    return control(CTRL2, R3INV, R6INV, 0, Fr(5, 729))


# ---------------------------------------------------------------- free associative words
class Word:
    def __init__(self, d):
        self.d = {k: c for k, c in d.items() if c}

    def __add__(self, o):
        d = dict(self.d)
        for k, c in o.d.items():
            d[k] = d.get(k, 0) + c
        return Word(d)

    def __mul__(self, o):
        d = {}
        for a, p in self.d.items():
            for b, q in o.d.items():
                d[a + b] = d.get(a + b, 0) + p * q
        return Word(d)

    def scale(self, c):
        return Word({k: c * a for k, a in self.d.items()})


@check("N", "free_ring_normalisation_and_vanishing", 4)
def _():
    x, y, z = Word({"x": 1}), Word({"y": 1}), Word({"z": 1})
    jor = lambda a, b: (a * b + b * a).scale(Fr(1, 2))
    uu = lambda a, b: a * b * a
    trip = lambda a, b, c: a * b * c + c * b * a
    up = lambda a, c, b: a * b * c + c * b * a

    def h8(a, b, c):
        return trip(uu(a, uu(b, c)), c, jor(a, b)) + uu(a, uu(b, uu(c, jor(a, b)))).scale(-1)

    def h9(a, b, c):
        return jor(uu(a, c), up(b, a, uu(c, b * b))).scale(2) + uu(a, uu(c, up(a, b, uu(b, c)))).scale(-1)

    need(h8(x, y, z).d == {"xyzyxzxy": Fr(1, 2), "yxzxyzyx": Fr(1, 2)}, "H8")
    need(h9(x, y, z).d == {"xzxxzyyzy": 1, "yzyyzxxzx": 1}, "H9")
    need(not (h8(x, y, z) + h8(y, x, z).scale(-1)).d, "G8 = 0 on special algebras")
    need(not (h9(x, y, z) + h9(y, x, z).scale(-1)).d, "G9 = 0 on special algebras")
    return 4


# ---------------------------------------------------------------- the slice
def octo(**k):
    return {int(a[1:]): b for a, b in k.items()}


SC = el((V["c1"], V["c2"], V["c3"]))
SA = el((V["d1"], V["d2"], V["d3"]), V["s"], V["t"], {0: V["u"], 1: V["v"]})
SB = el((V["b1"], V["b2"], V["b3"]),
        *[{0: V[f"w{i}x"], 1: V[f"w{i}y"], **{int(k): V[f"z{i}{k}"] for k in "234567"}} for i in "123"])
# lower triangular M_B with real p, r: a section of the SU(3)-action
SBT = el((V["b1"], V["b2"], V["b3"]), {0: V["w1x"], 1: V["w1y"], 2: V["p"]},
         {0: V["w2x"], 1: V["w2y"], 2: V["qx"], 3: V["qy"], 4: V["r"]},
         {0: V["w3x"], 1: V["w3y"], 2: V["xx"], 3: V["xy"], 4: V["yx"], 5: V["yy"], 6: V["mx"], 7: -V["my"]})
DELTA = (V["c1"] - V["c2"]) * (V["c1"] - V["c3"]) * (V["c2"] - V["c3"])
STV = V["s"] * V["t"] * V["v"]


def rows(B):
    return [to_c(s)[1] for s in slots(B)]


def cdet(M):
    k = cross(M[1], M[2])
    t = (0, 0)
    for i in range(3):
        t = cadd(t, cmul(M[0][i], k[i]))
    return t


def gram(M):
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            t = (0, 0)
            for a, b in zip(M[i], M[j]):
                t = cadd(t, cmul(a, conj(b)))
            row.append(t)
        out.append(row)
    return out


def sq(z):
    return z[0] * z[0] + z[1] * z[1]


def e2_gram(G):
    t = 0
    for i, j in ((0, 1), (0, 2), (1, 2)):
        t = t + G[i][i][0] * G[j][j][0] - sq(G[i][j])
    return t


def invariants(B):
    M = rows(B)
    G, d = gram(M), cdet(M)
    val = dict(g11=G[0][0][0], g22=G[1][1][0], g33=G[2][2][0], g21r=G[1][0][0], g21i=G[1][0][1],
               g31r=G[2][0][0], g31i=G[2][0][1], g32r=G[2][1][0], g32i=G[2][1][1], dr=d[0], di=d[1])
    for i, s in enumerate(slots(B)):
        val[f"b{i + 1}"], val[f"w{i + 1}x"], val[f"w{i + 1}y"] = B[i], s[0], s[1]
    return val


def slice_values(c, d, s, t, u, v):
    return dict(c1=c[0], c2=c[1], c3=c[2], d1=d[0], d2=d[1], d3=d[2], s=s, t=t, u=u, v=v)


TRI_OF_INV = {k: x for k, x in invariants(SBT).items() if k in INV}


@cached
def inv_product(ex):
    if not any(ex):
        return ONE
    k = next(i for i, e in enumerate(ex) if e)
    return inv_product(ex[:k] + (ex[k] - 1,) + ex[k + 1:]) * TRI_OF_INV[INV[k]]


def to_gram(f):
    """Rewrite an SU(3)-invariant polynomial, given on the triangular section, in the Gram entries
    and det M_B, by eliminating leading monomials (mx > my > yy > yx > r > ... > p)."""
    lo = SLOT[TRI[0]]
    mask, below = (1 << (WIDTH * len(TRI))) - 1, (1 << lo) - 1
    grp = {}
    for m, c in f.d.items():
        grp.setdefault((m >> lo) & mask, {})[m & below] = c
    out, last = {}, mask + 1
    while grp:
        top = max(grp)
        need(top < last, "the leading monomial must decrease")
        last = top
        co = dict(grp[top])
        p, qx, qy, xx, xy, r, yx, yy, my, mx = [(top >> (WIDTH * i)) & 31 for i in range(10)]
        dr = mx % 2
        r2, p2 = r - my - dr - yx - yy, p - my - dr - qx - qy - xx - xy
        need(r2 >= 0 and p2 >= 0 and r2 % 2 == 0 and p2 % 2 == 0, "the polynomial is not SU(3)-invariant")
        ex = (p2 // 2, r2 // 2, mx // 2, qx, qy, xx, xy, yx, yy, dr, my)
        for m, c in inv_product(ex).d.items():
            h = grp.setdefault(m >> lo, {})
            for a, b in co.items():
                w = h.get(a, 0) - c * b
                if w:
                    h[a] = w
                else:
                    h.pop(a, None)
            if not h:
                del grp[m >> lo]
        sh = sum(e << SLOT[n] for e, n in zip(ex, INV))
        for a, b in co.items():
            out[a + sh] = b
    return Poly(out)


# ---------------------------------------------------------------- group F: the reduction
@check("F", "slot_twist_preserves_the_triple_form", 512)
def _():
    u = [V[f"q{i}"] for i in range(8)]
    ub, n4, n = ocon(u), sum((a * a for a in u), NIL) ** 2, 0
    left = [omul(u, unit(i)) for i in range(8)]
    mid = [omul(unit(i), u) for i in range(8)]
    two = [omul(omul(ub, unit(i)), ub) for i in range(8)]
    for i in range(8):
        for j in range(8):
            lm, st = omul(left[i], mid[j]), omul(unit(i), unit(j))
            for k in range(8):
                got = sum((a * b * (1 if e == 0 else -1) for e, (a, b) in enumerate(zip(lm, two[k]))), NIL)
                want = omul(st, unit(k))[0]
                need(got == n4 * want, f"{i}{j}{k}")
                n += 1
    return n


def automorphism(f):
    im = [f(b) for b in BASIS]

    def lin(x):
        out = [0] * 27
        for a, b in zip(x, im):
            if a:
                out = add(out, scal(a, b))
        return out
    n = 0
    for i in range(27):
        for j in range(i, 27):
            need(P(im[i], im[j]) == lin(P(BASIS[i], BASIS[j])), f"product of {i},{j}")
            n += 1
    return n


@check("F", "real_rotation_is_an_automorphism", 378)
def _():
    c, s = Fr(3, 5), Fr(4, 5)

    def rot(X):  # X -> R X R^T for the rotation R in the (1,2)-plane
        x1, x2, x3 = slots(X)
        d1, d2 = X[0], X[1]
        y1 = add(scal(c, x1), scal(s, ocon(x2)))
        y2 = add(scal(c, x2), scal(-s, ocon(x1)))
        y3 = add(scal(c * c, x3), scal(-s * s, ocon(x3)))
        y3[0] = y3[0] + c * s * (d1 - d2)
        mix = 2 * c * s * x3[0]
        return [c * c * d1 + s * s * d2 - mix, s * s * d1 + c * c * d2 + mix, X[2]] + y1 + y2 + y3

    return automorphism(rot)


SU3 = [[(Fr(3, 5), 0), (Fr(4, 5), 0), (0, 0)], [(0, Fr(-4, 5)), (0, Fr(3, 5)), (0, 0)], [(0, 0), (0, 0), (0, -1)]]


def act(B, W):
    out = list(B[:3])
    for s in slots(B):
        a, z = to_c(s)
        w = []
        for j in range(3):
            t = (0, 0)
            for i in range(3):
                t = cadd(t, cmul(z[i], W[i][j]))
            w.append(t)
        out += from_c(a, w)
    return out


@check("F", "SU3_acts_by_automorphisms_fixing_H3(C)", 380)
def _():
    need(cdet(SU3) == (1, 0), "determinant")
    need(gram(SU3) == [[(1 if i == j else 0, 0) for j in range(3)] for i in range(3)], "unitary")
    return 2 + automorphism(lambda X: act(X, SU3))


def rank_mod(rows_, prime=(1 << 61) - 1):
    m = [[a % prime for a in r] for r in rows_]
    rk = 0
    for c in range(len(m[0])):
        k = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if k is None:
            continue
        m[rk], m[k] = m[k], m[rk]
        inv = pow(m[rk][c], -1, prime)
        piv = m[rk] = [a * inv % prime for a in m[rk]]
        for i in range(rk + 1, len(m)):
            f = m[i][c]
            if f:
                m[i] = [(a - f * b) % prime for a, b in zip(m[i], piv)]
        rk += 1
        if rk == len(m):
            break
    return rk


def rank_exact(rows_):
    """Rank over the rationals."""
    piv = {}
    for row in rows_:
        row = [Fr(a) for a in row]
        for c in range(len(row)):
            f = row[c]
            if f:
                if c not in piv:
                    piv[c] = [a * Fr(1, f) if a else a for a in row]
                    break
                row = [a - f * b if b else a for a, b in zip(row, piv[c])]
    return len(piv)


# 52 inner derivations 4[L_a, L_b]
PAIRS = ([(0, j) for j in range(11, 27)] + [(1, j) for j in range(3, 11)] + [(3, j) for j in range(4, 11)]
         + [(i, j) for i in range(4, 11) for j in range(i + 1, 11)])


def orbit_dim(*X):
    return rank_exact([[a for x in X for a in comm4(BASIS[i], BASIS[j], x)] for i, j in PAIRS])


def stab(*X):
    return 52 - orbit_dim(*X)


@check("F", "52_derivations_span_f4", 2)
def _():
    need(len(PAIRS) == 52)
    need(orbit_dim(*BASIS) == 52)
    return 2


GEN_B = rnd(5)()
GENERIC_B = {52: 28, 36: 14, 28: 8, 21: 3, 14: 0, 8: 0}  # Stab(C,A) -> Stab(C,A,generic B)
SIMPLE_ROWS = {  # C with distinct eigenvalues: slots of A
    "three slots, not real": (8, [(1, 2, {0: 1, 1: 1}), (2, 1, {1: 3})]),
    "three slots, real": (14, [(1, 2, 1), (2, 1, 2)]),
    "exactly two slots": (14, [(1, 2, 0), (0, 1, {0: 1, 1: 2}), (1, 0, 2)]),
    "exactly one slot": (21, [(1, 0, 0), (0, 1, 0), (0, 0, {0: 1, 1: 1})]),
    "no slot": (28, [(0, 0, 0)]),
}
DOUBLE_ROWS = {  # C = diag(2,2,-1): V = ((d1-d2)/2, a3), S = (a1,a2); entries (d,s,t,u,v)
    "V=0 S=0": (36, [((1, 1, 7), 0, 0, 0, 0)]),
    "V=0 S!=0": (21, [((1, 1, 7), 1, 0, 0, 0), ((1, 1, 7), 2, 1, 0, 0)]),
    "V!=0 S=0": (28, [((1, 4, 7), 0, 0, 0, 0), ((1, 1, 7), 0, 0, 1, 1), ((1, 4, 7), 0, 0, 2, 0)]),
    "aligned": (21, [((1, 4, 7), 2, 1, 2, 0), ((1, 4, 7), 1, 0, 0, 0), ((1, 1, 7), 1, 1, 3, 0), ((1, 4, 7), 0, 1, 0, 0)]),
    "not aligned": (14, [((1, 4, 7), 2, 1, 3, 0), ((1, 4, 7), 2, 1, 2, 1), ((1, 4, 7), 1, 1, 0, 0),
                         ((1, 4, 7), 0, 1, 2, 0), ((1, 1, 7), 1, 1, 3, 1)]),
}
SCALAR_ROWS = {  # C = I: spectrum of A
    "simple": (28, [dg(1, 2, 5)]),
    "double": (36, [dg(1, 1, 5), el((1, 4, 9), 6, 3, 2)]),  # the second is v v^T with v = (1,2,3)
    "scalar": (52, [ID]),
}


def alignment(d, s, t, u, v):
    """Zero iff S has a vanishing component in one of the two half-spin spaces of V (for V != 0)."""
    x, y = s * t * (d[0] - d[1]) - u * (t * t - s * s), s * s + t * t
    return v * v * y * y + x * x


def double_row(d, s, t, u, v):
    vec, spin = d[0] != d[1] or u != 0 or v != 0, s != 0 or t != 0
    if not vec or not spin:
        return ("V!=0" if vec else "V=0") + (" S!=0" if spin else " S=0")
    return "not aligned" if alignment(d, s, t, u, v) else "aligned"


@check("F", "stabilisers_C_alone_and_C_simple", 47)
def _():
    n = 0
    for C, d in ((dg(1, 0, -1), 28), (dg(1, 1, -2), 36), (ID, 52)):
        need(stab(C) == d, "C")
        n += 1
    for name, (e, slots_) in SIMPLE_ROWS.items():
        for s in slots_:
            for d in ((1, 2, 5), (1, 1, 1)):  # the diagonal of A does not matter
                need(stab(CAN_C, el(d, *s)) == e, name)
                need(stab(CAN_C, el(d, *s), GEN_B) == GENERIC_B[e], name + " with generic B")
                n += 2
    return n


@check("F", "stabilisers_C_double_every_row", 45)
def _():
    n, C = 0, dg(2, 2, -1)
    for name, (e, pts) in DOUBLE_ROWS.items():
        for d, s, t, u, v in pts:
            A = el(d, s, t, {0: u, 1: v})
            need([k for k in DOUBLE_ROWS if k == double_row(d, s, t, u, v)] == [name], "exactly one row")
            need(stab(C, A) == e, name)
            need(stab(C, A, GEN_B) == GENERIC_B[e], name + " with generic B")
            n += 3
    return n


@check("F", "alignment_witnesses_21_3_and_14_0", 4)
def _():
    C, n = dg(2, 2, -1), 0
    for a3, want in ((2, (21, 3)), (3, (14, 0))):
        A = el((1, 4, 7), 2, 1, a3)
        need((stab(C, A), stab(C, A, GEN_B)) == want, f"a3 = {a3}")
        n += 1
    # rotate the double eigenspace: R = [[1,2],[-2,1]]/sqrt5 turns [[1,2],[2,4]] into diag(5,0) and (1,2) into (sqrt5,0)
    R, M, c = [[1, 2], [-2, 1]], [[1, 2], [2, 4]], [1, 2]
    RM = [[sum(R[i][k] * M[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    need([[sum(RM[i][k] * R[j][k] for k in range(2)) for j in range(2)] for i in range(2)] == [[25, 0], [0, 0]], "block")
    need([sum(R[i][k] * c[k] for k in range(2)) for i in range(2)] == [5, 0], "one slot remains")
    return n + 2


@check("F", "alignment_criterion_identity_and_sweep", 41)
def _():
    d1, d2, s, t, u, v = [V[k] for k in ("d1", "d2", "s", "t", "u", "v")]
    # 4 |V|^2 |S|^4 - (2 <S,V.S>)^2 = 4 kappa, and V.(V.S) = |V|^2 S for S = (conj a2, a1)
    size, spin = (d1 - d2) ** 2 + (u * u + v * v) * 4, s * s + t * t
    inner = (d1 - d2) * (t * t - s * s) + s * t * u * 4
    need(size * spin ** 2 - inner ** 2 == alignment((d1, d2), s, t, u, v) * 4, "kappa")
    r, n, C, seen = random.Random(81), 1, dg(2, 2, -1), set()
    for _k in range(40):
        p = ((r.randint(0, 3), r.randint(0, 3), 7), r.randint(0, 2), r.randint(0, 2), r.randint(-2, 2), r.choice((0, 0, 1)))
        row = double_row(*p)
        need(stab(C, el(p[0], p[1], p[2], {0: p[3], 1: p[4]})) == DOUBLE_ROWS[row][0], f"{p} {row}")
        seen.add(row)
        n += 1
    need({"aligned", "not aligned", "V!=0 S=0"} <= seen, "the sweep meets the generic rows")
    return n


@check("F", "stabilisers_C_scalar_by_spectrum_of_A", 8)
def _():
    n = 0
    for name, (e, As) in SCALAR_ROWS.items():
        for A in As:
            need(stab(ID, A) == e, name)
            need(stab(ID, A, GEN_B) == GENERIC_B[e], name + " with generic B")
            n += 2
    return n


RANKS = [((), (), ()), ((2,), (2,), (2, 3)), ((2,), (4,), (2, 5)), ((2,), (4,), (6,))]


@check("F", "rank_strata_of_M_B_stabilisers_8_3_0_0", 8)
def _():
    n = 0
    A = el((1, 2, 5), 1, 2, {0: 1, 1: 1})
    for k, (r, want) in enumerate(zip(RANKS, (8, 3, 0, 0))):
        B = el((1, 1, 2), *[{i: j + 1 for i in row} for j, row in enumerate(r)])
        need(stab(dg(1, 0, -1), A, B) == want, f"rank {k}")
        G = gram(rows(B))
        need((cdet(rows(B)) != (0, 0)) == (k == 3) and (e2_gram(G) != 0) == (k >= 2), "rank")
        n += 2
    return n


@check("F", "gram_syzygy_and_e2_as_cofactor_norm", 2)
def _():
    M = rows(SB)
    G, d = gram(M), cdet(M)
    need(sq(d) == cdet(G)[0] and not cdet(G)[1], "|det M|^2 = det G")
    cof = sum((sq(z) for i in range(3) for z in cross(M[(i + 1) % 3], M[(i + 2) % 3])), NIL)
    need(cof == e2_gram(G), "sum of squared 2x2 minors = e2(G)")
    return 2


@check("F", "both_signs_of_Re_det_on_an_open_set", 5)
def _():
    B = el((0, 0, 0), {2: 2}, {2: 1, 4: 1}, {3: 1, 4: 1, 6: 1, 7: 2})
    w = invariants(B)
    phase = cmul((-w["dr"], w["di"]), (w["dr"], -w["di"]))  # -conj(delta)/delta, times |delta|^2
    q = Fr(1, sq((w["dr"], w["di"])))
    z = {k: cmul((x[0] * q, x[1] * q), phase) for k, x in enumerate(r[2] for r in rows(B))}
    B2 = []
    for k, s in enumerate(slots(B)):
        a, c = to_c(s)
        B2 += from_c(a, [c[0], c[1], z[k]])
    w2 = invariants([0, 0, 0] + B2)
    need(w["dr"] != 0 and w2["dr"] == -w["dr"] and w2["di"] == w["di"], "Re det changes sign")
    need(all(w[k] == w2[k] for k in INV[:9]), "the Gram matrix does not change")
    # G and Im det have independent differentials there, so they fill an open set of dimension 10
    f = invariants(SB)
    at = {f"z{i}{k}": slots(B)[int(i) - 1][int(k)] for i in "123" for k in "234567"}
    jac = [[evaluate(partial(f[g], x), at) for x in FULL] for g in INV[:9] + ["di"]]
    need(rank_exact(jac) == 10, "open image")
    need(evaluate(f["dr"], at) == w["dr"], "same point")
    # the tangent iM leaves G fixed and moves delta by 3i delta, so the last row must be d(Im det), not d(Re det)
    turn = [a for r in rows(B) for a in from_c((0, 0), [cmul((0, 1), z_) for z_ in r])[2:]]
    need([sum(a * b for a, b in zip(row, turn)) for row in jac] == [0] * 9 + [3 * w["dr"]], "derivative along iM")
    return 5


@check("F", "slice_is_transverse_54=44+10", 2)
def _():
    A, C = el((1, 2, 5), 1, 2, {0: 1, 1: 1}), dg(1, 0, -1)
    orb = [comm4(BASIS[i], BASIS[j], C) + comm4(BASIS[i], BASIS[j], A) for i, j in PAIRS]
    zero = [0] * 27
    sl = [BASIS[i] + zero for i in range(3)] + [zero + BASIS[i] for i in (0, 1, 2, 3, 11, 19, 20)]
    need(rank_mod(orb) == 44)
    need(rank_mod(orb + sl) == 54)
    return 2


# ---------------------------------------------------------------- group G: the vector G8
@check("P", "Q8_slice_factorisation", 1)
def _():
    need(Q8_128(SA, SB, SC) == DELTA * STV * cdet(rows(SB))[1] * 256)
    return 1


COORD = (["b1", "b2", "b3"] + [n for i in "123" for n in [f"w{i}x", f"w{i}y"] + [f"z{i}{k}" for k in "234567"]])


@cached
def rolled_vector():
    return G8_128(SC, SA, SB)


@check("P", "G8_is_the_gradient_of_Q8_in_the_rolled_gauge", 27)
def _():
    q, g, n = Q8_128(SC, SA, SB), rolled_vector(), 0
    for i, name in enumerate(COORD):
        need(g[i] * (1 if i < 3 else 2) == partial(q, name), name)
        n += 1
    return n


@check("P", "vector_norm_product_formula", 1)
def _():
    want = DELTA ** 2 * STV ** 2 * e2_gram(gram(rows(SB))) * (2 * 128 * 128)
    need(norm_poly(rolled_vector()) == want)
    return 1


@check("G", "certificate_spectral_factor", 1)
def _():
    a, b = V["c1"], V["c3"]
    m = -a - b
    n = a * a + b * b + a * b  # half the squared norm of diag(a, m, b)
    d = (a - m) * (a - b) * (m - b)
    need(n ** 3 * 4 - d * d == (a * m * b) ** 2 * 27)
    return 1


@check("G", "certificate_three_slot_factor", 1)
def _():
    x, y, w = V["s"] ** 2, V["t"] ** 2, V["v"] ** 2
    e = x + y + w
    sos = (e * ((x - y) ** 2 + (y - w) ** 2 + (w - x) ** 2)
           + (x * (y - w) ** 2 + y * (w - x) ** 2 + w * (x - y) ** 2) * 6)
    need((e ** 3 - x * y * w * 27) * 2 == sos)
    return 1


@check("G", "certificate_gram_factor", 1)
def _():
    h = [V["g11"], V["g22"], V["g33"]]
    off = {(1, 0): (V["g21r"], V["g21i"]), (2, 0): (V["g31r"], V["g31i"]), (2, 1): (V["g32r"], V["g32i"])}
    e1 = h[0] + h[1] + h[2]
    e2 = sum((h[i] * h[j] - sq(z) for (i, j), z in off.items()), NIL)
    sos = sum(((h[i] - h[j]) ** 2 + sq(z) * 6 for (i, j), z in off.items()), NIL)
    need((e1 * e1 - e2 * 3) * 2 == sos)
    return 1


@check("G", "certificate_assembly_8/81", 1)
def _():
    a, b, c, d2, p, e = [V[k] for k in ("nA", "nB", "nC", "D2", "P", "E")]
    lhs = a ** 3 * b ** 3 * c ** 2 * 8 - d2 * p * e * 162
    rhs = ((a ** 3 * 4 - d2) * p * e * 162 + a ** 3 * (b ** 3 - p * 27) * e * 24
           + a ** 3 * b ** 3 * (c ** 2 - e * 3) * 8)
    need(lhs == rhs)
    return 1


@check("G", "scalar_bound_4/27_follows_from_vector_bound", 2)
def _():
    # |3 Q8| <= |G8| |C| with |C|^2 = 2
    need(Fr(8, 81) * 2 * Fr(1, 9) == Fr(4, 27) ** 2)
    need(9 * Fr(4, 27) ** 2 * 4 * Fr(1, 8) == Fr(8, 81), "gradient bound (3 M |C|^2)^2 = 36 M^2")
    return 2


PHASES = [(1, 0), (0, 1), (-1, 0), (0, -1), (Fr(3, 5), Fr(4, 5)), (Fr(-5, 13), Fr(12, 13)), (Fr(8, 17), Fr(-15, 17))]


def colour(phase):
    return el((0, 0, 0), {2: 1}, {4: 1}, {6: phase[0], 7: -phase[1]})


def tr3(X):
    return Fr(ip(P(X, X), X), 2)


@check("G", "equality_circle_of_orbits", 8)
def _():
    n, seen = 0, set()
    for f in PHASES:
        X = colour(f)
        g = G8_128(CAN_C, CAN_A, X)
        # norms 2, 6, 6: divide by 1, 3^3, 3^2
        need(Fr(nsq(g), 128 ** 2 * 27 * 9) == Fr(8, 81), "norm")
        need(Fr(Q8_128(CAN_C, CAN_A, X), 128) == 4 * f[1], "Q8 = 4 Im")
        need(nsq(X) == 6 and tr3(X) == -6 * f[0], "tr X^3 = -6 Re, so spin-1 only for Re = 0")
        seen.add((Fr(Q8_128(CAN_C, CAN_A, X), 128), tr3(X)))
        n += 1
    need(len(seen) == 7, "the seven sample orbits are distinct")
    return n + 1


@check("G", "colour_determinant_is_-2_Re_det_M", 1)
def _():
    X = el((0, 0, 0), *[{int(k): V[f"z{i}{k}"] for k in "234567"} for i in "123"])
    need(ip(P(X, X), X) == cdet(rows(X))[0] * (-12))  # 2 tr X^3 = 6 det X
    return 1


@check("G", "second_critical_value_2/27_is_a_saddle", 3)
def _():
    X = el((0, 0, 0), {2: 1}, {4: 1}, 0)  # rank two, norm^2 = 4
    need(Fr(nsq(G8_128(CAN_C, CAN_A, X)), 128 ** 2 * 27 * 4) == Fr(2, 27))
    e = V["tau"]
    h = (ONE - e)
    need(h * h + e * h * 4 == ONE + e * 2 - e * e * 3, "4 e2 along diag((1-e)/2,(1-e)/2,e)")
    # nonzero eigenvalues g of a critical Gram matrix are equal: e2/e1^2 is 0, 1/4, 1/3
    need([Fr(k * (k - 1), 2 * k * k) for k in (1, 2, 3)] == [0, Fr(1, 4), Fr(1, 3)])
    return 3


@check("G", "rank_two_bound_needs_the_norm_factor", 12)
def _():
    X = el((0, 0, 0), {2: 1}, {4: 1}, 0)
    raw = Fr(nsq(G8_128(CAN_C, CAN_A, X)), 128 ** 2)
    need(raw == 8 and raw > Fr(2, 27), "unscaled counterexample")
    half = lambda Y: Fr(nsq(traceless(Y)), 18)  # n_Y = |Y_0|^2 / 2
    bound = lambda a, b, c: Fr(2, 27) * half(a) ** 3 * half(b) ** 3 * half(c) ** 2
    need(raw == bound(CAN_C, CAN_A, X), "attained with the factor")
    a, b = V["nA"], V["nB"]
    need((a + b) ** 2 - a * b * 4 == (a - b) ** 2, "e2 <= e1^2/4 at rank two")
    r, n = random.Random(83), 3
    for _k in range(4):
        z = [[r.randint(-2, 2) for _ in range(4)] for _ in range(3)]  # the third colour is zero: rank <= 2
        B = el([r.randint(-2, 2) for _ in range(3)], *[{0: r.randint(-1, 1), 1: 1} | {i + 2: c for i, c in enumerate(w)} for w in z])
        A = el((0, 1, 3), 1, 2, {0: r.randint(-1, 1), 1: 1})
        need(e2_gram(gram(rows(B))) > 0 and cdet(rows(B)) == (0, 0), "rank two")
        need(0 < Fr(nsq(G8_128(CAN_C, A, B)), 128 ** 2) <= bound(CAN_C, A, B), "scaled bound")
        n += 1
    full = CTRL1
    for c, m, x in ((dg(1, 1, -2), CAN_A, full), (CAN_C, el((1, 2, 4), 1, 2, 3), full), (CAN_C, el((1, 2, 4), 0, 1, {1: 1}), full),
                    (CAN_C, CAN_A, el((1, 0, 2), {2: 1}, {2: 2}, {0: 1, 3: 1})), (CAN_C, CAN_A, el((1, 0, 2), 1, 2, {1: 1}))):
        need(not any(G8_128(c, m, x)), "the vector vanishes on the smaller strata")
        n += 1
    return n


def gram_dets(A, B, C):
    a, b, c = traceless(A), traceless(B), traceless(C)
    g = [[ip(x, y) for y in (a, b, c)] for x in (a, b, c)]
    d2 = g[0][0] * g[1][1] - g[0][1] ** 2
    d3 = (g[0][0] * (g[1][1] * g[2][2] - g[1][2] ** 2) - g[0][1] * (g[0][1] * g[2][2] - g[1][2] * g[0][2])
          + g[0][2] * (g[0][1] * g[1][2] - g[1][1] * g[0][2]))
    return Fr(d2, 9 ** 2), Fr(d3, 9 ** 3)


@check("G", "gram_determinant_bounds", 9)
def _():
    r, n = rnd(21), 0
    for _k in range(6):
        A, B, C = r(), r(), r()
        d2, d3 = gram_dets(A, B, C)
        need(0 < Fr(nsq(G8_128(A, B, C)), 128 ** 2) * 2592 <= d2 * d3 ** 2, "vector")
        need(Fr(Q8_128(A, B, C), 128) ** 2 * 23328 <= d3 ** 3, "scalar")
        n += 1
    A, B, C = CAN_A, CTRL1, CAN_C
    for a, b, c in ((A, B, C), (A, add(B, scal(2, A)), add(C, A, scal(3, B), ID)), (scal(2, A), B, scal(3, C))):
        d2, d3 = gram_dets(a, b, c)
        need(Fr(nsq(G8_128(a, b, c)), 128 ** 2) * 2592 == d2 * d3 ** 2, "sharp")
        need(Fr(Q8_128(a, b, c), 128) ** 2 * 23328 == d3 ** 3, "sharp")
        n += 1
    return n


@check("G", "G8_unchanged_by_allowed_shears_only", 8)
def _():
    r, n = rnd(22), 0
    for _k in range(2):
        A, B, C = r(), r(), r()
        g = G8_128(A, B, C)
        need(G8_128(add(A, scal(2, B), ID), B, C) == g, "A + 2B + I")
        need(G8_128(A, B, add(C, scal(3, A), scal(-2, B), ID)) == g, "C + 3A - 2B + I")
        need(G8_128(A, add(B, scal(3, A), ID), C) == g, "B + 3A + I")
        need(G8_128(A, add(B, C), C) != g, "B + C is not an allowed shear for the vector")
        n += 4
    return n


@check("G", "singular_gram_matrices", 4)
def _():
    r, n = rnd(23), 0
    A, B, C = r(), r(), r()
    for a, b, c in ((ID, B, C), (A, add(scal(2, A), ID), C), (A, B, add(A, scal(2, B), ID)), (A, B, scal(3, ID))):
        need(not any(G8_128(a, b, c)) and Q8_128(a, b, c) == 0, "both invariants vanish")
        need(gram_dets(a, b, c)[1] == 0, "the Gram determinant vanishes")
        n += 1
    return n


def frame_part(p, k):
    """Coefficient of c_k^2 (for the slot opposite to the pair {i,j})."""
    out = {}
    for m, c in p.d.items():
        if exponent(m, f"c{k + 1}") == 2:
            out[m - (2 << SLOT[f"c{k + 1}"])] = c
    return Poly(out)


@check("R", "standard_gauge_eigenvalue_dependence", 27)
def _():
    g, c, n = G8_128(SA, SBT, SC), [V["c1"], V["c2"], V["c3"]], 0
    for i in range(3):
        need(g[i] == partial(DELTA, f"c{i + 1}") * STV * cdet(rows(SBT))[1] * 256, "diagonal")
        n += 1
    for k in range(3):
        i, j = (k + 1) % 3, (k + 2) % 3
        dk = (c[k] - c[i]) * (c[k] - c[j])
        for a in range(8):
            q = g[3 + 8 * k + a]
            need(q == dk * frame_part(q, k), f"slot {k + 1}")
            n += 1
    return n


@check("R", "G8_pairings_3Q8_with_C_and_0_with_I_A_B", 4)
def _():
    g, q = G8_128(SA, SBT, SC), Q8_128(SA, SBT, SC)
    need(ip(g, SC) == q * 3, "C")
    for X in (ID, SA, SBT):
        need(ip(g, X) == NIL)
    return 4


@check("R", "Q8_cyclic_alternating_and_shear_invariant", 5)
def _():
    q = Q8_128(SA, SBT, SC)
    need(Q8_128(SBT, SC, SA) == q, "(B,C,A)")
    need(Q8_128(SC, SA, SBT) == q, "(C,A,B)")
    need(Q8_128(SBT, SA, SC) == -q, "(B,A,C)")
    need(Q8_128(SA, SC, SBT) == -q, "(A,C,B)")
    sh = add(SBT, scal(V["tau"], SA), scal(V["sig"], SC), scal(V["rho"], ID))
    need(Q8_128(SA, sh, SC) == q, "B + tau A + sigma C + rho I")
    return 5


# ---------------------------------------------------------------- benchmark groups
def random_slice(seed):
    r = random.Random(seed)
    c, d = r.sample(range(-4, 5), 3), r.sample(range(-4, 5), 3)
    s, t, u, v = [r.choice((-3, -2, -1, 1, 2, 3)) for _ in range(4)]
    B = [r.randint(-3, 3) for _ in range(27)]
    return el(c), el(d, s, t, {0: u, 1: v}), B, dict(slice_values(c, d, s, t, u, v), **invariants(B))


def benchmark(fn, order, label, want_slice, want_red, want_vars, want_deg):
    """Monomials on the 39-coordinate slice and in reduced coordinates, with evaluation cross-checks.
    The label spells the argument order; the cross-checks use the label and not the function `order`."""
    need("".join(order("A", "B", "C")) == label, "the argument order differs from its label")
    n = 1
    red = to_gram(norm_poly(fn(*order(SA, SBT, SC))))
    need(len(red) == want_red, f"reduced monomials {len(red)}")
    need(len(used(red, BASE + INV)) == want_vars, f"reduced variables {len(used(red, BASE + INV))}")
    need(degree(red, BASE + INV) == want_deg, f"reduced degree {degree(red, BASE + INV)}")
    n += 3
    for seed in (31, 32):
        C, A, B, val = random_slice(seed)
        point = {"A": A, "B": B, "C": C}
        need(evaluate(red, val) == nsq(fn(*[point[x] for x in label])) != 0, "evaluation at a point off the section")
        n += 1
    if want_slice is not None:
        need(len(norm_poly(fn(*order(SA, SB, SC)))) == want_slice, "slice monomials")
        n += 1
    return n


STD = lambda a, b, c: (a, b, c)
ROLL = lambda a, b, c: (c, a, b)
BACK = lambda a, b, c: (b, c, a)
MID = lambda a, b, c: (a, c, b)


@check("B8", "G8_standard_gauge_1696176_to_34830", 7)
def _():
    return benchmark(G8_128, STD, "ABC", 1696176, 34830, 30, 14)


@check("B8r", "G8_rolled_gauge_2736_to_171", 7)
def _():
    return benchmark(G8_128, ROLL, "CAB", 2736, 171, 15, 14)


@check("B9", "G9_standard_gauge_1681008_to_34482", 7)
def _():
    return benchmark(G9_128, STD, "ABC", 1681008, 34482, 30, 16)


@check("B9r", "G9_gauge_CAB_34482", 6)
def _():
    return benchmark(G9_128, ROLL, "CAB", None, 34482, 30, 16)


@check("B9b", "G9_gauge_BCA_34482", 6)
def _():
    return benchmark(G9_128, BACK, "BCA", None, 34482, 30, 16)


@check("BA", "associator_902064_raw_to_463_to_243", 8)
def _():
    raw = [[var(f"{a}{i}") for i in range(27)] for a in "ABC"]
    need(len(norm_poly(assoc4(*raw))) == 902064, "raw monomials")
    return 1 + benchmark(assoc4, STD, "ABC", 463, 243, 24, 6)


@check("BA", "associator_transverse_middle_1019_to_469", 7)
def _():
    return benchmark(assoc4, MID, "ACB", 1019, 469, 28, 6)


@check("BA", "raw_size_bounds_and_SOS_basis", 3)
def _():
    # multihomogeneous monomials of multidegree (6,6,4) in 3 x 27 variables, and the Gram basis (3,3,2)
    need(comb(32, 6) ** 2 * comb(30, 4) == 22504545899377920)
    need(comb(29, 3) ** 2 * comb(28, 2) == 5046948648)
    need(comb(32, 6) ** 3 == 744150317739429888)
    return 3


# ---------------------------------------------------------------- group S: spectral collisions
def near_collision(eta, third="nB"):
    """diag(nA, nA, nB) + tau * eta with eta in the 9-dimensional block space N; third="nA" is the scalar locus."""
    e = V["tau"]
    return el((V["nA"] + e * eta[0], V["nA"] - e * eta[0], V[third]), 0, 0, {i: e * eta[i + 1] for i in range(8)})


@check("S", "block_space_N_has_nine_separate_axes", 11)
def _():
    base = near_collision([0] * 9)
    need([lift(a) for a in base] == [lift(a) for a in (V["nA"], V["nA"], V["nB"], *[0] * 24)], "base point")
    n, axes = 1, []
    for i in range(9):
        want = sub(BASIS[0], BASIS[1]) if i == 0 else BASIS[18 + i]
        got = sub(near_collision(unit(i, 9)), base)
        need([lift(a) for a in got] == [V["tau"] * a for a in want], f"axis {i}")
        axes.append(want)
        n += 1
    need(rank_exact(axes) == 9 and rank_exact(ETAS) == 3, "independent axes and directions")
    return n + 1


def R_128(a, b, c):
    """128 * 64 times Q8(a, [L_a, L_c] b, c)."""
    return Q8_128(a, comm4(a, c, b), c)


def disc(X):
    """Discriminant of the spectrum: (1/2) n^3 - 3 (tr X0^3)^2 with n = tr X0^2, times 3^6."""
    Y = traceless(X)
    n, k = nsq(Y), ip(P(Y, Y), Y)  # k = 2 tr Y^3
    return (n * n * n * 2 - k * k * 3) * Fr(1, 4)


ETAS = [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 1, 1, 0, 1, 3], [2, 1, -1, 1, 0, 1, 1, -2, 1]]


@check("S", "transverse_order_at_a_collision", 18)
def _():
    r, n = rnd(61), 0
    A, B = r(), r()
    for eta in ETAS:
        C = near_collision(eta)
        q, g = Q8_128(A, B, C), norm_poly(G8_128(A, B, C))
        for name, p, order in (("Q8", q, 1), ("Q8^2", q * q, 2), ("R", R_128(A, B, C), 2),
                               ("discriminant", disc(C), 2), ("|G8|^2", g, 0), ("|grad Q8^2|^2, 2m-2", q * q * g, 2)):
            need(low_degree(p, ["tau"]) == order, name)
            n += 1
    return n


@check("S", "scalar_locus_continuation", 12)
def _():
    # at c = c3 the group is F4; the expansion along N still makes sense and its order is the full degree
    need(stab(dg(1, 1, -2)) == 36 and stab(ID) == 52, "Spin(9) only for c != c3")
    r = rnd(61)
    A, B, n = r(), r(), 1
    for eta in ETAS[:2]:
        C, D = near_collision(eta), near_collision(eta, "nA")
        for name, f, order in (("Q8", lambda X: Q8_128(A, B, X), 3), ("R", lambda X: R_128(A, B, X), 6),
                               ("disc", disc, 6), ("|G8|^2", lambda X: norm_poly(G8_128(A, B, X)), 4)):
            need(low_degree(f(D), ["tau"]) == order, name + " at a scalar point")
            n += 1
        # polynomial continuation: the coefficient at c != c3 specialises to the one at c = c3
        p, t = Q8_128(A, B, C), {"nB": 5, "nA": 5}
        need(all(evaluate(p, dict(t, tau=x)) == evaluate(Q8_128(A, B, D), dict(t, tau=x)) for x in (1, 2, 3, 4)), "limit")
        n += 1
    idem = [BASIS[i] for i in range(3)]
    for k in range(3):
        for a in range(8):  # rank-one projections on the lines (1, conj(e_a)) in the three planes, times 2
            i, j = (k + 1) % 3, (k + 2) % 3
            X = add(BASIS[i], BASIS[j], BASIS[3 + 8 * k + a])
            need(P(X, X) == scal(4, X), "X^2 = 2X")
            idem.append(X)
    need(rank_exact(idem) == 27, "the collision cone at a scalar spans the whole algebra")
    return n + 1


@check("S", "zero_polynomial_has_no_multiplicity", 2)
def _():
    r = rnd(62)
    A, C, hits = r(), near_collision(ETAS[1]), 0
    z = lift(Q8_128(A, A, C))
    need(not z, "Q8(A,A,C) is the zero polynomial")
    try:
        low_degree(z, ["tau"])
    except Bad:
        hits = 1
    need(hits == 1, "an order was assigned to the zero polynomial")
    return 2


@check("S", "R_closed_form_with_double_collisions", 4)
def _():
    # P.Q8_slice_factorisation holds for every second argument, here 4[L_A,L_C]B
    M = rows(comm4(SA, SC, SB))
    need(DELTA * STV * cdet(M)[1] * 256 == DELTA ** 2 * STV ** 2 * cdet(rows(SB))[0] * (-512), "identity")
    n = 1
    for seed in (71, 72, 73):
        C, A, B, w = random_slice(seed)
        d = (w["c1"] - w["c2"]) * (w["c1"] - w["c3"]) * (w["c2"] - w["c3"]) * w["s"] * w["t"] * w["v"]
        need(R_128(A, B, C) == -512 * d * d * w["dr"] != 0, "direct evaluation")
        n += 1
    return n


@check("S", "discriminant_equals_Delta_squared", 1)
def _():
    need(disc(SC) == DELTA ** 2 * 729)
    return 1


def T_trace(A, C):
    """-Tr((4[L_A,L_C])^2)."""
    return -sum((comm4(A, C, comm4(A, C, b))[i] for i, b in enumerate(BASIS)), NIL)


@check("S", "residual_factor_with_genuine_eigenvalue_dependence", 3)
def _():
    # F = Q8 * (-Tr[L_A,L_C]^2): F/Delta(c) on two frames and two spectra is not a product
    cs = [(1, 0, -1), (3, 2, -5)]
    fr = [(el((0, 0, 0), 1, 1, {1: 1}), colour((0, 1))), (el((0, 0, 0), 1, 2, {1: 1}), colour((0, 1)))]
    val = []
    for A, B in fr:
        row = []
        for c in cs:
            d = (c[0] - c[1]) * (c[0] - c[2]) * (c[1] - c[2])
            f = Q8_128(A, B, dg(*c)) * evaluate(T_trace([lift(a) for a in A], [lift(a) for a in dg(*c)]), {})
            need(f % d == 0 and f != 0)
            row.append(f // d)
        val.append(row)
    need(val[0][0] * val[1][1] != val[0][1] * val[1][0], "separable")
    sep = [[Fr(Q8_128(A, B, dg(*c)), (c[0] - c[1]) * (c[0] - c[2]) * (c[1] - c[2])) for c in cs] for A, B in fr]
    need(sep[0][0] == sep[0][1] and sep[1][0] == sep[1][1], "Q8/Delta depends on the frames only")
    return 3


@check("S", "counterexample_a_norm_maximal_at_a_collision", 3)
def _():
    A, B, C = CAN_C, CAN_A, colour((1, 0))
    need(P(C, C) == sub(scal(4, ID), scal(2, C)), "C^2 + C - 2 = 0: eigenvalues 1, 1, -2")
    need(Q8_128(A, B, C) == 0, "Q8 = 0")
    need(Fr(nsq(G8_128(A, B, C)), 128 ** 2 * 27 * 9) == Fr(8, 81), "|G8|^2 = 8/81")
    return 3


@check("S", "spin1_labels_determine_a_form_modulo_c1c2c3", 9)
def _():
    n = 0
    labels = [(1, 0, -1), (0, 1, -1), (1, -1, 0)]
    for a, b, c in labels:
        need(a + b + c == 0 and a * b * c == 0)
    for deg in range(1, 10):
        ev = [[a ** i * b ** (deg - i) for i in range(deg + 1)] for a, b, _c in labels]
        kernel = deg + 1 - rank_mod(ev)
        need(kernel == max(0, deg - 2), f"degree {deg}")
        n += 1
    return n


SPIN1_LABELS = [(1, 0, -1), (0, 1, -1), (1, -1, 0)]  # up to sign these are all six


def divided_row(m, deg, label):
    """Values at a traceless label of Delta^m h, for h = c1^i c2^(deg-i), i = 0..deg."""
    a, b, c = label
    dl = ((a - b) * (a - c) * (b - c)) ** m
    return [dl * a ** i * b ** (deg - i) for i in range(deg + 1)]


@check("S", "residual_kernel_after_known_divisibility", 27)
def _():
    # The count max(0, deg - 2) is exact for ARBITRARY binary forms h of degree deg = n - 3m, that is, from homogeneity
    # and divisibility alone. For restrictions of invariants at a given pair (A, B) and frame it is only an upper bound;
    # see the next check.
    n = 0
    for m in range(3):
        need([divided_row(m, 0, p) for p in SPIN1_LABELS] == [[2 ** m], [(-2) ** m], [(-2) ** m]], f"Delta^{m} at the labels")
        n += 1
        for deg in range(7):
            ev = [divided_row(m, deg, p) for p in SPIN1_LABELS]
            need(deg + 1 - rank_exact(ev) == max(0, deg - 2), f"m = {m}, n - 3m = {deg}")
            n += 1
    # the ambiguity also occurs for invariants: Q8 det(C0) has n = 6, m = 1 and vanishes at all spin-1 labels
    A, B, r = CAN_A, CTRL1, rnd(61)
    f = lambda a, b, c: Q8_128(a, b, c) * ip(P(traceless(c), traceless(c)), traceless(c))  # 2 tr X^3 = 6 det X
    need(all(f(A, B, dg(*c)) == 0 != Q8_128(A, B, dg(*c)) for c in permutations((1, 0, -1))), "zero at spin-1 labels")
    need(f(A, B, dg(3, 2, -5)) != 0, "not zero in general")
    need(low_degree(f(r(), r(), near_collision(ETAS[2])), ["tau"]) == 1, "multiplicity one")
    return n + 3


@check("S", "invariant_restrictions_can_have_a_smaller_kernel", 9)
def _():
    # F = disc(C) + Q8 det(C0) has degree 6 and multiplicity 1, so n - 3m = 3 and the count for arbitrary forms is 1
    def F(a, b, c):
        y = traceless(c)  # 3 C0, and <P(y,y),y> = 6 * 27 det(C0)
        return disc(c) * Fr(1, 729) + Q8_128(a, b, c) * ip(P(y, y), y) * Fr(1, 128 * 162)
    r = rnd(63)
    A, B, C = r(), r(), r()
    need(F(A, B, scal(2, C)) == 64 * F(A, B, C) != 0, "degree 6")
    n = 1
    for eta in ETAS:
        need(low_degree(F(A, B, near_collision(eta)), ["tau"]) == 1, "multiplicity one")
        n += 1
    zero = [0] * 27
    need(F(zero, zero, SC) == DELTA ** 2, "only the discriminant is left at A = B = 0")
    n += 1
    # At A = B = 0 the restriction is symmetric in the labels. Kernels at the spin-1 labels: arbitrary, then symmetric forms
    points = [(1, 2, -3), (1, 3, -4), (2, 5, -7), (1, -4, 3), (3, -7, 4)]
    for m, deg, free, symmetric in ((0, 3, 1, 1), (0, 4, 2, 0), (1, 3, 1, 0), (2, 3, 1, 1)):
        ev = [divided_row(m, deg, p) for p in SPIN1_LABELS]
        sym = [sub(divided_row(m, deg, q), divided_row(m, deg, p)) for p in points for q in permutations(p)]
        kernels = [deg + 1 - rank_exact(e) for e in (ev, sym + ev)]
        need(kernels == [free, symmetric], f"m = {m}, n - 3m = {deg}")
        n += 1
    return n


def half_jordan(X, Y):
    return scal(Fr(1, 2), P(X, Y))


@check("S", "counterexample_b_spin1_supremum_below_general", 5)
def _():
    k = V["k"]
    A = el((V["d1"], -V["d1"] - V["d3"], V["d3"]), *[{i: V[f"{a}{i}"] for i in range(8)} for a in "xyz"])
    a1, a3 = V["d1"], V["d3"]
    n8 = lambda a: sum((V[f"{a}{i}"] ** 2 for i in range(8)), NIL)
    q = ip(P(SC_SPIN, A), A)  # 2 <C o A, A>
    lhs = (k * nsq(A) * 2 - q) * (k * 2 - ONE)
    # diagonal part: a square when 3 k^2 = 1; slots: 2k-1, 2k, 2k+1 times norms
    rhs = (((k * 2 - ONE) * a1 + k * a3) ** 2 * 2 + (k * k * 3 - ONE) * a3 * a3 * 2
           + (k * 2 - ONE) * ((k * 2 + ONE) * n8("x") + k * n8("y") * 2 + (k * 2 - ONE) * n8("z")) * 2)
    need(lhs == rhs, "top eigenvalue 1/sqrt3 of the compression, on the diagonal only")
    need(max(sum(p * q_ * r for p, q_, r in zip((1, 0, -1), b, c)) for b in permutations((1, 0, -1))
             for c in permutations((1, 0, -1))) == 1, "commuting spin-1 triples give at most 1")
    # witness 9/8: common +1 line, -1 lines at 120 degrees in the orthogonal plane
    h = Surd(0, 0, Fr(1, 4))
    X = dg(1, -1, 0)
    Y, Z = [el((1, Fr(-1, 4), Fr(-3, 4)), {0: e * h}) for e in (1, -1)]
    for W in (X, Y, Z):
        need(W[0] + W[1] + W[2] == 0 and nsq(W) == 2 and ip(P(W, W), W) == 0, "spin-1")
    need(ip(half_jordan(X, Y), Z) == Fr(9, 8), "value 9/8")
    top = dg(1, 1, -2)
    need(Fr(tr3(top) ** 2, 27) == Fr(4, 3) and Fr(9, 8) ** 2 < Fr(4, 3) and 1 < Fr(4, 3), "4/3 = (2/sqrt3)^2")
    return 5


SC_SPIN = [lift(a) for a in dg(1, 0, -1)]


# ---------------------------------------------------------------- group T: transfer to G9
QUADRATIC = {"AA": 3, "BB": 3, "CC": 1, "AB": 3, "AC": 2, "BC": 2}


@check("U", "G9_pairings_with_all_words_of_degree_at_most_2", 11)
def _():
    z = lambda X: [X[0], X[1], -X[0] - X[1]] + X[3:]
    A, B, C = z(SA), z(SBT), z(SC)
    g, q = G9_128(A, B, C), Q8_128(A, B, C)
    need(q != 0)
    need(ip(g, ID) == q * 6, "I")
    n = 1
    for X in (A, B, C):
        need(ip(g, X) == NIL, "linear")
        n += 1
    word, done, forms = {"A": A, "B": B, "C": C}, [], []
    for pair, w in QUADRATIC.items():
        X, Y = word[pair[0]], word[pair[1]]
        need(ip(g, P(X, Y)) == ip(X, Y) * q * (2 * w) != NIL, f"pair {pair}, weight {w}")
        done.append(pair)
        forms.append(ip(X, Y))
        n += 1
    need(sorted(done) == ["".join(x) for x in combinations_with_replacement("ABC", 2)], "all six unordered pairs")
    need(not any(forms[i] == forms[j] for i in range(6) for j in range(i)), "six different pairs of elements")
    return n + 1


@check("U", "G9_from_gradients_of_Q8", 27)
def _():
    # both sides 128-scaled; the textbook G9 is twice the signed sum of X o (gradient)
    want = sub(add(P(SA, G8_128(SBT, SC, SA)), P(SBT, G8_128(SC, SA, SBT))), P(SC, G8_128(SA, SBT, SC)))
    got, n = G9_128(SA, SBT, SC), 0
    for a, b in zip(got, want):
        need(a == b)
        n += 1
    return n


@check("T", "G9_contraction_suprema_8/9_and_8/27_attained", 6)
def _():
    A, B, C = scal(R3INV, CAN_A), scal(R3INV, scal(-1, CTRL1)), CAN_C
    g = scal(Fr(1, 128), G9_128(A, B, C))
    sqr = lambda X: half_jordan(X, X)
    need(ip(g, ID) == Fr(8, 9))
    need(ip(g, sqr(A)) == Fr(8, 9) and ip(g, sqr(B)) == Fr(8, 9))
    need(ip(g, sqr(C)) == Fr(8, 27))
    need(nsq(g) == Fr(160, 243))
    need(g == scal(Fr(4, 9), sub(add(sqr(A), sqr(B)), sqr(C))), "G9 = 4/9 (A^2 + B^2 - C^2)")
    return 6


@check("T", "G9_is_SL2_but_not_SL3_invariant", 6)
def _():
    r, n = rnd(41), 0
    for _k in range(2):
        A, B, C = r(), r(), r()
        g = G9_128(A, B, C)
        need(G9_128(add(A, scal(2, B)), B, C) == g and G9_128(A, add(B, scal(-3, A)), C) == g, "SL2, any C")
        defect = sub(G9_128(A, B, add(C, scal(3, A))), g)
        need(defect == scal(-6, P(A, G8_128(A, B, C))), "defect -4 tau A o G8")
        need(any(defect), "the defect is not zero")
        n += 3
    return n


TA = [el((1, 0, 2), 1, 2, {0: 1, 1: 1}), el((0, 1, 1), 2, 1, {1: 3})]


@check("T", "G9_norm_is_not_a_product_in_any_gauge", 6)
def _():
    r, n = rnd(42), 0
    Bs, C = [r(), r()], CAN_C
    for fn, order, product in ((G9_128, STD, False), (G9_128, ROLL, False), (G9_128, BACK, False),
                               (G8_128, STD, False), (G8_128, ROLL, True), (G8_128, BACK, False)):
        m = [[nsq(fn(*order(a, b, C))) for b in Bs] for a in TA]
        need(all(x > 0 for row in m for x in row))
        need((m[0][0] * m[1][1] == m[0][1] * m[1][0]) == product)
        n += 1
    return n


@check("T", "G9_survives_where_the_determinant_product_vanishes", 4)
def _():
    B = rnd(43)()
    real = el((1, 2, -3), 1, 2, 1)
    for a, c in ((real, CAN_C), (TA[0], dg(1, 1, -2))):
        need(Q8_128(a, B, c) == 0, "Q8 = 0")
        need(nsq(G9_128(a, B, c)) > 0, "G9 is not 0")
    need(nsq(G8_128(CAN_C, real, B)) == 0, "the rolled G8 vanishes for real A")
    need(nsq(G9_128(CAN_C, real, B)) > 0, "the rolled G9 does not")
    return 4


@check("T", "common_zeros_and_separating_points_of_Q8_and_G9", 7)
def _():
    n = 0
    for a, b, c in ((CAN_C, CAN_C, CAN_C), (CAN_C, dg(0, 1, -1), dg(1, -1, 0))):
        need(Q8_128(a, b, c) == 0 and not any(G9_128(a, b, c)), "diagonal spin-1 triples are common zeros")
        n += 1
    for a, b, c, want in ((CAN_A, CTRL2, CAN_C, 128), (el((0, 0, 0), 1, 1, 1), CTRL1, CAN_C, 96), (CAN_A, CTRL1, dg(1, 1, -2), 2592)):
        need(Q8_128(a, b, c) == 0 and Fr(nsq(G9_128(a, b, c)), 128 ** 2) == want, f"Q8 = 0, |G9|^2 = {want}")
        n += 1
    need(all(tr3(x) == 0 == x[0] + x[1] + x[2] for x in (CAN_A, CTRL2, CAN_C)), "the first separating triple is spin-1")
    need((nsq(CAN_A), nsq(CTRL2)) == (6, 12) and Fr(128, 3 ** 3 * 6 ** 3) == Fr(16, 729), "normalised value")
    return n + 2


@check("T", "each_term_of_G9_reaches_its_norm_bound", 3)
def _():
    A, B, C = CAN_A, CTRL1, CAN_C
    for X, g, w in ((C, G8_128(A, B, C), 27 * 27), (A, G8_128(B, C, A), 27 * 27), (B, G8_128(C, A, B), 27 * 27)):
        need(Fr(nsq(P(X, g)), 4 * 128 ** 2 * w) == Fr(8, 81))
    return 3


@check("T", "G9_rational_witness_just_below_v", 2)
def _():
    A = el((0, 0, 0), 553, 624, {1: 553})
    B = el((0, 0, 0), {2: 553}, {2: 57, 4: 621}, {3: 56, 5: -56, 7: -547})
    w4 = ip(A, A) * ip(B, B) - ip(A, B) ** 2  # 4 w
    val = Fr(nsq(G9_128(A, B, CAN_C)) * 64, 128 ** 2 * w4 ** 3)
    lo, hi = Fr(4825970, 100000), Fr(4825972, 100000)
    need(lo * lo < 2329 < hi * hi, "sqrt 2329")
    need(Fr(69336, 100000) < val <= (50053 + 95489 * lo) * Fr(1, 6718464))
    return 2


# ---------------------------------------------------------------- group A: transfer to the associator
def cplx_matrix(X):
    d, (x1, x2, x3) = X[:3], [(s[0], s[1]) for s in slots(X)]
    return [[(d[0], 0), x3, conj(x2)], [conj(x3), (d[1], 0), x1], [x2, conj(x1), (d[2], 0)]]


def cmat(X, Y):
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            t = (0, 0)
            for k in range(3):
                t = cadd(t, cmul(X[i][k], Y[k][j]))
            row.append(t)
        out.append(row)
    return out


def cbracket(X, Y):
    a, b = cmat(X, Y), cmat(Y, X)
    return [[csub(p, q) for p, q in zip(r, s)] for r, s in zip(a, b)]


def frob(X):
    return sum((sq(z) for r in X for z in r), NIL)


@check("A", "associator_norm_as_commutator_plus_colour_term", 1)
def _():
    K = cbracket(cplx_matrix(SA), cplx_matrix(SC))
    Kb = [[conj(z) for z in r] for r in K]
    want = frob(cbracket(cplx_matrix(SB), K)) + frob(cmat(Kb, rows(SB))) * 2
    need(norm_poly(assoc4(SA, SB, SC)) == want)
    return 1


PAIR_SUM = ((V["s"] ** 2) * (V["c2"] - V["c3"]) ** 2 + (V["t"] ** 2) * (V["c3"] - V["c1"]) ** 2
            + (V["u"] ** 2 + V["v"] ** 2) * (V["c1"] - V["c2"]) ** 2)


@check("A", "commutator_norm_and_killing_trace", 2)
def _():
    need(frob(cbracket(cplx_matrix(SA), cplx_matrix(SC))) == PAIR_SUM * 2)
    need(T_trace(SA, SC) == PAIR_SUM * 24)
    return 2


@check("A", "certificate_eigenvalue_spread", 3)
def _():
    a, b = V["c1"], V["c3"]
    m = -a - b
    need((a * a + b * b + m * m) * 2 - (a - b) ** 2 == m * m * 3, "2 sum h^2 - (h1 - h3)^2 = 3 h2^2")
    need((a - b) ** 2 - a * a == b * b - a * b * 2, "spread beats h1^2 when h1 h3 <= 0")
    need((a - b) ** 2 - b * b == a * a - a * b * 2, "spread beats h3^2 when h1 h3 <= 0")
    return 3


@check("A", "associator_equality_circle", 6)
def _():
    A, C, n = el((0, 0, 0), 0, 1, 0), CAN_C, 0
    for x, y, h in ((1, 0, 1), (0, 1, 1), (3, 4, 5), (-5, 12, 13), (-1, 0, 1), (8, -15, 17)):
        B = add(scal(x, A), scal(y, C))  # h times a spin-1 element
        need(B[0] + B[1] + B[2] == 0 and nsq(B) == 2 * h * h and tr3(B) == 0, "B is spin-1")
        need(nsq(assoc4(A, B, C)) == 16 * 2 * h * h, "value 2")
        need(stab(A, B, C) == 21, "stabiliser Spin(7)")
        n += 1
    return n


@check("A", "associator_gram_bound_on_dense_triples", 10)
def _():
    r, n = rnd(51), 0
    for _k in range(10):
        A, B, C = r(), r(), r()
        a, b, c = traceless(A), traceless(B), traceless(C)
        rhs = Fr(nsq(b) * (nsq(a) * nsq(c) - ip(a, c) ** 2), 729)
        need(0 < Fr(nsq(assoc4(A, B, C)), 16) * 4 < rhs)
        n += 1
    return n


@check("A", "maximiser_sits_on_the_most_degenerate_stratum", 3)
def _():
    red = to_gram(norm_poly(assoc4(SA, SBT, SC)))
    need(not used(red, ["dr", "di"]), "det M_B does not occur")
    need({sum(exponent(m, g) for g in INV) for m in red.d} == {0, 1}, "affine in the Gram matrix")
    # at the maximising (A,C) the colour coefficient is 2/16 h^2 with h = 2, against 4 h^2/16 on the root plane
    val = slice_values((1, 0, -1), (0, 0, 0), 0, 1, 0, 0)
    zero = {k: 0 for k in INV + ["b1", "b2", "b3", "w1x", "w1y", "w2x", "w2y", "w3x", "w3y"]}
    f = lambda **k: Fr(evaluate(red, {**zero, **val, **k}), 16)
    need([f(g11=1), f(g22=1), f(g33=1), f(w2x=1), f(w2y=1)] == [Fr(1, 2), 0, Fr(1, 2), 2, 0])
    return 3


@check("A", "universal_equality_cases", 9)
def _():
    n, C, A = 0, CAN_C, el((0, 0, 0), 0, 1)

    def sides(a, b, c):
        x, y, z = traceless(a), traceless(b), traceless(c)
        return Fr(nsq(assoc4(a, b, c)), 4), Fr(nsq(y) * (nsq(x) * nsq(z) - ip(x, z) ** 2), 729)
    for a, b, c in ((CAN_A, scal(3, ID), C), (add(scal(2, C), ID), CTRL2, C), (ID, CTRL2, C)):
        need(sides(a, b, c) == (0, 0), "automatic equality")
        n += 1
    for a, b, c in ((add(scal(3, A), scal(2, C), ID), add(scal(5, A), C, scal(4, ID)), scal(7, C)),
                    (add(A, scal(-4, C)), add(A, scal(2, C)), add(C, scal(5, ID)))):
        lhs, rhs = sides(a, b, c)
        need(lhs == rhs > 0, "sheared and rescaled circle")
        n += 1
    for a, b, c in ((CAN_A, CTRL2, C), (A, CAN_A, C)):
        lhs, rhs = sides(a, b, c)
        need(0 < lhs < rhs, "strict elsewhere")
        n += 1
    # iK for K = [A,C] is the Hermitian matrix with slot 2 equal to +-2 e1; A and C span its complement in the block
    iK = el((0, 0, 0), 0, {1: 2}, 0)
    K = cbracket(cplx_matrix(A), cplx_matrix(C))
    need([[(-z[1], z[0]) for z in r] for r in K] in (cplx_matrix(iK), cplx_matrix(scal(-1, iK))), "i K")
    need(ip(iK, A) == ip(iK, C) == 0 and nsq(assoc4(A, iK, C)) == 0, "the plane is perpendicular to iK")
    return n + 2


# ---------------------------------------------------------------- group C: operator commutators
@check("C", "trace_form_of_derivations_52x351", 351)
def _():
    left = [[P(a, b) for b in BASIS] for a in BASIS]
    sparse = lambda M: [{k: x for k, x in enumerate(v) if x} for v in M]

    def bracket(i, j):  # images of the basis under 4[L_i, L_j]
        out = []
        for b in range(27):
            v = [0] * 27
            for p, q, s in ((i, j, 1), (j, i, -1)):
                for k, x in enumerate(left[q][b]):
                    if x:
                        for m, y in enumerate(left[p][k]):
                            if y:
                                v[m] += s * x * y
            out.append(v)
        return out
    ders, n = [sparse(bracket(i, j)) for i, j in PAIRS], 0
    for x in range(27):
        for y in range(x + 1, 27):
            K, wy = sparse(bracket(x, y)), 1 if y < 3 else 2
            for T in ders:  # Tr(T [L_x, L_y]) = 3 <T x, y>
                tr = sum(c * T[m].get(b, 0) for b in range(27) for m, c in K[b].items())
                need(tr == 12 * T[x].get(y, 0) * wy, f"{x},{y}")
            n += 1
    return n


def sectional4(X, Y):
    """4 (<X^2,Y^2> - |X o Y|^2)."""
    return ip(P(X, X), P(Y, Y)) - nsq(P(X, Y))


@check("C", "sectional_form_and_second_proof_of_the_associator_bound", 12)
def _():
    need(T_trace(SA, SC) == sectional4(SA, SC) * 12, "-Tr T^2 = 3 S")
    need(sectional4(SA, SC) == PAIR_SUM * 2, "S = 1/2 sum |a_k|^2 (c_i - c_j)^2")
    r, n = rnd(52), 2
    for _k in range(5):
        A, B, C, Z = r(), r(), r(), r()
        a, c = traceless(A), traceless(C)
        need(0 < Fr(sectional4(A, C), 2) <= Fr(nsq(a) * nsq(c) - ip(a, c) ** 2, 81), "S <= Gram/2")
        need(ip(assoc4(A, B, C), Z) ** 2 <= sectional4(C, A) * sectional4(B, Z), "<TB,Z>^2 <= S(C,A) S(B,Z)")
        n += 2
    return n


# ---------------------------------------------------------------- group L: the type of Q8
def weyl_dimension(weight2):
    """Dimension of the F4-module whose highest weight, doubled and in orthonormal coordinates, is weight2."""
    pos = [tuple(2 * (k == i) for k in range(4)) for i in range(4)]
    pos += [tuple(2 * (k == i) + 2 * s * (k == j) for k in range(4)) for i in range(4) for j in range(i + 1, 4) for s in (1, -1)]
    pos += [(1, *q) for q in product((1, -1), repeat=3)]
    rho2 = [sum(a[k] for a in pos) // 2 for k in range(4)]
    need(len(pos) == 24 and rho2 == [11, 5, 3, 1], "positive roots")
    dot, d = lambda x, y: sum(p * q for p, q in zip(x, y)), Fr(1)
    for a in pos:
        d *= Fr(dot([p + q for p, q in zip(weight2, rho2)], a), dot(rho2, a))
    return d


@check("L", "dimensions_1_26_324_2652_and_273", 7)
def _():
    dims = [weyl_dimension((2 * k, 0, 0, 0)) for k in range(4)]
    need(dims == [1, 26, 324, 2652], "V(k w4)")
    need(weyl_dimension((3, 1, 1, 1)) == 273 and weyl_dimension((2, 2, 0, 0)) == 52, "V(w3), V(w1)")
    need(comb(28, 3) - sum(dims) == 273 == comb(26, 2) - 52, "cubic kernel and the complement of 52 in the wedge square")
    return 7


@check("L", "wedge_vanishes_at_collisions_and_spans_273", 3)
def _():
    idx = [i for i in range(27) if i != 2]

    def wedge(X):
        x = traceless(X)
        y = traceless(P(x, x))
        return [x[i] * y[j] - x[j] * y[i] for k, i in enumerate(idx) for j in idx[k + 1:]]
    need(not any(wedge(dg(V["nA"], V["nA"], V["nB"]))), "zero at a repeated eigenvalue")
    need(low_degree(ONE, ["tau"]) == 0, "F = 1 factors through the wedge and has order 0")
    r = rnd(91, -9, 9)
    need(rank_mod([wedge(r()) for _k in range(285)]) == 273, "coordinate span")
    return 3


# ---------------------------------------------------------------- driver
GROUPS = []
for _g, *_rest in CHECKS:
    if _g not in GROUPS:
        GROUPS.append(_g)

MANIFEST = [
    "O.guards_reject_false_conditions_and_wrong_counts:2",
    "O.octonion_tables_agree_and_compose:65",
    "O.jordan_product_equals_matrix_oracle:378",
    "O.identities_equal_oracle_on_dense_triples:8",
    "O.polynomial_powers_equal_binomial_expansions:13",
    "O.polarised_U_and_three_forms_of_Q8:6",
    "O.worker_count_parser:10",
    "N.control_1_unnormalised_Q_-4_norm_72:3",
    "N.control_1_normalised_Q_-4/27_norm_8/81:3",
    "N.control_2_unnormalised_Q_0_norm_40:3",
    "N.control_2_normalised_Q_0_norm_5/729:3",
    "N.free_ring_normalisation_and_vanishing:4",
    "F.slot_twist_preserves_the_triple_form:512",
    "F.real_rotation_is_an_automorphism:378",
    "F.SU3_acts_by_automorphisms_fixing_H3(C):380",
    "F.52_derivations_span_f4:2",
    "F.stabilisers_C_alone_and_C_simple:47",
    "F.stabilisers_C_double_every_row:45",
    "F.alignment_witnesses_21_3_and_14_0:4",
    "F.alignment_criterion_identity_and_sweep:41",
    "F.stabilisers_C_scalar_by_spectrum_of_A:8",
    "F.rank_strata_of_M_B_stabilisers_8_3_0_0:8",
    "F.gram_syzygy_and_e2_as_cofactor_norm:2",
    "F.both_signs_of_Re_det_on_an_open_set:5",
    "F.slice_is_transverse_54=44+10:2",
    "P.Q8_slice_factorisation:1",
    "P.G8_is_the_gradient_of_Q8_in_the_rolled_gauge:27",
    "P.vector_norm_product_formula:1",
    "G.certificate_spectral_factor:1",
    "G.certificate_three_slot_factor:1",
    "G.certificate_gram_factor:1",
    "G.certificate_assembly_8/81:1",
    "G.scalar_bound_4/27_follows_from_vector_bound:2",
    "G.equality_circle_of_orbits:8",
    "G.colour_determinant_is_-2_Re_det_M:1",
    "G.second_critical_value_2/27_is_a_saddle:3",
    "G.rank_two_bound_needs_the_norm_factor:12",
    "G.gram_determinant_bounds:9",
    "G.G8_unchanged_by_allowed_shears_only:8",
    "G.singular_gram_matrices:4",
    "R.standard_gauge_eigenvalue_dependence:27",
    "R.G8_pairings_3Q8_with_C_and_0_with_I_A_B:4",
    "R.Q8_cyclic_alternating_and_shear_invariant:5",
    "B8.G8_standard_gauge_1696176_to_34830:7",
    "B8r.G8_rolled_gauge_2736_to_171:7",
    "B9.G9_standard_gauge_1681008_to_34482:7",
    "B9r.G9_gauge_CAB_34482:6",
    "B9b.G9_gauge_BCA_34482:6",
    "BA.associator_902064_raw_to_463_to_243:8",
    "BA.associator_transverse_middle_1019_to_469:7",
    "BA.raw_size_bounds_and_SOS_basis:3",
    "S.block_space_N_has_nine_separate_axes:11",
    "S.transverse_order_at_a_collision:18",
    "S.scalar_locus_continuation:12",
    "S.zero_polynomial_has_no_multiplicity:2",
    "S.R_closed_form_with_double_collisions:4",
    "S.discriminant_equals_Delta_squared:1",
    "S.residual_factor_with_genuine_eigenvalue_dependence:3",
    "S.counterexample_a_norm_maximal_at_a_collision:3",
    "S.spin1_labels_determine_a_form_modulo_c1c2c3:9",
    "S.residual_kernel_after_known_divisibility:27",
    "S.invariant_restrictions_can_have_a_smaller_kernel:9",
    "S.counterexample_b_spin1_supremum_below_general:5",
    "U.G9_pairings_with_all_words_of_degree_at_most_2:11",
    "U.G9_from_gradients_of_Q8:27",
    "T.G9_contraction_suprema_8/9_and_8/27_attained:6",
    "T.G9_is_SL2_but_not_SL3_invariant:6",
    "T.G9_norm_is_not_a_product_in_any_gauge:6",
    "T.G9_survives_where_the_determinant_product_vanishes:4",
    "T.common_zeros_and_separating_points_of_Q8_and_G9:7",
    "T.each_term_of_G9_reaches_its_norm_bound:3",
    "T.G9_rational_witness_just_below_v:2",
    "A.associator_norm_as_commutator_plus_colour_term:1",
    "A.commutator_norm_and_killing_trace:2",
    "A.certificate_eigenvalue_spread:3",
    "A.associator_equality_circle:6",
    "A.associator_gram_bound_on_dense_triples:10",
    "A.maximiser_sits_on_the_most_degenerate_stratum:3",
    "A.universal_equality_cases:9",
    "C.trace_form_of_derivations_52x351:351",
    "C.sectional_form_and_second_proof_of_the_associator_bound:12",
    "L.dimensions_1_26_324_2652_and_273:7",
    "L.wedge_vanishes_at_collisions_and_spans_273:3",
]


def run_group(g):
    lines, ok = [], True
    for group, name, items, fn in CHECKS:
        if group != g:
            continue
        try:
            settle(fn(), items)
            lines.append(f"PASS {group}.{name} [{items}]")
        except Bad as e:  # a stated condition is false
            lines.append(f"FAIL {group}.{name}: assertion: {e}")
            ok = False
            break
        except Exception as e:  # any other error is a failure too, and is labelled as such
            lines.append(f"FAIL {group}.{name}: exception {type(e).__name__}: {e}")
            ok = False
            break
    return ok, lines


def run_parallel(groups, jobs):
    """One forked worker per group; the output order does not depend on scheduling."""
    results, running, queue = {}, {}, list(groups)
    while queue or running:
        while queue and len(running) < jobs:
            g = queue.pop(0)
            r, w = os.pipe()
            pid = os.fork()
            if pid == 0:
                os.close(r)
                ok, lines = run_group(g)
                with os.fdopen(w, "w") as f:
                    f.write("\n".join([str(int(ok))] + lines))
                os._exit(0)
            os.close(w)
            running[pid] = (g, r)
        pid, status = os.wait()
        g, r = running.pop(pid)
        with os.fdopen(r) as f:
            head, *lines = f.read().split("\n")
        results[g] = (status == 0 and head == "1", lines)
    return [results[g] for g in groups]


def positive(text):
    """A positive integer in ASCII digits, or None. Some digit characters and very long strings make int() fail."""
    try:
        n = int(text) if text.isascii() and text.isdigit() else 0
    except ValueError:
        return None
    return n if n > 0 else None


def main(argv):
    only, jobs, listing, seen = None, min(4, os.cpu_count() or 1), False, set()
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in seen or a not in ("--only", "--jobs", "--list"):
            print(f"usage error: {a}", file=sys.stderr)
            return 2
        seen.add(a)
        if a == "--list":
            listing = True
        else:
            i += 1
            if i >= len(argv):
                print(f"usage error: {a} needs a value", file=sys.stderr)
                return 2
            if a == "--only":
                only = argv[i]
                if only not in GROUPS:
                    print(f"usage error: unknown group {only}", file=sys.stderr)
                    return 2
            else:
                jobs = positive(argv[i])
                if jobs is None:
                    print("usage error: --jobs needs a positive integer", file=sys.stderr)
                    return 2
        i += 1
    have = [f"{g}.{n}:{k}" for g, n, k, _f in CHECKS]
    if listing:
        print("\n".join(have))
        return 0
    if have != MANIFEST:
        print("FAIL manifest: the registered checks differ from the pinned list")
        return 1
    groups = GROUPS if only is None else [only]
    res = run_parallel(groups, jobs)
    for _ok, lines in res:
        print("\n".join(lines))
    good = sum(x.startswith("PASS") for _o, ls in res for x in ls)
    total = sum(1 for c in CHECKS if c[0] in groups)
    ok = all(o for o, _l in res) and good == total
    items = sum(c[2] for c in CHECKS if c[0] in groups)
    scope = "full certificate" if only is None else f"PARTIAL RUN of group {only}, not a certificate"
    print(f"{'ALL PASS' if ok else 'FAILED'}: {good} of {total} checks, {items} items; {scope}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
