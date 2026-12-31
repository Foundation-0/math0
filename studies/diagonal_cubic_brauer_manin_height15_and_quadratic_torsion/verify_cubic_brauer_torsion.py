"""Exact height-15 diagonal cubic census, Brauer-Manin, and torsion verifier."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import stat
import sys


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class GuardReject(Exception):
    pass


def require(condition, claim):
    if not condition:
        raise MathReject(claim)


def audit_path(path, directory=False):
    if ".." in path.parts:
        raise GuardReject("parent traversal")
    path = Path.cwd().joinpath(path)
    try:
        for ancestor in reversed(path.parents):
            if not stat.S_ISDIR(os.lstat(ancestor).st_mode):
                raise GuardReject("ancestor is not a directory")
        mode = os.lstat(path).st_mode
    except OSError as error:
        raise GuardReject("unavailable path") from error
    test = stat.S_ISDIR if directory else stat.S_ISREG
    if not test(mode):
        raise GuardReject("unexpected file type")
    return path


def reject_float(token):
    raise CertReject("noninteger JSON number")


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def certificate_probe(path, derived):
    try:
        raw = path.read_bytes()
        supplied = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
        if raw != canonical(supplied) or raw != canonical(derived):
            raise CertReject("certificate differs from the exact reconstruction")
    except CertReject:
        raise
    except (UnicodeError, ValueError, RecursionError, OSError) as error:
        raise CertReject("invalid UTF-8 or JSON") from error


def cube(x):
    return x * x * x


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def primes(n):
    n = abs(n)
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def val(n, p):
    require(n, "nonzero valuation argument")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def local(a, p):
    m = 9 if p == 3 else p
    for s in (1, p, p * p):
        b = [(c if c % s == 0 else cube(p) * c) // s for c in a]
        options = {(0, False): ()}
        for c in b:
            options = {((v + c * cube(i)) % m, t or (c * i) % p != 0): r + (i,)
                       for (v, t), r in options.items() for i in range(p)}
        if (0, True) in options:
            r = list(options[0, True])
            j = -1
            for i in range(4):
                if b[i] * r[i] % p:
                    j = i
                    break
            require(j >= 0, "unit coordinate")

            def form():
                return sum(c * cube(x) for c, x in zip(b, r))

            for modulus in ([27] if p == 3 else [p * p, cube(p)]):
                step = modulus // m
                for _ in range(p):
                    if form() % modulus == 0:
                        break
                    r[j] += step
                require(form() % modulus == 0, "Hensel lift")
            return s, tuple(r)
    return None


def els(a):
    return all(local(a, p) is not None for p in primes(3 * a[0] * a[1] * a[2] * a[3]))


def point(a, H):
    b, c, d, e = a
    r = range(-H, H + 1)
    table = {b * cube(x) + c * cube(y): (x, y) for x in r for y in r if x or y}
    for z in r:
        for w in r:
            k = -d * cube(z) - e * cube(w)
            if k in table:
                return table[k] + (z, w)
            if k == 0 and (z or w):
                return 0, 0, z, w
    return None


def zero(a, P):
    return any(P) and sum(c * cube(x) for c, x in zip(a, P)) == 0


def box(B):
    C = [n for n in range(1, B + 1) if all(val(n, p) < 3 for p in primes(n))]
    return [(a, b, c, d) for a in C for b in C if a <= b
            for c in C if b <= c for d in C if c <= d]


def conductor(a):
    b, c, d, e = a
    N = 1
    for i, j in ((b * c, d * e), (b * d, c * e), (b * e, c * d)):
        u = v = 1
        for p in primes(i * j):
            r = (val(i, p) - val(j, p)) % 3
            if r == 1:
                u *= p
            if r == 2:
                v *= p
        N *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 27)
    return N


def census(S):
    L = [a for a in S if els(a)]
    counts = [len(S), len(L)]
    rem = L
    for H in (3, 10, 30, 100):
        left = []
        for a in rem:
            P = point(a, H)
            if P is None:
                left.append(a)
            else:
                require(zero(a, P) and max(map(abs, P)) <= H, "search witness")
        rem = left
        counts.append(len(L) - len(rem))
    return counts, rem


# Cyclotomic arithmetic in the basis 1, pi, with pi = 1 - zeta.
def cmul(x, y):
    a, b = x
    c, d = y
    return a * c - 3 * b * d, a * d + b * c + 3 * b * d


def units():
    table = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                x = (1, 0)
                for y, n in (((1, -1), a), ((-2, 3), b), ((-8, 6), c)):
                    for _ in range(n):
                        x = cmul(x, y)
                for s in (-1, 1):
                    table[(s * x[0] % 9, s * x[1] % 9)] = (a, b, c)
    require(len(table) == 54, "wild unit classes")
    return table


_TABLE = {}


def unit_table():
    if "units" not in _TABLE:
        _TABLE["units"] = units()
    return _TABLE["units"]


def cls(x):
    a, b = x
    require(a or b, "nonzero class")
    v = 0
    while a % 3 == 0:
        a, b = a + b, -(a // 3)
        v += 1
    table = unit_table()
    key = (a % 9, b % 9)
    require(key in table, "unit residue class")
    return (v,) + table[key]


def wild(x, y):
    i, a, b, c = cls(x)
    j, d, e, f = cls(y)
    return (2 * (i * f - c * j) + a * e - b * d) % 3


def tame(x, y, p, r=None):
    split = p % 3 == 1
    require(p != 3 and split == (r is not None), "tame place data")
    if split:
        require((r * r - 3 * r + 3) % p == 0, "split root")

    def red(u):
        a, b = u
        return ((a + b * r) % p, 0) if split else (a % p, b % p)

    def lead(u):
        a, b = u
        require(a or b, "nonzero lead")
        i = 0
        if not split:
            while a % p == 0 and b % p == 0:
                a, b, i = a // p, b // p, i + 1
            return i, red((a, b))
        t, m = r, p
        while (a + b * t) % m == 0:
            nxt = None
            for s in range(t, t + p * m, m):
                if (s * s - 3 * s + 3) % (m * p) == 0:
                    nxt = s
                    break
            require(nxt is not None, "root hike")
            t = nxt
            m *= p
            i += 1
        return i, ((a + b * t) // (m // p) % p, 0)

    i, u = lead(x)
    j, v = lead(y)

    def exp(z, n):
        a = (1, 0)
        while n:
            if n % 2:
                a = red(cmul(a, z))
            z = red(cmul(z, z))
            n //= 2
        return a

    q = p if split else p * p
    t = red(cmul(exp(v, i % 3), exp(u, (-j) % 3)))
    roots = [exp((1, -1), k) for k in range(3)]
    target = exp(t, (q - 1) // 3)
    require(target in roots, "tame symbol root")
    return roots.index(target)


def surface(d):
    return (3, 15, 4, d) if d == 10 else (5, 10, 9, d)


def theta(d):
    return 4 if d == 10 else 3 * d // 2


def polynomial(d, x, y, z, t):
    if d == 10:
        A, r, s, h, u = 5, x, x + y, y, 2 * z
    else:
        A, r, s, h, u = 2, -x, 2 * x - y, 2 * y, 3 * z
    a = cube(r - u) - cube(u) + 3 * A * u * s * h
    b = A * (cube(s) + theta(d) * cube(t))
    c = A * A * cube(h)
    return a + b - 2 * c, c - b


def residue_points(a, m):
    b, c, d, e = a
    Z = {}
    for z in range(m):
        Z.setdefault((-d * cube(z) - e) % (3 * m), []).append(z)
    for x in range(m):
        for y in range(m):
            for z in Z.get((b * cube(x) + c * cube(y)) % (3 * m), []):
                require(any(i % 3 for i in (b * x, c * y, d * z)), "primitive residue point")
                yield x, y, z


EXPECTED_SUMS = {4: [0, 1, 2], 6: [0, 1, 2], 12: [1], 36: [0], 10: [1]}
EXPECTED_COUNTS = {
    4: {(1, 0): 1458, (1, 1): 1458, (1, 2): 1458},
    6: {(3, 0): 729, (3, 1): 729, (3, 2): 729},
    12: {(3, 1): 2187},
    36: {(1, 0): 2187},
    10: {(1, 0): 2187},
}


def brauer(d):
    a = surface(d)
    require(els(a), "surface is everywhere locally soluble")
    Y = (theta(d), 0)
    if d in (4, 12, 36, 10):
        b, c, e, f = a
        vals = set()
        for x in range(8):
            for y in range(8):
                for z in range(8):
                    for t in range(8):
                        if ((x | y | z | t) % 2
                                and not (b * cube(x) + c * cube(y)
                                         + e * cube(z) + f * cube(t)) % 8):
                            require(x % 2 and (y if d == 10 else z) % 2, "mod 8 parity")
                            R = polynomial(d, x, y, z, t)
                            require(R[0] % 2 or R[1] % 2, "mod 2 form unit")
                            vals.add(tame(R, Y, 2))
        require(vals == {int(d == 10)}, "place at 2 image")
    else:
        require(Y[0] % 2, "odd Kummer parameter")
        vals = {0}
    require(Y[0] % 5, "Kummer parameter unit at 5")
    b, c, e, f = a
    for x in range(9):
        for y in range(9):
            for z in range(9):
                for t in range(9):
                    if (any(i % 3 for i in (x, y, z, t))
                            and not (b * cube(x) + c * cube(y)
                                     + e * cube(z) + f * cube(t)) % 27):
                        require(t % 3, "mod 27 unit coordinate")
                        if d == 36:
                            require(x % 3 == 0 and y % 3 == 0, "mod 27 rescaling")
    counts = {}
    for x, y, z in residue_points((15, 30, 1, 4) if d == 36 else a, 81):
        h = 3 if d == 36 else 1
        R = polynomial(d, h * x, h * y, z, 1)
        require(all(i % cube(h) == 0 for i in R), "rescaling divisibility")
        R = (R[0] // cube(h), R[1] // cube(h))
        v = cls(R)[0]
        require(v + 4 <= 8, "symbol precision")
        key = (v, wild(R, Y))
        counts[key] = counts.get(key, 0) + 1
    sums = sorted({(i + j) % 3 for i in vals for v, j in counts})
    require(sums == EXPECTED_SUMS[d], "adelic invariant sums")
    require(counts == EXPECTED_COUNTS[d], "lifting class counts")
    return [d, list(a), sorted(vals),
            [[k[0], k[1], counts[k]] for k in sorted(counts)], sums]


def symbol_section():
    require(cls((1, 1)) == (0, 2, 2, 0), "cube class 1+pi")
    require(cls((0, -1)) == (1, 0, 0, 0), "cube class -pi")
    require(cls((1, 2)) == (0, 1, 0, 2), "cube class 1+2pi")
    require(cls((0, -2)) == (1, 0, 1, 1), "cube class -2pi")
    grid = 0
    for a in range(-9, 10):
        for b in range(-9, 10):
            if b or a not in (0, 1):
                grid += 1
                require(wild((a, b), (1 - a, -b)) == 0, "wild Steinberg relation")
                for p, r in ((2, None), (5, None), (7, 4), (7, 6)):
                    require(tame((a, b), (1 - a, -b), p, r) == 0, "tame Steinberg relation")
    rows = [brauer(d) for d in (4, 6, 12, 36, 10)]
    switches = []
    for d, P in ((4, (1, 0, -1, 1)), (6, (1, 1, -1, -1)), (36, (-3, -6, -1, 4))):
        a = surface(d)
        require(zero(a, P), "switch witness")
        R = polynomial(d, *P)
        require(wild(R, (theta(d), 0)) == 0, "switch symbol vanishes")
        switches.append([d, list(a), list(P)])
    switched = (5, 9, 10, 36)
    require(zero(switched, (-3, -1, -6, 4)), "switched surface witness")
    switches.append([36, list(switched), [-3, -1, -6, 4]])
    cube_classes = [[[1, 1], list(cls((1, 1)))], [[0, -1], list(cls((0, -1)))],
                    [[1, 2], list(cls((1, 2)))], [[0, -2], list(cls((0, -2)))]]
    return {"unit_classes": len(unit_table()), "cube_classes": cube_classes,
            "steinberg_grid": grid, "brauer": rows, "switches": switches}


# Exact quadratic-field pairs (a, b) for a + b*sqrt(D), over Fraction.
def qc(a, b=0):
    return (Fraction(a), Fraction(b))


def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qneg(x):
    return (-x[0], -x[1])


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qmul(D, x, y):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qsq(D, x):
    return qmul(D, x, x)


def qcube(D, x):
    return qmul(D, qmul(D, x, x), x)


def qscale(k, x):
    return (k * x[0], k * x[1])


def qnorm(D, x):
    return x[0] * x[0] - D * x[1] * x[1]


def qdiv(D, x, y):
    n = qnorm(D, y)
    z = qmul(D, x, (y[0], -y[1]))
    return (Fraction(z[0], n), Fraction(z[1], n))


def qat(x, r):
    z = x[0] + r * x[1]
    require(z.denominator == 1, "integral reduction")
    return int(z)


def qjson(x):
    return [[x[0].numerator, x[0].denominator], [x[1].numerator, x[1].denominator]]


def inv(D, E):
    a, b, c, d, e = E
    u = qadd(qsq(D, a), qscale(4, b))
    v = qadd(qmul(D, a, c), qscale(2, d))
    w = qadd(qsq(D, c), qscale(4, e))
    h = qdiv(D, qsub(qmul(D, u, w), qsq(D, v)), qc(4))
    c4 = qsub(qsq(D, u), qscale(24, v))
    c6 = qadd(qneg(qcube(D, u)), qadd(qscale(36, qmul(D, u, v)), qscale(-216, w)))
    delta = qadd(qneg(qmul(D, qsq(D, u), h)),
                 qadd(qneg(qscale(8, qcube(D, v))),
                      qadd(qneg(qscale(27, qsq(D, w))),
                           qscale(9, qmul(D, qmul(D, u, v), w)))))
    return c4, c6, delta, w, h


def equation(D, E, x, y):
    a, b, c, d, e = E
    return qsub(qadd(qsq(D, y), qmul(D, qadd(qmul(D, a, x), c), y)),
                qadd(qcube(D, x), qadd(qmul(D, b, qsq(D, x)),
                                       qadd(qmul(D, d, x), e))))


def equation_mod(coeffs, x, y, p):
    a, b, c, d, e = coeffs
    return (y * y + (a * x + c) * y - x * x * x - b * x * x - d * x - e) % p


def slope(D, E, P, R):
    a, b, c, d, e = E
    x, y = P
    u, v = R
    if x == u:
        num = qsub(qadd(qscale(3, qsq(D, x)), qadd(qscale(2, qmul(D, b, x)), d)),
                   qmul(D, a, y))
        den = qadd(qscale(2, y), qadd(qmul(D, a, x), c))
        return qdiv(D, num, den)
    return qdiv(D, qsub(v, y), qsub(u, x))


def add(D, E, P, R):
    if P is None:
        return R
    if R is None:
        return P
    a, b, c, d, e = E
    x, y = P
    u, v = R
    if x == u and qadd(qadd(y, v), qadd(qmul(D, a, x), c)) == qc(0):
        return None
    m = slope(D, E, P, R)
    z = qsub(qsub(qadd(qsq(D, m), qmul(D, a, m)), qadd(b, x)), u)
    w = qsub(qneg(y), qadd(qmul(D, m, qsub(z, x)), qadd(qmul(D, a, z), c)))
    require(equation(D, E, z, w) == qc(0), "sum lies on the curve")
    return z, w


def times(D, E, k, P):
    T = None
    while k:
        if k % 2:
            T = add(D, E, T, P)
        k //= 2
        if k:
            P = add(D, E, P, P)
    return T


def pairing(D, E, P, R, n):
    def factor(A, B):
        x, y = A
        u, v = B
        line = qsub(qsub(v, y), qmul(D, slope(D, E, A, A), qsub(u, x)))
        if n == 3:
            return line
        double = add(D, E, A, A)
        return qdiv(D, qsq(D, line), qsub(u, double[0]))

    sign = qc(-1) if n == 3 else qc(1)
    return qmul(D, sign, qdiv(D, factor(P, R), factor(R, P)))


def size(D, E, p, r):
    coeffs = [qat(z, r) % p for z in E]
    total = 1
    for x in range(p):
        for y in range(p):
            if equation_mod(coeffs, x, y, p) == 0:
                total += 1
    return total


def additive_place(D, E, delta, N):
    t = qc(0, 1)
    L = [qc(0), qc(-3), t, qc(3), qc(0)]
    require(delta == qc(-27) and N == 729, "additive discriminant")
    require(inv(D, L)[:3] == inv(D, E)[:3], "translation preserves invariants")
    shift = qdiv(D, qsub(t, qc(1)), qc(2))
    for x in range(4):
        for y in range(3):
            left = equation(D, E, qc(x - 1), qadd(qc(y), shift))
            right = equation(D, L, qc(x), qc(y))
            require(left == right, "translated equation identity")
    w, h = inv(D, L)[3:]
    require(h == qc(0) and w == qc(-3), "additive b-invariants")
    v_delta = val(N, 3)
    v_b6 = val(abs(int(qnorm(D, w))), 3)
    require(v_delta == 6 and v_delta < 12 and v_b6 == 2 and L[4] == qc(0),
            "Tate type IV valuations")
    a3 = qdiv(D, L[2], t)
    a6 = qdiv(D, qneg(L[4]), qsq(D, t))
    c1 = qat(a3, 0)
    c0 = qat(a6, 0)
    require(c1 == 1 and c0 == 0, "component polynomial coefficients")
    roots = sum(1 for i in range(3) if (i * i + c1 * i + c0) % 3 == 0)
    require(roots == 2, "component polynomial roots")
    tamagawa = 1 + roots
    require(tamagawa == 3, "additive Tamagawa number")
    return [(3, 0, "IV", tamagawa)]


def bad_places(D, E):
    c4, c6, delta, w, h = inv(D, E)
    require(qsub(qcube(D, c4), qsq(D, c6)) == qscale(1728, delta), "invariant identity")
    norm_delta = qnorm(D, delta)
    require(norm_delta.denominator == 1 and norm_delta != 0, "integral discriminant")
    N = abs(int(norm_delta))
    if D == -3:
        return additive_place(D, E, delta, N)
    norm_c4 = qnorm(D, c4)
    norm_c6 = qnorm(D, c6)
    require(norm_c4.denominator == 1 and norm_c6.denominator == 1, "integral invariants")
    require(gcd(abs(int(norm_c4)), N) == 1, "multiplicative reduction")
    out = []
    for p in primes(N):
        V = val(N, p)
        require(p != 2 or D % 8 == 1, "even radicand congruence")
        if p == 2:
            def g(r):
                return r * r - r + (1 - D) // 4
        else:
            def g(r):
                return r * r - D
        roots = [r for r in range(p) if g(r) % p == 0]
        if not roots:
            require(V % 2 == 0, "inert valuation parity")
            split = any((i * i - int(norm_c6)) % p == 0 for i in range(1, p))
            out.append((p, None, V // 2, split))
        for r in roots:
            s = r
            n = V
            if len(roots) == 2:
                m = p
                for _ in range(V):
                    nxt = None
                    for i in range(s, s + m * p, m):
                        if g(i) % (m * p) == 0:
                            nxt = i
                            break
                    require(nxt is not None, "Hensel root lift")
                    s = nxt
                    m *= p
                n = val(qat(delta, 2 * s - 1 if p == 2 else s) % m, p)
            if not n:
                continue
            if p == 2:
                split = size(D, E, 2, 1) == 2
            else:
                split = any((i * i + qat(c6, r)) % p == 0 for i in range(1, p))
            out.append((p, r, n, split))
    rows = [(p, r, ("I" + str(n)) if s else ("nsI" + str(n)), n if s else 2 - n % 2)
            for p, r, n, s in out]
    rows.sort(key=lambda row: (row[0], -1 if row[1] is None else row[1]))
    return rows


EXPECTED_BOUNDS = {17: [13, 52], -15: [16, 16], 33: [18, 36], -3: [9, 9], -1: [16, 16]}
EXPECTED_PLACES = {
    17: [(2, 0, "I13", 13), (2, 1, "I13", 13), (5, None, "nsI1", 1)],
    -15: [(2, 0, "I16", 16), (2, 1, "I16", 16), (3, 0, "I8", 8), (5, 0, "I4", 4),
          (7, None, "I1", 1)],
    33: [(2, 0, "I9", 9), (2, 1, "I18", 18)],
    -3: [(3, 0, "IV", 3)],
    -1: [(3, None, "I4", 4), (5, 2, "I4", 4), (5, 3, "I4", 4)],
}


def expected_models():
    models = {}
    models[17] = [qc(-9, 2), qc(-74, 18), qc(-74, 18), qc(0), qc(0)]
    models[-15] = [qc(16, 1), qc(-60, 4), qc(-60, 4), qc(0), qc(0)]
    models[33] = [qc(-7, -2), qc(-27, -5), qc(1, -1), qc(0), qc(0)]
    models[-3] = [qc(0), qc(0), qc(1), qc(0), qc(0)]
    models[-1] = [qc(1), qc(-2), qc(0), qc(-9), qc(0)]
    return models


def expected_generators():
    gens = {}
    t = qc(0, 1)
    gens[17] = [(qc(0), qc(0))]
    gens[-15] = [(qc(0), qc(0))]
    gens[33] = [(qc(-14, -2), qc(-136, -24))]
    gens[-3] = [(qc(0), qc(0)), (qc(-1), qdiv(-3, qsub(t, qc(1)), qc(2)))]
    gens[-1] = [(qscale(3, t), qadd(qc(-6), qscale(3, t))), (qc(9), qc(18))]
    return gens


def curves_section():
    models = expected_models()
    gens = expected_generators()
    entries = []
    configs = (
        (17, 13, ((19, 6), (43, 19))),
        (-15, 16, ((17, 6), (19, 2))),
        (33, 18, ((17, 4), (29, 2))),
        (-3, 3, ((7, 2), (13, 6))),
        (-1, 4, ((13, 5), (17, 4))),
    )
    for D, n, good in configs:
        t = qc(0, 1)
        require(qsq(D, t) == qc(D) and all(val(D, p) == 1 for p in primes(D)),
                "squarefree radicand")
        if n in (13, 16, 18):
            if n == 13:
                s = qdiv(D, qsub(qc(1), t), qc(2))
                r = qadd(qc(3), qscale(2, s))
            elif n == 16:
                s = qdiv(D, qadd(qc(5), t), qc(2))
                r = qsub(s, qc(6))
            else:
                s = qdiv(D, qadd(qc(7), t), qc(2))
                r = qadd(qsub(qsq(D, s), s), qc(1))
            c = qmul(D, s, qsub(r, qc(1)))
            b = qmul(D, r, c)
            h = qadd(qc(6), t) if n == 18 else qc(1)
            E = [qdiv(D, qsub(qc(1), c), h),
                 qdiv(D, qneg(b), qsq(D, h)),
                 qdiv(D, qneg(b), qcube(D, h)),
                 qc(0), qc(0)]
            P = (qc(0), qc(0))
            if n == 18:
                T = (qdiv(D, qsub(t, qc(17)), qc(8)),
                     qdiv(D, qneg(qadd(qc(61), qscale(19, t))), qc(16)))
                require(equation(D, E, *T) == qc(0) and times(D, E, 2, T) is None,
                        "order 2 point")
                require(times(D, E, 9, P) is None, "order 9 point")
                P = add(D, E, P, T)
            G = [P]
        elif n == 3:
            E = [qc(0), qc(0), qc(1), qc(0), qc(0)]
            G = [(qc(0), qc(0)), (qc(-1), qdiv(D, qsub(t, qc(1)), qc(2)))]
        else:
            E = [qc(1), qc(-2), qc(0), qc(-9), qc(0)]
            G = [(qscale(3, t), qadd(qc(-6), qscale(3, t))), (qc(9), qc(18))]
        require(E == models[D], "model coefficients")
        require(G == gens[D], "generator coordinates")
        places = bad_places(D, E)
        for P in G:
            require(equation(D, E, *P) == qc(0), "generator on curve")
            require(times(D, E, n, P) is None, "generator order divides n")
            require(all(times(D, E, n // p, P) is not None for p in primes(n)),
                    "exact generator order")
        order = n
        pairing_json = None
        subgroup = None
        if len(G) == 2:
            z = pairing(D, E, G[0], G[1], n)
            expected_z = qdiv(D, qneg(qadd(qc(1), t)), qc(2)) if n == 3 else t
            require(z == expected_z, "Weil pairing value")
            if n == 3:
                require(qadd(qsq(D, z), qadd(z, qc(1))) == qc(0), "pairing cube root")
            else:
                require(qadd(qsq(D, z), qc(1)) == qc(0), "pairing fourth root")
            subgroup = {add(D, E, times(D, E, i, G[0]), times(D, E, j, G[1]))
                        for i in range(n) for j in range(n)}
            order = n * n
            require(len(subgroup) == order, "full subgroup size")
            pairing_json = qjson(z)
        bounds = []
        good_rows = []
        for p, r in good:
            require(list(primes(p)) == [p] and (r * r - D) % p == 0 and 2 * r % p,
                    "good prime data")
            require(qat(inv(D, E)[2], r) % p, "good reduction")
            count = size(D, E, p, r)
            bounds.append(count)
            good_rows.append([p, r, count])
        require(gcd(bounds[0], bounds[1]) == order, "reduction bound")
        require(bounds == EXPECTED_BOUNDS[D], "reduction counts")
        require(places == EXPECTED_PLACES[D], "bad place rows")
        p = good[0][0]
        ell = 7 if n == 16 else 5
        a = p + 1 - bounds[0]
        require(all((i * i - a * i + p) % ell for i in range(ell)), "isogeny exclusion")
        entries.append({
            "D": D,
            "order": n,
            "generators": len(G),
            "model": [qjson(coeff) for coeff in E],
            "points": [[qjson(P[0]), qjson(P[1])] for P in G],
            "good": good_rows,
            "places": [list(row) for row in places],
            "isogeny_excluded": ell,
            "pairing": pairing_json,
            "subgroup": len(subgroup) if subgroup is not None else None,
        })
    return entries


def identity_section():
    D = -3
    w = qdiv(D, qc(-1, 1), qc(2))
    v = qsq(D, w)
    points = 0
    for r in range(7):
        for s in range(7):
            for h in range(7):
                points += 1
                a = qc(r + s + h)
                b = qadd(qc(r), qadd(qmul(D, w, qc(s)), qmul(D, v, qc(h))))
                c = qadd(qc(r), qadd(qmul(D, v, qc(s)), qmul(D, w, qc(h))))
                m = qsub(qneg(qmul(D, qmul(D, a, b), c)), qc(1))
                l = qadd(qsub(qmul(D, a, b), b), qc(1))
                j = qsub(qadd(qc(1), w), b)
                N = qadd(qcube(D, l),
                         qadd(qmul(D, m, qcube(D, j)),
                              qadd(qmul(D, qsq(D, m), qcube(D, w)),
                                   qneg(qscale(3, qmul(D, qmul(D, qmul(D, m, l), j), w))))))
                f = qadd(qsub(qcube(D, qsub(qc(r), qc(1))), qc(1)),
                         qadd(qc(3 * s * h),
                              qadd(qmul(D, w, qadd(qcube(D, qc(s)), m)),
                                   qmul(D, v, qcube(D, qc(h))))))
                require(N == qscale(3, qmul(D, qmul(D, a, qsq(D, b)), f)),
                        "degree six identity")
    checks = 0
    for d in (4, 6, 12, 36, 10):
        a, b, c, e = surface(d)
        A = b // a
        n = 2 if d == 10 else 3
        require(cube(n) * a * e == theta(d) * b * c, "Kummer parameter identity")
        checks += 1
        for x in range(4):
            r, s, h = (x, x + 1, 1) if d == 10 else (-x, 2 * x - 1, 2)
            N = cube(r) + A * cube(s) + A * A * cube(h) - 3 * A * r * s * h
            require(N * c == cube(n) * (a * cube(x) + b), "norm identity")
            checks += 1
    return {"degree6_grid": points, "norm_checks": checks}


def det(M):
    if not M:
        return 1
    return sum((1 - 2 * (j % 2)) * x * det([row[:j] + row[j + 1:] for row in M[1:]])
               for j, x in enumerate(M[0]))


def rank_q(rows):
    pivots = {}
    for row in rows:
        row = {i: Fraction(x) for i, x in enumerate(row) if x}
        while row:
            i = min(row)
            if i not in pivots:
                inverse = Fraction(1, row[i])
                pivots[i] = {j: x * inverse for j, x in row.items()}
                break
            scale = row[i]
            for j, x in pivots[i].items():
                value = row.get(j, 0) - scale * x
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    return len(pivots)


def line_pair(x, y):
    if x == y:
        return -1
    return 1 if x[0] == y[0] or x[1] == y[1] else 0


def gram_matrix(lines):
    size = len(lines) + 1
    M = [[0] * size for _ in range(size)]
    M[0][0] = 3
    for j in range(len(lines)):
        M[0][j + 1] = 1
        M[j + 1][0] = 1
    for i, x in enumerate(lines):
        for j, y in enumerate(lines):
            M[i + 1][j + 1] = line_pair(x, y)
    return M


def lattice_section():
    sub0 = [(0, 0), (0, 1), (1, 0), (1, 1)]
    sub1 = [(1, 1), (1, 2), (2, 1), (2, 2)]
    spread = [(0, 0), (0, 2), (2, 0), (2, 2)]
    require(sub0 != sub1, "distinct subgrid bases")
    g0 = gram_matrix(sub0)
    g1 = gram_matrix(sub1)
    require(g0 == g1, "translation invariant Gram matrix")
    d0 = det(g0)
    d1 = det(g1)
    require(abs(d0) == 3 and abs(d1) == 3, "primitive subgrid lattices")
    d2 = det(gram_matrix(spread))

    def hvec():
        v = [0] * 10
        v[0] = 1
        return v

    def lvec(i, j):
        v = [0] * 10
        v[1 + 3 * i + j] = 1
        return v

    def combine(terms):
        v = [0] * 10
        for coeff, base in terms:
            for k in range(10):
                v[k] += coeff * base[k]
        return v

    relations = []
    for i in range(3):
        relations.append(combine([(1, lvec(i, 0)), (1, lvec(i, 1)), (1, lvec(i, 2)),
                                  (-1, hvec())]))
    for j in range(3):
        relations.append(combine([(1, lvec(0, j)), (1, lvec(1, j)), (1, lvec(2, j)),
                                  (-1, hvec())]))
    base_rank = rank_q(relations)
    require(base_rank == 5, "grid relation rank")

    def vanishes(v):
        return rank_q(relations + [v]) == base_rank

    def subv(x, y):
        return [a - b for a, b in zip(x, y)]

    def addv(x, y):
        return [a + b for a, b in zip(x, y)]

    def shift(v, rows, cols):
        out = [0] * 10
        out[0] = v[0]
        for i in range(3):
            for j in range(3):
                out[1 + 3 * ((i + rows) % 3) + ((j + cols) % 3)] = v[1 + 3 * i + j]
        return out

    R = combine([(1, lvec(0, 0)), (-1, lvec(1, 2))])
    S = combine([(1, lvec(0, 1)), (-1, lvec(1, 0))])
    require(vanishes(subv(shift(R, 1, 1), R)), "W fixes R")
    require(vanishes(subv(shift(S, 1, 1), S)), "W fixes S")
    require(vanishes(subv(shift(R, 0, 1), S)), "sigma R = S")
    require(vanishes(addv(shift(S, 0, 1), addv(R, S))), "sigma S = -R - S")
    require(rank_q(relations + [hvec(), R, S]) == base_rank + 3, "H R S independent")

    def diff_pair(u, v):
        total = 0
        for cu, iu in u:
            for cv, iv in v:
                total += cu * cv * line_pair(iu, iv)
        return total

    Rt = [(1, (0, 0)), (-1, (1, 2))]
    St = [(1, (0, 1)), (-1, (1, 0))]
    gram = [[diff_pair(Rt, Rt), diff_pair(Rt, St)],
            [diff_pair(St, Rt), diff_pair(St, St)]]
    require(gram == [[-2, 1], [1, -2]] and det(gram) == 3, "primitive rank two lattice")
    action = [[-1, -1], [1, -2]]
    require(det(action) == 3, "sigma minus one determinant")
    vdets = []
    for a in ((5, 10, 9, 12), (3, 15, 4, 10)):
        M = [[val(t, p) - val(a[0], p) for t in a[1:]] for p in (2, 3, 5)]
        d = det(M)
        require(d % 3 != 0, "independent coefficient ratios")
        vdets.append(d)
    return {"subgrid_dets": [d0, d1], "spread_det": d2, "pair_gram": gram,
            "action_det": det(action), "relation_rank": base_rank,
            "valuation_dets": vdets}


EXPECTED_DIAGONAL = {
    (5, 9, 10, 12): [[7, -2, 36], [11, 1, 133], [13, 1, 183], [17, 1, 307],
                     [19, 1, 381], [23, 1, 553], [31, -2, 900], [37, 1, 1407]],
    (3, 4, 10, 15): [[7, -2, 36], [11, 1, 133], [13, -2, 144], [17, 1, 307],
                     [19, -2, 324], [23, 1, 553], [31, 1, 993], [37, 1, 1407]],
}


def zeta_section():
    diagonal = []
    for a in ((5, 9, 10, 12), (3, 4, 10, 15)):
        b, c, d, e = a
        out = []
        for p in (7, 11, 13, 17, 19, 23, 31, 37):
            R = range(p)
            C = {cube(i) % p for i in R}
            k = sum(any((u - v * s) % p == 0 for s in C)
                    for u, v in ((b * c, d * e), (b * d, c * e), (b * e, c * d)))
            t = 1 if p % 3 == 2 else 3 * k - 2
            L = [0] * p
            for i in R:
                for j in R:
                    L[(b * cube(i) + c * cube(j)) % p] += 1
            aff = sum(L[(-d * cube(i) - e * cube(j)) % p] for i in R for j in R)
            require(aff == 1 + (p - 1) * (1 + p * p + p * t), "diagonal point count")
            out.append([p, t, 1 + p * p + p * t])
        require(out == EXPECTED_DIAGONAL[a], "diagonal count table")
        diagonal.append([list(a), out])
    coeff = [1]
    traces = []
    counts = []
    for n, M in enumerate((3, 7, 11, 19, 37, 67), 1):
        q = 1 << n
        R = range(q)

        def binmul(x, y):
            a = 0
            while y:
                if y & 1:
                    a ^= x
                x <<= 1
                if x & q:
                    x ^= M
                y >>= 1
            return a

        require(all(len({binmul(i, j) for j in R}) == q for i in range(1, q)),
                "field multiplication")
        L = [[binmul(binmul(i, i), j) for j in R] for i in R]
        N = 1
        for x in R:
            N += int(L[1][x] == 0)
            for y in R:
                N += int(L[1][x] == L[x][y])
                for z in R:
                    N += int(L[1][x] ^ L[x][y] ^ L[y][z] ^ L[z][1] == 0)
        counts.append(N)
        require((N - 1 - q * q) % q == 0, "trace integrality")
        traces.append((N - 1 - q * q) // q - 1)
        h = -sum(coeff[n - 1 - j] * traces[j] for j in range(n))
        require(h % n == 0, "Newton coefficient")
        coeff.append(h // n)
    require(counts == [11, 29, 89, 369, 1121, 4289], "cyclic cubic counts")
    require(coeff == [1, -2, 1, 0, -1, 2, -1], "cyclic zeta polynomial")
    return {"diagonal": diagonal,
            "cyclic": {"counts": counts, "traces": traces, "coeff": coeff}}


EXPECTED_LOCAL = {
    (3, 4, 10, 15): {2: [1, [1, 1, 1, 1]], 3: [1, [2, 1, 2, 0]], 5: [1, [29, 3, 4, 4]]},
    (5, 9, 10, 12): {2: [1, [5, 1, 1, 1]], 3: [1, [8, 2, 2, 2]], 5: [1, [4, 49, 4, 3]]},
}


def math_probe():
    S = box(15)
    counts, rem = census(S)
    require(counts == [2380, 2292, 2165, 2254, 2284, 2290], "census counts")
    require(rem == [(3, 4, 10, 15), (5, 9, 10, 12)], "obstructed surfaces")
    prime_list = (2, 3, 5, 7, 11, 13)
    fam1 = [(1, p, q, p * q * q) for p in prime_list for q in prime_list if p != q]
    c1, r1 = census(fam1)
    require(c1 == [30, 14, 13, 14, 14, 14] and not r1, "prime product family")
    fam2 = [(1, 2, p, 2 * p) for p in prime_list[1:]]
    c2, r2 = census(fam2)
    require(c2 == [5, 3, 3, 3, 3, 3] and not r2, "doubled family")
    values = [conductor(a) for a in S]
    require(min(values) == 27 and values.count(27) == 14, "conductor minimum")
    obstructed = [conductor(a) for a in rem]
    require(obstructed == [7873200, 70858800], "obstructed conductors")
    local_rows = []
    for a in rem:
        row = []
        for p in (2, 3, 5):
            found = local(a, p)
            require(found is not None, "local certificate exists")
            s, coords = found
            require([s, list(coords)] == EXPECTED_LOCAL[a][p], "local certificate table")
            b = [(c if c % s == 0 else cube(p) * c) // s for c in a]
            require(sum(c * cube(x) for c, x in zip(b, coords)) % cube(p) == 0,
                    "certificate equation")
            require(any(c * x % p for c, x in zip(b, coords)), "certificate unit")
            row.append([p, s, list(coords)])
        local_rows.append([list(a), row])
    return {
        "census": {"box": counts[0], "els": counts[1],
                   "insoluble": counts[0] - counts[1], "bounds": [3, 10, 30, 100],
                   "found": counts[2:], "remaining": [list(a) for a in rem]},
        "families": {"prime_product": c1, "doubled": c2},
        "conductors": {"minimum": min(values), "minimum_count": values.count(27),
                       "obstructed": obstructed},
        "local": local_rows,
        "symbols": symbol_section(),
        "identities": identity_section(),
        "lattice": lattice_section(),
        "zeta": zeta_section(),
        "torsion": curves_section(),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--math", action="store_true")
    mode.add_argument("--emit", action="store_true")
    mode.add_argument("--cases", nargs="+")
    args = parser.parse_args()
    try:
        root = audit_path(args.root, directory=True)
        audit_path(Path(__file__))
        for filename in ("README.md", "MANUSCRIPT.md", "verify_cubic_brauer_torsion.py",
                         "independent_oracle.py", "mutate_cubic_brauer_torsion.py",
                         "verify_bundle.py", "CERTIFICATES.json", "BUNDLE_RECEIPT.json",
                         "SHA256SUMS.txt"):
            candidate = root.joinpath(filename)
            try:
                os.lstat(candidate)
            except FileNotFoundError:
                continue
            except OSError as error:
                raise GuardReject("inaccessible bundle component") from error
            audit_path(candidate)
        names = args.cases or ([] if args.math or args.emit else ["CERTIFICATES.json"])
        if any(Path(name).name != name for name in names):
            raise GuardReject("certificate must be a direct child")
        paths = [audit_path(root.joinpath(name)) for name in names]
        derived = math_probe()
        if args.emit:
            sys.stdout.buffer.write(canonical(derived))
        elif args.cases:
            for path in paths:
                try:
                    certificate_probe(path, derived)
                except CertReject:
                    print("CERT-REJECT")
                else:
                    print("PASS")
        else:
            for path in paths:
                certificate_probe(path, derived)
            print("PASS")
    except (MathReject, CertReject, GuardReject) as error:
        code, label = {MathReject: (10, "MATH-REJECT"), CertReject: (11, "CERT-REJECT"),
                       GuardReject: (12, "GUARD-REJECT")}[type(error)]
        print(label, error)
        return code
    return 0


if __name__ == "__main__":
    sys.exit(main())
