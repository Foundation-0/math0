"""Independent oracle: wheel factorization, zeta-basis symbols, log-table fields."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import stat
import sys


class OracleMathError(Exception):
    pass


class OracleCertError(Exception):
    pass


class OraclePathError(Exception):
    pass


def check(condition, message):
    if not condition:
        raise OracleMathError(message)


def safe_path(original, want_dir=False):
    if ".." in original.parts:
        raise OraclePathError("parent traversal")
    absolute = Path.cwd().joinpath(original)
    for item in [absolute, *absolute.parents]:
        try:
            mode = os.lstat(item).st_mode
        except OSError as error:
            raise OraclePathError("unavailable component") from error
        wanted = stat.S_ISDIR(mode) if (item != absolute or want_dir) else stat.S_ISREG(mode)
        if not wanted:
            raise OraclePathError("unexpected component type")
    return absolute


def reject_float(token):
    raise OracleCertError("noninteger JSON number")


def compact(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def certificate_probe(path, derived):
    try:
        stream = path.read_bytes()
        document = json.loads(stream.decode("utf-8"), parse_float=reject_float,
                             parse_constant=reject_float)
        if compact(document) != stream or compact(derived) != stream:
            raise OracleCertError("certificate mismatch")
    except OracleCertError:
        raise
    except (UnicodeError, ValueError, RecursionError, OSError) as error:
        raise OracleCertError("invalid certificate") from error


def cube(x):
    return x * x * x


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def factor(n):
    n = abs(n)
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def prime_list(n):
    return sorted(factor(n))


def vp(n, p):
    check(n, "nonzero valuation argument")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def cubefree(n):
    return all(e < 3 for e in factor(n).values())


def modpow(base, exp, mod):
    result = 1 % mod
    base %= mod
    while exp:
        if exp % 2:
            result = result * base % mod
        base = base * base % mod
        exp //= 2
    return result


def coefficient_box(bound):
    coeffs = [n for n in range(1, bound + 1) if cubefree(n)]
    out = []
    for i0 in range(len(coeffs)):
        for i1 in range(i0, len(coeffs)):
            for i2 in range(i1, len(coeffs)):
                for i3 in range(i2, len(coeffs)):
                    out.append((coeffs[i0], coeffs[i1], coeffs[i2], coeffs[i3]))
    return out


def normalize(a, p, s):
    return [(c if c % s == 0 else cube(p) * c) // s for c in a]


def lift_solution(b, p, m, r):
    target = 27 if p == 3 else cube(p)
    r = list(r)
    modulus = m
    while modulus < target:
        value = sum(c * cube(x) for c, x in zip(b, r))
        check(value % modulus == 0, "lift base")
        newmod = modulus * p
        j = -1
        for i in range(4):
            if b[i] * r[i] % p != 0:
                j = i
                break
        check(j >= 0, "unit coordinate")
        if p == 3:
            found = sum(c * cube(x) for c, x in zip(b, r)) % newmod == 0
            for _ in range(p):
                if found:
                    break
                r[j] += 3
                found = sum(c * cube(x) for c, x in zip(b, r)) % newmod == 0
            check(found, "ramified lift")
        else:
            deriv = 3 * b[j] * r[j] * r[j] % p
            check(deriv != 0, "unit derivative")
            step = (-(value // modulus) * modpow(deriv, p - 2, p)) % p
            r[j] += step * modulus
            check(sum(c * cube(x) for c, x in zip(b, r)) % newmod == 0, "newton lift")
        modulus = newmod
    return tuple(r)


def local_solution(a, p):
    m = 9 if p == 3 else p
    cubes = [cube(i) % m for i in range(p)]
    for s in (1, p, p * p):
        b = normalize(a, p, s)
        left = {}
        for x0 in range(p):
            c0 = b[0] * cubes[x0] % m
            u0 = b[0] * x0 % p != 0
            for x1 in range(p):
                key = (c0 + b[1] * cubes[x1]) % m
                unit = u0 or b[1] * x1 % p != 0
                left.setdefault(key, []).append((x0, x1, unit))
        for x2 in range(p):
            c2 = b[2] * cubes[x2] % m
            u2 = b[2] * x2 % p != 0
            for x3 in range(p):
                need = (-c2 - b[3] * cubes[x3]) % m
                for x0, x1, u01 in left.get(need, ()):
                    if u01 or u2 or b[3] * x3 % p != 0:
                        return s, lift_solution(b, p, m, (x0, x1, x2, x3))
    return None


def everywhere_local(a):
    n = 3 * a[0] * a[1] * a[2] * a[3]
    return all(local_solution(a, p) is not None for p in prime_list(n))


def search_point(a, H):
    b, c, d, e = a
    r = range(-H, H + 1)
    right = {}
    for z in r:
        for w in r:
            if z or w:
                right.setdefault(-d * cube(z) - e * cube(w), (z, w))
    for x in r:
        for y in r:
            k = b * cube(x) + c * cube(y)
            hit = right.get(k)
            if hit is not None:
                return x, y, hit[0], hit[1]
            if k == 0 and (x or y):
                return x, y, 0, 0
    return None


def is_point(a, P):
    return any(P) and sum(c * cube(x) for c, x in zip(a, P)) == 0


def run_census(tuples):
    soluble = [a for a in tuples if everywhere_local(a)]
    counts = [len(tuples), len(soluble)]
    remaining = soluble
    for H in (3, 10, 30, 100):
        still = []
        for a in remaining:
            P = search_point(a, H)
            if P is None:
                still.append(a)
            else:
                check(is_point(a, P) and max(abs(v) for v in P) <= H, "witness check")
        remaining = still
        counts.append(len(soluble) - len(remaining))
    return counts, remaining


def artin_conductor(a):
    b, c, d, e = a
    total = 1
    for num, den in ((b * c, d * e), (b * d, c * e), (b * e, c * d)):
        u = 1
        v = 1
        for p, ex in factor(num * den * den).items():
            r = ex % 3
            if r == 1:
                u *= p
            elif r == 2:
                v *= p
        total *= u * u * v * v * (3 if (u * u - v * v) % 9 == 0 else 27)
    return total


# Cyclotomic arithmetic in the basis 1, zeta, with zeta^2 = -zeta - 1.
def zmul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def zmulmod(x, y, mod):
    a, b = x
    c, d = y
    return (a * c - b * d) % mod, (a * d + b * c - b * d) % mod


_ZETA = (0, 1)
_VUNIT = (1, -3)
_WUNIT = (-2, -6)


def unit_classes():
    table = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                x = (1, 0)
                for base, n in ((_ZETA, a), (_VUNIT, b), (_WUNIT, c)):
                    for _ in range(n):
                        x = zmulmod(x, base, 9)
                for sign in (1, -1):
                    key = (sign * x[0] % 9, sign * x[1] % 9)
                    table[key] = (a, b, c)
    check(len(table) == 54, "unit class count")
    return table


_CLASSES = {}


def class_table():
    if "units" not in _CLASSES:
        _CLASSES["units"] = unit_classes()
    return _CLASSES["units"]


def cube_class(x):
    a, b = x
    check(a or b, "nonzero element")
    v = 0
    while (a + b) % 3 == 0:
        a, b = (2 * a - b) // 3, (a + b) // 3
        v += 1
    table = class_table()
    key = (a % 9, b % 9)
    check(key in table, "unit residue")
    return (v,) + table[key]


def wild_symbol(x, y):
    i, a, b, c = cube_class(x)
    j, d, e, f = cube_class(y)
    return (2 * (i * f - c * j) + a * e - b * d) % 3


def tame_symbol(x, y, p, root=None):
    split = p % 3 == 1
    check(p != 3 and split == (root is not None), "place data")
    if split:
        check((root * root + root + 1) % p == 0, "zeta root")

        def valuation(u):
            a, b = u
            check(a or b, "nonzero")
            i = 0
            s = root
            m = p
            while (a + b * s) % m == 0:
                nxt = None
                for cand in range(s, s + p * m, m):
                    if (cand * cand + cand + 1) % (m * p) == 0:
                        nxt = cand
                        break
                check(nxt is not None, "root hike")
                s = nxt
                m *= p
                i += 1
            return i, (a + b * s) // (m // p) % p

        i, u = valuation(x)
        j, v = valuation(y)
        t = modpow(v, i % 3, p) * modpow(u, (-j) % 3, p) % p
        target = modpow(t, (p - 1) // 3, p)
        roots = [1, root, root * root % p]
        check(target in roots, "symbol root")
        return roots.index(target)

    def valuation(u):
        a, b = u
        check(a or b, "nonzero")
        i = 0
        while a % p == 0 and b % p == 0:
            a //= p
            b //= p
            i += 1
        return i, (a % p, b % p)

    def fmul(x1, y1):
        return ((x1[0] * y1[0] - x1[1] * y1[1]) % p,
                (x1[0] * y1[1] + x1[1] * y1[0] - x1[1] * y1[1]) % p)

    def fpow(z, n):
        result = (1, 0)
        while n:
            if n % 2:
                result = fmul(result, z)
            z = fmul(z, z)
            n //= 2
        return result

    i, u = valuation(x)
    j, v = valuation(y)
    q = p * p
    t = fmul(fpow(v, i % 3), fpow(u, (-j) % 3))
    target = fpow(t, (q - 1) // 3)
    roots = [(1, 0), (0, 1), (p - 1, p - 1)]
    check(target in roots, "symbol root")
    return roots.index(target)


def working_surface(d):
    return (3, 15, 4, d) if d == 10 else (5, 10, 9, d)


def kappa(d):
    return 4 if d == 10 else 3 * d // 2


def eval_form(d, x, y, z, t):
    if d == 10:
        A, r, s, h, Z = 5, x, x + y, y, 2 * z
    else:
        A, r, s, h, Z = 2, -x, 2 * x - y, 2 * y, 3 * z
    p0 = cube(r - Z) - cube(Z) + 3 * A * Z * s * h - A * A * cube(h)
    p1 = A * (cube(s) + kappa(d) * cube(t)) - A * A * cube(h)
    return p0, p1


EXPECTED_SUMS = {4: [0, 1, 2], 6: [0, 1, 2], 12: [1], 36: [0], 10: [1]}
EXPECTED_COUNTS = {
    4: {(1, 0): 1458, (1, 1): 1458, (1, 2): 1458},
    6: {(3, 0): 729, (3, 1): 729, (3, 2): 729},
    12: {(3, 1): 2187},
    36: {(1, 0): 2187},
    10: {(1, 0): 2187},
}


def brauer_row(d):
    a = working_surface(d)
    check(everywhere_local(a), "ELS surface")
    Y = (kappa(d), 0)
    if d in (4, 12, 36, 10):
        b, c, e, f = a
        vals = set()
        for t in range(8):
            for z in range(8):
                for y in range(8):
                    for x in range(8):
                        if ((x | y | z | t) % 2 == 1
                                and (b * cube(x) + c * cube(y)
                                     + e * cube(z) + f * cube(t)) % 8 == 0):
                            check(x % 2 == 1 and (y if d == 10 else z) % 2 == 1, "parity")
                            R = eval_form(d, x, y, z, t)
                            check(R[0] % 2 == 1 or R[1] % 2 == 1, "unit form")
                            vals.add(tame_symbol(R, Y, 2))
        check(vals == {1 if d == 10 else 0}, "image at 2")
    else:
        check(Y[0] % 2 == 1, "odd parameter")
        vals = {0}
    check(Y[0] % 5 != 0, "unit at 5")
    b, c, e, f = a
    for t in range(9):
        for z in range(9):
            for y in range(9):
                for x in range(9):
                    if ((x % 3 or y % 3 or z % 3 or t % 3)
                            and (b * cube(x) + c * cube(y)
                                 + e * cube(z) + f * cube(t)) % 27 == 0):
                        check(t % 3 != 0, "unit t")
                        if d == 36:
                            check(x % 3 == 0 and y % 3 == 0, "rescaling")
    counts = {}
    src = (15, 30, 1, 4) if d == 36 else a
    bb, cc, dd, ee = src
    cubes = [cube(i) % 243 for i in range(81)]
    table = {}
    for y in range(81):
        cy = cc * cubes[y] % 243
        for z in range(81):
            key = (cy + dd * cubes[z]) % 243
            table.setdefault(key, []).append((y, z))
    h = 3 if d == 36 else 1
    for x in range(81):
        need = (-bb * cubes[x] - ee) % 243
        for y, z in table.get(need, ()):
            if bb * x % 3 == 0 and cc * y % 3 == 0 and dd * z % 3 == 0:
                continue
            R = eval_form(d, h * x, h * y, z, 1)
            check(R[0] % cube(h) == 0 and R[1] % cube(h) == 0, "divisibility")
            R = (R[0] // cube(h), R[1] // cube(h))
            v = cube_class(R)[0]
            check(v + 4 <= 8, "precision")
            key = (v, wild_symbol(R, Y))
            counts[key] = counts.get(key, 0) + 1
    sums = sorted({(i + j) % 3 for i in vals for v, j in counts})
    check(sums == EXPECTED_SUMS[d], "adelic sums")
    check(counts == EXPECTED_COUNTS[d], "class counts")
    return [d, list(a), sorted(vals),
            [[k[0], k[1], counts[k]] for k in sorted(counts)], sums]


def symbol_section():
    check(cube_class((2, -1)) == (0, 2, 2, 0), "class of 1+pi")
    check(cube_class((-1, 1)) == (1, 0, 0, 0), "class of -pi")
    check(cube_class((3, -2)) == (0, 1, 0, 2), "class of 1+2pi")
    check(cube_class((-2, 2)) == (1, 0, 1, 1), "class of -2pi")
    grid = 0
    for a in range(-9, 10):
        for b in range(-9, 10):
            if b != 0 or a not in (0, 1):
                grid += 1
                check(wild_symbol((a, b), (1 - a, -b)) == 0, "wild Steinberg")
                for p, root in ((2, None), (5, None), (7, 4), (7, 2)):
                    check(tame_symbol((a, b), (1 - a, -b), p, root) == 0, "tame Steinberg")
    rows = [brauer_row(d) for d in (4, 6, 12, 36, 10)]
    switches = []
    for d, P in ((4, (1, 0, -1, 1)), (6, (1, 1, -1, -1)), (36, (-3, -6, -1, 4))):
        a = working_surface(d)
        check(is_point(a, P), "switch witness")
        R = eval_form(d, *P)
        check(wild_symbol(R, (kappa(d), 0)) == 0, "switch symbol")
        switches.append([d, list(a), list(P)])
    switched = (5, 9, 10, 36)
    check(is_point(switched, (-3, -1, -6, 4)), "switched witness")
    switches.append([36, list(switched), [-3, -1, -6, 4]])
    cube_classes = [[[1, 1], list(cube_class((2, -1)))],
                    [[0, -1], list(cube_class((-1, 1)))],
                    [[1, 2], list(cube_class((3, -2)))],
                    [[0, -2], list(cube_class((-2, 2)))]]
    return {"unit_classes": len(class_table()), "cube_classes": cube_classes,
            "steinberg_grid": grid, "brauer": rows, "switches": switches}


# Quadratic field arithmetic in the basis 1, t with t^2 = D, over Fraction.
def kconst(a, b=0):
    return (Fraction(a), Fraction(b))


def kadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def kneg(x):
    return (-x[0], -x[1])


def ksub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def kmul(D, x, y):
    return (x[0] * y[0] + D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def ksquare(D, x):
    return kmul(D, x, x)


def kcube(D, x):
    return kmul(D, kmul(D, x, x), x)


def kscale(n, x):
    return (n * x[0], n * x[1])


def knorm(D, x):
    return x[0] * x[0] - D * x[1] * x[1]


def kdiv(D, x, y):
    n = knorm(D, y)
    z = kmul(D, x, (y[0], -y[1]))
    return (Fraction(z[0], n), Fraction(z[1], n))


def reduce_int(z, r):
    value = z[0] + r * z[1]
    check(value.denominator == 1, "integral reduction")
    return int(value)


def encode_q(x):
    return [[x[0].numerator, x[0].denominator], [x[1].numerator, x[1].denominator]]


def curve_invariants(D, E):
    a1, a2, a3, a4, a6 = E
    b2 = kadd(ksquare(D, a1), kscale(4, a2))
    b4 = kadd(kmul(D, a1, a3), kscale(2, a4))
    b6 = kadd(ksquare(D, a3), kscale(4, a6))
    b8 = kdiv(D, ksub(kmul(D, b2, b6), ksquare(D, b4)), kconst(4))
    c4 = ksub(ksquare(D, b2), kscale(24, b4))
    c6 = kadd(kneg(kcube(D, b2)), kadd(kscale(36, kmul(D, b2, b4)), kscale(-216, b6)))
    disc = kadd(kneg(kmul(D, ksquare(D, b2), b8)),
                kadd(kneg(kscale(8, kcube(D, b4))),
                     kadd(kneg(kscale(27, ksquare(D, b6))),
                          kscale(9, kmul(D, kmul(D, b2, b4), b6)))))
    return c4, c6, disc, b6, b8


def curve_eq(D, E, x, y):
    a1, a2, a3, a4, a6 = E
    lhs = kadd(ksquare(D, y), kmul(D, kadd(kmul(D, a1, x), a3), y))
    rhs = kadd(kcube(D, x), kadd(kmul(D, a2, ksquare(D, x)),
                                 kadd(kmul(D, a4, x), a6)))
    return ksub(lhs, rhs)


def curve_add(D, E, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = E
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and kadd(kadd(y1, y2), kadd(kmul(D, a1, x1), a3)) == kconst(0):
        return None
    if x1 == x2:
        num = ksub(kadd(kscale(3, ksquare(D, x1)),
                        kadd(kscale(2, kmul(D, a2, x1)), a4)), kmul(D, a1, y1))
        den = kadd(kscale(2, y1), kadd(kmul(D, a1, x1), a3))
        lam = kdiv(D, num, den)
    else:
        lam = kdiv(D, ksub(y2, y1), ksub(x2, x1))
    mu = ksub(y1, kmul(D, lam, x1))
    x3 = ksub(ksub(kadd(ksquare(D, lam), kmul(D, a1, lam)), a2), kadd(x1, x2))
    y3 = kneg(kadd(kadd(kmul(D, lam, x3), mu), kadd(kmul(D, a1, x3), a3)))
    check(curve_eq(D, E, x3, y3) == kconst(0), "addition closure")
    return x3, y3


def curve_mul(D, E, n, P):
    result = None
    for _ in range(n):
        result = curve_add(D, E, result, P)
    return result


def weil_pairing(D, E, P, Q, n):
    a1, a2, a3, a4, a6 = E

    def helper(A, B):
        x, y = A
        u, v = B
        num = ksub(kadd(kscale(3, ksquare(D, x)),
                        kadd(kscale(2, kmul(D, a2, x)), a4)), kmul(D, a1, y))
        den = kadd(kscale(2, y), kadd(kmul(D, a1, x), a3))
        lam = kdiv(D, num, den)
        line = ksub(ksub(v, y), kmul(D, lam, ksub(u, x)))
        if n == 3:
            return line
        double = curve_add(D, E, A, A)
        return kdiv(D, ksquare(D, line), ksub(u, double[0]))

    sign = kconst(-1) if n == 3 else kconst(1)
    return kmul(D, sign, kdiv(D, helper(P, Q), helper(Q, P)))


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = modpow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def count_points(D, E, p, r):
    coeffs = [reduce_int(z, r) % p for z in E]
    a1, a2, a3, a4, a6 = coeffs
    if p == 2:
        total = 1
        for x in range(2):
            for y in range(2):
                if (y * y + (a1 * x + a3) * y
                        - x * x * x - a2 * x * x - a4 * x - a6) % 2 == 0:
                    total += 1
        return total
    total = 1 + p
    for x in range(p):
        disc = ((a1 * x + a3) * (a1 * x + a3)
                + 4 * (x * x * x + a2 * x * x + a4 * x + a6)) % p
        total += legendre(disc, p)
    return total


def additive_row(D, E, disc, N):
    t = kconst(0, 1)
    L = [kconst(0), kconst(-3), t, kconst(3), kconst(0)]
    check(disc == kconst(-27) and N == 729, "discriminant")
    check(curve_invariants(D, L)[:3] == curve_invariants(D, E)[:3], "invariants")
    shift = kdiv(D, ksub(t, kconst(1)), kconst(2))
    for x in range(4):
        for y in range(3):
            check(curve_eq(D, E, kconst(x - 1), kadd(kconst(y), shift))
                  == curve_eq(D, L, kconst(x), kconst(y)), "translation")
    b6, b8 = curve_invariants(D, L)[3:]
    check(b8 == kconst(0) and b6 == kconst(-3), "b invariants")
    vdisc = vp(N, 3)
    vb6 = vp(abs(int(knorm(D, b6))), 3)
    check(vdisc == 6 and vdisc < 12 and vb6 == 2 and L[4] == kconst(0), "type IV data")
    a3 = kdiv(D, L[2], t)
    a6 = kdiv(D, kneg(L[4]), ksquare(D, t))
    c1 = reduce_int(a3, 0)
    c0 = reduce_int(a6, 0)
    check(c1 == 1 and c0 == 0, "component polynomial")
    roots = sum(1 for i in range(3) if (i * i + c1 * i + c0) % 3 == 0)
    check(roots == 2, "component roots")
    tam = 1 + roots
    check(tam == 3, "Tamagawa")
    return [(3, 0, "IV", tam)]


def bad_rows(D, E):
    c4, c6, disc, b6, b8 = curve_invariants(D, E)
    check(ksub(kcube(D, c4), ksquare(D, c6)) == kscale(1728, disc), "invariant relation")
    nd = knorm(D, disc)
    check(nd.denominator == 1 and nd != 0, "integral discriminant")
    N = abs(int(nd))
    if D == -3:
        return additive_row(D, E, disc, N)
    nc4 = knorm(D, c4)
    nc6 = knorm(D, c6)
    check(nc4.denominator == 1 and nc6.denominator == 1, "integral c-invariants")
    check(gcd(abs(int(nc4)), N) == 1, "multiplicative only")
    found = []
    for p in prime_list(N):
        V = vp(N, p)
        check(p != 2 or D % 8 == 1, "radicand mod 8")
        if p == 2:
            def poly(r):
                return r * r - r + (1 - D) // 4
        else:
            def poly(r):
                return r * r - D
        roots = [r for r in range(p) if poly(r) % p == 0]
        if not roots:
            check(V % 2 == 0, "inert parity")
            split = legendre(int(nc6), p) == 1
            found.append((p, None, V // 2, split))
        for r in roots:
            s = r
            n = V
            if len(roots) == 2:
                m = p
                for _ in range(V):
                    nxt = None
                    for cand in range(s, s + m * p, m):
                        if poly(cand) % (m * p) == 0:
                            nxt = cand
                            break
                    check(nxt is not None, "root lift")
                    s = nxt
                    m *= p
                n = vp(reduce_int(disc, 2 * s - 1 if p == 2 else s) % m, p)
            if n == 0:
                continue
            if p == 2:
                split = count_points(D, E, 2, 1) == 2
            else:
                split = legendre(-reduce_int(c6, r) % p, p) == 1
            found.append((p, r, n, split))
    out = []
    for p, r, n, split in found:
        if split:
            out.append((p, r, "I" + str(n), n))
        else:
            out.append((p, r, "nsI" + str(n), 2 - n % 2))
    out.sort(key=lambda row: (row[0], -1 if row[1] is None else row[1]))
    return out


EXPECTED_BOUNDS = {17: [13, 52], -15: [16, 16], 33: [18, 36], -3: [9, 9], -1: [16, 16]}
EXPECTED_PLACES = {
    17: [(2, 0, "I13", 13), (2, 1, "I13", 13), (5, None, "nsI1", 1)],
    -15: [(2, 0, "I16", 16), (2, 1, "I16", 16), (3, 0, "I8", 8), (5, 0, "I4", 4),
          (7, None, "I1", 1)],
    33: [(2, 0, "I9", 9), (2, 1, "I18", 18)],
    -3: [(3, 0, "IV", 3)],
    -1: [(3, None, "I4", 4), (5, 2, "I4", 4), (5, 3, "I4", 4)],
}


def model_of(D):
    if D == 17:
        return [kconst(-9, 2), kconst(-74, 18), kconst(-74, 18), kconst(0), kconst(0)]
    if D == -15:
        return [kconst(16, 1), kconst(-60, 4), kconst(-60, 4), kconst(0), kconst(0)]
    if D == 33:
        return [kconst(-7, -2), kconst(-27, -5), kconst(1, -1), kconst(0), kconst(0)]
    if D == -3:
        return [kconst(0), kconst(0), kconst(1), kconst(0), kconst(0)]
    return [kconst(1), kconst(-2), kconst(0), kconst(-9), kconst(0)]


def generators_of(D):
    t = kconst(0, 1)
    if D == 17 or D == -15:
        return [(kconst(0), kconst(0))]
    if D == 33:
        return [(kconst(-14, -2), kconst(-136, -24))]
    if D == -3:
        return [(kconst(0), kconst(0)),
                (kconst(-1), kdiv(D, ksub(t, kconst(1)), kconst(2)))]
    return [(kscale(3, t), kadd(kconst(-6), kscale(3, t))), (kconst(9), kconst(18))]


def curves_section():
    entries = []
    specs = (
        (17, 13, ((19, 6), (43, 19))),
        (-15, 16, ((17, 6), (19, 2))),
        (33, 18, ((17, 4), (29, 2))),
        (-3, 3, ((7, 2), (13, 6))),
        (-1, 4, ((13, 5), (17, 4))),
    )
    for D, n, good in specs:
        t = kconst(0, 1)
        check(ksquare(D, t) == kconst(D)
              and all(vp(D, p) == 1 for p in factor(D)), "radicand")
        E = model_of(D)
        G = generators_of(D)
        rows = bad_rows(D, E)
        for P in G:
            check(curve_eq(D, E, *P) == kconst(0), "generator on curve")
            check(curve_mul(D, E, n, P) is None, "order divides n")
            check(all(curve_mul(D, E, n // p, P) is not None for p in factor(n)),
                  "exact order")
        order = n
        pairing_json = None
        subgroup = None
        if len(G) == 2:
            z = weil_pairing(D, E, G[0], G[1], n)
            want = kdiv(D, kneg(kadd(kconst(1), t)), kconst(2)) if n == 3 else t
            check(z == want, "pairing value")
            if n == 3:
                check(kadd(ksquare(D, z), kadd(z, kconst(1))) == kconst(0), "cube root")
            else:
                check(kadd(ksquare(D, z), kconst(1)) == kconst(0), "fourth root")
            seen = {None: True}
            stack = [None]
            while stack:
                cur = stack.pop()
                for P in G:
                    nxt = curve_add(D, E, cur, P)
                    if nxt not in seen:
                        seen[nxt] = True
                        stack.append(nxt)
            subgroup = len(seen)
            order = n * n
            check(subgroup == order, "subgroup size")
            pairing_json = encode_q(z)
        bounds = []
        good_rows = []
        for p, r in good:
            check(len(factor(p)) == 1 and (r * r - D) % p == 0 and 2 * r % p != 0,
                  "prime data")
            check(reduce_int(curve_invariants(D, E)[2], r) % p != 0, "good reduction")
            cnt = count_points(D, E, p, r)
            bounds.append(cnt)
            good_rows.append([p, r, cnt])
        check(gcd(bounds[0], bounds[1]) == order, "bound gcd")
        check(bounds == EXPECTED_BOUNDS[D], "bounds")
        check(rows == EXPECTED_PLACES[D], "places")
        p0 = good[0][0]
        ell = 7 if n == 16 else 5
        ap = p0 + 1 - bounds[0]
        check(all((i * i - ap * i + p0) % ell != 0 for i in range(ell)), "isogeny edge")
        entries.append({
            "D": D,
            "order": n,
            "generators": len(G),
            "model": [encode_q(coeff) for coeff in E],
            "points": [[encode_q(P[0]), encode_q(P[1])] for P in G],
            "good": good_rows,
            "places": [list(row) for row in rows],
            "isogeny_excluded": ell,
            "pairing": pairing_json,
            "subgroup": subgroup,
        })
    return entries


def fconst(a, b=0):
    return (Fraction(a), Fraction(b))


def fadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def fneg(x):
    return (-x[0], -x[1])


def fsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def fmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def fscale(n, x):
    return (n * x[0], n * x[1])


def fpow(x, n):
    result = (Fraction(1), Fraction(0))
    while n:
        if n % 2:
            result = fmul(result, x)
        x = fmul(x, x)
        n //= 2
    return result


def identity_section():
    w = (Fraction(0), Fraction(1))
    v = fmul(w, w)
    points = 0
    for r in range(-3, 4):
        for s in range(-3, 4):
            for h in range(-3, 4):
                points += 1
                a = fconst(r + s + h)
                b = fadd(fconst(r), fadd(fmul(w, fconst(s)), fmul(v, fconst(h))))
                c = fadd(fconst(r), fadd(fmul(v, fconst(s)), fmul(w, fconst(h))))
                m = fsub(fneg(fmul(fmul(a, b), c)), fconst(1))
                l = fadd(fsub(fmul(a, b), b), fconst(1))
                j = fsub(fadd(fconst(1), w), b)
                N = fadd(fpow(l, 3),
                         fadd(fmul(m, fpow(j, 3)),
                              fadd(fmul(fpow(m, 2), fpow(w, 3)),
                                   fneg(fscale(3, fmul(fmul(fmul(m, l), j), w))))))
                f = fadd(fsub(fpow(fsub(fconst(r), fconst(1)), 3), fconst(1)),
                         fadd(fconst(3 * s * h),
                              fadd(fmul(w, fadd(fconst(cube(s)), m)),
                                   fmul(v, fconst(cube(h))))))
                check(N == fscale(3, fmul(fmul(a, fpow(b, 2)), f)), "degree six identity")
    checks = 0
    for d in (4, 6, 12, 36, 10):
        a, b, c, e = working_surface(d)
        A = b // a
        n = 2 if d == 10 else 3
        check(cube(n) * a * e == kappa(d) * b * c, "parameter identity")
        checks += 1
        for x in range(4):
            if d == 10:
                r, s, h = x, x + 1, 1
            else:
                r, s, h = -x, 2 * x - 1, 2
            N = cube(r) + A * cube(s) + A * A * cube(h) - 3 * A * r * s * h
            check(N * c == cube(n) * (a * cube(x) + b), "norm identity")
            checks += 1
    return {"degree6_grid": points, "norm_checks": checks}


def rank_of(rows):
    mat = [[Fraction(x) for x in row] for row in rows]
    ncols = len(mat[0]) if mat else 0
    rank = 0
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        lead = mat[r][c]
        mat[r] = [Fraction(x, lead) for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                scale = mat[i][c]
                mat[i] = [x - scale * y for x, y in zip(mat[i], mat[r])]
        r += 1
        rank += 1
        if r == len(mat):
            break
    return rank


def determinant(M):
    n = len(M)
    if n == 0:
        return 1
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def lattice_section():
    def grid_gram(indices):
        n = len(indices)
        M = [[0] * (n + 1) for _ in range(n + 1)]
        M[0][0] = 3
        for j in range(n):
            M[0][j + 1] = 1
            M[j + 1][0] = 1
        for i in range(n):
            for j in range(n):
                x, y = indices[i], indices[j]
                if x == y:
                    M[i + 1][j + 1] = -1
                elif x[0] == y[0] or x[1] == y[1]:
                    M[i + 1][j + 1] = 1
        return M

    base_a = [(0, 0), (0, 1), (1, 0), (1, 1)]
    base_b = [(1, 1), (1, 2), (2, 1), (2, 2)]
    base_c = [(0, 0), (0, 2), (2, 0), (2, 2)]
    check(base_a != base_b, "distinct bases")
    Ga = grid_gram(base_a)
    Gb = grid_gram(base_b)
    check(Ga == Gb, "translation invariance")
    da = determinant(Ga)
    db = determinant(Gb)
    check(abs(da) == 3 and abs(db) == 3, "subgrid determinants")
    dc = determinant(grid_gram(base_c))

    def hvec():
        return {0: 1}

    def lvec(i, j):
        return {1 + 3 * i + j: 1}

    def combine(terms):
        out = {}
        for coeff, base in terms:
            for k, val in base.items():
                out[k] = out.get(k, 0) + coeff * val
        return out

    def dense(v):
        return [v.get(k, 0) for k in range(10)]

    relations = []
    for i in range(3):
        relations.append(dense(combine([(1, lvec(i, 0)), (1, lvec(i, 1)),
                                        (1, lvec(i, 2)), (-1, hvec())])))
    for j in range(3):
        relations.append(dense(combine([(1, lvec(0, j)), (1, lvec(1, j)),
                                        (1, lvec(2, j)), (-1, hvec())])))
    base_rank = rank_of(relations)
    check(base_rank == 5, "relation rank")

    def in_span(v):
        return rank_of(relations + [dense(v)]) == base_rank

    def vsub(x, y):
        out = dict(x)
        for k, val in y.items():
            out[k] = out.get(k, 0) - val
        return {k: val for k, val in out.items() if val}

    def vadd(x, y):
        out = dict(x)
        for k, val in y.items():
            out[k] = out.get(k, 0) + val
        return {k: val for k, val in out.items() if val}

    def shift(v, di, dj):
        out = {}
        for k, val in v.items():
            if k == 0:
                out[0] = val
            else:
                idx = k - 1
                out[1 + 3 * ((idx // 3 + di) % 3) + ((idx % 3 + dj) % 3)] = val
        return out

    R = combine([(1, lvec(0, 0)), (-1, lvec(1, 2))])
    S = combine([(1, lvec(0, 1)), (-1, lvec(1, 0))])
    check(in_span(vsub(shift(R, 1, 1), R)), "W fixes R")
    check(in_span(vsub(shift(S, 1, 1), S)), "W fixes S")
    check(in_span(vsub(shift(R, 0, 1), S)), "sigma R = S")
    check(in_span(vadd(shift(S, 0, 1), vadd(R, S))), "sigma S = -R - S")
    check(rank_of(relations + [dense(hvec()), dense(R), dense(S)]) == base_rank + 3,
          "independence")

    def ipair(x, y):
        if x == y:
            return -1
        return 1 if (x[0] == y[0] or x[1] == y[1]) else 0

    def dgram(u, v):
        total = 0
        for cu, iu in u:
            for cv, iv in v:
                total += cu * cv * ipair(iu, iv)
        return total

    Rt = [(1, (0, 0)), (-1, (1, 2))]
    St = [(1, (0, 1)), (-1, (1, 0))]
    gram = [[dgram(Rt, Rt), dgram(Rt, St)], [dgram(St, Rt), dgram(St, St)]]
    check(gram == [[-2, 1], [1, -2]], "pair gram")
    check(determinant(gram) == 3, "pair determinant")
    action = [[-1, -1], [1, -2]]
    check(determinant(action) == 3, "action determinant")
    vdets = []
    for a in ((5, 10, 9, 12), (3, 15, 4, 10)):
        M = [[vp(t, p) - vp(a[0], p) for t in a[1:]] for p in (2, 3, 5)]
        d = determinant(M)
        check(d % 3 != 0, "ratio independence")
        vdets.append(d)
    return {"subgrid_dets": [da, db], "spread_det": dc, "pair_gram": gram,
            "action_det": determinant(action), "relation_rank": base_rank,
            "valuation_dets": vdets}


EXPECTED_DIAGONAL = {
    (5, 9, 10, 12): [[7, -2, 36], [11, 1, 133], [13, 1, 183], [17, 1, 307],
                     [19, 1, 381], [23, 1, 553], [31, -2, 900], [37, 1, 1407]],
    (3, 4, 10, 15): [[7, -2, 36], [11, 1, 133], [13, -2, 144], [17, 1, 307],
                     [19, -2, 324], [23, 1, 553], [31, 1, 993], [37, 1, 1407]],
}


def mulmod(x, y, poly, n):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if (x >> n) & 1:
            x ^= poly
    return result & ((1 << n) - 1)


def build_field(n):
    q = 1 << n
    for poly in range((1 << n) | 1, 1 << (n + 1), 2):
        exp = [1]
        log = {1: 0}
        x = 1
        for k in range(1, q):
            x = mulmod(x, 2, poly, n)
            if x == 0 or x in log:
                break
            log[x] = k
            exp.append(x)
        if len(log) == q - 1:
            return poly, exp, log
    check(False, "no irreducible polynomial")


def zeta_section():
    diagonal = []
    for a in ((5, 9, 10, 12), (3, 4, 10, 15)):
        b, c, d, e = a
        out = []
        for p in (7, 11, 13, 17, 19, 23, 31, 37):
            if p % 3 == 2:
                t = 1
            else:
                k = 0
                for u, v in ((b * c, d * e), (b * d, c * e), (b * e, c * d)):
                    ratio = u * modpow(v, p - 2, p) % p
                    if modpow(ratio, (p - 1) // 3, p) == 1:
                        k += 1
                t = 3 * k - 2
            left = sorted((b * cube(i) + c * cube(j)) % p
                          for i in range(p) for j in range(p))
            right = sorted((-d * cube(i) - e * cube(j)) % p
                           for i in range(p) for j in range(p))
            aff = 0
            i = 0
            j = 0
            while i < len(left) and j < len(right):
                if left[i] < right[j]:
                    i += 1
                elif left[i] > right[j]:
                    j += 1
                else:
                    value = left[i]
                    ci = 0
                    while i < len(left) and left[i] == value:
                        ci += 1
                        i += 1
                    cj = 0
                    while j < len(right) and right[j] == value:
                        cj += 1
                        j += 1
                    aff += ci * cj
            check(aff == 1 + (p - 1) * (1 + p * p + p * t), "affine count")
            out.append([p, t, 1 + p * p + p * t])
        check(out == EXPECTED_DIAGONAL[a], "diagonal table")
        diagonal.append([list(a), out])
    coeff = [1]
    traces = []
    counts = []
    for n in range(1, 7):
        q = 1 << n
        poly, exp, log = build_field(n)

        def fmul(x, y):
            if x == 0 or y == 0:
                return 0
            return exp[(log[x] + log[y]) % (q - 1)]

        for g in range(1, q):
            check(len({fmul(g, h) for h in range(q)}) == q, "field permutation")
        total = 2
        for x2 in range(q):
            for x3 in range(q):
                if x2 ^ fmul(fmul(x2, x2), x3) == 0:
                    total += 1
        for x1 in range(q):
            for x2 in range(q):
                for x3 in range(q):
                    if (x1 ^ fmul(fmul(x1, x1), x2)
                            ^ fmul(fmul(x2, x2), x3) ^ fmul(x3, x3)) == 0:
                        total += 1
        counts.append(total)
        check((total - 1 - q * q) % q == 0, "trace divisibility")
        traces.append((total - 1 - q * q) // q - 1)
        h = -sum(coeff[n - 1 - j] * traces[j] for j in range(n))
        check(h % n == 0, "Newton divisibility")
        coeff.append(h // n)
    check(counts == [11, 29, 89, 369, 1121, 4289], "cyclic counts")
    check(coeff == [1, -2, 1, 0, -1, 2, -1], "zeta polynomial")
    return {"diagonal": diagonal,
            "cyclic": {"counts": counts, "traces": traces, "coeff": coeff}}


EXPECTED_LOCAL = {
    (3, 4, 10, 15): {2: [1, [1, 1, 1, 1]], 3: [1, [2, 1, 2, 0]], 5: [1, [29, 3, 4, 4]]},
    (5, 9, 10, 12): {2: [1, [5, 1, 1, 1]], 3: [1, [8, 2, 2, 2]], 5: [1, [4, 49, 4, 3]]},
}


def local_rows():
    rows = []
    for a in ((3, 4, 10, 15), (5, 9, 10, 12)):
        check(everywhere_local(a), "ELS surface")
        row = []
        for p in (2, 3, 5):
            s, coords = EXPECTED_LOCAL[a][p]
            b = normalize(a, p, s)
            check(sum(c * cube(x) for c, x in zip(b, coords)) % cube(p) == 0,
                  "certificate equation")
            check(any(c * x % p for c, x in zip(b, coords)), "certificate unit")
            check(local_solution(a, p) is not None, "solver agreement")
            row.append([p, s, list(coords)])
        rows.append([list(a), row])
    return rows


def math_probe():
    tuples = coefficient_box(15)
    counts, rem = run_census(tuples)
    check(counts == [2380, 2292, 2165, 2254, 2284, 2290], "census counts")
    check(rem == [(3, 4, 10, 15), (5, 9, 10, 12)], "obstructed surfaces")
    primes6 = (2, 3, 5, 7, 11, 13)
    fam1 = [(1, p, q, p * q * q) for p in primes6 for q in primes6 if p != q]
    c1, r1 = run_census(fam1)
    check(c1 == [30, 14, 13, 14, 14, 14] and not r1, "prime product family")
    fam2 = [(1, 2, p, 2 * p) for p in primes6[1:]]
    c2, r2 = run_census(fam2)
    check(c2 == [5, 3, 3, 3, 3, 3] and not r2, "doubled family")
    values = [artin_conductor(a) for a in tuples]
    check(min(values) == 27 and values.count(27) == 14, "conductor minimum")
    obstructed = [artin_conductor(a) for a in rem]
    check(obstructed == [7873200, 70858800], "obstructed conductors")
    return {
        "census": {"box": counts[0], "els": counts[1],
                   "insoluble": counts[0] - counts[1], "bounds": [3, 10, 30, 100],
                   "found": counts[2:], "remaining": [list(a) for a in rem]},
        "families": {"prime_product": c1, "doubled": c2},
        "conductors": {"minimum": min(values), "minimum_count": values.count(27),
                       "obstructed": obstructed},
        "local": local_rows(),
        "symbols": symbol_section(),
        "identities": identity_section(),
        "lattice": lattice_section(),
        "zeta": zeta_section(),
        "torsion": curves_section(),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--math", action="store_true")
    group.add_argument("--emit", action="store_true")
    group.add_argument("--cases", nargs="+")
    args = parser.parse_args()
    try:
        root = safe_path(args.root, True)
        safe_path(Path(__file__))
        for name in ("README.md", "MANUSCRIPT.md", "verify_cubic_brauer_torsion.py",
                     "independent_oracle.py", "mutate_cubic_brauer_torsion.py",
                     "verify_bundle.py", "CERTIFICATES.json", "BUNDLE_RECEIPT.json",
                     "SHA256SUMS.txt"):
            candidate = root.joinpath(name)
            try:
                os.lstat(candidate)
            except FileNotFoundError:
                continue
            except OSError as error:
                raise OraclePathError("inaccessible component") from error
            safe_path(candidate)
        if args.cases:
            requested = args.cases
        elif args.math or args.emit:
            requested = []
        else:
            requested = ["CERTIFICATES.json"]
        for name in requested:
            if Path(name).name != name:
                raise OraclePathError("direct child required")
        targets = [safe_path(root.joinpath(name)) for name in requested]
        observed = math_probe()
        if args.emit:
            sys.stdout.buffer.write(compact(observed))
        elif args.cases:
            for target in targets:
                try:
                    certificate_probe(target, observed)
                except OracleCertError:
                    print("CERT-REJECT")
                else:
                    print("PASS")
        else:
            for target in targets:
                certificate_probe(target, observed)
            print("PASS")
    except OracleMathError as error:
        print("MATH-REJECT", error)
        return 10
    except OracleCertError as error:
        print("CERT-REJECT", error)
        return 11
    except OraclePathError as error:
        print("GUARD-REJECT", error)
        return 12
    return 0


if __name__ == "__main__":
    sys.exit(main())
