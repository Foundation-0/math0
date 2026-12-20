#!/usr/bin/env python3
"""Exact finite probes of inverse maps and their obstructions. No sampling at runtime."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import isqrt, prod


checks = 0


def check(ok, label, *case):
    global checks
    if not ok:
        raise ArithmeticError(label, *case)
    checks += 1


def table(n, entry):
    return tuple(tuple(Q(entry(i, j)) for j in range(n)) for i in range(n))


def eye(n):
    return table(n, lambda i, j: int(i == j))


def tr(a):
    return tuple(zip(*a))


def add(a, b, k=1):
    return table(len(a), lambda i, j: a[i][j] + k * b[i][j])


def scale(k, a):
    return table(len(a), lambda i, j: k * a[i][j])


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in tr(b)) for row in a)


def det(a):
    return sum((-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
               * prod(a[i][j] for i, j in enumerate(p)) for p in permutations(range(len(a))))


def inverse(a):
    n = len(a)
    rows = [list(map(Q, x+y)) for x, y in zip(a, eye(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if rows[i][j]), None)
        if p is None:
            return None
        rows[p], rows[j] = rows[j], rows[p]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    return tuple(tuple(r[n:]) for r in rows)


def cayley(a):
    unit = eye(len(a))
    b = add(unit, a)
    inv = inverse(b)
    check((inv is None) == (det(b) == 0), "pole iff determinant", a)
    if inv is None:
        return None
    result = mul(add(unit, a, -1), inv)
    check(mul(add(unit, result), b) == scale(2, unit), "inverse denominator", a)
    return result


def stereographic(v):
    r = sum(x*x for x in v)
    return (Q(1-r, 1+r),) + tuple(Q(2*x, 1+r) for x in v)


def project(u):
    return None if u[0] == -1 else tuple(Q(x, 1+u[0]) for x in u[1:])


def rotation(q):
    a, b, c, d = q
    s = sum(x*x for x in q)
    return scale(Q(1, s), ((s-2*(c*c+d*d), 2*(b*c-a*d), 2*(b*d+a*c)),
                           (2*(b*c+a*d), s-2*(b*b+d*d), 2*(c*d-a*b)),
                           (2*(b*d-a*c), 2*(c*d+a*b), s-2*(b*b+c*c))))


def skew(v):
    a, b, c = v
    return ((0, -c, b), (c, 0, -a), (-b, a, 0))


def orthogonal(a):
    unit = eye(len(a))
    check(mul(tr(a), a) == unit and det(a) == 1, "proper rotation", a)
    b = cayley(a)
    if b is not None:
        check(tr(b) == scale(-1, b) and cayley(b) == a, "skew inverse", a)
    return b


def rotations():
    for t in (Q(i, j) for j in range(1, 6) for i in range(-12, 13)):
        x, y = stereographic((t,))
        check(x*x+y*y == 1 and project((x, y)) == (t,), "circle", t)
        check(orthogonal(((x, y), (-y, x))) == ((0, -t), (t, 0)), "SO2", t)
    check(orthogonal(scale(-1, eye(2))) is None, "SO2 pole")
    check(project((-1, 0, 0, 0)) is None and rotation((-1, 0, 0, 0)) == eye(3), "spin pole")
    for v in product(map(Q, range(-2, 3)), repeat=3):
        q = stereographic(v)
        check(sum(x*x for x in q) == 1 and project(q) == v, "SU2", v)
        check(cayley(skew(v)) == rotation((1,) + tuple(-x for x in v)), "Rodrigues", v)
    for q in product(range(-2, 3), repeat=4):
        if any(q):
            r = rotation(q)
            check(r == rotation(tuple(-x for x in q)), "double cover", q)
            b = orthogonal(r)
            check(det(add(eye(3), r)) == Q(8*q[0]**2, sum(x*x for x in q)), "SO3 pole", q)
            expected = None if not q[0] else skew(tuple(Q(-x, q[0]) for x in q[1:]))
            check(b == expected, "SO3 chart", q)
    # Enumerate unit points independently of the forward map.
    for n in (2, 4):
        for w in product(range(-4, 5), repeat=n):
            norm = sum(x*x for x in w)
            d = isqrt(norm)
            if not d or d*d != norm:
                continue
            q = tuple(Q(x, d) for x in w)
            v = project(q)
            check((v is None) == (q[0] == -1), "reverse pole", q)
            if v is not None:
                check(stereographic(v) == q, "reverse lift", q)
    for n in (1, 2, 10, 10000):
        x, y = stereographic((n,))
        check(1+x == Q(2, 1+n*n) and project((x, y)) == (n,), "pole approach")
    print("circle, SU2, SO2, SO3 | spin -1 maps to I, scalar-zero spin maps to pi")


def complex_block(a, b):
    # Realification of A+iB, transposition represents adjoint.
    n = len(a)
    return table(2*n, lambda i, j: (a if i//n == j//n else b)[i%n][j%n]
                 * (-1 if i < n <= j else 1))


def gauss(x, y):
    return complex_block(((x,),), ((y,),))


def scattering():
    unit = eye(2)
    for a, b in product(range(-6, 7), repeat=2):
        x, y = Q(a, 5), Q(b, 5)
        s = gauss(x, y)
        if x*x+y*y <= 1:
            adm = cayley(s)
            check((adm is None) == (x == -1), "admittance pole", s)
            if adm is not None:
                check(adm[0][0] == (1-x*x-y*y)/((1+x)**2+y*y) >= 0 and cayley(adm) == s,
                      "disk inverse", s)
        if x >= 0:
            z = s
            scat = scale(-1, cayley(z))
            check(cayley(scale(-1, scat)) == z and cayley(scat) == inverse(z), "Z and Y", z)
            check(add(unit, mul(tr(scat), scat), -1) == scale(4*x/((x+1)**2+y*y), unit),
                  "passivity", z)
    check(cayley(unit) == scale(0, unit) and cayley(scale(-1, unit)) is None, "port endpoints")
    # Boundary of the contraction ball need not be unitary.
    boundary = ((1, 0), (0, 0))
    check(cayley(boundary) == ((0, 0), (0, 1)) and mul(tr(boundary), boundary) != unit,
          "partial loss")
    for a, b, c, h in product(range(-1, 2), range(-1, 2), range(-1, 2), range(3)):
        z = complex_block(((h, 0), (0, 0)), ((a, b), (b, c)))
        s = scale(-1, cayley(z))
        w = add(eye(4), z)
        defect = add(eye(4), mul(tr(s), s), -1)
        check(mul(mul(tr(w), defect), w) == scale(2, add(z, tr(z))), "defect congruence", z)
        check(cayley(scale(-1, s)) == z and cayley(s) == inverse(z), "two ports", z)
        check((defect == scale(0, w)) == (h == 0), "lossless iff", z)
        y = cayley(s)
        if y is not None:
            t = add(eye(4), s)
            check(mul(mul(tr(t), add(y, tr(y))), t) == scale(2, defect), "Y accretive", s)
    print("Gaussian rationals | Z=0 gives S=-I, Y undefined; S=I gives Y=0, Z undefined")


def root(x):
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    r = Q(a, b)
    return r if r*r == x else None


def fisher():
    for n in (2, 3, 4):
        for v in product(range(4), repeat=n-1):
            x = tuple(map(abs, stereographic(v)))
            p = tuple(a*a for a in x)
            check(sum(p) == 1 and tuple(map(root, p)) == x, "square map", x)
            if min(p):
                u = (1, -1) + (0,)*(n-2)
                dx = [Q(a, 2*b) for a, b in zip(u, x)]
                check(sum(a*b for a, b in zip(dx, x)) == 0 and
                      4*sum(t*t for t in dx) == sum(Q(a*a, b) for a, b in zip(u, p)),
                      "pullback", p)
    check(root(Q(1, 2)) is None, "rational nonsurjectivity")
    for i, j in product(range(1, 8), repeat=2):
        if i+j >= 9:
            continue
        p = (Q(i, 9), Q(j, 9), Q(9-i-j, 9))
        h = table(2, lambda a, b: int(a == b)/p[a] + 1/p[2])
        g = table(2, lambda a, b: p[a]*(int(a == b)-p[b]))
        check(mul(g, h) == eye(2), "dual Hessian", p)
        # A_i=H^{-1} d_i H. Differentiate H^{-1}H=I. Fourth derivatives cancel.
        a, b = [mul(g, table(2, lambda r, s: 1/p[2]**2 - int(r == s == k)/p[k]**2))
                for k in range(2)]
        bracket = add(mul(a, b), mul(b, a), -1)
        for t in (Q(0), Q(1), Q(1, 2)):
            curvature = add(scale(-t, bracket), scale(t*t, bracket))
            target = table(2, lambda r, s: t*(1-t)*(int(r == 0)*h[1][s]-int(r == 1)*h[0][s]))
            check(curvature == target, "dual and symmetric curvature", p, t)
        mid = [(x+Q(1, 3))/2 for x in p]
        check(sum(mid) == 1 and all(x > 0 for x in mid) and
              2*sum(abs(x-y) for x, y in zip(mid, p)) == sum(abs(x-Q(1, 3)) for x in p),
              "affine mixture and TV")
    for n in (2, 3, 4):
        for a in product(range(10), repeat=n):
            if sum(a) != 9:
                continue
            p = tuple(Q(x, 9) for x in a)
            r = tuple(map(root, p))
            check((None not in r) == all(isqrt(x)**2 == x for x in a), "rational image", a)
            if None not in r:
                check(tuple(x*x for x in r) == p, "simplex inverse", a)
    # Zero-sum tangent plane with TV norm.
    def tv2(v):
        return Q(sum(map(abs, v)), 2)**2
    check(tv2((1, 1, -2))+tv2((1, -1, 0)) != 2*(tv2((1, 0, -1))+tv2((0, 1, -1))),
          "TV tangent parallelogram")
    print("simplex | square image, pullback, dual Hessians, curvature 0,0,1/4; 1/2 has no rational root")


def padic(x, p):
    if not x:
        return Q(0)
    a, b = x.numerator, x.denominator
    size = Q(1)
    while a % p == 0:
        a //= p
        size /= p
    while b % p == 0:
        b //= p
        size *= p
    return size


def order():
    # C generated by (1,0),(1,2). Dual extreme rays are coordinate functionals in this basis.
    for x, y in product(range(-8, 9), repeat=2):
        a, b = x-Q(y, 2), Q(y, 2)
        check((a+b, 2*b) == (x, y), "basis inverse")
        fs = (2*x-y, y)
        check((min(fs) >= 0) == (min(a, b) >= 0), "closed cone")
        check((min(fs) > 0) == (min(a, b) > 0), "strict separation")
        if min(fs) < 0:
            f = (lambda u, v: v) if y < 0 else (lambda u, v: 2*u-v)
            check(f(x, y) < 0 <= min(f(1, 0), f(1, 2)), "separator")
    check(2*1-3 < 0 < 3, "omitted test accepts (1,3)")
    for bits in product((0, 1), repeat=9):
        diag = [1-bits[3*i+i] for i in range(3)]
        check(all(diag != list(bits[3*i:3*i+3]) for i in range(3)), "finite diagonal")
    for p in (2, 3, 5, 7):
        vals = sorted({Q(i, d) for i in range(-8, 9) for d in (1, p, p*p)})
        for x, y in product(vals, repeat=2):
            a, b, c = (padic(t, p) for t in (x, y, x+y))
            check(c <= max(a, b) and (a == b or c == max(a, b)), "strong triangle", x, y, p)
            check(padic(x*y, p) == a*b, "multiplicative")
        check(padic(Q(p), p) < 1 and padic(Q(1, p), p) == p, "valuation orientation")
    print("order | oblique cone, 512 diagonal tables, p=2,3,5,7")


def arithmetic():
    for m in range(2, 13):
        d = m*m+1
        n = d*m
        def cn(x, mod):
            return min(x % mod, (-x) % mod)
        def lengths(j, mod):
            return [cn(j*c, mod) for c in (1, m, m*m)]
        rows = []
        for j in range(1, n):
            a, b = j % m, j % d
            check((d*a-m*m*b) % n == j, "CRT reconstruction", j, m)
            v = lengths(j, n)
            w = lengths(a, m)+lengths(b, d)
            rows.append((max(v), sum(x*x for x in v), max(w), sum(x*x for x in w), bool(a and b)))
        check(min(r[0] for r in rows) == m*m, "cyclic minimum", m)
        if m == 6:
            minima = tuple(min(col) for col in list(zip(*rows))[:4])
            both = tuple(min(col) for col in list(zip(*(r for r in rows if r[-1])))[2:4])
            check(minima == (36, 1333, 1, 1) and both == (6, 39), "product norm change")
    g = ((2, 1), (1, 3))
    for a, b, c, d in product(range(-2, 3), repeat=4):
        m = ((a, b), (c, d))
        check(det(mul(mul(tr(m), g), m)) == det(m)**2*det(g), "index squared", m)
    for k in range(1, 10):
        m = ((k, 0), (0, 1))
        h = mul(mul(tr(m), g), m)
        check(Q(h[0][1]**2, h[0][0]*h[1][1]) == Q(1, 6) and det(h) == 5*k*k, "lost index")
        c0, c1, c2 = 2*k, 3*k, 5*k
        check((Q(c1, c0), Q(2*c2, c0)-Q(c1, c0)**2) == (Q(3, 2), Q(11, 4)), "jet quotient")
        x = (3*k, 4*k)
        length = isqrt(sum(t*t for t in x))
        u = tuple(Q(t, length) for t in x)
        check(u == (Q(3, 5), Q(4, 5)) and tuple(length*t for t in u) == x, "radial lift")
    print("CRT | cyclic 36,1333 product 1,1 both 6,39; Gram | correlation^2=1/6 det=5k^2")


def residues():
    for a, b, c, d in product(range(-3, 4), repeat=4):
        x, y = (a, b), (c, d)
        def defect(f):
            return f((a+c, b+d))+f((a-c, b-d))-2*(f(x)+f(y))
        check(defect(lambda z: sum(u*u for u in z)) == 0, "parallelogram")
        if (a, b, c, d) == (1, 0, 0, 1):
            check(defect(lambda z: sum(map(abs, z))**2) == 4, "taxicab")
            check(defect(lambda z: max(map(abs, z))**2) == -2, "sup")
    def lorentz(v):
        return sum(v)**2 - sum(a*a for a in v)
    check([lorentz(z) for z in ((1, 1, 1), (1, -1, 0), (1, 0, 0))] == [6, -2, 0],
          "indefinite")
    for a, b in product(range(-5, 6), repeat=2):
        check(-lorentz((a, -a-2*b, b)) == 2*((a+b)**2+b*b), "primitive negativity")
    def moments(xs, ws):
        mu = sum(x*w for x, w in zip(xs, ws))
        var = sum(w*(x-mu)**2 for x, w in zip(xs, ws))
        check(var == sum(w*v*(x-y)**2 for w, x in zip(ws, xs) for v, y in zip(ws, xs))/2,
              "variance pair identity")
        return mu, var, sum(w*(x-mu)**3 for x, w in zip(xs, ws))
    check(moments((-1, 1), (Q(1, 2),)*2) == (0, 1, 0), "symmetric")
    check(moments((-1, 0, 2), (Q(1, 3), Q(1, 2), Q(1, 6))) == (0, 1, 1), "skew")
    print("residues | parallelogram 0,4,-2; signature +--; equal variance, third 0 vs 1")


def charges():
    # Interior point at the origin. Use genuine Euclidean distances 3,4,5.
    pts = ((3, 0), (0, 4), (-3, -4))
    r = (3, 4, 5)
    check(all(x*x+y*y == z*z for (x, y), z in zip(pts, r)), "distances")
    def force(s):
        return tuple(sum(w*v[j] for w, v in zip(s, pts)) for j in range(2))
    for k in range(1, 11):
        q = tuple(k*t**3 for t in r)
        s = tuple(Q(x, t**3) for x, t in zip(q, r))
        mu = tuple(y/sum(s) for y in s)
        check(force(s) == (0, 0) and mu == (Q(1, 3),)*3 and sum(s) == 3*k, "equilibrium")
        check(tuple(sum(s)*u*t**3 for u, t in zip(mu, r)) == q, "charge lift")
        check(force(tuple(Q(x, t**3) for x, t in zip(q, (3, 4, 7)))) != (0, 0), "metric swap")
    for s in product(range(1, 8), repeat=3):
        check((force(s) == (0, 0)) == (s[0] == s[1] == s[2]), "only barycentric")
    print("charges | k*(27,64,125) balanced; taxicab substitution fails")


if __name__ == "__main__":
    for suite in (rotations, scattering, fisher, order, arithmetic, residues, charges):
        suite()
    print("PASS checks=%d" % checks)
