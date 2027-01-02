#!/usr/bin/env python3
"""Exact finite challenges to Siege B1. No report, network or prior output is read.

Infinite arguments in the report have finite tests of their steps, not decision
procedures for their conclusions. Each mutation must be rejected by a witness.
"""
from collections import Counter
from decimal import Decimal as D, FloatOperation, getcontext
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations, product
import json
from math import factorial, gcd
from functools import reduce

getcontext().prec = 50
getcontext().traps[FloatOperation] = True
counts = Counter()
mutations = []


def check(label, result):
    if not result:
        raise RuntimeError("failed " + label)
    counts[label.split()[0]] += 1


def reject(label, mutant_holds):
    if mutant_holds or label in mutations:
        raise RuntimeError("survived or duplicate mutation " + label)
    mutations.append(label)


def val(x, p=5):
    if not x:
        raise ValueError("use support for zero")
    num, den = abs(x.numerator), x.denominator
    depth = 0
    while num % p == 0:
        num //= p
        depth += 1
    while den % p == 0:
        den //= p
        depth -= 1
    return depth


def mat(rows):
    return tuple(tuple(row) for row in rows)


def tr(a):
    return tuple(zip(*a))


def mul(a, *rest):
    for b in rest:
        columns = tr(b)
        a = mat([sum(x*y for x, y in zip(row, col, strict=True))
                 for col in columns] for row in a)
    return a


def diag(*v):
    return mat([x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v))


def det(a):
    if not a:
        return 1
    return sum((-1)**i*x*det(tuple(r[:i]+r[i+1:] for r in a[1:]))
               for i, x in enumerate(a[0]) if x)


def unit(n, entries=()):
    m = [list(r) for r in diag(*([1]*n))]
    for i, j, x in entries:
        m[i][j] = x
    return mat(m)


def inverse_u(a):
    n = len(a)
    b = [list(r) for r in unit(n)]
    for i in reversed(range(n)):
        for j in range(i+1, n):
            b[i][j] = -sum(a[i][k]*b[k][j] for k in range(i+1, j+1))
    return mat(b)


def conj(a, v):
    return mul(diag(*v), a, diag(*(F(1, x) for x in v)))


def sp(a, b, c, d):
    return ((1, a, b, d), (0, 1, c, b-a*c), (0, 0, 1, -a), (0, 0, 0, 1))


def gl3(b, c, d):
    return ((1, b, d), (0, 1, c), (0, 0, 1))


def ratios(g):
    a, b, c = g[0][1], g[1][2], g[2][3]
    return F(a*b, g[0][2]), F(b*c, g[1][3]), F(a*b*c, g[0][3])


OM = ((0, 0, 0, 1), (0, 0, 1, 0), (0, -1, 0, 0), (-1, 0, 0, 0))
SW = ((1, -1), (1, 1), (0, 2), (2, 0))


def split(g):
    t = [r[i] for i, r in enumerate(g)]
    return mul(g, diag(*(F(1, x) for x in t))), t


def test_cups():
    # Several actual group elements, including nontrivial character twists.
    a = sp(1, 4, 2, 3)
    b = sp(3, -2, -1, 2)
    words = (a, b, mul(a, b), inverse_u(a), mul(b, diag(2, 3, F(1, 3), F(1, 2))))
    for g, h in product(words, repeat=2):
        x, t = split(g)
        y, _ = split(h)
        z, _ = split(mul(g, h))
        ty = conj(y, t)
        for i, j in combinations(range(4), 2):
            cup = sum(x[i][l]*ty[l][j] for l in range(i+1, j))
            check("A1 twisted cup", ty[i][j]-z[i][j]+x[i][j] == -cup)
    def obstruction(g, h):
        x, t = split(g)
        y = conj(split(h)[0], t)
        return x[0][1]*y[1][3]+x[0][2]*y[2][3]
    for g, h, k in product(words[:2] + words[-1:], repeat=3):
        check("A1 closed top", F(g[0][0], g[3][3])*obstruction(h, k)
              - obstruction(mul(g, h), k) + obstruction(g, mul(h, k))
              - obstruction(g, h) == 0)
    reject("A1 drop second cup", obstruction(a, b) == a[0][1]*b[1][3])
    h = gl3(4, 0, 0)
    moved = mul(h, gl3(1, 1, 1), inverse_u(h))
    check("A1 shear", moved == gl3(1, 1, 5))
    reject("A1 splitting invariant", val(moved[0][2]) == 0)
    # A simultaneous pivot on two generators cannot be chosen independently.
    def shape(gs):
        return tuple(tuple(F(r[i][j], gs[0][i][j]) for r in gs)
                     for i, j in combinations(range(4), 2))
    v = (2, 3, 4, 5)
    check("A1 shape", shape((a, b)) == shape((conj(a, v), conj(b, v))))
    reject("A1 independent pivots", shape((a, b)) == shape((a, conj(b, v))))


def forest(n, edges, zs, p):
    # Multiplicative finite field test. Solve for the vertex weights by BFS.
    t = {}
    for root in range(n):
        if root in t:
            continue
        t[root] = 1
        stack = [root]
        while stack:
            v = stack.pop()
            for (i, j), z in zip(edges, zs, strict=True):
                if v == i and j not in t:
                    t[j] = t[i]*z % p
                    stack.append(j)
                if v == j and i not in t:
                    t[i] = t[j]*pow(z, -1, p) % p
                    stack.append(i)
    return tuple(z*t[i]*pow(t[j], -1, p) % p
                 for (i, j), z in zip(edges, zs, strict=True))


def orbit_checks():
    # Partition by direct action on every support. Check orbit counts separately.
    p = 5
    units = range(1, p)
    for n in (3, 4):
        edges = tuple(combinations(range(n), 2))
        for length in range(len(edges)+1):
            for support in combinations(edges, length):
                blocks = [{i} for i in range(n)]
                for i, j in support:
                    x, y = (next(s for s in blocks if u in s) for u in (i, j))
                    if x != y:
                        x.update(y)
                        blocks.remove(y)
                factors = {tuple(t[i]*pow(t[j], -1, p) % p for i, j in support)
                           for t in product(units, repeat=n)}
                seen, labels = set(), set()
                for base in product(units, repeat=length):
                    if base in seen:
                        continue
                    key = forest(n, support, base, p)
                    check("A2 separate", key not in labels)
                    labels.add(key)
                    for f in factors:
                        z = tuple(x*y % p for x, y in zip(base, f, strict=True))
                        check("A2 preserve", key == forest(n, support, z, p))
                        seen.add(z)
                check("A2 quotient", len(labels) == 4**(length-n+len(blocks)))
                check("A2 coverage", len(seen) == 4**length)
    for length in range(5):
        for idx in combinations(range(4), length):
            rows = [SW[i] for i in idx]
            d1 = gcd(*(a for r in rows for a in r))
            minors = [a*d-b*c for (a, b), (c, d) in combinations(rows, 2)]
            d2 = gcd(*minors)//d1 if minors else 0
            expected = (0, 0) if not rows else (
                (1 if idx[0] < 2 else 2, 0) if length == 1
                else (2 if idx == (2, 3) else 1, 2))
            check("A3 Smith", (d1, d2) == expected)
            for modulus in (4, 5, 6):
                image = {tuple((i*a+j*b) % modulus for a, b in rows)
                         for i, j in product(range(modulus), repeat=2)}
                size = modulus**length//len(image)
                count = modulus**(length-min(2, length))
                for d in (d1, d2):
                    if d:
                        count *= gcd(d, modulus)
                check("A3 cyclic depth", size == count)
    def key(z):
        a, b, c, d = z
        return b*pow(a*c, -1, p) % p, d*pow(a*a*c, -1, p) % p, pow(c, 2, p)
    labels = set()
    for z in product(units, repeat=4):
        a, b, c, d = z
        labels.add(key(z))
        for s, t in product(units, repeat=2):
            w = (s, t, pow(t, -1, p), pow(s, -1, p))
            actual = mat([x % p for x in r] for r in
                         mul(diag(*w), sp(*z), diag(*(pow(x, -1, p) for x in w))))
            A, B, C, E = (x*pow(s, u, p)*pow(t, v, p) % p
                          for x, (u, v) in zip(z, SW, strict=True))
            check("A3 action", actual == mat([x % p for x in row] for row in sp(A, B, C, E))
                  and key(z) == key((A, B, C, E)))
    check("A3 dense", len(labels) == 2*4**2)
    reject("A3 erase unit class", key((1, 2, 1, 1)) == key((1, 4, 2, 2)))
    reject("A3 erase parity", any(2*t % 6 == 1 for t in range(6)))
    g = gl3(5**3, 5**4, 5**2)
    h = sp(2, 3, 5, 7)
    signs = set()
    for shift in product((-5, 0, 5), repeat=4):
        scale = tuple(F(5)**r for r in shift)
        gg, hh = conj(g, scale[:3]), conj(h, scale)
        signs.add(val(gg[0][1]))
        check("A2 depth", val(gg[0][1])+val(gg[1][2])-val(gg[0][2]) == 5)
        check("A2 ratios", ratios(hh) == ratios(h) and
              F(hh[0][2]*hh[2][3], hh[0][3]) == ratios(hh)[2]/ratios(hh)[0])
    check("A2 cross zero", min(signs) < 0 < max(signs))
    fake = mat([2*x if (i, j) == (0, 3) else x for j, x in enumerate(r)]
               for i, r in enumerate(h))
    check("A2 equal depths", tuple(map(val, ratios(fake))) == tuple(map(val, ratios(h))))
    reject("A2 erase units or third chord", ratios(fake) == ratios(h))


def integral(g):
    return all(x.denominator % 5 for row in g for x in row)


def apartment():
    for z in product((-2, 0, 1, 2), repeat=4):
        g = sp(*z)
        check("A3 form", mul(tr(g), OM, g) == OM and mul(g, inverse_u(g)) == unit(4))
    bad = mat([4 if (i, j) == (1, 3) else x for j, x in enumerate(r)]
              for i, r in enumerate(sp(1, 4, 2, 3)))
    reject("A3 omit ac", mul(tr(bad), OM, bad) == OM)
    shears = (unit(2, ((0, 1, 1),)), unit(2, ((0, 1, F(1, 5)),)))
    check("A4 quotient", split(shears[0])[1] == split(shears[1])[1])
    reject("A4 ambient blind", integral(shears[0]) == integral(shears[1]))
    odd, corner = sp(5**5, 5**5, 5**5, 5**3), sp(5**4, 5**4, 5**4, 5**6)

    def fixed(g, u, v):
        return integral(conj(g, [F(5)**(-i) for i in (u, v, -v, -u)]))
    moved = conj(odd, [F(5)**i for i in (2, -1, 1, -2)])
    for u, v in product(range(-6, 7), repeat=2):
        check("A4 corner inequalities", fixed(corner, u, v) ==
              (u-v <= 4 and 2*v <= 4 and u+v <= 4 and 2*u <= 6))
        check("A4 odd inequalities", fixed(odd, u, v) ==
              (u-v <= 5 and 2*v <= 5 and u+v <= 5 and 2*u <= 3))
        check("A4 translate", fixed(moved, u+2, v-1) == fixed(odd, u, v))
    walls = [(1, -1, 4), (0, 2, 4), (1, 1, 4), (2, 0, 6)]
    vertices = set()
    for (a, b, c), (d, e, f) in combinations(walls, 2):
        disc = a*e-d*b
        if disc:
            u, v = F(c*e-b*f, disc), F(a*f-c*d, disc)
            if all(i*u+j*v <= l for i, j, l in walls):
                vertices.add((u, v))
    check("A4 real intersections", vertices == {(3, -1), (3, 1), (2, 2)})
    reject("A4 only two tips", len(vertices) <= 2)
    ex = (2, 0, 0, -1)
    dual = tuple(-i for i in reversed(ex))
    check("A4 para", integral(conj(odd, tuple(F(5)**(-i) for i in ex))) and
          dual == (1, 0, 0, -2) and all(0 <= a-b <= 1 for a, b in zip(ex, dual)))
    check("A4 index", 5**(sum(ex)-sum(dual)) == 25 and fixed(odd, 1, 0))
    reject("A4 round up", fixed(odd, 2, 0))
    # In U(1,1,1,125) the sum of the two short bounds limits 2*m1 to 0.
    reject("A4 always active", val(125) <= val(1)+val(1))
    columns = [(0, 0, 0, 1)]
    for _ in range(3):
        columns.append(tr(mul(odd, tr((columns[-1],))))[0])
    basis = tr(columns)
    gram = mul(tr(basis), OM, basis)
    vmin = min(val(x) for r in gram for x in r if x)
    check("A4 Gram", (val(det(basis)), vmin, val(det(gram))) == (30, 3, 60))
    reject("A4 homothety saves cyclic", val(det(gram))-4*vmin <= 4)


def cyc_mul(a, b):
    # Z[zeta_5] basis 1,z,z^2,z^3, reduce z^4 and use z^5=1.
    c = [0]*5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i+j) % 5] += x*y
    return tuple(x-c[4] for x in c[:4])


def cyc_add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def cyc_pow(a, n):
    return reduce(cyc_mul, [a]*n, (1, 0, 0, 0))


def frob(a):
    z2 = (0, 0, 1, 0)
    return reduce(cyc_add, [tuple(c*x for x in cyc_pow(z2, i))
                            for i, c in enumerate(a)])


def lower_to_swan(sizes, codims):
    return sum((F(s, sizes[0])*c for s, c in zip(sizes[1:], codims[1:], strict=True)), F(0))


def wild():
    one, z = (1, 0, 0, 0), (0, 1, 0, 0)
    check("A5 unramified", [pow(2, i, 5) for i in range(5)] == [1, 2, 4, 3, 1])
    denom = cyc_add(z, cyc_pow(z, 4))
    t = next(a for a in product(range(-2, 3), repeat=4) if cyc_mul(a, denom) == z)
    h = tuple(2*x-y for x, y in zip(t, one))
    check("A5 unit", tuple(x % 2 for x in h) == one)
    check("A5 involution", cyc_add(t, frob(frob(t))) == one and
          cyc_add(h, frob(frob(h))) == (0,)*4)
    # In theta=h*alpha+delta*h*t compare the alpha and delta coefficients.
    hh = frob(frob(h))
    check("A5 fixed theta", tuple(-x for x in hh) == h and
          cyc_add(h, cyc_mul(hh, frob(frob(t)))) == cyc_mul(h, t))
    R = ((0, -1), (1, 0))
    rots = [unit(2)]
    for _ in range(4):
        rots.append(mul(rots[-1], R))
    check("A5 C4", rots[2] == diag(-1, -1) and rots[4] == rots[0])
    kernel = {(i, j) for i, j in product(range(4), range(2))
              if rots[(i+2*j) % 4] == rots[0]}
    check("A5 kernel", kernel == {(0, 0), (2, 1)})
    depths = []
    for g in rots[1:3]:
        diff = mat([x-int(i == j) for j, x in enumerate(row)] for i, row in enumerate(g))
        depths.append(min(val(x, 2) for row in diff for x in row if x))
        check("A5 fixed dimension", det(diff) != 0)
    check("A5 depth", depths == [0, 1])
    # Spheres via kernels of primitive linear forms modulo 2^n, up to units.
    fixed = []
    total = 1
    for n in range(1, 7):
        m = 2**n
        forms = [(1, i) for i in range(m)] + [(i, 1) for i in range(0, m, 2)]
        total += len(forms)
        if n == 3:
            check("A5 ball", total == 22)
        def stable(g, form):
            a, b = form
            image = mul((form,), g)[0]
            return (image[0]*b-image[1]*a) % m == 0
        for form in forms:
            if stable(R, form):
                fixed.append((n, form))
            check("A5 central tree", stable(rots[2], form))
    check("A5 edge", fixed == [(1, (1, 1))])
    reject("A5 vertex only", not fixed)
    swans = {}
    for e, short in product((1, 25), (False, True)):
        terms = [2*e+1] + ([2] if short else [])
        check("A5 parity", len({j % 2 for j in terms}) == len(terms))
        threshold = min(terms)
        sizes = [1+int(threshold >= i+1) for i in range(2*e+3)]
        codim = [2 if size == 2 else 0 for size in sizes]
        swans[e, short] = lower_to_swan(sizes, codim)
        upper = sum(F(s, sizes[0]) for s in sizes[1:threshold])
        check("A5 break", upper == threshold-1 and sizes[threshold] == 1)
        reject("A5 include inertia "+str((e, short)), sum(codim) == swans[e, short])
    check("A5 Swan", [swans[e, s] for e in (1, 25) for s in (True, False)] == [2, 4, 2, 100])
    reject("A5 target depth determines Swan", swans[25, True] == swans[25, False])
    for e in (2, 4):
        for coefficients in product(range(1, 6), repeat=e-1):
            derivative = [e*(val(i, 2)+a)+i-1
                          for i, a in enumerate(coefficients+(0,), 1)]
            check("A5 derivative", len({x % e for x in derivative}) == e and
                  min(derivative) <= e*val(e, 2)+e-1)
        for a, b in product(range(12), repeat=2):
            if (a and e < 4) or 3*a+b > e*val(e, 2):
                continue
            sizes = [e]+[4]*a+[2]*b+[1]
            s = lower_to_swan(sizes, [2]*(1+a+b)+[0])
            check("A5 bound", s <= 4*val(e, 2) <= 8)
            if e == 4 and a >= 1 and a+b >= 2:
                check("A5 cyclic inertia", s > 2)
    reject("A5 quartic over Q2", 100 <= 4*val(4, 2))
    return swans


def main():
    test_cups()
    orbit_checks()
    apartment()
    wild()
    summary = {
        "oracle": "verify_siege_b1_astra.py",
        "checks": sum(counts.values()),
        "by_section": dict(sorted(counts.items())),
        "rejected_mutations": len(mutations),
        "status": "SIEGE_B1_ASTRA_CHECKS_VERIFIED",
    }
    payload = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    print(json.dumps({
        "summary": summary,
        "payload_sha256": hashlib.sha256(payload.encode()).hexdigest(),
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

