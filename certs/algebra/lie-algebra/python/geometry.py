"""Finite root orbits, Killing forms, Weyl words and Coxeter spectra."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd

from cartan import dot, eye, flat, matvec, product, require


# Root count, Coxeter number, dual Coxeter number, short-root count, length ratio.
SYSTEMS = {
    "A4": (20, 5, 5, 0, 1),
    "B3": (18, 6, 5, 6, 2),
    "C3": (18, 6, 4, 12, 2),
    "D4": (24, 6, 6, 0, 1),
    "G2": (12, 6, 4, 6, 3),
    "F4": (48, 12, 9, 24, 2),
    "E6": (72, 12, 12, 0, 1),
    "E7": (126, 18, 18, 0, 1),
    "E8": (240, 30, 30, 0, 1),
}


def reflect(v, i, a):
    return v[:i] + (v[i] - dot(a[i], v),) + v[i + 1:]


def generate(s, count):
    roots = set(eye(s.n))
    stack = list(roots)
    while stack:
        v = stack.pop()
        for i in range(s.n):
            w = reflect(v, i, s.a)
            if w not in roots:
                require(len(roots) < count, "root orbit too large")
                roots.add(w)
                stack.append(w)
    require(len(roots) == count, "incomplete orbit")
    return tuple(sorted(roots))


def check_roots(s, norms):
    pool = set(s.roots)
    for b in s.roots:
        require(min(b) >= 0 or max(b) <= 0, "mixed root signs")
        require(gcd(*b) == 1 and tuple(-x for x in b) in pool, "reducedness")
        require(all(reflect(b, i, s.a) in pool for i in range(s.n)), "simple closure")
        gb = matvec(s.gram, b)
        for a in s.roots:
            q, rem = divmod(2 * dot(a, gb), norms[b])
            require(rem == 0, "nonintegral Cartan integer")
            if q:
                require(tuple(x - q * y for x, y in zip(a, b)) in pool, "root reflection")
    top = max(s.roots, key=sum)
    require(all(all(x <= y for x, y in zip(v, top)) for v in s.roots), "highest root")
    require(sum(top) + 1 == s.h and norms[top] == 2 * max(s.d), "Coxeter marks")
    require(dot(top, s.d) == (s.dual - 1) * max(s.d), "dual marks")
    return top


def killing(s):
    values = tuple(matvec(s.a, v) for v in s.roots)
    columns = tuple(zip(*values))
    k = product(columns, values)
    for i in range(s.n):
        for j in range(s.n):
            require(k[i][j] * s.d[j] == 2 * s.dual * max(s.d) * s.a[i][j],
                    "Killing identity")
    return k


def triality(s):
    pool = set(s.roots)
    automorphisms = set()
    for p in permutations(range(4)):
        if all(s.a[p[i]][p[j]] == s.a[i][j] for i in range(4) for j in range(4)):
            require(all(tuple(v[i] for i in p) in pool for v in pool), "diagram action")
            automorphisms.add(p)
    require(len(automorphisms) == 6 and all(p[1] == 1 for p in automorphisms), "triality")
    return len(automorphisms)


def multiply_poly(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def kissing(s):
    # Delsarte bound in dimension eight. P_k(1)=1. Factor signs on [-1,1/2].
    p = [(1,) + (0,) * 6, (0, 1) + (0,) * 5]
    for k in range(1, 6):
        p.append(tuple(Fraction((2 * k + 6) * a - k * b, k + 6)
                       for a, b in zip((0,) + p[-1], p[-2])))
    weights = (6, 48, 150, 312, 399, 360, 165)
    f = (80,)
    for factor in ((1, 1), (1, 2), (1, 2), (0, 1), (0, 1), (-1, 2)):
        f = multiply_poly(f, factor)
    require(min(weights) > 0 and matvec(tuple(zip(*p)), weights) == f, "zonal expansion")
    require(sum(f) == weights[0] * len(s.roots), "kissing bound")
    for a in s.roots:
        ga = matvec(s.gram, a)
        require(all(dot(ga, b) <= 1 for b in s.roots if b != a), "kissing angles")
    return len(s.roots)


def order(m, target):
    identity = eye(len(m))
    power = identity
    for i in range(1, target + 1):
        power = product(power, m)
        require((power == identity) == (i == target), "incorrect order")


def characteristic(m):
    # Newton identities, descending internally, ascending in the certificate.
    coeffs = [1]
    traces = []
    power = eye(len(m))
    for k in range(1, len(m) + 1):
        power = product(power, m)
        traces.append(sum(row[i] for i, row in enumerate(power)))
        x, rem = divmod(-dot(coeffs, reversed(traces)), k)
        require(rem == 0, "characteristic polynomial")
        coeffs.append(x)
    return tuple(reversed(coeffs))


def monic_divide(f, g):
    work = list(f)
    out = [0] * (len(f) - len(g) + 1)
    for i in reversed(range(len(out))):
        out[i] = work.pop()
        for j, c in enumerate(g[:-1]):
            work[i + j] -= c * out[i]
    return None if any(work) else tuple(out)


def exponents(poly, h):
    # For d | h, each occurrence of Phi_d contributes the primitive d-th roots.
    factors = {}
    spectrum = []
    for d in range(1, h + 1):
        if h % d:
            continue
        cyclo = (-1,) + (0,) * (d - 1) + (1,)
        for k, factor in factors.items():
            if d % k == 0:
                cyclo = monic_divide(cyclo, factor)
                require(cyclo is not None, "cyclotomic division")
        factors[d] = cyclo
        while (quotient := monic_divide(poly, cyclo)) is not None:
            poly = quotient
            spectrum.extend(i * (h // d) for i in range(d) if gcd(i, d) == 1)
    require(poly == (1,) and 0 not in spectrum, "non-Coxeter spectrum")
    return tuple(sorted(spectrum))


def longest(s, generators, row):
    w = eye(s.n)
    word = []
    positive = {v for v in s.roots if min(v) >= 0}
    for _ in range(len(positive)):
        i = next((j for j, col in enumerate(zip(*w)) if col in positive), None)
        require(i is not None, "premature longest element")
        word.append(i + 1)
        w = product(w, generators[i])
    require({matvec(w, v) for v in positive} == {tuple(-x for x in v) for v in positive},
            "inversions of longest element")
    basis = eye(s.n)
    opp = tuple(1 + basis.index(tuple(-x for x in col)) for col in zip(*w))
    expected = {"A4": (4, 3, 2, 1), "E6": (6, 2, 5, 4, 3, 1)}
    require(opp == expected.get(s.name, tuple(range(1, s.n + 1))), "opposition")
    row("WORD", *word)
    row("OPPOSITION", *opp)


def weyl(s, row):
    identity = eye(s.n)
    generators = tuple(tuple(zip(*(reflect(v, i, s.a) for v in identity)))
                       for i in range(s.n))
    braid = []
    c = identity
    for i, u in enumerate(generators):
        c = product(c, u)
        order(u, 2)
        for j, v in enumerate(generators):
            m = 1 if i == j else (2, 3, 4, 6)[s.a[i][j] * s.a[j][i]]
            order(product(u, v), m)
            braid.append(m)
    order(c, s.h)
    polynomial = characteristic(c)
    spectrum = exponents(polynomial, s.h)
    require(sum(spectrum) == len(s.roots) // 2, "exponent sum")
    if s.name == "E8":
        require(polynomial == (1, 1, 0, -1, -1, -1, 0, 1, 1), "Phi_30")
    row("BRAID", *braid)
    row("COXETER", *flat(c))
    row("POLY", *polynomial)
    row("EXPONENTS", *spectrum)
    longest(s, generators, row)


def geometry(s, row):
    count, s.h, s.dual, short, ratio = SYSTEMS[s.name]
    s.roots = generate(s, count)
    norms = {b: dot(b, matvec(s.gram, b)) for b in s.roots}
    require(Counter(norms.values()) == Counter([2] * short + [2 * ratio] * (count - short)),
            "root lengths")
    s.theta = check_roots(s, norms)
    row("SYSTEM", count, s.h, s.dual)
    for v in s.roots:
        coroot = tuple(divmod(2 * d * x, norms[v]) for d, x in zip(s.d, v))
        require(all(r == 0 for _, r in coroot), "coroot lattice")
        row("ROOT", *v, norms[v], *(q for q, _ in coroot))
    row("HIGHEST", *s.theta)
    row("KILLING", *flat(killing(s)))
    if s.name == "D4":
        row("TRIALITY", triality(s))
    if s.name == "E8":
        row("KISSING", kissing(s))
    weyl(s, row)
