#!/usr/bin/env python3
"""Exact finite tests for three Euclidean Ramsey proofs. No data files by default."""

import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product


def check(condition, name):
    if not condition:
        raise ValueError(name)


def paired(good, bad, name):
    check(good, name + " positive case")
    check(not bad, name + " negative control")


def square(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y, strict=True))


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    top = 0
    for j in range(len(a[0])):
        i = next((i for i in range(top, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[top], a[i] = a[i], a[top]
        pivot = a[top][j]
        a[top] = [x / pivot for x in a[top]]
        for i in range(top + 1, len(a)):
            a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[top], strict=True)]
        top += 1
    return top


def rows(points):
    return [[x * y for x in (1,) + p for y in (1,) + p] for p in points]


def geometry():
    cube = tuple(product((-1, 1), repeat=3))
    signs = [tuple(tuple(a*b for a, b in zip(x, h, strict=True)) for x in cube)
             for h in cube]

    def action(transforms):
        return (all(set(t) == set(cube) and
                    all(square(t[i], t[j]) == square(cube[i], cube[j])
                        for i, j in combinations(range(8), 2)) for t in transforms)
                and all({t[i] for t in transforms} == set(cube) for i in range(8)))

    paired(action(signs), action(signs[:-1]), "transitivity")
    check(rank(rows(cube)) == 7, "dependent quadratic rows on cube")
    subset = [0, 1, 3, 6, 7]
    fill = [cube, signs[2], (cube[5],) * 8, signs[7], signs[4]]
    image = [tuple(F(c, 2) for block in fill for c in block[i]) + (0,) for i in subset]
    for i, j in combinations(range(len(subset)), 2):
        d = square(cube[subset[i]], cube[subset[j]])
        paired(square(image[i], image[j]) == d, square(image[i], image[j]) == 4*d,
               "four active copies with a fixed block")

    circle = ((1, 0), (0, 1), (-1, 0), (0, -1), (F(3, 5), F(4, 5)))
    sixth = (F(4, 5), F(3, 5))
    check(all(square(p, (0, 0)) == 1 for p in circle + (sixth,)), "unit circle")
    check(rank([(1,) + p for p in circle]) == 3, "affine plane")
    paired(rank(rows(circle)) == rank(rows(circle + (sixth,))) == 5,
           rank(rows(circle + (sixth,))) == 6, "sixth point")
    paired(rank(rows(circle)) == 5, rank(rows(circle[:-1] + circle[:1])) == 5,
           "duplicate row")

    def factor(group, p, x):
        a, b = group[0]
        if len(group) == 1:
            return (p[0]-a)*(x[0]-a) + (p[1]-b)*(x[1]-b)
        c, d = group[1]
        return (c-a)*(x[1]-b) - (d-b)*(x[0]-a)

    def separated(pts):
        for i, p in enumerate(pts):
            rest = pts[:i] + pts[i+1:]
            vals = []
            for x in pts:
                value = 1
                for j in range(0, len(rest), 2):
                    value *= factor(rest[j:j+2], p, x)
                vals.append(value != 0)
            if vals != [j == i for j in range(len(pts))]:
                return False
        return True

    paired(all(separated(pts) for n in range(1, 6) for pts in combinations(circle, n)),
           separated(((0, 0), (1, 0), (2, 0))), "isolating line factors")
    check(rank(rows(((),))) == 1, "dimension zero singleton")
    print("PASS geometry | cube rank 7, 31 nonempty circle subsets, sixth-point control")


def color_slots():
    words = list(product(range(2), repeat=3))
    for bits in product(range(2), repeat=8):
        colors = dict(zip(words, bits, strict=True))
        single = [w for w in words if sum(w) == 1]
        match = next(((x, y) for x, y in combinations(single, 2)
                      if colors[x] == colors[y]), None)
        check(match is not None and square(*match) == 2, "C2 fixed count")
        chain = [(1,)*j + (0,)*(3-j) for j in range(4)]
        check(any(colors[x] == colors[y] for x, y in combinations(chain, 2)),
              "two-letter line")
    paired(len({sum(w) % 2 for w in words if sum(w) == 1}) == 1,
           len({sum(w) % 2 for w in words if sum(w) <= 1}) == 1,
           "one active letter can fail")

    # Two slots. A single-one word of the huge second slot is stored by its index.
    n1 = 2**(2**1) + 1
    n2 = 2**(2**n1) + 1
    check((n1, n2) == (5, 4294967297), "reserved lengths")

    def color(u, j):
        return ((j + 6) >> u) & 1

    def profile(j):
        return tuple(color(u, j) for u in range(2**n1))

    paired(profile(0) == profile(n2-1), profile(0) == profile(n2-2), "suffix profile")
    first = [1 << i for i in range(n1)]
    last = (0, n2-1)
    a, b = next((a, b) for a, b in combinations(first, 2)
                if all(color(a, j) == color(b, j) for j in last))
    check(len({color(u, j) for u in (a, b) for j in last}) == 1, "two-slot invariance")
    print("PASS colorings | 256 binary colorings, two-slot profiles at full lengths")


def split_and_stabilize():
    wrong_merge = False
    tested = 0
    for m in range(2, 7):
        for size in range(2, m+1):
            template = (0,)*(m-size+1) + tuple(range(1, size))
            v = list(template)
            v.remove(0)
            v.remove(1)
            classes = defaultdict(set)
            for z in set(permutations(template)):
                for j, x in enumerate(z):
                    pair = (z[:j]+z[j+1:], (x,)+tuple(v))
                    check(Counter(pair[0]+pair[1]) == Counter(z)+Counter(v),
                          "one of each input before pair filling")
                    contents = tuple(sorted(tuple(sorted(part)) for part in pair))
                    classes[max(1, x)].add(contents)
                    tested += 1
            check(all(len(values) == 1 for values in classes.values()), "split")
            if size > 2:
                wrong_merge |= len(classes[1] | classes[2]) != 1
    paired(tested > 0, not wrong_merge, "merging a third letter")

    def compose(p, q):
        return tuple(p[i] for i in q)

    for m in range(2, 6):
        last = m-1
        syms = list(permutations(range(m)))
        stabilizer = [p for p in syms if p[last] == last]
        swaps = []
        for j in range(m):
            swap = list(range(m))
            swap[j], swap[last] = swap[last], swap[j]
            swaps.append(tuple(swap))
        for p in syms:
            orbit = {compose(h, p) for h in stabilizer}
            check(orbit == {q for q in syms if q.index(last) == p.index(last)},
                  "left stabilizer orbit")
            check([compose(h, p).index(last) for h in swaps] ==
                  [p.index(i) for i in range(m)], "distinct template pullback")
            check({compose(h, p) for h in syms} == set(syms), "regular rearrangement")
        if m == 3:
            p = (2, 0, 1)
            orbit = {compose(h, p) for h in stabilizer}
            paired(len({q.index(last) for q in orbit}) == 1,
                   len({q[last] for q in orbit}) == 1, "inverse versus forward")
    print("PASS substitutions |", tested, "splits by position, stabilizers through S5")


def switches():
    # The five points are in one signed permutation orbit. Four copies of
    # (x,-x) can switch to a constant followed by one untouched copy of x.
    pts = ((3, 4), (4, 3), (3, -4), (-4, 3), (-3, -4))

    def block(x):
        return tuple(F(c, 3) for c in x + tuple(-d for d in x))*4

    high = [block(x) + tuple(F(c, 3) for c in x) for x in pts]
    low = [block(pts[0]) + tuple(F(c, 3) for c in x) for x in pts]
    q = F(1, 9)
    check(all(Counter(f) == Counter(g) for f, g in zip(high, low, strict=True)),
          "per-label coordinate permutation")
    check(not all(f == g for f, g in zip(high, low, strict=True)), "nontrivial switch")
    for i, j in combinations(range(5), 2):
        d = square(pts[i], pts[j])
        check(square(high[i], high[j]) == d and square(low[i], low[j]) == q*d,
              "two squared scales")
        for n in range(1, 9):
            cuts = [(F(1, t)-q)/(1-q) for t in range(1, n+1)] + [F(0)]
            lengths = [a-b for a, b in zip(cuts[:-1], cuts[1:], strict=True)]
            check(min(lengths) > 0 and sum(lengths) == 1, "interval partition")
            for t in range(1, n+1):
                total = sum(length * square(pair[i], pair[j])
                            for slot, length in enumerate(lengths, 1)
                            for pair in [high if slot >= t else low])
                paired(t*total == d, (t+1)*total == d, "variable count")
    paired((F(1, 8)-q)/(1-q) > 0, (F(1, 10)-q)/(1-q) > 0, "strict scale range")
    print("PASS scale | 5 labels, 10 pairs, all 36 cuts through length 8")


# Rational basis 1,X,Y,XY for X^2=Y^2=2 in the quadratic tensor example.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def plus(*items):
    return tuple(map(sum, zip(*items, strict=True)))


def scale(c, v):
    return tuple(c*x for x in v)


def times(p, q):
    out = [0]*4
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i ^ j] += a*b*2**((i & j).bit_count())
    return tuple(out)


def diagonal(v):
    a, b, c, d = v
    return a + 2*d, b + c


def tensor():
    x, y = (0, 1, 0, 0), (0, 0, 1, 0)
    h = [-1, -1, -1, 1]
    b = [scale(c, ONE) for c in h]
    matrix = []
    for sign in (1, -1):
        a, d = plus(ONE, scale(sign, x)), plus(ONE, scale(sign, y))
        matrix.append([ONE, d, a, times(a, d)])

    def apply(z):
        return [plus(*(times(a, v) for a, v in zip(row, z, strict=True)))
                for row in matrix]

    e, f = apply(b)
    paired(diagonal(e) == diagonal(f) == (0, 0), e == f == ZERO, "lift error")
    for col in (1, 3):
        top, bottom = matrix[0][col], matrix[1][col]
        det = plus(bottom, scale(-1, top))
        a, c = diagonal(det)
        norm = a*a - 2*c*c
        check(norm != 0, "selected real minor")
        inverse = (F(a, norm), F(-c, norm), 0, 0)
        adj = [plus(times(bottom, e), scale(-1, times(top, f))), plus(f, scale(-1, e))]
        z = [times(det, v) for v in b]
        for j, correction in zip((0, col), adj, strict=True):
            z[j] = plus(z[j], scale(-1, correction))
        z = [times(inverse, v) for v in z]
        check(apply(z) == [ZERO, ZERO], "adjugate kernel")
        check([diagonal(v) for v in z] == [(c, 0) for c in h], "normalization")
        if col == 1:
            check(adj != [ZERO, ZERO], "actual nonzero correction")
        else:
            other = plus(x, scale(-1, y))
            check(other != ZERO and det != ZERO and times(det, other) == ZERO,
                  "nonunit determinant")
    print("PASS tensor | two minors, nonzero correction and zero divisor")


# Finite measures on (intercept, slope). Negative exponents are allowed.
UNIT = {(0, 0): 1}


def add(*terms):
    out = defaultdict(int)
    for c, law in terms:
        for x, mass in law.items():
            out[x] += c*mass
    return {x: z for x, z in out.items() if z}


def conv(*laws):
    result = UNIT
    for law in laws:
        out = defaultdict(int)
        for (i, j), a in result.items():
            for (v, u), b in law.items():
                out[i+v, j+u] += a*b
        result = {p: c for p, c in out.items() if c}
    return result


def difference(i, j):
    return {(i, j): 1, (0, 0): -1}


def push(law, t):
    out = defaultdict(int)
    for (v, u), a in law.items():
        out[v+t*u] += a
    return {x: v for x, v in out.items() if v}


def moments(law):
    return tuple(sum(c*v**i*u**j for (v, u), c in law.items())
                 for i, j in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)))


def binomial(n, k):
    p = 1
    for j in range(1, k+1):
        p = p*(n+1-j)//j
    return p


def lattice_lift():
    # Labels 0 and 2. Substituting X_2 = X_1^2 reveals a genuine truncation error.
    def logpoly(d):
        return add(*((F((-1)**(j+1), j), conv(*([d]*j))) for j in range(1, 6)))

    y1, y2 = logpoly(difference(1, 0)), logpoly(difference(0, 1))
    f = add((F(1, 2), conv(y2, y2)), (-1, conv(y1, y2)))
    nu = add((F(1, 2), conv(difference(0, 1), difference(-2, 1))))
    residual = push(f, 2)
    check(residual and not push(f, 0), "truncated logarithm loses exact cancellation")
    check(all(sum(c*binomial(i, j) for i, c in residual.items()) == 0 for j in range(6)),
          "truncated logarithm vanishes to required order")
    paired(all(not push(nu, i) for i in (0, 2)), not push(f, 2), "coset correction")
    check(moments(f) == moments(nu) == (0, 0, 0, 0, -1, 1), "same two-jet")
    check(moments(add((1, f), (-1, nu))) == (0,)*6, "third-order difference")
    print("PASS lattice | truncated logarithm, exact lift, matching quadratic jets")


def smoothing():
    nu = add((F(1, 2), conv(difference(0, 1), difference(-1, 1))))
    check(moments(nu) == (0, 0, 0, 0, F(-1, 2), 1), "base moments")
    paired(all(not push(nu, j) for j in (0, 1)), not push(nu, 2), "evaluation lattice")

    def centered(u):
        return {(0, 0): F(5, 8), (1, u): F(1, 8), (-1, -u): F(1, 8),
                (0, 1): F(1, 16), (0, -1): F(1, 16)}

    p, q = centered(-2), centered(0)
    check(moments(q) == (1, 0, 0, F(1, 4), 0, F(1, 8)), "small covariance")
    check(moments(p) == (1, 0, 0, F(1, 4), F(-1, 2), F(9, 8)), "large covariance")
    err = add((1, nu), (-1, p), (1, q))
    paired(moments(err) == (0,)*6, moments(add((1, nu), (1, p), (-1, q))) == (0,)*6,
           "error sign")
    for radius in (1, 2, 4):
        width = 2*radius+1
        b = {x: F(1, width**2) for x in product(range(-radius, radius+1), repeat=2)}
        kernel = conv(b, b, b)
        dx, dy = difference(1, 0), difference(0, 1)
        check(sum(map(abs, conv(b, dy).values())) == F(2, width), "two faces")
        triple = conv(kernel, dx, dy, dy)
        check(triple == conv(conv(b, dx), conv(b, dy), conv(b, dy)), "split differences")
        check(sum(map(abs, triple.values())) <= F(2, width)**3, "third difference bound")
        if radius == 1:
            small_kernel = kernel

    # The telescoping and moment identities hold separately at every n and radius.
    kernel = small_kernel
    n = 4
    d = add(*((1, conv(*([p]*j + [q]*(n-1-j)))) for j in range(n)))
    check(sum(d.values()) == n, "telescoping mass")
    mu = conv(nu, kernel, d)
    main = conv(add((1, conv(*([p]*n))), (-1, conv(*([q]*n)))), kernel)
    correction = conv(err, kernel, d)
    paired(mu == add((1, main), (1, correction)), mu == main, "smoothing error required")
    check(moments(mu) == tuple(n*x for x in moments(nu)), "exact signed moments")
    plus_law = {x: z for x, z in mu.items() if z > 0}
    minus_law = {x: -z for x, z in mu.items() if z < 0}
    check(sum(plus_law.values()) == sum(minus_law.values()), "equal total weight")
    for label in (0, 1):
        check(push(plus_law, label) == push(minus_law, label), "equal multisets")
    bad = minus_law.copy()
    (v, u), amount = next(iter(bad.items()))
    del bad[v, u]
    bad[v+1, u] = bad.get((v+1, u), 0) + amount
    check(sum(bad.values()) == sum(minus_law.values()), "control mass")
    paired(push(plus_law, 1) == push(minus_law, 1), push(plus_law, 1) == push(bad, 1),
           "moving an atom preserves total mass only")

    def energy(law):
        return sum(u*u*abs(z) for (_, u), z in law.items())

    a = conv(err, kernel)
    bound = 2*n*energy(a) + 2*sum(map(abs, a.values()))*energy(d)
    check(energy(correction) <= bound, "weighted convolution error")
    check(energy(minus_law) <= n*F(1, 8)+energy(kernel)+bound, "negative energy")
    negative = F(energy(minus_law), n)
    eta = negative + F(1, 3)
    common = eta-negative
    good = F(energy(plus_law), n) + common
    paired(good/(1+eta) == 1, (good-common)/(1+eta) == 1, "common Gram padding")
    check((negative+common)/(1+eta) == eta/(1+eta), "light Gram")
    for t in (2, 3, 5, 11, 101):
        n, radius = t**5, t**2
        check(F(radius**2, n)+F(1, radius)+F(n, radius**3) ==
              F(2, t)+F(1, t*t), "normalized bound")
    print("PASS smoothing | finite signed support", len(mu), "| negative energy ratio", negative)


def full_smoothing():
    # T=2 in the actual sequence. Keep all multiplicities integral and
    # accumulate the geometric sum by D_(j+1) = P D_j + Q^j.
    p = {(0, 0): 10, (1, -2): 2, (-1, 2): 2, (0, 1): 1, (0, -1): 1}
    q = {(0, 0): 10, (1, 0): 2, (-1, 0): 2, (0, 1): 1, (0, -1): 1}
    n, radius = 2**5, 2**2
    d = power = UNIT
    for _ in range(1, n):
        power = conv(q, power)
        d = add((1, conv(p, d)), (1, power))
    check(sum(d.values()) == n*16**(n-1), "geometric sum mass")
    z = conv(difference(0, 1), difference(-1, 1), d)
    for _ in range(3):
        axis = range(-radius, radius+1)
        z = conv(z, {(i, 0): 1 for i in axis}, {(0, i): 1 for i in axis})
    den = 2 * 16**(n-1) * (2*radius+1)**6
    check(moments(z) == (0, 0, 0, 0, -n*den//2, n*den), "full moments")
    check(not push(z, 0) and not push(z, 1), "full projected cancellations")
    neg = F(sum(-c*u*u for (_, u), c in z.items() if c < 0), n*den)
    eta = F(1, 3)
    paired(neg < eta, 1 < eta, "smoothed versus unsmoothed trace")
    check(F(1, 8) < eta/2 and eta/(1+eta) == F(1, 4), "target ratio")
    print("PASS T=2 |", len(z), "atoms, n=32, box radius 4, negative trace < 1/3")


def references():
    from hashlib import sha256
    from pathlib import Path

    root = Path(__file__).resolve().parent
    proof = (root / "COMPARATOR_WAVE6_FULL_SOLVES.md").read_text(encoding="utf-8")
    pins = (
        ("Transitive", 19, 24, "81b6f2afdaff49bc8d2841d1cb1dc094b9d1e0fd12b82e8ab069212f032e397c"),
        ("Quadratic", 31, 37, "18006dbc96b366ba98cc80c1b06946268555636481a3c3eed88b01b8ed42a364"),
        ("Circle", 21, 23, "23fabb8603a8f3b916eca92a3e371f10ac55a1fa4bf0fa7c9bd33dfcc0712bba"),
    )
    for name, start, end, digest in pins:
        filename = "EuclideanRamsey" + name + ".lean"
        raw = (root / "refs" / "ComparatorChallenges" / filename).read_bytes()
        check(sha256(raw).hexdigest() == digest, "source drift " + filename)
        header = "\n".join(raw.decode("utf-8").splitlines()[start-1:end])
        check(proof.count("\n" + header + "\n") == 1, "quotation " + filename)
        check(f"{filename}:{start}-{end}" in proof, "line range " + filename)
    print("PASS optional source and quotation checks | 3 files")


def main():
    if sys.argv[1:] == ["--check-refs"]:
        references()
    elif sys.argv[1:]:
        raise SystemExit("usage: verify_comparator_wave6.py [--check-refs]")
    geometry()
    color_slots()
    split_and_stabilize()
    switches()
    tensor()
    lattice_lift()
    smoothing()
    full_smoothing()
    print("PASS exact finite checks | universal deductions are in the proof")


if __name__ == "__main__":
    main()
