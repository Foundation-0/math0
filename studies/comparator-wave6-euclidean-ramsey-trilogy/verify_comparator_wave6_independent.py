#!/usr/bin/env python3
"""Exact finite adversarial tests for three Ramsey proofs. No project imports.

Default mode uses only mathematical fixtures. --check-refs also authenticates
the three source texts. Universal arguments are in the accompanying audit.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path


def require(claim, detail):
    if not claim:
        raise ArithmeticError(detail)


def sources():
    root = Path(__file__).resolve().parent / "refs" / "ComparatorChallenges"
    expected = {
        "Circle": "23fabb8603a8f3b916eca92a3e371f10ac55a1fa4bf0fa7c9bd33dfcc0712bba",
        "Quadratic": "18006dbc96b366ba98cc80c1b06946268555636481a3c3eed88b01b8ed42a364",
        "Transitive": "81b6f2afdaff49bc8d2841d1cb1dc094b9d1e0fd12b82e8ab069212f032e397c",
    }
    for suffix, digest in expected.items():
        filename = root / ("EuclideanRamsey" + suffix + ".lean")
        require(sha256(filename.read_bytes()).hexdigest() == digest, suffix + " source mismatch")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def dist2(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y, strict=True))


def similar(points, image, scale2):
    return len(points) == len(image) and all(
        dist2(image[i], image[j]) == scale2 * dist2(points[i], points[j])
        for i, j in product(range(len(points)), repeat=2)
    )


def rank(rows):
    # Integer-style elimination without normalizing pivots.
    pivots = {}
    for x in rows:
        for i, y in pivots.items():
            if x[i]:
                x = tuple(y[i] * a - x[i] * b for a, b in zip(x, y, strict=True))
        for i, z in enumerate(x):
            if z:
                pivots[i] = x
                break
    return len(pivots)


def rows(points):
    return tuple(tuple(a * b for a in (1,) + p for b in (1,) + p) for p in points)


def line(group, target):
    if not group:
        return 1, 0, 0
    x, y = group[0]
    if len(group) == 1:
        u, v = target[0] - x, target[1] - y
    else:
        u, v = group[1][1] - y, x - group[1][0]
    return -u * x - v * y, u, v


def test_geometry():
    five = ((1, 0), (-1, 0), (0, 1), (0, -1), (Q(3, 5), Q(4, 5)))
    six = five + ((Q(4, 5), Q(3, 5)),)
    require(rank(rows(six)) == 5, "six-point row obstruction")
    require(all(dot(p, p) == 1 for p in six), "circle hypothesis")
    require(rank(rows(five + (five[1],))) == 5, "coincident labels")
    skew = tuple((Q(1 - t*t, 1 + t*t), Q(2*t, 1 + t*t)) for t in (0, 1, 2, 3, 5))
    require(len({dist2(p, q) for p, q in combinations(skew, 2)}) == 10, "asymmetry")
    moved = tuple((3*x + 7, 3*y - 4) for x, y in skew)
    require(all(dist2(p, (7, -4)) == 9 for p in moved), "translated radius")
    samples = 0
    for family in (six, moved):
        for n in range(1, 6):
            for pts in combinations(family, n):
                require(rank(rows(pts)) == n, "ordered products")
                require(rank([(1,) + p for p in pts]) == min(3, n), "affine rank")
                for i, point in enumerate(pts):
                    rest = pts[:i] + pts[i+1:]
                    for order in permutations(rest):
                        a = line(order[:2], point)
                        b = line(order[2:], point)
                        coeff = tuple(x*y for x in a for y in b)
                        values = [dot(row, coeff) for row in rows(pts)]
                        require(values[i] and sum(bool(t) for t in values) == 1, "separator")
                        samples += 1
    require(samples == sum(comb(m, n)*factorial(n) for m in (5, 6) for n in range(1, 6)),
            "separator coverage")
    # A full-dimensional non-planar sharp rank example in dimension three.
    axes = tuple(tuple(sign * int(i == j) for i in range(3))
                 for j in range(3) for sign in (-1, 1))
    nine = axes + tuple(tuple(Q(v, 5) for v in p) for p in ((3,4,0), (0,3,4), (4,0,3)))
    require(rank(rows(nine)) == 9 and all(dot(x, x) == 1 for x in nine), "rank nine")
    require(rank(rows(nine + ((0, Q(4, 5), Q(3, 5)),))) == 9, "rank cap")
    triangle = ((0,0),(1,0),(0,1))
    require(rank([(1,)+p for p in triangle]) == rank(rows(triangle)) == 3 and
            {dist2(p,(Q(1,2),Q(1,2))) for p in triangle} == {Q(1,2)}, "simplex")
    bad = triangle + ((2, 2),)
    require(rank(rows(bad)) == 4 and rank([(1,) + p + (dot(p, p),) for p in bad]) == 4,
            "independence alone cannot supply the sphere")
    require(similar(((),), ((0,),), 1) and rank(rows(((),))) == 1, "zero dimension")
    require(similar((), (), 1), "empty label set")
    print(f"geometry OK   {samples} separators, rank caps 5 and 9, degenerate labels")


# Arithmetic of a+b*sqrt(2). The two evaluation channels of F tensor F
# send u tensor v to uv and u*conj(v). Together they are faithful.
class Root:
    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def bar(self):
        return Root(self.a, -self.b)

    def __eq__(self, other):
        return isinstance(other, Root) and (self.a, self.b) == (other.a, other.b)

    def __add__(self, other):
        return Root(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Root(-self.a, -self.b)

    def __mul__(self, other):
        return Root(self.a*other.a + 2*self.b*other.b, self.b*other.a + self.a*other.b)

    def inverse(self):
        return self.bar() * Root(Q(1, 1) / (self.a**2 - 2*self.b**2))


ZERO, ONE = Root(0), Root(1)


def determinant(mat):
    # Alternating sum, independent of field elimination.
    answer = ZERO
    for p in permutations(range(len(mat))):
        inversions = sum(i > j for i, j in combinations(p, 2))
        answer += prod((row[k] for row, k in zip(mat, p, strict=True)), start=Root((-1)**inversions))
    return answer


def evaluate(mat, v):
    return [sum((a*b for a, b in zip(row, v, strict=True)), ZERO) for row in mat]


def test_tensor():
    # Translated circle with conjugate first and second points.
    x, y = Root(Q(1, 5), Q(-8, 15)), Root(Q(19, 15), Q(2, 5))
    pts = ((ONE, x, y), (ONE, x.bar(), y.bar()), (ONE, ZERO, Root(2)))
    require(determinant(pts) != ZERO, "affine plane")
    h = [Root(a) for a in (0,0,-1,0,1,0,-1,0,1)]
    for selected in ((0,4,8), (0,1,2)):
        outputs = []
        for twist in (False, True):
            mat = [[u * (v.bar() if twist else v) for u in p for v in p] for p in pts]
            error = evaluate(mat, h)
            require((error == [ZERO]*3) != twist, "ordinary zero versus tensor zero")
            minor = [[r[j] for j in selected] for r in mat]
            delta = determinant(minor)
            require((delta == ZERO) == (twist and 4 in selected), "nonunit tensor minor")
            if not twist:
                norm = delta.inverse()
            # Cramer numerators compute adj(M)Dh without matrix inversion.
            z = [u*delta for u in h]
            wrong = z.copy()
            for i, k in enumerate(selected):
                column = [row[:i] + [e] + row[i+1:] for row, e in zip(minor, error, strict=True)]
                correction = determinant(column)
                z[k] += -correction
                wrong[k] += correction
            require(evaluate(mat, z) == [ZERO]*3, "adjugate lift")
            if twist and delta != ZERO:
                require(evaluate(mat, wrong) != [ZERO]*3, "reversed adjugate sign")
            result = [u*norm for u in z]
            # Flip transposes in channel one, and also conjugates in channel two.
            sym = []
            for i in range(9):
                a = result[(i % 3)*3 + i//3]
                sym.append((result[i] + (a.bar() if twist else a)) * Root(Q(1, 2)))
            require(evaluate(mat, sym) == [ZERO]*3, "rational tensor symmetrization")
            outputs.append(sym)
        require(outputs[0] == h, "spatial identity")
        # Expand to a rational tensor on rows e_j and sqrt(2)*e_j.
        C = [[0]*6 for _ in range(6)]
        for k,(a,b) in enumerate(zip(*outputs, strict=True)):
            i,j = 2*(k//3), 2*(k%3)
            C[i][j] = (a.a+b.a)/2
            C[i+1][j+1] = (a.a-b.a)/4
            C[i+1][j], C[i][j+1] = (a.b+b.b)/2, (a.b-b.b)/2
        require(C == list(map(list,zip(*C))), "symmetric coefficient matrix")
        for p in pts:
            values = [u*v for u in p for v in (ONE,Root(0,1))]
            parts = ([v.a for v in values], [v.b for v in values])
            require(all(dot(l, [dot(row, r) for row in C]) == 0
                        for l,r in product(parts,repeat=2)), "quotient tensor coefficients")
        for i,j in product((2,4),repeat=2):
            require(C[i][j]+2*C[i+1][j+1] == int(i==j) and C[i+1][j]+C[i][j+1] == 0,
                    "rational expansion gradient contractions")
    print("tensor OK     zero-divisor and unit minors, adjugate sign, rational 6x6 expansion")


def combine(*summands):
    result = defaultdict(int)
    for multiplier, law in summands:
        for point, weight in law.items():
            result[point] += multiplier * weight
    return {x: y for x, y in result.items() if y}


def convolve(a, b):
    result = defaultdict(int)
    for x, value in a.items():
        for y, coefficient in b.items():
            result[tuple(i+j for i, j in zip(x, y, strict=True))] += value * coefficient
    return {x: y for x, y in result.items() if y}


def moment(law):
    k = len(next(iter(law)))
    return tuple(tuple(sum(w*x[i]*x[j] for x, w in law.items())
                       for j in range(k)) for i in range(k))


def low_zero(law):
    return sum(law.values()) == 0 and all(dot(law.values(), col) == 0 for col in zip(*law))


def cancels(law, points):
    for point in points:
        histogram = Counter()
        for row, mass in law.items():
            histogram[dot((1,) + point, row)] += mass
        if any(histogram.values()):
            return False
    return True


def l1(law):
    return sum(map(abs, law.values()))


def test_lattice():
    unit = {(0, 0): 1}
    first = {(0, 1): 1, (0, 0): -1}
    second = {(-1, 1): 1, (0, 0): -1}
    nu = combine((Q(1, 2), convolve(first, second)))
    labels = ((0,), (1,))
    C = ((0, Q(-1, 2)), (Q(-1, 2), 1))
    require(cancels(nu, labels) and low_zero(nu) and moment(nu) == C, "quotient jet")
    require(not cancels(nu, ((2,),)), "new evaluation")
    for x in (0, 1):
        require(dot((1, x), tuple(dot(row, (1, x)) for row in C)) == 0, "tensor evaluation")
    moved = combine((1,nu), (Q(1,2),{(0,0):-1,(1,0):1}))
    require(sum(moved.values()) == 0 and not cancels(moved,labels), "single atom moved")
    cubic = convolve(convolve(first, first), first)
    broken = combine((1, nu), (1, cubic))
    require(low_zero(broken) and moment(broken) == C and not cancels(broken, labels),
            "moments do not replace full coset sums")
    # Symmetric integer-atom laws with common denominator 64.
    P = {(0,0): 24, (2,0): 16, (-2,0): 16, (0,1): 4, (0,-1): 4}
    T = {(0,0): 18, (2,-1): 8, (-2,1): 8, (2,0): 8, (-2,0): 8, (0,2): 7, (0,-2): 7}
    for law, gram in ((P, ((128,0),(0,8))), (T, ((128,-32),(-32,72)))):
        require(min(law.values()) > 0 and sum(law.values()) == 64 and moment(law) == gram,
                "lattice covariance")
        require(all(law[-a, -b] == w for (a,b), w in law.items()), "centering")
        require(gram[0][0]*gram[1][1] > gram[0][1]**2, "positive definiteness")
    # Here T and P stand for the larger-slope and smaller-slope laws.
    error = combine((64, nu), (1, P), (-1, T))
    wrong = combine((64, nu), (-1, P), (1, T))
    require(moment(wrong) == tuple(tuple(128*x for x in row) for row in C),
            "reversing the law difference doubles the desired moment")
    # Expand X^2 Y^2 error(X,Y) about (1,1), extracting triple differences.
    coeff = Counter()
    for (a, b), w in error.items():
        for i, j in product(range(a+3), range(b+3)):
            coeff[i,j] += w * comb(a+2, i) * comb(b+2, j)
    dx = {(1,0): 1, (0,0): -1}
    dy = first
    total = {}
    bound = 0
    for (i,j), w in coeff.items():
        if not w:
            continue
        require(i+j >= 3, "third order remainder")
        piece = {(-2,-2): w}
        for difference in [dx]*i + [dy]*j:
            piece = convolve(piece, difference)
        total = combine((1,total), (1,piece))
        bound += abs(w)*2**(i+j-3)
    require(total == error, "full Laurent reconstruction")
    for radius in (1,2,4):
        box = dict.fromkeys(product(range(-radius, radius+1), repeat=2), 1)
        kernel = convolve(convolve(box, box), box)
        width = 2*radius+1
        err = convolve(error, kernel)
        require(l1(convolve(dx, box)) == l1(convolve(dy, box)) == 2*width, "box boundary")
        require(l1(err) <= bound*(2*width)**3, "smoothing bound")
        require(moment(kernel)[1][1] == radius*(radius+1)*width**6, "noise variance")
    # Exact telescoping at a finite length, with no Laurent truncation.
    n = 4
    pows, tows = [unit], [unit]
    for _ in range(n):
        pows.append(convolve(pows[-1], P))
        tows.append(convolve(tows[-1], T))
    bridge = combine(*((1, convolve(tows[j], pows[n-1-j])) for j in range(n)))
    diff = combine((1, tows[n]), (-1, pows[n]))
    require(convolve(combine((1,T),(-1,P)), bridge) == diff, "orientation")
    require(convolve(combine((1,P),(-1,T)), bridge) != diff, "sign mutation")
    mu = convolve(combine((64, nu)), convolve(bridge, kernel))
    require(mu == combine((1, convolve(diff, kernel)), (1, convolve(err, bridge))),
            "error plus main term")
    normalizer = n*64**n*width**6
    require(moment(mu) == tuple(tuple(x*normalizer for x in row) for row in C)
            and cancels(mu, labels) and low_zero(mu), "signed smoothing invariants")
    # A large symbolic parameter check. Supp(error) is inside [-2,2]^2.
    # For a centered walk the cross term with a fixed shift vanishes.
    for L in (1, 10**6):
        R, n = L**2, L**5
        main = Q(1,8) + Q(R*(R+1), n)
        remainder = Q(bound,64) * Q(2,2*R+1)**3 * ((3*R+2)**2 + (n-1)*Q(9,8))
        require((main + remainder < Q(1,4)) == (L > 1), "quantitative negative trace")
    print(f"lattice OK    signed cosets, third differences, telescope, bound constant {Q(bound,64)}")


def test_padding():
    square = tuple(product((-1, 1), repeat=2))
    # Integral coefficients of twice the signed law. Shift before taking signs.
    law = {}
    for i, c in enumerate((-2,1,1)):
        for sign in (-1,1):
            law[tuple(sign*int(i == j) for j in range(3))] = c
    mu = convolve(law, {(0,0,0): 1, (1,1,0): 1})
    require(low_zero(mu) and cancels(mu, square), "square shift")
    require(moment(mu) == ((-8,0,0), (0,4,0), (0,0,4)), "square second moment")
    images = []
    raw = []
    for sign in (1,-1):
        rows0 = [v for v, w in mu.items() for _ in range(2*sign*w)]
        require(len(rows0) == 12, "total multiplicity")
        base = tuple(tuple(Q(dot((1,)+p, v),4) for v in rows0) for p in square)
        raw.append(base)
        images.append(tuple(b + (x*Q(1,4),)*2 + (y*Q(1,2),)*2
                            for b, (x, y) in zip(base, square, strict=True)))
    f, g = images
    require(all(sorted(x) == sorted(y) for x, y in zip(f, g, strict=True)), "padding histogram")
    require(similar(square, f, 1) and similar(square, g, Q(1,2)), "two exact scales")
    require(not similar(square, raw[0], 1) and not similar(square, raw[1], Q(1,2)),
            "missing common completion")
    print("padding OK    square, 12 signed-list entries per side plus 4 common entries")


def compose(g, h):
    return tuple(g[j] for j in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def swap(m, a, b):
    s = list(range(m))
    s[a], s[b] = s[b], s[a]
    return tuple(s)


def test_cosets():
    trials = 0
    for m in range(1, 6):
        group = tuple(permutations(range(m)))
        fixed = [g for g in group if g[-1] == m-1]
        reps = [swap(m, j, m-1) for j in range(m)]
        orbits = [{compose(h, rep) for h in fixed} for rep in reps]
        require(any(len({g[-1] for g in orbit}) > 1 for orbit in orbits) == (m >= 3),
                "forward index is not invariant")
        wrong = 0
        for pi in group:
            for j, rep in enumerate(reps):
                slot = compose(rep, pi)
                require(slot in orbits[inverse(pi)[j]], "left stabilizer")
                wrong += int(compose(pi, rep) not in orbits[inverse(pi)[j]])
                trials += 1
            require({compose(g, pi) for g in group} == set(group), "group enumeration")
        require((wrong > 0) == (m >= 3), "order sensitivity")
        # Full left multiplication descends only for a normal subgroup.
        descends = all(len({inverse(compose(a, g))[-1] for g in orbit}) == 1
                       for orbit in orbits for a in group)
        require(descends == (m <= 2), "nonnormal stabilizer")
        even = [g for g in group if sum(i > j for i,j in combinations(g,2)) % 2 == 0]
        parity = set(even)
        for g in group:
            require(all((compose(h, g) in parity) == (g in parity) and
                        (compose(g, h) in parity) == (g in parity) for h in even),
                    "normal quotient")
    print(f"cosets OK     {trials} left-action slots, nonnormal and reversed controls")


def split(word, j, extra):
    return word[:j] + word[j+1:], word[j:j+1] + extra


def unordered(pair):
    return tuple(sorted(tuple(sorted(half)) for half in pair))


def test_templates():
    sample = tuple(split(z, 0, (1,)) for z in ((1,1,2), (1,2,1), (2,1,1)))
    require(sample == (((1,2),(1,1)), ((2,1),(1,1)), ((1,1),(2,1))), "112 split")
    require(len(set(map(unordered, sample))) == 1 and
            len({tuple(tuple(sorted(t)) for t in y) for y in sample}) == 2, "half exchange")
    # All ordered multiplicity patterns, all choices of the two letters to merge.
    checked = 0
    for m in range(2,6):
        k = m-1
        perms = tuple(permutations(range(k)))
        # Enumerate the full pair action on a repeated-letter alphabet for k<=3.
        if k <= 3:
            for w in product(range(2), repeat=2*k):
                left, right = w[:k], w[k:]
                orbit = set()
                for p, q in product(perms, repeat=2):
                    a, b = compose(left,p), compose(right,q)
                    orbit.update(((a,b), (b,a)))
                require(orbit == {(u[:k], u[k:]) for u in product(range(2), repeat=2*k)
                                  if unordered((u[:k],u[k:])) == unordered((left,right))},
                        "full unordered-content fiber")
        for cuts in product((0,1), repeat=k):
            if not any(cuts):
                continue
            template = tuple(sum(cuts[:i]) for i in range(m))
            for a,b in combinations(sorted(set(template)), 2):
                rest = list(template)
                rest.remove(a)
                rest.remove(b)
                table = {}
                for z in sorted(set(permutations(template))):
                    for j in range(m):
                        pair = split(z, j, tuple(rest))
                        key = a if z[j] == b else z[j]
                        require(table.setdefault(key, unordered(pair)) == unordered(pair),
                                "split depends on hidden letter")
                        checked += 1
                # Track positions symbolically. A fixed outer letter consumes no variables.
                for old, h in ((1,1), (2,3)):
                    uses = Counter()
                    for j in list(range(m))*old:
                        pair = split(tuple(range(m)), j, (-1,)*(m-2))
                        for p in range(h):
                            for half in pair[::(-1)**p]:
                                uses.update(x for x in compose(half, perms[p % len(perms)]) if x >= 0)
                    require(uses == dict.fromkeys(range(m), m*old*h), "active multiplicities")
    require(unordered(split((1,1,2),0,(2,))) != unordered(split((2,1,1),0,(2,))),
            "wrong extra letter")
    print(f"templates OK  {checked} slot substitutions, all merge pairs through length 5")


def test_profiles():
    # Exhaust the entire C2 base at two colors. One active position fails on parity.
    cube = tuple(product((0,1), repeat=3))
    single = [w for w in cube if sum(w) == 1]
    for coloring in product((0,1), repeat=8):
        table = dict(zip(cube, coloring, strict=True))
        require(any(table[u] == table[v] and dist2(u,v) == 2
                    for u,v in combinations(single,2)), "two active positions")
    require(all(sum(u)%2 != sum(v)%2 for u,v in combinations(cube,2) if dist2(u,v) == 1),
            "one active position")
    # Two slots with one extra fixed point 2. The second raw slot is enormous.
    # Its single-1 words are indexed sparsely. Use all first-slot contexts
    # as ternary integers. Two distinct profile indices can agree at context 0.
    first = 2**3 + 1
    contexts = 3**first
    last = 1 << contexts
    require((first,contexts) == (9,19683), "profile counts")

    def color(prefix, suffix_index):
        # For single-1 suffixes read the prefix bit of the profile.
        # None denotes two 2s at the chosen positions. Other words may have color 0.
        digit = prefix % 4
        if suffix_index is None:
            return digit // 2
        return ((suffix_index % last) >> prefix) % 2 ^ (digit % 2)

    require(color(0,0) == color(0,2) and color(1,0) != color(1,2), "short profile")
    require(all(color(i,0) == color(i,last) for i in range(contexts)), "raw slot invariance")
    profiles = [tuple(color(3**j, v) for v in (0,last,None)) for j in range(first)]
    require(len(set(profiles)) == 2 and profiles[0] != profiles[1], "singleton context")
    i,j = next((i,j) for i,j in combinations(range(first),2) if profiles[i] == profiles[j])
    a = (3**i,3**j,2*(3**i+3**j))
    b = (0,last,None)
    classes = {}
    for u,v in product(range(3), repeat=2):
        key = (u == 2, v == 2)
        value = color(a[u],b[v])
        require(classes.setdefault(key, value) == value, "simultaneous profiles")
    require(len(set(classes.values())) == 2, "different orbits may differ")
    # Ordinary, nonuniform two-letter collapse on a larger alphabet. A
    # third letter is passed through the entire differing interval.
    counts = set()
    for colors in product(range(3),repeat=4):
        i,j = next((i,j) for i,j in combinations(range(4),2) if colors[i] == colors[j])
        image = [(0,)*i + (x,)*(j-i) + (1,)*(3-j) for x in range(3)]
        require(image[0].count(0) == j and image[1].count(0) == i
                and image[2].count(2) == j-i, "line collapse")
        counts.add(j-i)
    require(counts == {1,2,3}, "ordinary multiplicities may vary")
    print("profiles OK   256 binary colorings, 19683 raw contexts, simultaneous changes")


def test_transitive():
    cube = tuple(product((-1,1), repeat=3))
    table = [[dist2(x,y) for x in cube] for y in cube]
    group = [g for g in permutations(range(8))
             if all(table[i][j] == table[g[i]][g[j]] for i,j in combinations(range(8),2))]
    require(len(group) == 48 and rank(rows(cube)) == 7, "dependent transitive family")
    require(all(Counter(g[i] for g in group) == dict.fromkeys(range(8),6) for i in range(8)),
            "transitive group")
    family = tuple((11,) + p for p in cube)
    subset = (6,0,2,7,3)
    pts = tuple(family[i] for i in subset)
    require(rank([(1,)+p for p in family]) == 4 and rank(rows(family)) == 7, "proper affine span")
    require(len({tuple(sorted(dist2(p,q) for q in pts)) for p in pts}) > 1,
            "subset need not be transitive")
    # A fixed example filling with four active entries plus a constant.
    # This tests distance bookkeeping for a *given* filling, not existence.
    g0,g1,g2,g3 = group[::12]
    images = tuple(tuple(Q(x,2) for j in (4, g0[i], g1[i], g2[i], g3[i]) for x in family[j]) + (0,)
                   for i in subset)
    require(similar(pts, images, 1) and not similar(pts, images, Q(5,4)), "active count scale")
    require(all(len(p) == 21 for p in images), "dimension order")
    print("transitive OK 48 isometries, dependent cube, nontransitive subset in a proper flat")


def test_log():
    def power_series(a, b, n):
        return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(n+1))

    for n in range(2,10):
        log = (0,) + tuple(Q((-1)**(j+1),j) for j in range(1,n+1))
        for h in range(-5,6):
            # (1+z)^h - 1 in Q[z]/(z^(n+1)).
            z = (0,) + tuple(Q(prod(h-i for i in range(j)),factorial(j)) for j in range(1,n+1))
            value = [0]*(n+1)
            p = (1,) + (0,)*n
            for j in range(1,n+1):
                p = power_series(p,z,n)
                value = [a+log[j]*b for a,b in zip(value,p,strict=True)]
            require(value == [h*x for x in log], "negative Laurent powers")
    # Exact quotient repair in the two-label example. The order-2 jet
    # F=(Y^2-XY)/2, X=x-1 and Y=y-1, ALREADY cancels on both quotients.
    # Higher truncated logarithms still agree through degree 2 but their
    # restriction at a negative-power relation need not vanish identically.
    jet = {(0,2): Q(1,2), (0,1): Q(-1,2), (1,1): Q(-1,2), (1,0): Q(1,2)}
    reversed_axis = {(i,-j): w for (i,j),w in jet.items()}
    require(cancels(jet, ((0,), (1,))) and cancels(reversed_axis, ((0,), (-1,))),
            "exact integer evaluation kernels")
    bad_jet = {(0,2): Q(1,2), (0,1): Q(-3,2), (0,0): 1,
               (1,1): Q(1,2), (1,0): Q(-1,2)}
    require(moment(bad_jet) == moment(reversed_axis) and low_zero(bad_jet)
            and not cancels(bad_jet, ((0,),(-1,))), "jet alone fails")
    print("log lift OK   signed exponents, quotient repair beyond quadratic order")


def test_switch():
    # Both ratios are measured on squared distances. Each square root weight
    # is implemented by a rational vector of that norm in orthogonal blocks.
    heavy = ((0,4),(5,1))
    light = (heavy[0], (1,5))
    q = Q(1,17)
    require(similar(heavy,light,q), "input scales")
    weights = ((5,2,1),(5,3,0))
    require([Q(dot(w,w),64) for w in weights] == [Q(15,32),Q(17,32)], "interval lengths")

    def blocks(word, switch):
        for i, letter in enumerate(word):
            for j, w in enumerate(weights):
                p = light if i in switch and j == 1 else heavy
                yield tuple(Q(x*z,8) for z in w for x in p[letter])

    words = tuple(product((0,1),repeat=2))
    lines = []
    for u,v in combinations(words,2):
        if any(x > y for x,y in zip(u,v,strict=True)):
            continue
        active = {i for i in range(2) if u[i] != v[i]}
        switched = active if len(active) == 2 else set()
        end = []
        for w in (u,v):
            before = tuple(blocks(w,set()))
            after = tuple(blocks(w,switched))
            require(list(map(sorted,before)) == list(map(sorted,after)), "orbit retention")
            end.append(sum(after, ()))
        require(similar(heavy,end,1), "switched line")
        lines.append((words.index(u),words.index(v),len(active)))
    require(len(lines) == 5, "binary line count")
    found = set()
    for coloring in product((0,1),repeat=4):
        good = frozenset(t for i,j,t in lines if coloring[i] == coloring[j])
        require(good, "finite line")
        found.add(good)
    require(found == {frozenset((1,)),frozenset((2,)),frozenset((1,2))},
            "neither variable count alone works")
    require(not similar(heavy, [sum(blocks(w,set()),()) for w in ((0,0),(1,1))],1),
            "unchanged double line")
    for n in range(1,33):
        for q in (Q(1,n+1), Q(1,3*n)):
            cuts = [(Q(1,t)-q)/(1-q) for t in range(1,n+1)] + [0]
            lengths = [a-b for a,b in zip(cuts[:-1],cuts[1:],strict=True)]
            require(min(lengths)>0 and sum(lengths)==1, "strict cut order")
            for t in range(1,n+1):
                require(t*(sum(lengths[t-1:])+q*sum(lengths[:t-1])) == 1, "exact scale")
        if n > 1:
            for q, sign in ((Q(1,n),0), (Q(2,n+1),-1)):
                first = (Q(1,n)-q)/(1-q)
                require((first == 0 if sign == 0 else first < 0), "strict cut threshold")
    print("switch OK     all binary two-position lines and palettes, cuts through 32")


def packed_walk(n, radius):
    """Evaluate two-variable nonnegative polynomials as wide integers.

    Use X = base**stride, Y = base and translate the supports first.
    Separate signs at the very end. All intermediate answers we unpack
    have total coefficient mass below base. No carries can mix the atoms.
    """
    width = 2*radius+1
    denominator = 2*16**(n-1)*width**6
    size = ((n*denominator).bit_length()+7)//8
    stride = 4*(n-1)+6*radius+3
    height = 2*(n-1)+6*radius+2
    Y = 1 << (8*size)
    X = Y**stride
    # The two laws are translated by (1,2) to clear negative exponents.
    common = X*Y*(1+10*Y+Y*Y)
    p = common + 2*(Y**4+X**2)
    q = common + 2*Y**2*(1+X**2)
    walk, remainder = divmod(p**n-q**n, p-q)
    require(remainder == 0, "exact geometric quotient")
    block = ((X**width-1)//(X-1))*((Y**width-1)//(Y-1))
    walk *= block**3
    # Twice the signed law translated by (1,0).
    positive = ((X+Y**2)*walk).to_bytes(size*height*stride, "little")
    negative = ((X+1)*Y*walk).to_bytes(size*height*stride, "little")
    x0, y0 = n+3*radius, 2*(n-1)+3*radius
    answer = {}
    for i in range(0,len(positive),size):
        w = int.from_bytes(positive[i:i+size], "little") - int.from_bytes(negative[i:i+size], "little")
        if w:
            x,y = divmod(i//size, stride)
            answer[x-x0,y-y0] = w
    expected = n*denominator
    require(low_zero(answer) and cancels(answer, ((0,),(1,))), "packed quotient")
    require(moment(answer) == ((0, -expected//2),(-expected//2,expected)), "packed Gram")
    energy = sum(-y*y*w for (x,y),w in answer.items() if w < 0)
    return len(answer), Q(energy,expected)


def test_recovery():
    # Conjugate points 1 +/- sqrt(2), radius sqrt(2). At X=Y=sqrt(2)
    # and at Y=-X, inspect both the scalar and tensor equations.
    signs = (Root(0,1), Root(0,-1))
    h = [-ONE,-ONE,-ONE,ONE]
    for twist in (False,True):
        mat = []
        for x in signs:
            u, v = ONE+x, ONE+(x.bar() if twist else x)
            mat.append([ONE,v,u,u*v])
        errors = evaluate(mat,h)
        require(errors == [Root(-4 if twist else 0)]*2, "mixed sphere residual")
        for j in (1,2,3):
            minor = [[r[0],r[j]] for r in mat]
            delta = determinant(minor)
            require((delta == ZERO) == (twist and j == 3), "conjugate singularity")
            if j == 3:
                require(delta == Root(0,0 if twist else -4), "minor orientation")
            sol = [delta*t for t in h]
            sol[0] += -(errors[0]*minor[1][1]+-(errors[1]*minor[0][1]))
            sol[j] += -(errors[1]+-errors[0])
            require(evaluate(mat,sol) == [ZERO,ZERO], "two-label tensor correction")
            if not twist:
                require([delta.inverse()*u for u in sol] == h, "tensor normalization")
    # Restrict the degree-four log expansion to X2=X1^2. Write X1=1+z.
    # The input to log(1+w) then becomes w=2z+z^2.
    linear = { (i,):Q((-1)**(i+1),i) for i in range(1,5) }
    curved = combine(*((Q((-1)**(i+1),i), {(i+t,):comb(i,t)*2**(i-t) for t in range(i+1)})
                       for i in range(1,5)))
    restricted = convolve(curved,combine((Q(1,2),curved),(-1,linear)))
    require(min(restricted) == (6,), "truncated lift fails past degree five")
    repaired = combine((Q(1,2),convolve({(0,1):1,(0,0):-1},{(-2,1):1,(0,0):-1})))
    require(cancels(repaired, ((0,),(2,))) and low_zero(repaired)
            and moment(repaired) == ((0,-1),(-1,1)), "two-label exact repair")
    require(not dot(line(((0,0),(2,2)),(1,1)),(1,1,1)), "collinear separator obstruction")
    for n in range(1,9):
        for t in range(1,n+1):
            alpha = (Q(9,t)-1)/8
            for i,j in combinations(range(5),2):
                f = [tuple(int(k==a) for k in range(5)) for a in (i,j)]
                big = [tuple(Q(z,3) for z in v)*9 for v in f]
                small = [b[:5]+(Q(1,3),0,0,0,0)*8 for b in big]
                require(all(sorted(u)==sorted(v) for u,v in zip(big,small,strict=True)),
                        "five-label histograms")
                value = alpha*dist2(*big)+(1-alpha)*dist2(*small)
                require(t*value == dist2(*f) != (t+1)*value, "wrong active count")
    require(packed_walk(4,1) == (230,Q(14449,82944)), "small packed fixture")
    count,energy = packed_walk(32,4)
    require(count == 9248 and 0 < energy < Q(1,3), "large packed fixture")
    require(energy == Q(384418850092439801989190785173336224328371,
                        3767500028308967874196651348919715209674752), "large exact energy")
    print("packed OK     230 atoms at 14449/82944, 9248 atoms below 1/3")
    print("recovery OK   conjugate points, degree-six residual, 36 five-label cuts")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check-refs", action="store_true")
    if parser.parse_args().check_refs:
        sources()
    test_geometry()
    test_tensor()
    test_log()
    test_lattice()
    test_padding()
    test_cosets()
    test_templates()
    test_profiles()
    test_transitive()
    test_switch()
    test_recovery()
    print("PASS independent finite checks | NO_FORCED_LINK beyond the audited arguments")


if __name__ == "__main__":
    main()
