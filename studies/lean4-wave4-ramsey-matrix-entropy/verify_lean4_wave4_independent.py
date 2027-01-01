"""Offline, deterministic source and finite witness audit. No theorem elaboration."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
UPSTREAM = ROOT / "refs" / "upstream_math" / "lean" / "ComparatorChallenges"


class Defect(Exception):
    """A failed invariant, independent of interpreter optimization."""


def need(condition, reason):
    if not condition:
        raise Defect(reason)


def reject(test, reason):
    try:
        test()
    except Defect as exc:
        need(str(exc) == reason, f"unexpected rejection {exc}")
    else:
        raise Defect(f"accepted mutation {reason}")


def squared(x, y):
    need(len(x) == len(y), "dimension")
    return sum((a-b)**2 for a, b in zip(x, y))


def rank(rows, prime=None):
    """Eliminate in Q or a prime field, with no column selection heuristic."""
    pivots = {}
    for row in rows:
        r = list(map(Q, row)) if prime is None else list(row)
        for i in range(len(r)):
            if not r[i]:
                continue
            if i not in pivots:
                if prime is None:
                    pivots[i] = [v / r[i] for v in r]
                else:
                    pivots[i] = [(v * pow(r[i], -1, prime)) % prime for v in r]
                break
            r = [v-r[i]*w for v, w in zip(r, pivots[i])]
            if prime is not None:
                r = [v % prime for v in r]
    return len(pivots)


def orbit_tests():
    # Every binary coloring of all length-three words.
    for palette in product(range(2), repeat=8):
        bits = (1, 2, 4)
        i, j = next((i, j) for i, j in combinations(bits, 2) if palette[i] == palette[j])
        pair = [tuple(int(bool(w & b)) for b in bits) for w in (i, j)]
        need(Q(squared(*pair), 2) == 1, "fixed activity")
    parity = [i.bit_count() % 2 for i in range(8)]
    need(all(parity[i] != parity[i ^ j] for i in range(8) for j in (1, 2, 4)),
         "single active slot obstruction")

    def compose(a, b):
        return tuple(a[j] for j in b)

    points = tuple(range(4))
    group = list(permutations(points))
    stabilizer = [p for p in group if p[3] == 3]
    for p in group:
        need({compose(h, p) for h in stabilizer} ==
             {q for q in group if q.index(3) == p.index(3)}, "stabilizer")
        for j in points:
            swap = list(points)
            swap[j], swap[3] = swap[3], swap[j]
            need(compose(swap, p).index(3) == p.index(j), "inverse index")
    reject(lambda: need(compose((1, 2, 3, 0), (3, 1, 2, 0)).index(3) ==
                        (1, 2, 3, 0).index(0), "right action"), "right action")
    # Merge 0 with 1, including repeated letters and indices.
    for word in ((0, 1), (0, 1, 2), (0, 0, 1, 1, 2), (0, 1, 2, 3)):
        tail = list(word)
        tail.remove(0)
        tail.remove(1)
        profiles = defaultdict(set)
        for z in permutations(word):
            for j, letter in enumerate(z):
                halves = (tuple(sorted(z[:j] + z[j+1:])), tuple(sorted(tail + [letter])))
                profiles[max(1, letter)].add(tuple(sorted(halves)))
        need(all(len(v) == 1 for v in profiles.values()), "template split")
    for d in range(4):
        cube = tuple(product((-1, 1), repeat=d))
        for p, q in product(cube, repeat=2):
            flip = tuple(x*y for x, y in zip(p, q))
            image = [tuple(x*y for x, y in zip(flip, v)) for v in cube]
            need(image[cube.index(p)] == q and
                 all(squared(v, w) == squared(image[i], image[j])
                     for i, v in enumerate(cube) for j, w in enumerate(cube)),
                 "transitive isometry")
    need(rank(map(products, cube)) == 7, "cube rank")


def products(point):
    p = (1,) + point
    return tuple(x*y for x in p for y in p)


def circle_tests():
    unit = ((1, 0), (-1, 0), (0, 1), (0, -1), (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5)))
    center = (Q(2, 7), Q(-1, 3))
    ring = tuple(tuple(a + 3*b for a, b in zip(center, p)) for p in unit)
    need(all(squared(p, center) == 9 for p in ring), "sphere")
    for k in range(1, 7):
        for sample in combinations(ring, k):
            need(rank(map(products, sample)) == min(k, 5), "ordered row rank")
            if k == 6:
                continue
            for p in sample:
                others = [z for z in sample if z != p]
                factors = []
                for j in range(0, len(others), 2):
                    x, y = others[j]
                    if j+1 < len(others):
                        u, v = others[j+1]
                        a, b = v-y, x-u
                    else:
                        a, b = p[0]-x, p[1]-y
                    factors.append((-a*x-b*y, a, b))
                factors += [(1, 0, 0)] * (2-len(factors))
                coeff = [a*b for a in factors[0] for b in factors[1]]
                for z in sample:
                    val = sum(a*b for a, b in zip(products(z), coeff))
                    need((val != 0) == (z == p), "separator")
    reject(lambda: need(rank(map(products, ring)) == 6, "six rows"), "six rows")
    reject(lambda: need(rank(map(products, (ring[1],)*2)) == 2, "collision"), "collision")
    simplex = ((0, 0), (1, 0), (0, 1))
    need(rank([(1,)+x for x in simplex]) == rank(map(products, simplex)) == 3 and
         all(squared(x, (Q(1, 2),)*2) == Q(1, 2) for x in simplex), "full span")
    need(rank(map(products, ())) == 0 and products(()) == (1,), "empty dimensions")


def combine(*terms):
    mass = defaultdict(Q)
    for c, law in terms:
        for x, v in law.items():
            mass[x] += c*v
    return {x: v for x, v in mass.items() if v}


def convolve(left, right):
    out = defaultdict(Q)
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            out[a+c, b+d] += x*y
    return combine((1, out))


def moments(law):
    return tuple(sum(v*x**i*y**j for (x, y), v in law.items())
                 for i, j in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)))


def fibers(law):
    for sign in (-1, 1):
        values = defaultdict(Q)
        for (a, b), c in law.items():
            values[a+sign*b] += c
        need(not any(values.values()), "evaluation fiber")


def lattice_tests():
    p = {(0, i): Q(1, 2) for i in (-1, 1)}
    q = {(i, 0): Q(1, 2) for i in (-1, 1)}
    diff = combine((1, p), (-1, q))
    nu = combine((2, diff), (-1, convolve(diff, {(1, 0): 1})))
    error = combine((1, nu), (-1, diff))
    need(error and moments(error) == (0,)*6, "third order")
    fibers(nu)
    reject(lambda: fibers(combine((1, nu), (1, {(0, 0): 1}))), "evaluation fiber")
    box = {x: Q(1, 9) for x in product(range(-1, 2), repeat=2)}
    kernel = convolve(convolve(box, box), box)
    series = combine((1, convolve(p, p)), (1, convolve(p, q)), (1, convolve(q, q)))
    mu = convolve(nu, convolve(kernel, series))
    fibers(mu)
    need(moments(mu) == (0, 0, 0, -3, 0, 3), "scaled second moment")
    main = convolve(kernel, combine((1, convolve(p, convolve(p, p))),
                                    (-1, convolve(q, convolve(q, q)))))
    rest = convolve(error, convolve(kernel, series))
    need(mu == combine((1, main), (1, rest)), "telescoping")
    reject(lambda: need(mu == combine((1, main), (-1, rest)), "error sign"), "error sign")
    # Variation of a single box difference, including both faces.
    for r in range(1, 6):
        b = {(i, 0): Q(1, 2*r+1) for i in range(-r, r+1)}
        der = convolve(b, {(1, 0): 1, (0, 0): -1})
        need(sum(map(abs, der.values())) == Q(2, 2*r+1), "box boundary")

    left = ((0, 1, 2, 3), (3, 2, 1, 0))
    right = (left[0], (1, 0, 2, 3))
    need(all(sorted(a) == sorted(b) for a, b in zip(left, right)), "coordinate orbit")
    ratio = Q(squared(*right), squared(*left))
    cuts = [(Q(1, t)-ratio)/(1-ratio) for t in (1, 2, 3)] + [Q(0)]
    widths = [a-b for a, b in zip(cuts, cuts[1:])]
    need(cuts[0] == 1 and min(widths) > 0, "cut partition")
    for mask in range(1, 8):
        count = mask.bit_count()
        def check_switch(threshold):
            total = sum(width*squared(*(right if j < threshold else left))
                        for i in range(3) if mask & (1 << i)
                        for j, width in enumerate(widths, 1))
            need(total == squared(*left), "switch scale")
        check_switch(count)
        reject(lambda: check_switch(count+1), "switch scale")


def prescribed(i, j):
    if max(i, j) < 64:
        if i >= 32 and j >= 59:
            return ((i-32) // 2**(63-j)) % 2
        return int(i != j)
    if min(i, j) < 64:
        return int(max(i, j) - min(i, j) == 64)
    return int(i == 65 or j == 64)


def anchor_certificate():
    # Independent construction by rows, with explicit unit signatures.
    rows = []
    for i in range(64):
        s = [1]*64
        s[i] = 0
        if i >= 32:
            s[59:] = [int(b) for b in format(i-32, "05b")]
        rows.append(tuple(s))
    cols = tuple(zip(*rows))
    for axis, weight in ((rows, 58), (cols, 48)):
        need(len(set(axis)) == 64 and min(map(sum, axis)) >= weight and
             min(sum(r[:32]) for r in axis) == 31, "rigid anchor")
    need({r[59:] for r in rows[32:]} == set(product(range(2), repeat=5)), "all bit words")
    pattern = [r+(int(i == 0), int(i == 1)) for i, r in enumerate(rows)]
    pattern.extend([(1, 0)+(0,)*62+(1, 0), (0, 1)+(0,)*62+(1, 1)])
    def check(entries):
        need(all(entries[i][j] == prescribed(i, j) for i, j in product(range(66), repeat=2)),
             "fixed pattern")
    check(pattern)
    broken = list(pattern)
    broken[33] = broken[33][:59]+broken[33][59:64][::-1]+broken[33][64:]
    reject(lambda: check(broken), "fixed pattern")
    reject(lambda: check(pattern[:-2]+pattern[-2:][::-1]), "fixed pattern")


def matrix_tests():
    anchor_certificate()
    # State variables are the two child-parent and two child-child bits.
    corner = (1, 0, 1, 1)
    def survivors(modes):
        states = []
        for u, w, v, z in product((0, 1), repeat=4):
            tables = ((1, u, 1, 1), (1, 0, 1, w), (u, v, 1, 1), (z, w, 1, 1))
            if all(tables[j] != corner for j in modes):
                states.append((u, w, v, z))
        need(states == [(1, 0, 1, 0)], "propagation")
    survivors(range(4))
    for omitted in range(4):
        reject(lambda: survivors(set(range(4))-{omitted}), "propagation")

    for height in range(1, 5):
        m = 1 << height
        n = (386*height+2)*m
        pairs = list(product(range(m), repeat=2))
        # Protected cells can use either root/dummy offsets or the leaf path.
        for r, c in ((0, 1), (0, 2), (2, 1)):
            coord = [(x, y, (x+y) % m) for x, y in pairs]
            need({(v[r], v[c]) for v in coord} == set(pairs), "protected disjointness")
        reject(lambda: need(len({(x, x) for x, y in pairs}) == m*m, "lost offset"),
               "lost offset")
        dummy = (-1, 0, 0)

        def blocks(level, sign, parity=None):
            return [(level, p, sign if level < height else 0) for p in range(1 << level)
                    if parity is None or p % 2 == parity]

        def order(a, axis):
            d, p, s = a
            if a == dummy:
                return (4*axis,)
            return tuple(1+((p >> i) & 1) for i in reversed(range(d))) + (s*axis*2+1,)

        def size(a):
            return m if a == dummy else m >> a[0]

        def bit(a, b):
            if dummy in (a, b):
                return 1
            d, p, s = a
            e, q, t = b
            if d not in (e, e+1) or (s and s != t):
                return 0
            return int((p >> (d-e)) + int(t < 0) <= q)

        both = [dummy] + [b for d in range(height+1) for s in
                          ((-1, 1) if d < height else (0,)) for b in blocks(d, s)]
        need(sum(map(size, both))+64*6*height*m == n, "host dimension")
        for axis in (1, -1):
            need(len(set(order(x, axis) for x in both)) == len(both), "order ties")
        modes = []
        for d in range(1, height+1):
            for s in (1, -1):
                parents, children = blocks(d-1, s), blocks(d, s)
                first, second = (children, parents) if s == 1 else (parents, children)
                modes.append((first, second, [dummy], parents))
                for parity in (0, 1):
                    part = blocks(d, s, parity)
                    cols = (parents, part) if s == 1 else (part, parents)
                    modes.append((part, [dummy], *cols))
        need(len(modes) == 6*height, "mode count")
        for a in both[1:]:
            for start in (0, 2):
                degree = sum(a in role for mode in modes for role in mode[start:start+2])
                need(degree <= 4, "tree incidence")
        # Count ordered choices per role after restricting to a single matched mode.
        totals = defaultdict(int)
        for A, B, C, D in modes:
            need(not set(A).intersection(B) and not set(C).intersection(D), "ambiguous roles")
            for a, b, c, d in product(A, B, C, D):
                if order(a, 1) >= order(b, 1) or order(c, -1) >= order(d, -1):
                    continue
                if (bit(a, c), bit(a, d), bit(b, c), bit(b, d)) != corner:
                    continue
                need(b == dummy and a == c and a[0] == height and
                     d == (height-1, a[1]//2, -1), "non-leaf copy")
                totals[c[1]] += size(a)*size(c)*size(d)
        need(totals == dict.fromkeys(range(m), 2), "parent offsets")
        for budget in range(m*m+1):
            remaining = sum(totals[col] for row, col in pairs if row*m+col >= budget)
            need(remaining * m**128 == 2*m**128*(m*m-budget), "restricted repair count")
        need(Q(m*m, n*n) == Q(1, (386*height+2)**2) < 1, "distance normalization")

    # Bound real powers for specific rational parameters by integer ceiling.
    for c, C in ((Q(1, 10**6), Q(1, 2)), (Q(1, 10**9), Q(11, 3)), (Q(1), Q(71))):
        k = -(-2*C // 1)
        h = 1
        while 2*(386*h+2)**k >= c * 4**h:
            h *= 2
        d, m = 386*h+2, 2**h
        need(k >= 2*C and 2*m**130 < c*Q(1, d**k)*(d*m)**132, "strict removal bound")


def array_tests():
    # Two slots, dimension two each. Include (i,i) and all disjoint lists
    # modulo permutation of the four rows. A small instance of the basis test.
    prime = 2147483647
    need(all(prime % d for d in range(2, 46341)), "prime field")
    tuples = list(product(range(8), repeat=2))
    rows = [(1, 2**i, 3**j, 2**i * 3**j) for i, j in tuples]
    support = [(1 << i) | (1 << j) for i, j in tuples]

    def disjoint(start, used, indices):
        if len(indices) == 4:
            need(rank((rows[i] for i in indices), prime) == 4, "array basis")
            return 1
        return sum(disjoint(i+1, used | support[i], indices+(i,))
                   for i in range(start, len(rows)) if not used & support[i])

    count = disjoint(0, 0, ())
    # k ordered off-diagonal pairs and 4-k singletons, unordered as a family.
    expected = sum(comb(8, 4+k)*factorial(4+k)//(factorial(k)*factorial(4-k))
                   for k in range(5))
    need(count == expected, "disjoint count")
    bad = [(1, 2**i, 2**i, 4**i) for i in range(4)]
    reject(lambda: need(rank(bad, prime) == 4, "equal slot vectors"), "equal slot vectors")
    # Full small field. A projective line of labels has one exceptional
    # label per nonzero difference. Exhaust all pairs and one-step fibers.
    pts = list(product(range(5), repeat=2))
    def labels(v):
        x, y = v
        return {i: (x+i*y) % 5 for i in range(5)} | {5: y}
    for x, y in combinations(pts, 2):
        a, b = labels(x), labels(y)
        keep = [j for j in a if a[j] != b[j]]
        need(len(keep) == 5 and all(a[j] != b[j] for j in keep), "label deletion")


def signed_tests():
    # Balls of paths generated by label equalities, including disconnected graphs.
    s, u = 3, 3
    H = s*s*2**u
    vertices = range(31)
    types = (3, 5, 6, 7)
    labels = [tuple((v+i) // 2 for v in vertices) for i in range(u)]
    distances = {}
    for mask in types:
        for start in vertices:
            dist = {start: 0}
            todo = [start]
            for z in todo:
                for x in vertices:
                    if x not in dist and any(mask & (1 << j) and labels[j][x] == labels[j][z]
                                             for j in range(u)):
                        dist[x] = dist[z]+1
                        todo.append(x)
            distances[start, mask] = dist

    def ball(v, mask, r):
        return {x for x, d in distances[v, mask].items() if d <= r}

    columns = {(2, 3): Q(5, 13), (19, 5): Q(-5, 13), (9, 6): Q(1, 13),
               (25, 7): Q(-1, 13), (6, 7): Q(1, 13)}
    need(sum(map(abs, columns.values())) == 1, "signed budget")
    def missed(i):
        return sum(abs(w) for (_, mask), w in columns.items() if not mask & (1 << i))
    i = min(range(u), key=missed)
    need(0 < missed(i) <= Q(1, s), "missing mass")
    approx = defaultdict(Q)
    exact = defaultdict(Q)
    changes = defaultdict(int)
    for j in range(s):
        r = 3**j-1
        live = [(v, mask) for v, mask in columns if mask & (1 << i)]
        balls = {k: ball(*k, r) for k in columns}
        for k in columns:
            for x in balls[k]:
                exact[x] += columns[k] / s
        slots = 0
        while live:
            def weight(z):
                return sum(abs(columns[k]) for k in live if z in balls[k])
            z = max(vertices, key=weight)
            if weight(z) <= Q(1, s):
                break
            slots += 1
            rep = labels[i].index(labels[i][z])
            weights = defaultdict(Q)
            for v, mask in list(live):
                k = (v, mask)
                if z not in balls[k]:
                    continue
                live.remove(k)
                weights[mask] += columns[k]
                replacement = ball(rep, mask, 2*r+1)
                need(balls[k] <= replacement <= ball(v, mask, 3*r+2), "ball sandwich")
                for x in replacement - balls[k]:
                    changes[k, x] += 1
            for mask, w in weights.items():
                integer = (w*H) // 1
                need(-H <= integer <= H and 0 <= w-Q(integer, H) < Q(1, H), "floor")
                for x in ball(rep, mask, 2*r+1):
                    approx[x] += Q(integer, H*s)
        need(0 < slots <= s, "slot bound")
    need(changes and max(changes.values()) == 1, "telescoping indicators")
    need(all(abs(approx[v]-exact[v]) <= Q(4, s) for v in vertices), "decoder")
    reject(lambda: need(0 <= Q(-1, 13)-Q(int(Q(-H, 13)), H), "round to zero"),
           "round to zero")


def cover_tests():
    # A separate exact witness for the original predicates at one pair.
    # K = radius * cube. The two signed tests below cover entire intervals.
    n, a, b, radius = 12, Q(101, 100), Q(3, 2), Q(21, 20)
    need(a >= 1 and b >= 1 and 1 < radius <= 2, "body parameters")
    # In each coordinate, [-radius,0] and [0,radius] use centers -1 and 1.
    for sign in (-1, 1):
        need(max(abs(t-sign) for t in (0, sign*radius)) <= 1, "primal intervals")
    vertices = set(product((-radius, radius), repeat=n))
    need(len(vertices) == 2**n and 2*radius > 2, "primal packing")
    # If t is the largest absolute coordinate of a point of the polar,
    # its norm after subtracting sign(t) / n on that index is bounded by
    # min(n*t,1) - t + |t-1/n|. This is affine on each of two segments.
    def dual_bound(scale):
        for t in (Q(0), Q(1, n), Q(1)):
            need(scale*radius*(min(n*t, 1)-t+abs(t-Q(1, n))) <= 1, "dual intervals")
    dual_bound(a)
    reject(lambda: dual_bound(2*a), "dual intervals")
    centers = [tuple(Q(sign, n) if j == i else Q(0) for j in range(n))
               for i in range(n) for sign in (-1, 1)]
    def check_axes(test):
        for i in range(n):
            for sign in (-1, 1):
                need(any(a*radius*sum(abs(int(i == j)*sign-v) for j, v in enumerate(center))
                         <= 1 for center in test), "missing center")
    check_axes(centers)
    reject(lambda: check_axes(centers[1:]), "missing center")
    def power(dual, primal, exponent):
        need(0 < dual and exponent >= b and dual**exponent < primal, "strict power")
    power(len(centers), len(vertices), -(-b // 1))
    reject(lambda: power(0, 1, 2), "strict power")
    reject(lambda: power(2, 4, 2), "strict power")
    for exponent in (1, 2, 7):
        for s in range(2, 5):
            h = 3**(s-1)
            r = 2*exponent*h*s*s
            D = r**h
            need(2*exponent*s*s*h*r**(h-1) == D and exponent + D//2 < D, "power slack")


def lifted_kernel():
    # Split algebra Q x Q with first projection and diagonal inclusion.
    # The first component of D has a right inverse. The second component
    # makes the lifted square matrix singular, so inversion would fail.
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))
    def mv(D, w):
        return tuple(dot(row, w) for row in D)
    B = ((1, 0), (0, 1), (0, 0))
    v = (-2, 1, 1)
    for axis, D in enumerate((((1, 0, 2), (0, 1, -1)), ((1, 2, 3), (2, 4, 1)))):
        (a, b), (c, d) = (tuple(dot(row, col) for col in zip(*B)) for row in D)
        det, adj = a*d-b*c, ((d, -b), (-c, a))
        need(det == 1-axis, "nonunit")
        correction = mv(B, mv(adj, mv(D, v)))
        z = tuple(det*x-y for x, y in zip(v, correction))
        need(mv(D, z) == (0, 0) and (axis or v == z), "adjugate lift")
        if axis:
            reject(lambda: need(mv(D, v) == (0, 0), "only projected"), "only projected")
            reject(lambda: need(det != 0, "unit pivot"), "unit pivot")


def normalization_tests():
    # Realize SignedRows on the square. Add one identical nonzero
    # gradient to both lists so the alternating-product correction matters.
    common = [(0, 1, -1)]
    pos = [(0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)] + common
    neg = [(1, 0, 0), (1, 0, 0), (-1, 0, 0), (-1, 0, 0)] + common
    points = list(product((-1, 1), repeat=2))
    def evaluations(rows, x):
        return [c+u*x[0]+v*x[1] for c, u, v in rows]
    scale = 2
    trace = sum(u*u+v*v for _, u, v in neg)
    for x in points:
        need(sorted(evaluations(pos, x)) == sorted(evaluations(neg, x)), "square fibers")
    for x, y in product(points, repeat=2):
        delta = (x[0]-y[0], x[1]-y[1])
        plus = squared(evaluations(pos, x), evaluations(pos, y))
        minus = squared(evaluations(neg, x), evaluations(neg, y))
        corr = sum(Q((u[i]*delta[j]-u[j]*delta[i])**2, 2)
                   for _, *u in neg for i, j in product(range(2), repeat=2))
        D = squared(x, y)
        need(plus-minus == scale*D and minus+corr == trace*D, "alternating products")
        need(Q(plus+corr, scale+trace) == D and
             Q(minus+corr, scale+trace) == Q(trace, scale+trace)*D, "normalization")
    reject(lambda: need(trace < scale, "tiny trace"), "tiny trace")


def contraction_tests():
    # On a square, equal evaluation fibers survive every intercept shift.
    square = tuple(product((-1, 1), repeat=2))
    law = {(0, i, j): Q(1, 2) for i, j in ((0, 1), (0, -1), (1, 0), (-1, 0))}
    law.update({(t, 0, 0): Q(-1) for t in (-1, 1)})

    def shift(rows, offset):
        return {(t+offset, x, y): c for (t, x, y), c in rows.items()}

    def loss(rows):
        return sum(max(0, -c)*(x*x+y*y) for (_, x, y), c in rows.items())

    def certify(rows, scale=1, labels=square):
        need(sum(rows.values()) == 0, "affine total")
        for a, b in labels:
            masses = defaultdict(Q)
            for (t, x, y), c in rows.items():
                masses[t+a*x+b*y] += c
            need(not any(masses.values()), "affine marginal")
        for i, j in ((2, 0), (1, 1), (0, 2)):
            entry = sum(c*x**i*y**j for (_, x, y), c in rows.items())
            need(entry == scale*int(i != j), "affine moment")

    current = combine((2, law), (-1, shift(law, 1)))
    certify(current, labels=square+square[:1])
    need(loss(current) == 2, "nonzero loss")
    for n in (1, 2, 4, 8, 16, 32):
        def contract(offset):
            candidate = combine((Q(1, 2), current), (Q(1, 2), shift(current, offset)))
            certify(candidate)
            need(2*loss(candidate) <= loss(current), "contraction")
            return candidate
        reject(lambda: contract(0), "contraction")
        current = contract(n)
        need(loss(current) == Q(1, n), "exact loss")
        cleared = {w: 4*n*c for w, c in current.items()}
        need(all(c.denominator == 1 for c in cleared.values()), "cleared weights")
        certify(cleared, 4*n)
        reject(lambda: certify(cleared), "affine moment")
    # With no labels, a moment does not force zero total mass.
    raw = {(0, 1, 0): 1, (0, 0, 1): 1}
    reject(lambda: certify(raw, labels=()), "affine total")
    corrected = combine((1, raw), (-2, {(0, 0, 0): 1}))
    certify(corrected, labels=())
    need(loss(raw) == loss(corrected) == 0, "mass repair")

    # A fourth difference in the four evaluation kernels. Distinct subset
    # choices are counted separately, even when sums coincide.
    increments = ((1, 2), (-1, 1), (2, -3), (-3, 1))
    def differences(omit):
        rows = defaultdict(Q)
        for mask in product((0, 1), repeat=len(square)):
            t, x, y = 1, 2, -1
            for i, (a, b) in enumerate(square):
                dx, dy = increments[i]
                if mask[i]:
                    x += dx
                    y += dy
                    if i != omit:
                        t -= a*dx+b*dy
            rows[t, x, y] += (-1)**sum(mask)
        return combine((1, rows))
    error = differences(None)
    need(error and loss(error) > 0, "mixed difference")
    certify(error, 0)
    reject(lambda: certify(differences(0), 0), "affine marginal")
    distorted = combine((1, law), (Q(2, 7), error))
    certify(distorted)
    # Test quadratic descent in a non-diagonal direction on the support.
    def check_form(f):
        for _, x, y in distorted:
            need(-x*x-y*y <= f(x, y) <= 0, "domination")
            need(f(2*x, 2*y) == 4*f(x, y), "quadratic scaling")
        value = sum(c*f(x, y) for (_, x, y), c in distorted.items())
        need(value == f(1, 0)+f(0, 1) <= 0, "quadratic trace")
    check_form(lambda x, y: -Q((x+2*y)**2, 5))
    reject(lambda: check_form(lambda x, y: x*x+y*y), "domination")
    reject(lambda: check_form(lambda x, y: -min(1, x*x+y*y)), "quadratic scaling")

    # Check the finite telescoping identity behind a translation mean.
    offsets = (1, 1, -2)
    for n in (2, 3, 7):
        base = [sum(a*k for a, k in zip(offsets, ks))
                for ks in product(range(n), repeat=len(offsets))]
        def probe(t):
            return Q(1, 1+t*t)
        def boundary(points):
            moved = sum(probe(t+1)-probe(t) for t in points)
            faces = sum(probe(j-2*k+n)-probe(j-2*k)
                        for j, k in product(range(n), repeat=2))
            need(moved == faces and abs(moved) <= 2*n*n, "translation boundary")
        boundary(base)
        reject(lambda: boundary(set(base)), "translation boundary")


def parameter_tests():
    for c, C in ((Q(1, 17), Q(1, 3)), (Q(7, 19), Q(5)), (Q(1, 10**7), Q(32, 7))):
        k = -(-C // 1)
        h = 1
        while (516*h+2)**(2*k) >= c*2**h:
            h *= 2
        d = 516*h+2
        n = d*2**h
        epsilon = Q(2**(2*h), n*n)
        need(epsilon == Q(1, d*d) < 1 and k >= C and
             n**131 < c*epsilon**k*n**132, "chain exponent")
    for i, j, s, m, c, B in ((3, 1, 3, 4, 2, 1), (2, 2, 2, 2, 3, 2)):
        dimension = j*s*s*B+1
        u = i*((c**j)**s*m)**s
        p = u**B+2
        messages = i*(((c*p)**j)**s*m)**s
        need(messages**B == u**B*p**(j*s*s*B) < p**dimension, "message count")
        reject(lambda: need(messages**B < p**(dimension-1), "missing power slack"),
               "missing power slack")


def chain_tests():
    for h in range(1, 5):
        m = 2**h
        need(8*h*64*m + (2*h+1)*2*m == (516*h+2)*m, "chain size")
        def node(i, x):
            return x // 2**abs(h-i)
        def key(row, i, x):
            length = 2**abs(h-i)
            edge = node(i, x)*length + (length if (i < h) == row else 1)
            return edge, 2*h-i if row else i
        def bit(i, j, x, y):
            p, q = node(i, x), node(j, y)
            if i == j:
                return p <= q if i <= h else p < q
            if i == j+1:
                return j < h and p//2 <= q
            return j == i+1 and i >= h and p//2 < q
        matches = 0
        for i in range(2*h):
            high, low = (i+1, i) if i < h else (i, i+1)
            for x, y in product(range(m), repeat=2):
                row = key(True, i+1, x) < key(True, i, y)
                col = key(False, i, x) < key(False, i+1, y)
                p, q = node(i+1, x), node(i, y)
                need(row == (p//2 <= q if i < h else p <= q//2), "row order")
                p, q = node(i, x), node(i+1, y)
                need(col == (p <= q//2 if i < h else p//2 <= q), "column order")
                for z in range(m):
                    if row:
                        need(bit(i+1, low, x, z) or not bit(i, low, y, z), "vertical copy")
                    same = node(high, z) % 2 == node(high, y if i < h else x) % 2
                    if col and same and bit(high, i, z, x) and not bit(high, i+1, z, y):
                        need(i == h and x == z and y//2 == z//2, "horizontal copy")
                        matches += 1
        need(matches*m == 2*m*m, "chain count")


def projection_tests():
    # Two levels of the natural-number construction, r=m=2.
    arrays = tuple(product(range(2), repeat=4))
    vectors = tuple(product(range(4), repeat=2))
    def project(u, x):
        return (u[0]*x[0]+u[1]*x[2], u[0]*x[1]+u[1]*x[3])
    def difference(x, y):
        return tuple(a-b for a, b in zip(x, y))
    def zeros(z):
        # Second-level forbidden indices in [0,128)^2.
        x, y = z
        if y == 0:
            return {(0, j) for j in range(128)}
        return {(i, -i*x//y) for i in range(128) if i*x % y == 0 and 0 <= -i*x//y < 128}
    for x, y in combinations(arrays, 2):
        z = difference(x, y)
        forbidden = {u for u in vectors if project(u, z) == (0, 0)}
        need(len(forbidden)*4 <= len(vectors), "collision bound")
        bad = set()
        for u in vectors:
            if u not in forbidden:
                bad.update(zeros(project(u, z)))
        need(2*(len(forbidden)*128**2 + len(vectors)*len(bad)) <= len(vectors)*128**2,
             "deletion budget")
        for w in arrays:
            if any(u not in forbidden and project(u, x) == project(u, w) for u in vectors):
                # A further link requires one coefficient pair killing both slices.
                v = difference(w, y)
                need(any(v), "first step")
                candidates = zeros(v[:2] if any(v[:2]) else v[2:])
                need(all(t in bad or project(t, (v[0], v[2], v[1], v[3])) != (0, 0)
                         for t in candidates), "two-step path")


# Upstream ComparatorChallenges revision a2bbc6fd79ca59f967fa6599169d1e688ca75185
# SHA256 of the full source, byte length and SHA256 of its declarations
# before helper insertion, then the literal header and final scope stack.
REFERENCES = {
    "EuclideanRamseyTransitive": (
        "81b6f2afdaff49bc8d2841d1cb1dc094b9d1e0fd12b82e8ab069212f032e397c",
        505, "ad8a08f2d88ef230475ec5fe649582629133bc5bc0315e7a71f5043bec32c8ff",
        """theorem subset_of_finite_transitive_ramsey {s t D : ℕ}
    (a : Fin s → Space D) (y : Fin t → Space D)
    (hs : 0 < s) (ha : Function.Injective a) (_hy : Function.Injective y)
    (htrans : ∀ i j : Fin t, ∃ σ : Equiv.Perm (Fin t),
      (∀ k l : Fin t, dist (y (σ k)) (y (σ l)) = dist (y k) (y l)) ∧ σ i = j)
    (hsub : Set.range a ⊆ Set.range y) : Ramsey a := by""",
        ('OAI', 'EuclideanRamsey', 'TransitiveConsequence')),
    "EuclideanRamseyQuadratic": (
        "18006dbc96b366ba98cc80c1b06946268555636481a3c3eed88b01b8ed42a364",
        1050, "003c091336ff466216a3f9e56c2779a5187f4dd2b68eb33c42870486d980383c",
        """theorem spherical_quadraticIndependent_ramsey_all {s d : ℕ}
    (a : Fin s → Space d) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent (Coeff a)
      (fun i : Fin s => fun q : Option (Fin d) × Option (Fin d) =>
        augmented a i q.1 * augmented a i q.2)) : Ramsey a := by""",
        ('OAI', '', 'EuclideanRamsey')),
    "EuclideanRamseyCircle": (
        "23fabb8603a8f3b916eca92a3e371f10ac55a1fa4bf0fa7c9bd33dfcc0712bba",
        494, "14aa17032dcb653c31d50550ab84ca5904563404d849071199678b693b394ce9",
        """theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → Space 2)
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r) : Ramsey a := by""",
        ('OAI', '', 'EuclideanRamsey', 'CircleConsequence')),
    "MatrixRemoval": (
        "1db0fac5a4ddc57a90e9950cfd4e7e4e1681b4c8ce755e6ba5c169f3656b77e9",
        1765, "8dda72e318b618c051cb4c4e57d6946afaf7fa4ca494f3d88df6903d24f02fdc",
        """theorem no_polynomial_removal_bound :
    ∀ c C : ℝ, 0 < c → 0 < C →
  ∃ n : ℕ, 1 ≤ n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ A : BinaryMatrix n,
        fixedDistance A ≥ ε ∧
        (copyCount fixedH A : ℝ) <
          c * Real.rpow ε C * ((n : ℝ) ^ 132) := by""",
        ('OAI', '', 'Problem348')),
    "MetricEntropyDuality": (
        "56e4e4aaa1c1cb998e03aca8f659471996a0428e35736316dfa4cb31f9457cc8",
        1327, "ae3e536bab96b5f49939ac33eb4e20eed46bf6a09f554b0febaf0d0986eb060c",
        """theorem exists_entropy_duality_counterexample_with_covers
    (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (RealSpace (Fin n)),
      IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      b * Real.log (coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) : ℝ) <
        Real.log (coveringNumber K (cube (Fin n)) : ℝ) := by""",
        ('OAI', '', 'MetricEntropyDuality')),
}

# Entries in this table must be reviewed manually. A source hash never
# substitutes for an upstream declaration or kernel check.
REVIEWED = {
    "EuclideanRamseyCircle": "f293e632873b412f653bc15d926a6a6e42655839ebbb51ef3adc6f63a2a2d7a1",
    "EuclideanRamseyQuadratic": "06bf773b90b119293804b4a50dc33cd43be29741bea2423421309a7b13b5a668",
    "EuclideanRamseyTransitive": "41b27cf4f680e20ac783f96822116bf608450082c7e6da8a646b4b278294e373",
    "MatrixRemoval": "96369ba652fbf90dc152783b5978e7cc5520cad89a6df2f3757fa2a446f2933d",
    "MetricEntropyDuality": "de3e527c4d559ee87b9068485c894f58f38f92299f5198f238eb995965fbed43",
}


def digest(blob):
    return sha256(blob).hexdigest()


def check_reference(stem, source):
    full, length, prefix, header, _ = REFERENCES[stem]
    need(digest(source) == full, "upstream bytes")
    need(digest(source[:length]) == prefix, "upstream declarations")
    need(source.decode("utf-8").count(header+"\n  sorry\n") == 1, "upstream target")


def active(source):
    """Blank nested block and line comments, retaining line and column numbers.

    The reviewed files do not require strings, escapes, syntax quotations or
    metaprogramming. Reject unsupported syntax instead of silently skipping it.
    """
    result = list(source)
    depth = pos = 0
    while pos < len(source):
        if depth == 0 and source.startswith("--", pos):
            end = source.find("\n", pos)
            end = len(source) if end < 0 else end
            result[pos:end] = " "*(end-pos)
            pos = end
        elif source.startswith("/-", pos):
            result[pos:pos+2] = "  "
            depth += 1
            pos += 2
        elif source.startswith("-/", pos):
            need(depth > 0, "comment nesting")
            result[pos:pos+2] = "  "
            depth -= 1
            pos += 2
        else:
            if depth and source[pos] != "\n":
                result[pos] = " "
            pos += 1
    need(depth == 0, "comment nesting")
    return "".join(result)


def clean_source(source):
    text = active(source)
    need(not re.search(r"(?<![\w'])"
                       r"(?:sorry|admit|axioms?|constants?|sorryAx|opaque|native_decide|unsafe|"
                       r"extern|partial|implemented_by|run_tac|run_cmd|elab|macro|syntax|"
                       r"notation|postulate|initialize|builtin_initialize|by_contra!\?|"
                       r"ofReduceBool|ofReduceNat|exact\?|apply\?|simp\?)(?![\w'])", text),
         "untrusted token")
    need(not re.search(r'["`«»\u200b-\u200f\u202a-\u202e\u2066-\u2069]|^\s*#', text, re.M),
         "unreviewed syntax")
    need(not re.search(r"^\s*(?:include|omit)\b", text, re.M), "section assumptions")
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    stack = []
    for ch in text:
        if ch in pairs.values():
            stack.append(ch)
        if ch in pairs:
            need(stack and stack.pop() == pairs[ch], "delimiters")
    need(not stack, "delimiters")
    return text


def targets(stem, source):
    _, length, pre, header, expected = REFERENCES[stem]
    need(digest(source[:length]) == pre, "declaration prefix")
    original = source.decode("utf-8")
    need("uncompiled_source" in original, "source status")
    code = clean_source(original)
    need(not re.search(r"\bimport\b", code[len(source[:length].decode("utf-8")):]),
         "extra import")
    name = header.split()[1]
    found = 0
    scope = []
    for match in re.finditer(r"^(\S[^\n]*)", code, re.M):
        line = match[1].rstrip()
        m = re.fullmatch(r"(?:noncomputable )?(namespace|section|end)(?:\s+([.\w']+))?", line)
        if m:
            kind, label = m[1], m[2] or ""
            if kind == "end":
                need(scope and scope.pop() == label, "scope")
            else:
                scope.append(label)
        if re.match(rf"theorem\s+{re.escape(name)}(?![\w'])", line):
            need(tuple(scope) == expected, "target scope")
            pos = match.start()
            need(code.startswith(header+"\n", pos), "theorem signature")
            proof = code[pos+len(header):].splitlines()[1:]
            first = next((ln for ln in proof if ln.strip()), "")
            need(first.startswith("  "), "empty proof")
            found += 1
    need(not scope, "scope")
    need(found == 1, "target count")
    mentions = re.findall(rf"(?<![\w']){re.escape(name)}(?![\w'])", code)
    need(len(mentions) == 1, "target reference")
    return code


def lift_chain(code):
    # Check explicit dependencies at the source level. These are textual
    # checks on the reviewed proof bodies. They cannot establish a proof graph.
    deps = {
        "tensorToScales_of_smoothing": ("finiteLift",),
        "smoothing_of_halving": ("clearLaw",),
        "qExtend": ("qExtendStep",),
        "makeMean": ("exists_extension_of_le_sublinear", "tinyDiff"),
        "qMean": ("InterceptMean.makeMean",),
        "qDegree": ("qGrowthDiff", "vanTrim"),
        "qDescent": ("qDegree", "qDouble", "qExpand", "qMoment"),
        "qSeparate": ("qExtend", "qFactor"),
        "qNormalize": ("qMarginals",),
        "qEliminate": ("qShift", "qBoundStep", "qAvgVan"),
        "qNoGap": ("qMean", "qTranslate", "qEliminate", "qDescent"),
        "halving": ("qSeparate", "qNoGap", "qNormalize"),
        "tensorToScales": ("tensorToScales_of_smoothing", "smoothing_of_halving", "halving"),
    }
    for name, uses in deps.items():
        matches = re.findall(rf"^(?:private )?theorem {name}\b[^\n]*(?:\n[ \t][^\n]*)*",
                             code, re.M)
        need(len(matches) == 1, "lift theorem")
        body = matches[0].partition(":=")[2]
        for term in uses:
            need(re.search(rf"(?<![\w']){re.escape(term)}(?![\w'])", body), "lift dependency")
    need("theorem halving : Halving := by" in code and
         "theorem tensorToScales : TensorToScales :=" in code and
         code.count("AffineLift.tensorToScales") == 1, "lift conclusion")


def audit(stem, source, seal):
    code = targets(stem, source)
    if stem in ("EuclideanRamseyQuadratic", "EuclideanRamseyCircle"):
        lift_chain(code)
    need(digest(source) == seal, "reviewed bytes")


def negative_source(stem, source):
    # Run declaration controls even in a reference-free directory.
    h = REFERENCES[stem][3]
    altered = h.replace("≤", "<", 1) if "≤" in h else h.replace("0 < ", "0 ≤ ", 1)
    if altered == h:
        altered = h.replace("Function.Injective", "Function.Surjective", 1)
    need(altered != h, "missing signature control")
    for token in ("sorry", "admit", "axiom", "Lean.sorryAx", "native_decide"):
        reject(lambda: clean_source("/- nested /- text -/ -/\n"+token), "untrusted token")
    clean_source("-- admit\n/- /- sorry -/ axiom -/")
    reject(lambda: clean_source("/- unfinished"), "comment nesting")
    reject(lambda: clean_source("by\n  exact (x]"), "delimiters")
    reject(lambda: targets(stem, b" "+source), "declaration prefix")
    need(h in source.decode(), "control header")
    def substitute(text):
        return source.replace(h.encode(), text.encode(), 1)
    for bad in (h.replace(" := by", " := by trivial"), h.replace("theorem ", "theorem  ")):
        reject(lambda: targets(stem, substitute(bad)), "theorem signature")
    reject(lambda: targets(stem, substitute("namespace Evade\n"+h)), "target scope")
    reject(lambda: targets(stem, substitute("/- "+h+" -/")), "target count")
    reject(lambda: targets(stem, substitute(h+"\n  exact "+h.split()[1])),
           "target reference")
    reject(lambda: audit(stem, source+b"\n", REVIEWED[stem]), "reviewed bytes")
    reject(lambda: targets(stem, substitute(altered)), "theorem signature")
    # A copied header in a comment and a conditional proof used to coexist.
    name = h.split()[1]
    conditional = h.replace(name, name + "_of_lift (hlift : TensorToScales)", 1)
    reject(lambda: targets(stem, substitute("/- " + h + " -/\n" + conditional)), "target count")
    reject(lambda: targets(stem, substitute(h.replace(name, name + " (bad : False)", 1))),
           "theorem signature")
    if stem in ("EuclideanRamseyQuadratic", "EuclideanRamseyCircle"):
        code = active(source.decode())
        reject(lambda: lift_chain(code.replace("smoothing_of_halving halving",
                                               "smoothing_of_halving hyp")), "lift dependency")
        reject(lambda: lift_chain(code.replace("AffineLift.tensorToScales", "extra")),
               "lift conclusion")
    hidden = "variable (__bad : False)\ninclude __bad in\n" + h
    reject(lambda: audit(stem, substitute(hidden), REVIEWED[stem]), "section assumptions")
    assumption = h.replace(" := by", " := by\n  exact True.intro")
    reject(lambda: audit(stem, substitute(assumption), REVIEWED[stem]), "reviewed bytes")
    reject(lambda: targets(stem, substitute("import Mathlib\n"+h)), "extra import")
    reject(lambda: targets(stem, substitute(h+"\n  sorry")), "untrusted token")


def main():
    need(sys.argv[1:] in ([], ["--strict"]), "usage [--strict]")
    need(set(REFERENCES) == set(REVIEWED) and len(REVIEWED) == 5, "source inventory")
    for check in (orbit_tests, circle_tests, lattice_tests, matrix_tests,
                  array_tests, signed_tests, cover_tests, lifted_kernel, chain_tests,
                  projection_tests, normalization_tests, parameter_tests, contraction_tests):
        check()
        print("PASS", check.__name__)
    live = (ROOT / "refs").exists()
    have = []
    for stem in REFERENCES:
        if live:
            original = (UPSTREAM / (stem+".lean")).read_bytes()
            check_reference(stem, original)
            reject(lambda: check_reference(stem, original+b" "), "upstream bytes")
        source = (ROOT / (stem+"Proof.lean")).read_bytes()
        audit(stem, source, REVIEWED[stem])
        negative_source(stem, source)
        have.append(stem)
        print(stem, "header exact",
              "| declarations and mutation controls PASS")
    print(f"uncompiled_source | upstream headers {len(have)}/{len(REFERENCES)} | no elaboration")
    if "--strict" in sys.argv:
        need(len(have) == len(REFERENCES), "unconditional targets missing")


if __name__ == "__main__":
    try:
        main()
    except (Defect, OSError, UnicodeError, KeyError) as problem:
        print("FAIL", problem.filename and Path(problem.filename).name
              if isinstance(problem, OSError) else problem)
        sys.exit(1)
