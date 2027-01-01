"""Independent exact checks. Run with Python 3.10+ and no adjacent data files."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt, prod


def check(truth, witness):
    if not truth:
        raise ArithmeticError(witness)


class CyclicField:
    """Polynomial-basis digit addition and cyclic multiplication tables."""

    def __init__(self, size):
        cycles = {4: (2, 2, [1, 2, 3]), 8: (2, 3, [1, 2, 4, 3, 6, 7, 5]),
                  9: (3, 2, [1, 3, 4, 7, 2, 6, 8, 5])}
        p, e, cycle = cycles.get(size, (size, 1, []))
        self.q, self.p, self.e = size, p, e
        el = self.el = range(size)
        basis = self.basis = [p**k for k in range(e)]
        self.add = [[sum(((x//b % p + y//b) % p)*b for b in basis)
                     for y in el] for x in el]
        self.mul = [[x*y % size for y in el] for x in el]
        for i, x in enumerate(cycle):
            for j, y in enumerate(cycle):
                self.mul[x][y] = cycle[(i+j) % (size-1)]
        a, m = self.add, self.mul
        self.neg = [row.index(0) for row in a]
        self.inv = [0] + [row.index(1) for row in m[1:]]
        for x, y, z in product(el, repeat=3):
            check(a[x][0] == x == m[1][x] and m[x][0] == 0 and
                  a[x][y] == a[y][x] and m[x][y] == m[y][x] and
                  a[x][a[y][z]] == a[a[x][y]][z] and
                  m[x][m[y][z]] == m[m[x][y]][z] and
                  m[x][a[y][z]] == a[m[x][y]][m[x][z]], (size, x, y, z))
        self.trace = []
        for index in el:
            t, y = 0, index
            for _ in basis:
                t = a[t][y]
                prev = y
                for _ in range(p-1):
                    y = m[y][prev]
            check(t < p, "trace")
            self.trace.append(t)

    def det(self, rows):
        if not rows:
            return 1
        if len(rows) == 1:
            return rows[0][0]
        s = 0
        for j, x in enumerate(rows[0]):
            minor = [r[:j] + r[j+1:] for r in rows[1:]]
            term = self.mul[x][self.det(minor)]
            s = self.add[s][self.neg[term] if j % 2 else term]
        return s

    def charts(self, k):
        # [I | A] with a border of ones. For k = 2 or 3, entries,
        # cofactors and determinant together test every square minor.
        choices = tuple((1,) + r for r in permutations(range(2, self.q), k-1))
        for tail in permutations(choices, k-1):
            a = ((1,)*k,) + tail
            det = self.det(a)
            if not det:
                continue
            b = []
            for i in range(k):
                row = []
                for j in range(k):
                    co = self.det([r[:j]+r[j+1:] for r in a[:i]+a[i+1:]])
                    row.append(self.mul[self.inv[det]][co if (i+j) % 2 else self.neg[co]])
                b.append(row)
            if any(0 in r for r in b):
                continue
            for i, j in product(range(k), repeat=2):
                dot = int(i == j)
                for x, y in zip(a[i], b[j]):
                    dot = self.add[dot][self.mul[x][y]]
                check(dot == 0, "dual graph")
            yield a, b

    def additive_maps(self):
        # Enumerate images of a prime-field basis with no semilinearity assumption.
        for images in product(self.el, repeat=self.e):
            values = []
            for x in self.el:
                s = 0
                for b, y in zip(self.basis, images):
                    s = self.add[s][self.mul[x//b % self.p][y]]
                values.append(s)
            yield tuple(values)


class LabelAudit:
    """Transport each local block around the fundamental four-cycles of K(k,k)."""

    def __init__(self, f):
        self.f = f
        self.maps = tuple(f.additive_maps())
        self.linear = frozenset(map(tuple, f.mul))
        self.cache = {}
        self.counts = {}

    def commute(self, u, v):
        # f(ux)=v f(x). Equality on the basis suffices for additive maps.
        if (u, v) not in self.cache:
            m = self.f.mul
            self.cache[u, v] = frozenset(
                h for h in self.maps if all(h[m[u][x]] == m[v][h[x]] for x in self.f.basis))
        return self.cache[u, v]

    def classify(self, a, b):
        f = self.f
        m, inv, k = f.mul, f.inv, len(a)
        # From information site 0 traverse edge (0,j), then backwards
        # through (i,j). Compare with the path through parity site 0.
        def paths(c):
            info = [m[c[0][0]][inv[r[0]]] for r in c]
            loops = [m[m[info[i]][c[i][j]]][inv[c[0][j]]]
                     for i in range(1, k) for j in range(1, k)]
            return info + list(c[0]), loops

        (x, u), (z, v) = map(paths, (a, b))
        weights = {m[r][s] for r, s in zip(x, z)}
        # Local symplecticity after conjugating by diag(r,s) amounts
        # to preserving Tr(rs * determinant). Given the unweighted form
        # this is equivalent to commuting with multiplication by rs.
        sets = []
        for src, dst in ((u, u), (v, u), (u, v), (v, v)):
            valid = self.commute(1, 1)
            for h, j in zip(src, dst):
                valid = valid & self.commute(h, j)
            linear_part = valid & self.linear
            check(len(linear_part) in (1, f.q), "linear block size")
            for w in weights:
                valid = valid & self.commute(w, w)
            # For the hexacode, diag(w,w^-1) is fixed-point free and
            # central even among the surviving additive block maps.
            if f.q == 4 and k == 3:
                i, j = len(sets) % 2, len(sets) // 2
                scalars = (2, inv[2])
                check(valid <= self.commute(scalars[i], scalars[j]), "central element")
            sets.append(valid)
        key = tuple(sets)
        if key not in self.counts:
            linear = tuple(s & self.linear for s in sets)
            dims = tuple(int(len(s) == f.q) for s in linear)
            check(dims in ((1, 0, 0, 1), (1, 1, 1, 1)), dims)
            label = self.frames(linear)
            check(label == (f.q*(f.q*f.q-1) if dims[2] else f.q-1), label)
            all_label = label if key == linear else self.frames(key)
            check(all_label % label == 0, (label, all_label))
            self.counts[key] = (dims[2], label, all_label)
        return self.counts[key]

    def frames(self, blocks):
        # Branch over images of X and Z basis vectors in alternating order.
        # Each prefix must extend in its own column and preserve all pairings.
        f = self.f
        vectors = list(product(f.el, repeat=2))
        pair = [[f.trace[f.add[f.mul[a][d]][f.neg[f.mul[b][c]]]]
                 for c, d in vectors] for a, b in vectors]
        original = [i for t in f.basis for i in (t*f.q, t)]
        choices = {}
        for axis in range(2):
            for g, h in product(blocks[axis], blocks[axis+2]):
                prefix = ()
                for t in f.basis:
                    y = f.q*g[t]+h[t]
                    choices.setdefault((axis, prefix), set()).add(y)
                    prefix += (y,)

        def extend(used):
            j = len(used)
            if j == len(original):
                return 1
            total = 0
            for y in choices[j % 2, used[j % 2::2]]:
                if y and all(pair[y][z] == pair[original[j]][original[i]]
                             for i, z in enumerate(used)):
                    total += extend(used+(y,))
            return total

        return extend(())


def orbits(f, k, catalogue):
    """Direct action of every coordinate order via ordered minors."""
    rest, m, inv = set(catalogue), f.mul, f.inv
    frobenius = []
    for x in f.el:
        y = x
        for _ in range(f.p-1):
            y = m[y][x]
        frobenius.append(y)
    plain, extended = Counter(), Counter()
    while rest:
        root = min(rest)
        rows = [tuple(int(i == j) for j in range(k)) + r for i, r in enumerate(root)]
        dets = {p: f.det([[r[j] for j in p] for r in rows])
                for p in permutations(range(2*k), k)}
        check(all(dets.values()), root)
        single = set()
        for order in permutations(range(2*k)):
            # A common determinant in Cramer's rule cancels on normalising.
            raw = [[dets[order[:i]+(j,)+order[i+1:k]] for j in order[k:]]
                   for i in range(k)]
            norm = tuple(tuple(m[m[x][inv[r[0]]]][m[raw[0][0]][inv[y]]]
                               for x, y in zip(r, raw[0])) for r in raw)
            single.add(norm)
        check(factorial(2*k) % len(single) == 0, "orbit size")
        union, image = set(), single
        for _ in range(f.e):
            if image & union:
                check(image == single, "Galois closure")
                break
            plain[catalogue[root], len(single)] += 1
            union.update(image)
            image = {tuple(tuple(frobenius[x] for x in r) for r in code) for code in image}
        check(image == single, "Frobenius orbit")
        check(union <= rest and all(catalogue[c] == catalogue[root] for c in union),
              "orbit overlaps or label counts change")
        extended[catalogue[root], len(union)] += 1
        rest -= union
    return plain, extended


def shadow():
    # The all-antisymmetric local projectors have a nonnegative joint
    # probability. Expand their product, leaving out the common 2^-12.
    ideal = Q()
    losses = 0
    for subset in range(1 << 12):
        k = subset.bit_count()
        ideal += Q((-1)**k, 3**min(k, 12-k))
        losses += int(k % 2 == 0 and 0 < k < 12)
    check(ideal == Q(-160, 243) and losses == 2046 and
          -ideal/losses == Q(80, 248589), (ideal, losses))
    print("12 qutrits: signed purity", ideal, "even proper terms", losses,
          "maximum excess at least", -ideal/losses)


def binary_checks():
    """Explicit projective matrices over the Gaussian integers, with scale suppressed."""
    f = CyclicField(4)
    unit = ((1, 0), (0, 1), (-1, 0), (0, -1))
    zero = (0, 0)

    def times(u, v):
        a, b = u
        c, d = v
        return a*c-b*d, a*d+b*c

    def compose(u, v):
        def dot(r, s):
            products = [times(a, b) for a, b in zip(r, s)]
            return tuple(map(sum, zip(*products)))
        return [[dot(r, c) for c in zip(*v)] for r in u]

    def same(u, v):
        a, b = next((x, y) for r, s in zip(u, v) for x, y in zip(r, s) if x != zero)
        return b != zero and all(times(y, a) == times(x, b)
                                 for r, s in zip(u, v) for x, y in zip(r, s))

    def pauli(x, z):
        return [[unit[2*f.trace[f.mul[z][j]]] if i == f.add[j][x] else zero
                 for j in f.el] for i in f.el]

    def quadratic(field, t, x):
        active = [b for b in field.basis if x & b]
        phase = lambda i, j: field.trace[field.mul[t][field.mul[i][j]]]
        return (sum(phase(i, i) for i in active)
                + 2*sum(phase(i, j) for i, j in combinations(active, 2))) % 4

    def chirp(t):
        return [[unit[quadratic(f, t, x)] if x == y else zero for y in f.el] for x in f.el]

    fourier = [[unit[2*f.trace[f.mul[i][j]]] for j in f.el] for i in f.el]
    r = compose(pauli(2, 0), chirp(2))
    s = compose(chirp(1), fourier)
    for x, z in product(f.el, repeat=2):
        for g, a, b in ((r, x, z ^ f.mul[2][x]), (s, z, x ^ z)):
            check(same(compose(g, pauli(x, z)), compose(pauli(a, b), g)), "Pauli action")
    identity = pauli(0, 0)
    for g, n in ((r, 2), (s, 3), (compose(r, s), 5)):
        u = identity
        for j in range(1, n+1):
            u = compose(u, g)
            check(same(u, identity) == (j == n), ("projective order", n))
    # Remove the central scalar using the first nonzero entry, and
    # verify closure of the 60 projective matrices without a presentation.
    def canonical(u):
        cells = [entry for row in u for entry in row]
        a, b = next(x for x in cells if x != zero)
        scaled = [times(x, (a, -b)) for x in cells]
        divisor = gcd(*(component for x in scaled for component in x))
        return tuple((x//divisor, y//divisor) for x, y in scaled)

    pending, seen = [identity], set()
    while pending:
        u = pending.pop()
        key = canonical(u)
        if key not in seen:
            seen.add(key)
            check(len(seen) <= 60, "projective kernel")
            pending.extend([compose(u, r), compose(u, s)])
    check(len(seen) == 60, "section order")
    # Count the images independently by their first and second columns.
    columns = {(1, 0, 0, 1)}
    for _ in range(60):
        images = {(a, b ^ f.mul[2][a], c, d ^ f.mul[2][c]) for a, b, c, d in columns}
        images.update((b, a ^ b, d, c ^ d) for a, b, c, d in columns)
        if images <= columns:
            break
        columns.update(images)
    check(len(columns) == len(seen), "distinct label actions")
    print("F4 projective orders r s rs", 2, 3, 5, "section", len(seen))

    f = CyclicField(8)
    forced = []
    for t in f.el:
        possible = []
        for x in f.el:
            # Square the monomial unitary on computational basis states.
            # A Z correction contributes a constant to this squared phase.
            phases = {(quadratic(f, t, y) + quadratic(f, t, y ^ x)) % 4 for y in f.el}
            if len(phases) == 1:
                possible.append(x)
        if t:
            check(len(possible) == 1 and f.mul[t][f.mul[possible[0]][possible[0]]] == 1,
                  ("involutory shifts", t, possible))
            forced.extend(possible)
        else:
            forced.append(0)
    failures = sum(forced[x] ^ forced[y] != forced[x ^ y] for x, y in product(f.el, repeat=2))
    check(failures == 42, "additivity of shifts")
    print("F8 forced shifts", forced, "ordered additivity failures", failures)


def rook_example():
    # The four nonzero squares of F9 are exactly the points on the
    # two coordinate axes in the basis 1,i with i^2 = -1.
    def entry(i, j):
        if i == j:
            return 0
        if 9 in (i, j) or i//3 == j//3 or i % 3 == j % 3:
            return 1
        return -1

    for i, j in product(range(10), repeat=2):
        check(sum(entry(i, v)*entry(v, j) for v in range(10)) == 9*int(i == j),
              "rook conference")
    hist = Counter()
    for four in combinations(range(9), 4):
        half = four+(9,)
        moment = sum(sum(entry(i, t)*entry(t, j) for t in half)**2
                     for i, j in product(half, repeat=2))
        hist[Q(5*81-18*20+moment, 81)] += 1
    check(hist == {Q(145, 81): 36, Q(59, 27): 90}, hist)
    print("order ten projective halves", sorted(hist.items()))


def shadow_controls(q, n):
    for t in range(n+1):
        signs = (1 << t)-1
        value = sum(Q((-1)**((subset & signs).bit_count()),
                      q**min(subset.bit_count(), n-subset.bit_count()))
                    for subset in range(1 << n))
        check(value >= 0 and (t % 2 == 0 or value == 0), (q, n, t))


def groups():
    for q in (2, 3, 4, 5, 7, 8, 9):
        f = CyclicField(q)
        audit = LabelAudit(f)
        # Count both abstract possibilities, including unrealised orders.
        tallies = Counter()
        for a, b, c, d in product(f.el, repeat=4):
            if f.add[f.mul[a][d]][f.neg[f.mul[b][c]]] == 1:
                tallies["SL"] += 1
                tallies["T"] += int(b == c == 0)
        check((tallies["T"], tallies["SL"]) == (q-1, q*(q*q-1)), q)
        print("q", q, "linear preimage sizes T SL", q*q*tallies["T"], q*q*tallies["SL"])
        expected = {
            2: [{}, {}], 3: [{(1, 24, 24): 1}, {}],
            4: [{(1, 60, 60): 2}, {(0, 3, 18): 2}],
            5: [{(1, 120, 120): 3}, {(1, 120, 120): 6}],
            7: [{(1, 336, 336): 5}, {(0, 6, 6): 80, (1, 336, 336): 60}],
            8: [{(1, 504, 504): 6}, {(0, 7, 7): 270, (1, 504, 504): 120}],
            9: [{(1, 720, 720): 6, (1, 720, 51840): 1},
                {(0, 8, 8): 660, (0, 8, 96): 12, (1, 720, 720): 210}],
        }
        for k in (1, 2, 3):
            if k == 1:
                # Bell pair: label algebra only. Rigidity does not apply.
                charts = list(f.charts(1))
                check(charts == [(((1,),), [[f.neg[1]]])], "dimension one")
                check(all(f.mul[x][f.neg[1]] == f.neg[x] for x in f.el), "Bell witness")
                check(audit.frames((audit.linear,)*4) == tallies["SL"], "Bell labels")
                print(" k 1 nullity 1, linear labels", tallies["SL"])
                continue
            else:
                catalogue = {a: audit.classify(a, b) for a, b in f.charts(k)}
                census = Counter(catalogue.values())
                if catalogue:
                    shadow_controls(q, 2*k)
                plain, extended = orbits(f, k, catalogue)
                orbit_numbers = {2: [(0, 0), (0, 0)], 3: [(1, 1), (0, 0)],
                                 4: [(1, 1), (1, 1)], 5: [(1, 1), (1, 1)],
                                 7: [(2, 2), (3, 3)], 8: [(1, 1), (5, 3)],
                                 9: [(2, 2), (7, 6)]}
                check((sum(plain.values()), sum(extended.values())) == orbit_numbers[q][k-2],
                      (q, k, "equivalence classes"))
                print(" orbits", sum(plain.values()), sum(extended.values()),
                      "profiles", sorted(plain.items()), sorted(extended.items()))
                check(census == expected[q][k-2], (q, k, census))
            print(" k", k, "(nullity, linear, additive):frequency", sorted(census.items()))


def signed_matrices(n):
    # Represent a row by its set of negative positions. Orthogonality
    # means Hamming distance (n-2)/2 after dropping the two diagonal sites.
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        rows = [0]*n
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if all(((rows[i] ^ rows[j]) & ~((1 << i) | (1 << j))).bit_count() == n//2-1
               for i, j in edges):
            yield tuple(tuple(0 if i == j else 1-2*(rows[i] >> j & 1)
                              for j in range(n)) for i in range(n))


def cut_check(c):
    tau = Counter()
    for half in combinations(range(6), 3):
        other = sorted(set(range(6)).difference(half))
        i, j, k = half
        v = c[j][k], c[k][i], c[i][j]
        tau[prod(v)] += 1
        r = [[c[h][l] for l in other] for h in half]
        for a, b in product(range(3), repeat=2):
            gram = sum(x*y for x, y in zip(r[a], r[b]))
            check(gram == 4*int(a == b) - v[a]*v[b], (r, v))
        # Cauchy-Binet: elementary symmetric functions of squared
        # singular values by sums of squares of minors of each order.
        coefficients = []
        for size in (1, 2, 3):
            squares = 0
            for src in combinations(range(3), size):
                for dst in combinations(range(3), size):
                    det = 0
                    for perm in permutations(dst):
                        parity = sum(x > y for x, y in combinations(perm, 2))
                        det += (-1)**parity * prod(r[a][b] for a, b in zip(src, perm))
                    squares += det**2
            coefficients.append(Q(squares, 5**size))
        check(coefficients == [Q(9, 5), Q(24, 25), Q(16, 125)], coefficients)
    check(tau == {-1: 10, 1: 10}, tau)


def shifted_chart(f, c, t):
    # Recover parity columns from the first three rows by Cramer's rule.
    # Check the other three rows directly and test all projection minors.
    r = [[t if i == j else x % f.p for j, x in enumerate(row)]
         for i, row in enumerate(c)]
    left = [row[:3] for row in r[:3]]
    det = f.det(left)
    check(det != 0, "singular information block")
    for cols in combinations(range(6), 3):
        check(f.det([[row[i] for i in cols] for row in r[:3]]) != 0, (t, cols))
    a = []
    for i in range(3):
        a.append([f.mul[f.inv[det]][f.det([row[:i] + [row[j]] + row[i+1:3]
                                            for row in r[:3]])] for j in range(3, 6)])
    for row in r:
        for j in range(3):
            total = 0
            for i in range(3):
                total = f.add[total][f.mul[row[i]][a[i][j]]]
            check(total == row[3+j], "row span")
    return a


def conference():
    check(len(list(signed_matrices(2))) == 2 and not list(signed_matrices(4)), "small orders")
    matrices = list(signed_matrices(6))
    check(len(matrices) == 384 and sum(row[0][1:] == (1,)*5 for row in matrices) == 12,
          "order six")
    for c in matrices:
        cut_check(c)
    print("conference: 384 labelled, 12 normalised, 7680 halves, e1,e2,e3=9/5,24/25,16/125")
    for q, expected in ((5, (1, 120, 120)), (9, (0, 8, 96)), (11, (0, 10, 10))):
        f = CyclicField(q)
        audit = LabelAudit(f)
        roots = [t for t in f.el if f.mul[t][t] == 5 % f.p]
        check(len(roots) == (1 if q == 5 else 2), roots)
        for c in matrices:
            charts = {t: shifted_chart(f, c, t) for t in roots}
            for t, a in charts.items():
                b = charts[f.neg[t]]
                for i, j in product(range(3), repeat=2):
                    dot = int(i == j)
                    for x, y in zip(a[i], b[j]):
                        dot = f.add[dot][f.mul[x][y]]
                    check(dot == 0, (q, t, i, j))
                check(audit.classify(a, b) == expected, (q, t, c))
        print("C+tI", q, "instances", len(matrices)*len(roots), "profile", expected,
              "full projective order", q*q*expected[2])


def exponents():
    cutoff = Q(13, 5)
    elementary = max(cutoff-1, Q(3, 2), Q(10, 3)-2*cutoff/3, 4-cutoff)
    rho = Q(12, 7)
    lam = Q(88, 57)
    branches = (4-2*lam+rho*(5-3*lam), rho-(rho-1)*(2*lam-Q(14, 5)),
                3*lam-4+rho*(4-9*lam/4))
    check(branches == (Q(88, 57), Q(86, 57), Q(204, 133)) and
          max(branches) == lam and elementary == Q(8, 5) and elementary-lam == Q(16, 285),
          branches)
    check(max(Q(3, 2), 3-lam, *branches[1:]) < lam, "subsidiary exponents")
    print("elementary", elementary, "cubic", *branches, "gap", elementary-lam)


def support(n):
    primes = set()
    i = 2
    while i*i <= n:
        if n % i == 0:
            primes.add(i)
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        primes.add(n)
    return frozenset(primes)


def box(height):
    # Traverse the coprime-pair tree. Subtracting the smaller from
    # the larger gives the unique parent and strictly decreases height.
    factors = [support(i) for i in range(height+1)]
    buckets = Counter()
    pending = [(1, 1)]
    while pending:
        a, b = pending.pop()
        c = a+b
        if a <= b:
            key = factors[a] | factors[b] | factors[c]
            buckets[prod(key)] += 1
        if a+c <= height:
            pending.append((a, c))
        if c+b <= height:
            pending.append((c, b))
    check(buckets[2] == 1, "short orbit")
    paired = sum(n*(n-1)//2 for n in buckets.values())
    top = max(buckets.values())
    leaders = sorted(r for r, n in buckets.items() if n == top)
    summary = (sum(buckets.values()), len(buckets), sum(n > 1 for n in buckets.values()),
               paired, 2*paired, 72*paired, top, leaders)
    records = {
        10: (16, 8, 3, 16, 32, 1152, 5, [30]),
        100: (1522, 912, 259, 1921, 3842, 138312, 22, [2310]),
        1000: (152096, 120888, 14954, 105006, 210012, 7560432, 58, [2310]),
    }
    check(summary == records[height], (height, summary))
    print("X", height, "sums radicals repeated unordered ordered signed-ordered max leaders", summary)
    # Compare the square construction to the collision table and a
    # separate count by differences. No summand ordering is imposed on
    # the second triple until we insert it into the set of witnesses.
    n = isqrt(height)
    witnesses = set()
    for a, b in combinations(range(1, n+1), 2):
        if gcd(a, b) != 1:
            continue
        short = (a, b, a+b)
        tall = (*sorted((a*a, b*b-a*a)), b*b)
        primes = support(prod(short))
        match = primes == support(prod(tall))
        check(match == ((b-a).bit_count() == 1), (a, b, "difference"))
        if match:
            check(short[2] < tall[2] <= height and gcd(*tall) == 1 and
                  buckets[prod(primes)] >= 2, (short, tall))
            witnesses.add((short, tall))
    by_difference = n-1 + sum((n-(1 << j)+1)//2 for j in range(1, n.bit_length()))
    check(len(witnesses) == by_difference == {10: 3, 100: 17, 1000: 79}[height], witnesses)
    print("square construction", len(witnesses))


if __name__ == "__main__":
    binary_checks()
    groups()
    rook_example()
    conference()
    shadow()
    exponents()
    for limit in (10, 100, 1000):
        box(limit)
    print("Independent exact checks passed")
