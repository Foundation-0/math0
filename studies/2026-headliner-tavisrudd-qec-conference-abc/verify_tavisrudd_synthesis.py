#!/usr/bin/env python3
"""Exact replay. No file access, random choices, optional packages or asserts."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def transpose(a):
    return tuple(zip(*a))


class Field:
    """Digits low to high. Reduction rules give the residue of X**e."""
    def __init__(self, q):
        p, rule = {4: (2, (1, 1)), 8: (2, (1, 1, 0)),
                   9: (3, (2, 0))}.get(q, (q, (0,)))
        e = len(rule)
        self.p, self.e, self.q, self.el = p, e, q, range(q)
        check(p**e == q)
        digits = [tuple(i // p**j % p for j in range(e)) for i in self.el]

        def index(v):
            return sum((x % p) * p**j for j, x in enumerate(v))

        def times(a, b):
            v = [0] * (2*e-1)
            for j, x in enumerate(a):
                for k, y in enumerate(b):
                    v[j+k] += x*y
            for j in range(2*e-2, e-1, -1):
                for k, c in enumerate(rule):
                    v[j-e+k] += v[j]*c
            return index(v[:e])

        add = self.add = [[index(x+y for x, y in zip(a, b))
                           for b in digits] for a in digits]
        mul = self.mul = [[times(a, b) for b in digits] for a in digits]
        self.neg = [r.index(0) for r in add]
        self.inv = [None] + [r.index(1) for r in mul[1:]]
        for a, b, c in product(self.el, repeat=3):
            check(add[a][b] == add[b][a] and add[a][0] == a and
                  mul[a][b] == mul[b][a] and mul[a][1] == a and
                  mul[mul[a][b]][c] == mul[a][mul[b][c]] and
                  add[add[a][b]][c] == add[a][add[b][c]] and
                  mul[a][add[b][c]] == add[mul[a][b]][mul[a][c]], q, a, b, c)
        self.frob = []
        for a in self.el:
            b = 1
            for _ in range(p):
                b = mul[b][a]
            self.frob.append(b)

    def sum(self, terms):
        s = 0
        for x in terms:
            s = self.add[s][x]
        return s

    def reduce(self, rows):
        """RREF, recording pivot columns."""
        a = [list(row) for row in rows]
        pivots = []
        for j in range(len(a[0])):
            k = len(pivots)
            pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
            if pivot is None:
                continue
            a[k], a[pivot] = a[pivot], a[k]
            scale = self.mul[self.inv[a[k][j]]]
            a[k] = [scale[x] for x in a[k]]
            for i, row in enumerate(a):
                if i != k and row[j]:
                    scale = self.mul[self.neg[row[j]]]
                    a[i] = [self.add[x][scale[y]] for x, y in zip(row, a[k])]
            pivots.append(j)
            if len(pivots) == len(a):
                break
        return tuple(tuple(row) for row in a[:len(pivots)]), pivots

    def kernel(self, rows):
        a, pivots = self.reduce(rows)
        basis = []
        for j in range(len(a[0])):
            if j not in pivots:
                v = [0]*len(a[0])
                v[j] = 1
                for i, r in zip(pivots, a):
                    v[i] = self.neg[r[j]]
                basis.append(tuple(v))
        return tuple(basis)

    def normal(self, g):
        """Right block after systematic reduction and scaling the border to 1."""
        rows, piv = self.reduce(g)
        m = len(rows)
        check(piv == list(range(m)))
        a = [r[m:] for r in rows]
        return tuple(tuple(self.mul[self.mul[x][a[0][0]]]
                           [self.inv[self.mul[row[0]][y]]]
                           for x, y in zip(row, a[0])) for row in a)

    def conductor(self, g, h_dual):
        basis = self.kernel(tuple(self.mul[x][y] for x, y in zip(u, v))
                            for u in g for v in h_dual)
        check(len(basis) <= 1 and all(all(v) for v in basis), g, h_dual)
        return basis

    def twist(self, g):
        return tuple(tuple(self.frob[x] for x in row) for row in g)

    def classify(self, g):
        """All four ordinary blocks, then all additive sectors by Schur products."""
        m = len(g)
        h = self.kernel(g)
        a, b = self.normal(g), self.normal(h)
        ones = ((1,)*(2*m),)
        check(self.conductor(g, h) == self.conductor(h, g) == ones)
        direct, reverse = self.conductor(g, g), self.conductor(h, h)
        d = len(direct)
        check(d == len(reverse) == int(a == b))
        if direct:
            check(tuple(self.mul[x][y] for x, y in zip(direct[0], reverse[0]))
                  == ones[0])
        self_hits, dual_hits = [], []
        u, v, normal = g, h, a
        for j in range(self.e):
            same, other = self.conductor(u, h), self.conductor(u, g)
            check(len(same) == len(self.conductor(v, g)) == int(normal == a))
            check(len(other) == len(self.conductor(v, h)) == int(normal == b))
            if same:
                self_hits.append(j)
            if other:
                dual_hits.append(j)
            u, v, normal = self.twist(u), self.twist(v), self.twist(normal)
        check(u == g and v == h and normal == a)
        if len(self_hits) > 1:
            check((self.q, m, self_hits, dual_hits) == (9, 2, [0, 1], [0, 1]))
            return d, 'Sp4'
        if d:
            check(dual_hits == [0])
            return d, 'SL'
        if dual_hits:
            check(self.q in (4, 9) and dual_hits == [1])
            return d, 'U'
        return d, 'T'

    def orders(self):
        mul, add, neg, f = self.mul, self.add, self.neg, self.frob
        sl = torus = unitary = 0

        def form(a, b, c, d):
            return add[mul[a][f[d]]][neg[mul[b][f[c]]]]

        for a, b, c, d in product(self.el, repeat=4):
            if add[mul[a][d]][neg[mul[b][c]]] == 1:
                sl += 1
                torus += int(b == c == 0)
            if self.e == 2 and form(a, c, a, c) == form(b, d, b, d) == 0:
                unitary += int(form(a, c, b, d) == 1)
        q = self.q
        check((sl, torus) == (q*(q*q-1), q-1))
        orders = {'SL': sl, 'T': torus}
        if self.e == 2:
            check(unitary == (q-1)*(self.p+1)*self.p)
            orders['U'] = unitary
        if q == 9:
            orders['Sp4'] = symplectic_bases()
        return orders


def symplectic_bases():
    # All symplectic bases of the standard alternating space in dimension four.
    vectors = list(product(range(3), repeat=4))

    def pair(x, y):
        return (x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]) % 3

    zero = {x: {y for y in vectors if pair(x, y) == 0} for x in vectors}
    one = {x: {y for y in vectors if pair(x, y) == 1} for x in vectors}
    count = 0
    for x in vectors:
        for y in one[x]:
            plane = zero[x] & zero[y]
            check(len(plane) == 9)
            count += sum(len(one[u] & plane) for u in plane)
    check(count == 3**4 * (3**2-1) * (3**4-1))
    return count


def systematic(a):
    return tuple(tuple(int(i == j) for j in range(len(a))) + row
                 for i, row in enumerate(a))


def mds(field, g):
    m = len(g)
    return all(len(field.reduce(rows)[0]) == m
               for rows in combinations(transpose(g), m))


def charts(field, m):
    head = (1,)*m
    choices = product(range(2, field.q), repeat=(m-1)**2)
    for v in choices:
        a = (head,) + tuple((1,) + v[i*(m-1):(i+1)*(m-1)] for i in range(m-1))
        g = systematic(a)
        if mds(field, g):
            check(field.normal(g) == a)
            yield a, field.classify(g)


def orbit_profile(field, catalogue, semilinear):
    todo = set(catalogue)
    sizes = []
    while todo:
        seed = todo.pop()
        stack = [seed]
        size = 0
        while stack:
            a = stack.pop()
            size += 1
            g = list(transpose(systematic(a)))
            neighbours = [field.twist(a)] if semilinear else []
            for i in range(len(g)-1):
                g[i], g[i+1] = g[i+1], g[i]
                neighbours.append(field.normal(transpose(g)))
                g[i], g[i+1] = g[i+1], g[i]
            for b in neighbours:
                check(catalogue[b] == catalogue[seed])
                if b in todo:
                    todo.remove(b)
                    stack.append(b)
        sizes.append(size)
    check(sum(sizes) == len(catalogue))
    return tuple(sorted(sizes))


def shadow(n, q):
    tests = []
    for t in range(n+1):
        terms = [sum((-1)**h*comb(t, h)*comb(n-t, j-h)
                     for h in range(min(t, j)+1)) for j in range(n+1)]
        value = sum(Q(k, q**min(j, n-j)) for j, k in enumerate(terms))
        check(t % 2 == 0 or value == 0)
        tests.append(value)
    return tests


# (torus, unitary, SL2, Sp4), monomial orbit sizes, semilinear orbit sizes.
EXPECTED = {
    2: ((0, 0, 0, 0), (), ()),
    3: ((0, 0, 0, 0), (), ()),
    4: ((0, 2, 0, 0), (2,), (2,)),
    5: ((0, 0, 6, 0), (6,), (6,)),
    7: ((80, 0, 60, 0), (20, 60, 60), (20, 60, 60)),
    8: ((270, 0, 120, 0), (30, 30, 30, 120, 180), (90, 120, 180)),
    9: ((660, 12, 210, 0), (12, 30, 120, 120, 180, 180, 240),
        (12, 30, 180, 180, 240, 240)),
}


def field_audit():
    for q in (2, 3, 4, 5, 7, 8, 9):
        field = Field(q)
        orders = field.orders()
        # Algebra only on the two-site Bell state.
        bell = ((1, 1),)
        check(mds(field, bell) and
              field.conductor(bell, bell) == ((field.neg[1], 1),))
        print("q", q, "label orders", orders, "projective",
              {k: q*q*v for k, v in orders.items()})
        for m in (2, 3):
            catalogue = dict(charts(field, m))
            if catalogue:
                check(min(shadow(2*m, q)) >= 0)
            profile = sorted(Counter(catalogue.values()).items())
            mono = orbit_profile(field, catalogue, False)
            semi = orbit_profile(field, catalogue, True)
            counts = Counter(catalogue.values())
            numbers = tuple(counts[k] for k in
                            ((0, 'T'), (0, 'U'), (1, 'SL'), (1, 'Sp4')))
            check(sum(numbers) == len(catalogue))
            if m == 2:
                extra = int(q == 9)
                sizes = {2: (), 7: (2, 3), 9: (1, 6)}.get(q, (q-2,))
                check(numbers == (0, 0, q-2-extra, extra) and mono == semi == sizes)
            else:
                check((numbers, mono, semi) == EXPECTED[q])
            print(" m", m, "profile", profile, "monomial", mono, "semilinear", semi)
    gap = -shadow(12, 3)[12] / sum(comb(12, j) for j in (2, 4, 6, 8, 10))
    check(gap == Q(80, 248589))
    print("AME(12,3) marginal purity gap", gap)


def binary_splitting():
    """Over F4 use actions on the Pauli basis, phases measured in quarters."""
    f = Field(4)
    m = f.mul
    # Encode (x,z) as x + 4*z. Addition is bitwise xor.
    labels = range(16)
    ident = tuple((u, 0) for u in labels)

    def cocycle(u, v):
        z = m[u//4][v % 4]
        return 2*(z ^ f.frob[z])

    def lift(matrix, signs):
        a, b, c, d = matrix
        image = [(m[a][x] ^ m[b][z]) + 4*(m[c][x] ^ m[d][z])
                 for z in f.el for x in f.el]
        check(len(set(image)) == 16)
        phases = [0]*16
        for u in range(1, 16):
            v = u & -u
            w = u ^ v
            if not w:
                phases[u] = cocycle(image[u], image[u])//2 + 2*int(bool(signs & v))
            else:
                phases[u] = (phases[v]+phases[w]+cocycle(image[v], image[w])
                             - cocycle(v, w)) % 4
        for u, v in product(labels, repeat=2):
            check((image[u] ^ image[v]) == image[u ^ v])
            check((phases[u]+phases[v]+cocycle(image[u], image[v])
                   - phases[u ^ v]-cocycle(u, v)) % 4 == 0)
        return tuple(zip(image, phases))

    def compose(g, h):
        return tuple((g[i][0], (g[i][1]+j) % 4) for i, j in h)

    shear = next(g for g in (lift((1, 0, 1, 1), s) for s in labels)
                 if compose(g, g) == ident)
    other = lift((0, 3, 2, 1), 0)
    stack, seen = [ident], {ident}
    while stack:
        g = stack.pop()
        for h in (shear, other):
            k = compose(g, h)
            if k not in seen:
                stack.append(k)
                seen.add(k)
    images = {tuple(i for i, j in g) for g in seen}
    check(len(images) == len(seen) == 60)
    # Over F8 a section on the additive shear subgroup would force
    # t -> 1/sqrt(t) (and 0 -> 0) to be additive.
    f = Field(8)
    u = [0] + [f.frob.index(f.inv[t]) for t in range(1, 8)]
    check(u[1 ^ 2] != u[1] ^ u[2])
    print("SL2(4) section", len(seen), "SL2(8) shear obstruction", u[3], u[1] ^ u[2])


def gram(rows):
    return tuple(tuple(sum(x*y for x, y in zip(u, v)) for v in rows) for u in rows)


def conference(c):
    n = len(c)
    return gram(c) == tuple(tuple((n-1)*int(i == j) for i in range(n))
                            for j in range(n))


def cut(c, s):
    return tuple(tuple(x for j, x in enumerate(c[i]) if j not in s) for i in s)


def det3(a):
    (x, y, z), (u, v, w), (r, s, t) = a
    return x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)


def order_six():
    pairs = tuple(combinations(range(1, 6), 2))
    for signs in product((-1, 1), repeat=10):
        a = [[int(i != j) for i in range(6)] for j in range(6)]
        for (i, j), x in zip(pairs, signs):
            a[i][j] = a[j][i] = x
        if not conference(a):
            continue
        for s in combinations(range(6), 3):
            i, j, k = s
            v = (a[j][k], a[i][k], a[i][j])
            b = cut(a, s)
            g = gram(b)
            check(abs(det3(b)) == 4)
            check(g == tuple(tuple(4*int(r == l)-x*y for l, y in enumerate(v))
                             for r, x in enumerate(v)))
            # Coefficients of det(tI-G/5) in descending order.
            tr = sum(g[i][i] for i in range(3))
            second = sum(g[i][i]*g[j][j]-g[i][j]**2
                         for i, j in combinations(range(3), 2))
            coeff = (1, -Q(tr, 5), Q(second, 25), -Q(det3(g), 125))
            check(coeff == (1, -Q(9, 5), Q(24, 25), -Q(16, 125)))
        yield a


def order_ten():
    # Extend the quadratic character table of F9 by a positive border.
    f = Field(9)
    squares = {f.mul[x][x] for x in range(1, 9)}
    c = [[0] + [1]*9]
    for i in f.el:
        c.append([1] + [0 if i == j else
                        (1 if f.add[i][f.neg[j]] in squares else -1)
                        for j in f.el])
    check(conference(c) and tuple(map(tuple, c)) == transpose(c))
    hist = Counter()
    for s in combinations(range(10), 5):
        g = gram(cut(c, s))
        hist[Q(sum(x*x for row in g for x in row), 81)] += 1
    check(hist == {Q(145, 81): 72, Q(59, 27): 180})
    print("order 10 oriented purity frequencies", sorted(hist.items()))


def bridge(matrices):
    for q, expected in ((5, (1, 'SL')), (9, (0, 'U')), (11, (0, 'T'))):
        f = Field(q)
        roots = [x for x in f.el if f.mul[x][x] == 5 % f.p]
        check(len(roots) == (1 if q == 5 else 2))
        count = 0
        for a, t in product(matrices, roots):
            def shift(x):
                return tuple(tuple(x if i == j else a[i][j] % f.p for j in range(6))
                             for i in range(6))

            g, h = shift(t), shift(f.neg[t])
            check(all(f.sum(f.mul[x][y] for x, y in zip(u, v)) == 0
                      for u in g for v in h))
            rows, piv = f.reduce(g)
            dual, _ = f.reduce(h)
            check(len(piv) == len(dual) == 3 and mds(f, rows) and mds(f, dual))
            check(f.classify(rows) == expected)
            check(f.reduce(f.kernel(rows))[0] == dual)
            if q == 9:
                check(f.twist(g) == h)
            count += 1
        print("shifted conference q", q, "cases", count, "type", expected)


def exponent_audit():
    a, rho = Q(13, 5), Q(12, 7)
    elementary = Q(3, 2), a-1, Q(10, 3)-2*a/3, 4-a
    check(elementary == (Q(3, 2), Q(8, 5), Q(8, 5), Q(7, 5)))
    lam = (4+5*rho)/(3+3*rho)
    zero = 4-2*lam+rho*(5-3*lam)
    line = rho-(rho-1)*(2*lam-Q(14, 5))
    plane = 3*lam-4+rho*(4-9*lam/4)
    check(lam == zero == Q(88, 57))
    check(line == Q(86, 57) and plane == Q(204, 133))
    check(max(Q(3, 2), 3-lam, line, plane) < lam)
    check(max(elementary)-lam == Q(16, 285))
    print("elementary", max(elementary), "cubic zero/line/plane", zero, line,
          plane, "gap", max(elementary)-lam)


def radical_box(limit):
    rad = [1]*(limit+1)
    phi = list(range(limit+1))
    for p in range(2, limit+1):
        if rad[p] == 1:
            for j in range(p, limit+1, p):
                rad[j] *= p
                phi[j] -= phi[j]//p

    def key(a, b):
        # In a primitive sum the three factors are pairwise coprime.
        return rad[a]*rad[b]*rad[a+b]

    sizes = Counter()
    weights = Counter()
    pairs = ordered = 0
    for c in range(2, limit+1):
        for a in range(1, c//2+1):
            b = c-a
            if gcd(a, b) != 1:
                continue
            r = key(a, b)
            w = 3 if a == b else 6
            pairs += sizes[r]
            ordered += 2*w*weights[r]
            sizes[r] += 1
            weights[r] += w
    check(sum(sizes.values()) == 1 + sum(phi[3:])//2)
    check(sizes[2] == 1 and ordered == 72*pairs)
    check(pairs == sum(comb(k, 2) for k in sizes.values()))
    n = isqrt(limit)
    k = (n-1).bit_length()-1
    constructed = 0
    for a, b in combinations(range(1, n+1), 2):
        if gcd(a, b) == 1:
            d = b-a
            same = key(a, b) == key(a*a, b*b-a*a)
            check(same == (d & (d-1) == 0) and a+b < b*b)
            if same:
                check(sizes[key(a, b)] >= 2)
                constructed += 1
    check(constructed == n + k*((n+1)//2) - 2**k)
    result = (sum(sizes.values()), len(sizes), sum(v >= 2 for v in sizes.values()),
              max(sizes.values()), pairs, ordered, constructed)
    print("X", limit, "sums keys repeated max pairs ordered constructed", result)
    return result


def main():
    field_audit()
    binary_splitting()
    matrices = list(order_six())
    check(len(matrices) == 12)
    print("order 6 normal forms", len(matrices), "oriented cuts", 20*len(matrices),
          "spectrum 1/5 4/5 4/5")
    order_ten()
    bridge(matrices)
    exponent_audit()
    boxes = {10: (16, 8, 3, 5, 16, 1152, 3),
             100: (1522, 912, 259, 22, 1921, 138312, 17),
             1000: (152096, 120888, 14954, 58, 105006, 7560432, 79)}
    for limit, expected in boxes.items():
        check(radical_box(limit) == expected)
    print("PASS")


if __name__ == '__main__':
    main()
