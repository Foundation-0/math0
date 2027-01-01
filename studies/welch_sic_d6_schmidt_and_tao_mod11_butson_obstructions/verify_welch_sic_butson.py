"""Exact certificates for Weyl-Heisenberg SICs, the Tao Butson matrix,
mutually unbiased bases, Zauner multiplicities and frame moments.

All arithmetic uses only the Python standard library: integers and
Fraction. There are no floating-point operations, no complex literals,
no exponentiation operator, no pow() calls and no assert statements.
Every failed check raises RuntimeError with a descriptive label.

Run with: python3 -I -B verify_welch_sic_butson.py
"""

from fractions import Fraction as F


def check(cond, label):
    if not cond:
        raise RuntimeError(label)


def power(a, n):
    v = 1
    for _ in range(n):
        v = v * a
    return v


def bar(x):
    return x.conjugate()


# Sparse normal forms for iterated monic extensions. Each algebra is local.
def algebra():
    rules = []
    stars = []
    cache = {}

    class A:
        def __init__(self, t):
            self.t = t

        def __eq__(self, y):
            return self.t == lift(y).t

        def __neg__(self):
            return A({k: -v for k, v in self.t.items()})

        def __add__(self, y):
            d = self.t.copy()
            for k, v in lift(y).t.items():
                d[k] = d.get(k, 0) + v
                if not d[k]:
                    del d[k]
            return A(d)

        __radd__ = __add__

        def __sub__(self, y):
            return self + -y

        def __rsub__(self, y):
            return -self + y

        def __mul__(self, y):
            d = {}
            for i, a in self.t.items():
                for j, b in lift(y).t.items():
                    for k, c in normal(tuple(sorted(i + j))).items():
                        d[k] = d.get(k, 0) + a * b * c
            return A({k: v for k, v in d.items() if v})

        __rmul__ = __mul__

        def __truediv__(self, n):
            return self * F(1, n)

        def conjugate(self):
            r = lift(0)
            for m, v in self.t.items():
                for i in m:
                    v = v * stars[i]
                r = r + v
            return r

    def lift(x):
        if isinstance(x, A):
            return x
        return A({(): x} if x else {})

    def normal(m):
        if m not in cache:
            for i in set(m):
                n, f = rules[i]
                if m.count(i) >= n:
                    j = m.index(i)
                    cache[m] = (A({m[:j] + m[j + n:]: 1}) * f).t
                    break
            else:
                cache[m] = {m: 1}
        return cache[m]

    def root(n, f, star=lambda x: x):
        i = len(rules)
        x = A({(i,): 1})
        rules.append((n, None))
        rules[i] = (n, lift(f(x) if callable(f) else f))
        stars.append(star(x))
        return x

    return root, lift


def divide(a, b):
    q = [0] * (len(a) - len(b) + 1)
    a = a[:]
    for j in reversed(range(len(q))):
        q[j] = a[j + len(b) - 1]
        for i, v in enumerate(b):
            a[i + j] -= q[j] * v
    check(not any(a), "monic division")
    return q


def cyclo(n):
    phi = {}
    for k in range(1, n + 1):
        if n % k:
            continue
        p = [-1] + [0] * (k - 1) + [1]
        for j, factor in phi.items():
            if k % j == 0:
                p = divide(p, factor)
        phi[k] = p
    root, lift = algebra()
    z = root(
        len(p) - 1,
        lambda x: -sum(v * power(x, i) for i, v in enumerate(p[:-1]) if v),
        lambda x: power(x, n - 1),
    )
    check(
        power(z, n) == 1 and all(power(z, k) != 1 for k in range(1, n) if n % k == 0),
        "root order",
    )
    return z, root, lift


def inner(u, v):
    return sum(bar(a) * b for a, b in zip(u, v))


def disp(v, p, q, z):
    d = len(v)
    return [
        power(z, ((d + 1) * p * q + 2 * q * (j - p)) % (2 * d)) * v[(j - p) % d]
        for j in range(d)
    ]


def score(u, v):
    return inner(u, v) * inner(v, u)


def sic(v, z):
    d = len(v)
    norm = inner(v, v)
    check(norm != 0, "zero vector")
    for p in range(d):
        for q in range(d):
            if p or q:
                w = disp(v, p, q, z)
                check(score(v, w) * (d + 1) == norm * norm, ("SIC", d, p, q))
    print("SIC", d, "nonidentity", d * d - 1, "squared", F(1, d + 1))


def zu(v, z):
    d = len(v)
    return [
        sum(
            power(z, ((d + 1) * j * j + 2 * j * k) % (2 * d)) * a
            for k, a in enumerate(v)
        )
        for j in range(d)
    ]


def parallel(v, w):
    k = next(j for j, x in enumerate(v) if x != 0)
    return w[k] != 0 and all(x * w[k] == y * v[k] for x, y in zip(v, w))


def zauner():
    for d in range(2, 16):
        z, _, _ = cyclo(2 * d)
        roots = [power(z, k) for k in range(2 * d)]
        B = [
            [roots[((d + 1) * j * j + 2 * j * k) % (2 * d)] for k in range(d)]
            for j in range(d)
        ]
        for k in range(d):
            check(
                sum(roots[(2 * k * j) % (2 * d)] for j in range(d)) == d * int(k == 0),
                "character sum",
            )
        trB = sum(B[j][j] for j in range(d))
        col = [row[0] for row in B]
        for _ in range(2):
            col = [sum(a * b for a, b in zip(row, col)) for row in B]
        lam = col[0]
        check(
            lam * bar(lam) == d * d * d and all(x == 0 for x in col[1:]), "scalar cube"
        )
        for p in range(d):
            for q in range(d):
                for j in range(d):
                    for h in range(d):
                        k = (p + j) % d
                        r = (h - q) % d
                        left = (d + 1) * (p * q + r * r) + 2 * (q * j + r * k)
                        right = (d + 1) * (-q * (p - q) + h * h) + 2 * (
                            (p - q) * h + h * j
                        )
                        check((left - right) % (2 * d) == 0, "covariance")
        m = d // 3
        triple = [(m + 1, m, m - 1), (m + 1, m, m), (m + 1, m + 1, m)][d % 3]
        x, y, w = triple
        J = trB * trB * trB
        if d % 3:
            check(J == lam * (1 if d % 3 == 1 else -1), "trace cube")
        else:
            om = roots[2 * d // 3]
            check(J == lam * power(x + y * om + w * bar(om), 3), "orientation")
        check(
            x + y + w == d
            and x * x + y * y + w * w - x * y - y * w - w * x
            == (3 if d % 3 == 0 else 1),
            "multiplicities",
        )
        print("Zauner", d, x, y, w)


def small():
    z, _, l = cyclo(12)
    r = z + bar(z)
    i = z * z * z
    check(r * r == 3 and i * i == -1, "qubit radicals")
    v = [l(1), (1 - i) * (r - 1) / 2]
    sic(v, i)
    check(parallel(v, zu(v, i)), "two symmetry")
    z, _, l = cyclo(6)
    v = [l(0), l(1), l(-1)]
    sic(v, z)
    check(parallel(v, zu(v, z)), "three symmetry")
    om = z * z
    S = [1, om * om, om * om]
    for j in range(3):
        check(S[(j + 1) % 3] == S[j] * om * om * power(om, j), "Hesse shear")
    t = [(l(0), 0), (l(1), 0), (l(-1), 1)]
    for p in range(3):
        for q in range(3):
            w = disp([a for a, k in t], p, q, z)
            g = {}
            for j, (a, k) in enumerate(t):
                for m, (b, h) in enumerate(t):
                    key = t[j - p][1] - k - t[m - p][1] + h
                    g[key] = g.get(key, 0) + bar(a) * w[j] * b * bar(w[m])
            check(
                g[0] == (1 if p or q else 4) and all(g[k] == 0 for k in g if k),
                "Laurent Hesse",
            )
    print("Hesse Laurent family verified")
    z, root, l = cyclo(8)
    x = root(4, lambda x: 4 * x * x + 1)
    v = [x + z, z + 1, x - z, z - 1]
    sic(v, z)
    v = disp(v, 3, 1, z)
    check(parallel(v, zu(v, z)), "four symmetry")
    check(power(x * x - 2, 2) == 5, "four quartic")


def dependence(t):
    """First linear dependency of the powers from 0 through 8."""
    pivots = {}
    f = t * 0 + 1
    for j in range(9):
        v = f.t.copy()
        w = [0] * 9
        w[j] = 1
        while v:
            k = max(v)
            if k not in pivots:
                pivots[k] = (v, w)
                break
            r, b = pivots[k]
            q = F(v[k], r[k])
            for m, a in r.items():
                v[m] = v.get(m, 0) - q * a
                if not v[m]:
                    del v[m]
            w = [x - q * y for x, y in zip(w, b)]
        else:
            return w
        f = f * t


def six():
    z, root, l = cyclo(12)
    i = z * z * z
    r = z + bar(z)
    s = root(2, F(3, 7))
    a = (1 + s) / 2
    b = 1 - a
    delta = root(2, s / 2 - F(3, 14))
    c = (a + delta) / 2
    e = a - c
    check(
        (b - a / 2) * (b - a / 2) + 3 * delta * delta / 4 == F(1, 7),
        "Schmidt probabilities",
    )
    check(c * e == F(1, 7) and a * b == F(1, 7), "probs")
    t = e * (2 * b - a + i * r * delta) * 49 * e * e / 2
    u = -b * (2 * b + (1 + i * r) * delta) * 49 * e * e
    check(
        t * bar(t) == power(e * e * 7, 3) and u * bar(u) == power(14 * b * e, 3),
        "cubes",
    )
    x = root(3, t, lambda x: x * x * bar(t) * power(7 * c * c, 2))
    y = root(3, u, lambda y: y * y * bar(u) * power(7 * a * c / 2, 2))
    check(x * bar(x) == 7 * e * e and y * bar(y) == 14 * b * e, "norm")
    h = (r - 1) * (1 + i) / 2
    n = [l(1), h]
    m = [-bar(h), l(1)]
    v = [
        (-1 - i) * y * m[j % 2] / 2
        if j % 3 == 0
        else (1 if j % 3 == 1 else x) * n[j % 2]
        for j in range(6)
    ]
    v = [(-1 + i) * f for f in v]
    check(v[3] == y and y * y * y == u, "degree coordinate")
    sic(v, z)

    def cycle(v):
        a, b = v
        return [(1 - i) * a + (-1 - i) * b, (1 - i) * a + (1 + i) * b]

    om = power(z, 4)
    check(
        cycle(n) == [(1 - i * r) * v for v in n]
        and cycle(m) == [(1 + i * r) * v for v in m]
        and (1 - i * r) * om == 1 + i * r,
        "six symmetry",
    )
    f = dependence(u)
    check(f == [4096, 13312, 20224, 3904, 7504, -488, 316, -26, 1], "octic")
    check(
        all(79 % j for j in range(2, 9)) and power(23, 3) % 79 == 1, "prime and unity"
    )
    check(
        sum(v * power(9, j) for j, v in enumerate(f)) % 79 == 0
        and sum(j * v * power(9, j - 1) for j, v in enumerate(f) if j) % 79 == 33
        and power(9, 26) % 79 == 55,
        "noncube",
    )
    check(
        7 * delta * delta * 2 == 7 * s - 3 and power(14 * delta * delta + 3, 2) == 21,
        "difference quartic",
    )
    print("coordinate degree 24, simple noncube 9 mod 79")


dirs = [(1, 0), (0, 1), (1, 1), (1, 2)]


def act(a, b, c, d, u):
    x, y = u
    p = ((a * x + b * y) % 3, (c * x + d * y) % 3)
    if p in dirs:
        return dirs.index(p) + 1
    return -dirs.index(tuple(-v % 3 for v in p)) - 1


group = [
    [act(a, b, c, d, u) for u in dirs]
    for a in range(3)
    for b in range(3)
    for c in range(3)
    for d in range(3)
    if (a * d - b * c) % 3
]


def ok(m):
    return all(sum(x * v[i] for x, v in zip(m, dirs)) % 3 == 0 for i in (0, 1))


def mons(n, r=4):
    if r == 0:
        yield ()
        return
    for j in range(-n, n + 1):
        for l in mons(n - abs(j), r - 1):
            yield (j,) + l


def tr(m, g):
    return tuple(m[abs(i) - 1] if i > 0 else -m[-i - 1] for i in g)


def deg(m):
    return sum(map(abs, m))


def reps(n, G):
    V = {m for m in mons(n) if ok(m)}
    L = []
    while V:
        m = V.pop()
        S = {tr(m, g) for g in G}
        L.append(max(S))
        V -= S
    return sorted(L, key=lambda x: (deg(x), x))


O = (0,) * 4


class P(dict):
    """Laurent terms carry an implicit sqrt(7) exactly in odd degree."""

    def __add__(s, t):
        p = P(s)
        for m, v in pol(t).items():
            p[m] = p.get(m, 0) + v
            if not p[m]:
                del p[m]
        return p

    __radd__ = __add__

    def __neg__(s):
        return P({m: -v for m, v in s.items()})

    def __sub__(s, t):
        return s + -t

    def __rsub__(s, t):
        return t + -s

    def __mul__(s, t):
        p = P()
        for (a, b, c, d), v in s.items():
            for (i, j, k, l), w in pol(t).items():
                m = a + i, b + j, c + k, d + l
                p[m] = p.get(m, 0) + v * w * (
                    7 if (a + b + c + d) % 2 and (i + j + k + l) % 2 else 1
                )
        return P({m: v for m, v in p.items() if v})

    __rmul__ = __mul__

    def __truediv__(s, t):
        return s * F(1, t)


def pol(t):
    return t if isinstance(t, P) else P({O: t})


def neg(u):
    return tuple(-x % 3 for x in u)


def add(u, v):
    return tuple((x + y) % 3 for x, y in zip(u, v))


def trace(*vs):
    """Real part of the trace of a product of qutrit displacements."""
    x = y = h = 0
    for a, b in vs:
        h += x * b - y * a
        x += a
        y += b
    if x % 3 or y % 3:
        return 0
    return 3 if h % 3 == 0 else F(-3, 2)


z0 = (0, 0)
V = [z0] + dirs + list(map(neg, dirs))
R = {z0: pol(7)}
for j, v in enumerate(dirs):
    for k in (1, -1):
        R[v if k == 1 else neg(v)] = P({tuple(k * int(i == j) for i in range(4)): 1})


def eqs():
    """Build the determinant, four longitudinal moments, and pair equations."""
    det = (
        sum(
            R[a] * R[b] * R[c] * trace(a, b, c)
            for a in V
            for b in V
            for c in V
            if add(a, b) == neg(c)
        )
        - 21 * 21 * 21
        + 3 * 63 * 21
    )
    p = {a: 3 * R[neg(a)] for a in V}
    T = {
        a: 2
        * sum(R[b] * R[c] * trace(a, b, c) for b in V for c in V if add(a, b) == neg(c))
        - 21 * p[a]
        for a in V
    }
    Q = {
        (a, b): 2
        * sum(
            R[c] * R[d] * trace(a, c, b, d)
            for c in V
            for d in V
            if add(a, b) == neg(add(c, d))
        )
        - p[a] * p[b]
        for a in V
        for b in V
    }
    L = [[z0, v, neg(v)] for v in dirs]
    h = [sum(T[a] * T[neg(a)] for a in l) / 189 - 189 for l in L]

    def pair(i, j):
        t = sum(Q[a, b] * Q[neg(a), neg(b)] for a in L[i] for b in L[j]) - 3 * 189 * 189
        r = (
            sum(T[a] * Q[neg(a), neg(b)] * T[b] for a in L[i] for b in L[j]) / 189
            - 189 * (h[i] + h[j])
            - 189 * 189
        )
        return 2 * t - 12 * r + 9 * h[i] * h[j]

    return det, h, pair


def schmidt():
    """Reynolds projection and rational echelon reduction, high degree first."""
    for j in range(3):
        for k in range(3):
            check(
                2 * (2 * int(j == k)) - 4 * (1 + int(j == k)) + 4 == 0, "polarization"
            )
    det, h, pair = eqs()
    pairs = {(i, j): pair(i, j) for i in range(4) for j in range(4)}
    diag = pairs[0, 0]
    cross = pairs[0, 1]
    check([len(a) for a in (det, h[0], diag, cross)] == [17, 21, 101, 157], "supports")
    check(len(group) == 48, "GL2")
    for g in group:

        def move(f, g=g):
            return {tr(m, g): v for m, v in f.items()}

        check(
            move(det) == det
            and all(move(h[abs(j) - 1]) == h[i] for i, j in enumerate(g)),
            "orbit action",
        )
        i, j = [next(k for k, x in enumerate(g) if abs(x) == a) for a in (1, 2)]
        check(move(diag) == pairs[i, i] and move(cross) == pairs[i, j], "pair orbits")
    columns = reps(18, group)
    check(len(columns) == 227 and sum(deg(x) <= 16 for x in columns) == 151, "columns")
    rep = {tr(m, g): m for m in columns for g in group}

    def row(f):
        p = {}
        for m, v in f.items():
            a = rep[m]
            p[a] = p.get(a, 0) + v
        return {m: v for m, v in p.items() if v}

    B = {}

    def elim(p, insert=False):
        while p:
            a = max(p, key=lambda m: (deg(m), m))
            if a not in B:
                if insert:
                    B[a] = {m: F(v, p[a]) for m, v in p.items()}
                return p
            p = P(p) - P(B[a]) * p[a]
        return p

    def insert(f, m):
        elim(row(f * P({m: 1})), True)

    row_counts = []
    for f, G, n in [
        (det, group, 15),
        (diag, [g for g in group if abs(g[0]) == 1], 10),
        (cross, [g for g in group if set(map(abs, g[:2])) == {1, 2}], 8),
    ]:
        multipliers = reps(n, G)
        row_counts.append(len(multipliers))
        for m in multipliers:
            insert(f, m)
    check(row_counts == [122, 103, 59] and len(reps(10, G)) == 139, "row counts")
    extra = (0, 0, 6, 3)
    insert(cross, extra)

    def ranks():
        return len(B), sum(deg(m) <= 16 for m in B)

    check(ranks() == (201, 134), "Schmidt ranks")
    ff = pol(1)
    for a in h:
        ff = ff * (378 - a)
    check(not elim(row(ff)), "product")
    y = pol(1)
    moments = []
    for i in range(1, 5):
        y = y * h[0]
        val = power(378, i) + 3 * power(126, i)
        check(not elim(row(4 * y - val)), ("moment", i))
        moments.append(val)
    print("Schmidt rank", ranks(), "product zero, moments", *moments)
    for m in reps(10, G):
        if deg(m) > 8 and m != extra:
            insert(cross, m)
    check(ranks() == (206, 139), "full rank")
    print("Schmidt full rank", ranks())


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x / v[i] for x in v]
                break
            v = [a - v[i] * b for a, b in zip(v, basis[i])]
    return len(basis)


def all_butson(E):
    def perm(items):
        if not items:
            yield ()
        for j, x in enumerate(items):
            for t in perm(items[:j] + items[j + 1:]):
                yield (x,) + t

    rows = sorted({(0,) + x for x in perm((0, 1, 1, 2, 2))})

    def choose(pool, k):
        if k == 0:
            yield ()
            return
        for j, a in enumerate(pool):

            def orth(b, a=a):
                s = [(x - y) % 3 for x, y in zip(a, b)]
                return s.count(0) == s.count(1) == 2

            for t in choose([b for b in pool[j + 1:] if orth(b)], k - 1):
                yield (a,) + t

    solutions = set(choose(rows, 5))
    orbit = {
        tuple(sorted(tuple(a[j] for j in (0,) + p) for a in E[1:]))
        for p in perm((1, 2, 3, 4, 5))
    }
    check(
        len(rows) == 30 and len(solutions) == 12 and solutions == orbit,
        "dephased classification",
    )
    print("BH dephased row sets 12, ordered 1440, classes 1")


def auxiliaries():
    def mm(A, B, p):
        return tuple(
            tuple(sum(A[i][k] * B[k][j] for k in range(2)) % p for j in range(2))
            for i in range(2)
        )

    for p, U, S, C in [
        (3, ((0, 2), (1, 2)), ((1, 0), (1, 1)), ((1, 2), (0, 1))),
        (3, ((0, 1), (2, 2)), ((1, 0), (2, 1)), ((1, 1), (0, 1))),
        (2, ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((0, 1), (1, 0))),
    ]:
        check(
            mm(U, C, p) == mm(C, S, p)
            and (C[0][0] * C[1][1] - C[0][1] * C[1][0]) % p == 1,
            "symplectic similarity",
        )
    for d in range(2, 16):
        A = ((0, -1), (1, -1))
        check(mm(A, mm(A, A, 2 * d), 2 * d) == ((1, 0), (0, 1)), "order three")
        if d == 6:
            labels = {
                ((p % 2, q % 2), (p % 3, 2 * q % 3)) for p in range(6) for q in range(6)
            }
            check(len(labels) == 36, "CRT")
            for q in range(6):
                for j in range(6):
                    check(
                        (q * j - 3 * (q % 2) * (j % 2) - 2 * (2 * q % 3) * (j % 3)) % 6
                        == 0,
                        "CRT phases",
                    )
    check(
        all(D < 4 * k * k for D, k in [(5, 2), (21, 3)])
        and all((x * x - x - 5) % 2 for x in (0, 1)),
        "ordinary class bounds",
    )
    check(
        all((a * a - a * b + b * b) % 2 for a, b in [(1, 0), (0, 1), (1, 1)]),
        "inert two",
    )
    for s in (-1, 1):
        for t in (-1, 1):
            C, D = (s + t) // 2, (s - t) // 2
            check(
                C * D == 0 and C * C + D * D == 1 and 5 < 3 * 3,
                "four small parity mass",
            )
    check(2 * 2 < 5 < 3 * 3 and 4 * 4 < 21 < 5 * 5 and 21 > 3 * 3, "quadratic signs")


def tao():
    E = [
        list(map(int, s))
        for s in ("000000", "001122", "010221", "012012", "022101", "021210")
    ]
    all_butson(E)
    W = range(6)
    om, _, _ = cyclo(3)
    H = [[power(om, j) for j in r] for r in E]
    lines = []
    haag = set()
    for a in W:
        for b in W:
            check(inner(H[a], H[b]) == 6 * int(a == b), "Butson")
            diff = [(x - y) % 3 for x, y in zip(E[a], E[b])]
            haag.update((x - y) % 3 for x in diff for y in diff)
            if a < b:
                for coord in (0, 1):
                    lines.append(
                        [
                            (int(i == a) - int(i == b))
                            * (int(diff[j] == coord) - int(diff[j] == 2))
                            for i in range(1, 6)
                            for j in range(1, 6)
                        ]
                    )
    check(haag == {0, 1, 2} and rank(lines) == 25, "defect")
    print("Tao HH*=6I, Haagerup exponents 0 1 2, tangent rank 25, defect 0")

    check(all((j * j + 1) % 11 for j in range(11)), "residue field")

    def mul(z, w):
        a, b = z
        c, d = w
        return ((a * c - b * d) % 11, (a * d + b * c) % 11)

    def norm(z):
        return (z[0] * z[0] + z[1] * z[1]) % 11

    roots = [(1, 0)]
    for j in range(12):
        roots.append(mul(roots[-1], (3, 5)))
    check(
        roots.pop() == (1, 0)
        and len(set(roots)) == 12
        and all(norm(z) == 1 for z in roots),
        "norm subgroup",
    )

    def total(v):
        return tuple(sum(roots[k % 12][j] for k in v) % 11 for j in range(2))

    check(total([0, 4, 8]) == (0, 0), "residue cube")
    check(
        all((a * a % 11) != 10 for a in range(11)) and 5 * 5 % 11 == 3,
        "split real prime",
    )
    cand = []
    for j in range(power(12, 5)):
        v = [0]
        for _ in range(5):
            v.append(j % 12)
            j //= 12
        if norm(total(v)) == 6 and all(
            norm(total([v[k] - 4 * E[k][l] for k in W])) == 6 for l in range(1, 6)
        ):
            cand.append(v)
    hist = [0] * 11
    for i, v in enumerate(cand):
        for w in cand[:i]:
            hist[norm(total([a - b for a, b in zip(v, w)]))] += 1
    check(hist == [0, 360, 180, 360, 0, 720, 1125, 720, 360, 180, 0], "pair histogram")
    check(len(cand) == 90 and hist[0] == 0 and sum(hist) == 4005, "Tao reduction")
    print("Tao mod 11 candidates", len(cand), "pair norms", *hist)


def moments(name, d, n, x, real=False):
    check(len(x) == n * (n - 1) and min(x) >= 0 and max(x) <= 1, "off diagonal")
    L = len(x)
    A = F(n - d, d * (n - 1))
    M = max(x)
    phi = [n + sum(power(a, j) for a in x) for j in (1, 2, 3)]
    limits = [
        F(n * n, d),
        F(2 * n * n, d * (d + 1)),
        F(6 * n * n, d * (d + 1) * (d + 2)),
    ]
    if real:
        limits = [
            limits[0],
            F(3 * n * n, d * (d + 2)),
            F(15 * n * n, d * (d + 2) * (d + 4)),
        ]
    defect = phi[1] - limits[1]
    V = sum((a - A) * (a - A) for a in x)
    check(
        phi[0] == limits[0] and all(a >= b for a, b in zip(phi, limits)),
        "design bounds",
    )
    if not real:
        check(
            defect - V == F(n * n * (d - 1) * (d * d - n), d * d * (d + 1) * (n - 1)),
            "complex offset",
        )
    check(defect == V + n + L * A * A - limits[1], "defect")
    check(
        V + sum(a * (M - a) for a in x) == L * A * (M - A)
        and L * (M - A) * (M - A) <= (L - 1) * V,
        "variance",
    )
    check((M == A) == (V == 0), "Welch equality")
    print(name, d, n, *phi, M, V, defect)


def frame(name, vs, real=False):
    d = len(vs[0])
    x = []
    norms = [inner(u, u) for u in vs]
    for j, u in enumerate(vs):
        for k, v in enumerate(vs):
            if j != k:
                y = score(u, v)
                if not isinstance(y, (int, F)):
                    check(all(m == () for m in y.t), "rational score")
                    y = y.t.get((), 0)

                def scalar(t):
                    if isinstance(t, (int, F)):
                        return t
                    check(all(m == () for m in t.t), "rational norm")
                    return t.t.get((), 0)

                x.append(F(y, scalar(norms[j]) * scalar(norms[k])))
    moments(name, d, len(vs), x, real)
    return x


def frames():
    z, _, l = cyclo(12)
    i = power(z, 3)
    om = power(z, 4)
    r = z + bar(z)

    def std(d):
        return [[l(int(k == j)) for k in range(d)] for j in range(d)]

    qubit = [std(2)] + [[[l(1), sg * t] for sg in (1, -1)] for t in [l(1), i]]
    qutrit = [std(3)] + [
        [[power(om, (a * j * j + b * j) % 3) for j in range(3)] for b in range(3)]
        for a in range(3)
    ]
    tensor = [
        [[x * y for x in u for y in v] for u in A for v in B]
        for A, B in zip(qubit, qutrit)
    ]
    print("frame d N Phi1 Phi2 Phi3 mu_squared V defect")
    for bases in (qubit, qutrit, tensor):
        d = len(bases[0])
        for j, B in enumerate(bases):
            for k, C in enumerate(bases):
                for a, u in enumerate(B):
                    for b, v in enumerate(C):
                        check(
                            score(u, v)
                            == (int(a == b) if j == k else F(1, d))
                            * inner(u, u)
                            * inner(v, v),
                            "MUB",
                        )
        frame("MUB", [v for basis in bases for v in basis])
        if d == 6:
            for B, s in zip(bases, [l(1), (1 - i) * r / 6, (1 - i) * r / 6]):
                check(all(inner(u, u) * s * bar(s) == 1 for u in B), "normalization")
    for B in qutrit[:3]:
        for u in qutrit[3]:
            for v in qutrit[3]:
                if u == v:
                    continue
                ratios = [inner(w, u) * inner(v, w) for w in B]
                check(
                    sum(ratios) == 0
                    and all(
                        x * bar(x) == ratios[0] * bar(ratios[0]) != 0 for x in ratios
                    ),
                    "equator",
                )
    for d in (2, 3, 4, 6):
        n = d * d
        moments("SIC", d, n, [F(1, d + 1)] * (n * (n - 1)))
    for d in range(2, 16):
        check(F(d * d - d, d * (d * d - 1)) == F(1, d + 1), "Welch")
    e, f = std(2)
    du = [e, e, f, f]
    si = [e, [-x for x in e], f, [-x for x in f]]
    check(frame("duplicate", du) == frame("signed", si), "phase invariant")
    check(inner(du[0], du[1]) == 1 and inner(si[0], si[1]) == -1, "signed Gram")
    frame("triangle", [[l(2), l(0)], [l(-1), r], [l(-1), -r]], True)
    frame("four-lines", [e, f, [1, 1], [1, -1]], True)
    examples = []
    for a, b, c in [(3, 4, 5), (5, 12, 13)]:
        vs = [[l(1), sg * t] for t in [l(1), i, (a + b * i) / c] for sg in (1, -1)]
        x = frame("six-rays", vs)
        check(max(x) == F(b + c, 2 * c) < 1, "distinct")
        examples.append([sum(power(t, j) for t in x) for j in (1, 2, 3)])
    check(examples[0] == examples[1], "three moments")


def main():
    auxiliaries()
    zauner()
    small()
    six()
    schmidt()
    tao()
    frames()
    print("PASS")


if __name__ == "__main__":
    main()
