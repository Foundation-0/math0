"""Round 3. Exact finite cases and arithmetic checks for the analytic proof."""
from fractions import Fraction as F
from itertools import groupby, product
from functools import cache
from math import comb

BETA = F(127, 250)
EPS = F(1, 200)
GRID = 256


def check(ok, label):
    if not ok:
        raise RuntimeError(str(label))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def graph(n, edges):
    a = [0] * n
    for u, v in edges:
        check(u != v and not a[u] >> v & 1, "simple edge")
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)


def covers(a):
    """All cliques with independent complement, including nonminimal ones."""
    full = (1 << len(a)) - 1

    def walk(k, extra):
        rest = full ^ k
        if all(not (a[i] & rest) for i in bits(rest)):
            yield k
        while extra:
            b = extra & -extra
            extra -= b
            yield from walk(k | b, extra & a[b.bit_length() - 1])

    return list(walk(0, full))


def supports(ks):
    choices = {0}
    for k in ks:
        new = set()
        for s in choices:
            if s & k:
                new.add(s)
            else:
                new.update(s | (1 << i) for i in bits(k))
        choices = {s for s in new if not any(t != s and t & s == t for t in new)}
    return sorted(choices)


def charpoly(a, mask=0):
    """Faddeev-LeVerrier, monic first. Store rows of the auxiliary matrix."""
    n = len(a)
    diag = [r.bit_count() - (mask >> i & 1) for i, r in enumerate(a)]
    nb = [list(bits(r)) for r in a]
    c = [1]
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        out = []
        for i, d in enumerate(diag):
            row = [d * x for x in b[i]]
            for j in nb[i]:
                row = [x - y for x, y in zip(row, b[j])]
            out.append(row)
        v, rem = divmod(-sum(row[i] for i, row in enumerate(out)), k)
        check(rem == 0, "nonintegral coefficient")
        c.append(v)
        for i in range(n):
            out[i][i] += v
        b = out
    check(not any(map(any, b)), "Cayley-Hamilton")
    return c


def above(scaled, t):
    """Descartes on the translation by t of a real-rooted polynomial."""
    b = scaled.copy()
    for end in range(len(b) - 1, 0, -1):
        for j in range(1, end + 1):
            b[j] += t * b[j - 1]
    signs = [x > 0 for x in b if x]
    return sum(u != v for u, v in zip(signs, signs[1:]))


def lower(a, k, mask=0):
    p = [x * GRID ** i for i, x in enumerate(charpoly(a, mask))]
    m = sum(r.bit_count() for r in a) // 2
    value = GRID * (m + k * (k + 1) // 2)
    hi = len(a) * GRID
    for rank in range(1, k + 1):
        lo = -GRID - 1
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if above(p, mid) >= rank:
                lo = mid
            else:
                hi = mid
        check(above(p, hi) < rank <= above(p, lo), "root bracket")
        value -= hi
    return F(value, GRID)


def adversaries():
    tests = 0
    for m in (5, 7, 13):
        cross = list(product(range(3), range(3, m + 3)))
        for h in range(4):
            edges = cross + [(0, 1), (1, 2), (0, 2)][:h]
            for extra in (0, 1):
                a = graph(m + 3, edges + [(3, 4)][:extra])
                check(lower(a, 3) == 3 - h + extra, ("join", m, h, extra))
                check(bool(covers(a)) == (h == 3), "split join")
                tests += 1
        for vertex in (0, 2):
            a = graph(m + 3, list(product(range(2), range(2, m + 2))) + [(vertex, m + 2)])
            check(not covers(a) and lower(a, 3) > F(1, 2), "bipartite plus leaf")
            tests += 1
        witness = [(1, 2), (2, 3), (3, 4), (4, 1)] + [(1, i) for i in range(5, m + 5)]
        a = graph(m + 5, witness + [(0, i) for i in range(1, m + 5)])
        check(not covers(a) and lower(a, 3) == lower(graph(m + 5, witness), 2), "cone")
        tests += 1
    print("adversarial graphs", tests)


def sequences(k, cap, target):
    """Necessary moment inequality for a strict violation, with positive degrees."""
    c = k * (k + 1) // 2
    h = c - target
    for m in range(c, 2 * k * cap - c + 1):
        for n in range(k + 2, m + 2):
            limit = m + h
            if k * min(n, 2 * cap) <= limit:
                continue
            check(limit * (n - 1) >= 2 * m * k, "increasing second moment")
            threshold = limit ** 2 / k + (m - h) ** 2 / (n - k - 1) - 2 * m
            need = threshold.numerator // threshold.denominator + 1
            yield from prefixes((), n, 2 * m, need, min(cap, n - 1))


def prefixes(p, r, s, q, d):
    """Append r descending degrees in [1,d] of sum s and square sum >= q."""
    if not r:
        if s == 0 and q <= 0:
            yield p
        return
    if s < r or s > r * d:
        return
    if d == 1:
        if q <= r:
            yield p + (1,) * r
        return
    a, b = divmod(s - r, d - 1)
    if a * d * d + r - a + b * (b + 2) < q:
        return
    j = len(p) + 1
    for x in range(min(d, s - r + 1), (s - 1) // r, -1):
        if sum(p) + x <= j * (j - 1) + min(s - x, j * (r - 1)):
            yield from prefixes(p + (x,), r - 1, s - x, q - x * x, x)


def realize(p):
    """Fix rows in order. Vertices with the same history and demand can permute."""
    n = len(p)
    a = [0] * n
    d = list(p)

    def visit(i):
        while i < n and d[i] == 0:
            i += 1
        if i == n:
            yield tuple(a)
            return
        classes = {}
        for j in range(i + 1, n):
            if d[j]:
                classes.setdefault((a[j], d[j]), []).append(j)
        groups = list(classes.values())

        def select(h, left, available):
            if left > available:
                return
            if left == 0:
                yield from visit(i + 1)
                return
            g = groups[h]
            size = min(left, len(g))
            for count in range(size + 1):
                yield from select(h + 1, left - count, available - len(g))
                if count < size:
                    j = g[count]
                    a[i] |= 1 << j
                    a[j] |= 1 << i
                    d[j] -= 1
            for j in g[:size]:
                a[i] ^= 1 << j
                a[j] ^= 1 << i
                d[j] += 1

        yield from select(0, d[i], sum(map(len, groups)))

    yield from visit(0)




@cache
def labelled(p):
    """Independent count with prescribed labels. Delete the largest demand."""
    if not p:
        return 1
    if p[0] >= len(p):
        return 0
    groups = [(x, len(list(g))) for x, g in groupby(p[1:])]

    def branch(i, left, rest):
        if not left:
            return labelled(tuple(sorted(rest + [x for x, m in groups[i:] for _ in range(m)],
                                         reverse=True)))
        if i == len(groups):
            return 0
        x, m = groups[i]
        return sum(comb(m, b) * branch(i + 1, left - b, rest + [x] * (m - b)
                                        + [x - 1] * (b if x > 1 else 0))
                   for b in range(min(left, m) + 1))
    return branch(0, p[0], [])


def weight(a, p):
    w = 1
    for i in range(len(p)):
        classes = {}
        for j in range(i + 1, len(p)):
            key = p[j], a[j] % (1 << i)
            counts = classes.setdefault(key, [0, 0])
            counts[0] += 1
            counts[1] += a[j] >> i & 1
        for size, chosen in classes.values():
            w *= comb(size, chosen)
    return w


def finite(k, cap, target):
    count = graphs = tested = marked = order = 0
    minimum = F(100)
    for p in sequences(k, cap, target):
        count += 1
        mass = 0
        for a in realize(p):
            mass += weight(a, p)
            check(tuple(x.bit_count() for x in a) == p, "realization degrees")
            graphs += 1
            order = max(order, len(a))
            ks = covers(a)
            if not ks:
                tested += 1
                gap = lower(a, k)
                check(gap >= target, ("non-split", k, a, gap))
                minimum = min(minimum, gap)
            elif k == 2:
                for mask in supports(ks):
                    marked += 1
                    gap = lower(a, k, mask)
                    check(gap >= target, ("marked", a, mask, gap))
                    minimum = min(minimum, gap)
        check(mass == labelled(p), ("label count", p, mass, labelled(p)))
    print("rank", k, "prefix completions", count, "outputs", graphs,
          "non-split", tested, "marked", marked, "max n", order, "min bound", minimum)
    return count, graphs, tested, marked, order, minimum


def arithmetic():
    check((2 - BETA - F(1, 13)) ** 2 > 2 and BETA + F(1, 13) < 2, "star margin")
    check(F(6, 5) * (1 - F(25, 121)) + F(1, 5) * (F(11, 5) - F(5, 11)) > 1,
          "double star product")
    for k, degree, goal, base in ((2, 13, BETA, F(4, 5)), (2, 13, BETA, 1),
                                  (3, 9, EPS, BETA)):
        check((degree - k - goal) * (base - goal) > k + goal, "feedback")
    check(9 - 3 - F(21, 4) > F(3, 5) and F(7, 5) ** 2 < 2, "four stars")
    check(F(9, 25) * 37 >= 12 and 1 + F(2, 5) * 37 - 3 - F(45, 4) > F(1, 6),
          "large trace transfer")
    x = F(1, 9)
    check(x*x + (37 + 2 - F(9, 2))*x > F(7, 2) and F(1, 2) - 3*x == F(1, 6),
          "small trace transfer")
    for mask in (3, 5, 6):
        check(lower((6, 5, 3), 2, mask) >= BETA, "marked triangle")
    print("arithmetic and marked triangles passed")


def regression():
    # The residual edge can outrank a hub mode at m = 4.
    small = graph(7, list(product(range(3), range(3, 7))) + [(3, 4)])
    check(lower(small, 3) == 3, "small join crossing")
    for t in (1, 2, 3):
        # Disjoint high stars plus (4-t) copies of K_(b,b) attain 2b.
        b = 3
        edges = [(u, t + 8*u + j) for u in range(t) for j in range(8)]
        n = 9*t
        for _ in range(4 - t):
            edges.extend(product(range(n, n+b), range(n+b, n+2*b)))
            n += 2*b
        a = graph(n, edges)
        for removed in (1, t):
            r = tuple(x >> removed for x in a[removed:])
            # A deleted star centre leaves isolated leaves with diagonal one in B.
            p = charpoly(r)
            j = 4 - removed
            check(above(p, 2*b) == t-removed and above(p, 2*b-1) >= j,
                  "interlacing extremum")
    print("join crossing and degree-only separation examples passed")


if __name__ == "__main__":
    adversaries()
    regression()
    arithmetic()
    check(finite(2, 12, BETA) == (1643, 10139, 8755, 3935, 24, F(19, 32)), "rank two receipt")
    check(finite(3, 8, EPS) == (1911, 13069, 8261, 0, 19, F(11, 16)), "rank three receipt")
    print("ALL CHECKS PASSED")
