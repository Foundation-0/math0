"""Exact local certificates. Static source inspection does not check Lean proofs."""
import ast
import collections
from fractions import Fraction as F
import hashlib
import heapq
import itertools
import math
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
PROFILES = {}


def check(condition, code):
    if not condition:
        raise ValueError(code)


def profile(name, start, stop, threshold, tests, fault=""):
    # The graph is built before the proposed dual potential is even evaluated.
    source, goal = "s", "t"
    rows = {n: tuple(tests(n)) for n in range(start, stop+1)}
    check(0 <= start <= stop and all(rows.values()), "branch arity")
    check(all(type(m) in (int, F) for r in rows.values() for m in r), "rational rows")
    dim = 1 + max(map(len, rows.values()))
    unit = (F(1),)*dim
    depth = {source: 0, goal: 0}
    edges = {}
    blocked = {}
    for n, row in rows.items():
        k = len(row)
        depth[n, 0] = k
        edges[source, n] = ((n, 0), n, k, unit, 0)
        for j, m in enumerate(row, 1):
            scale = 1 - F(m)/(1+abs(m))
            diagonal = list(unit)
            diagonal[0], diagonal[j] = scale, F(0)
            ok = all(a*a <= 1 for a in diagonal)
            check(scale > 0 and ok == (m >= 0), "Schur sign")
            if not ok and fault != "force":
                blocked[n] = (j, m)
                break
            dest = goal if j == k else (n, j)
            if dest != goal:
                depth[dest] = k-j
            edges[(n, j-1), 0] = (dest, 0, -1, tuple(diagonal), j)
    check(all(x in depth and y in depth for (x, _), (y, *_) in edges.items()), "domain")
    if fault == "phantom":
        depth[stop+1, 0] = 1
    if fault == "delta":
        depth[start, 0] += 1
    # Pi is the exact control. The action rows are deterministic, including veto.
    prices = {x: min(x[0], threshold) for x in depth if isinstance(x, tuple)}
    prices.update({source: 0, goal: threshold})
    def coarse(x):
        if isinstance(x, tuple):
            n, j = x
            return (j, rows[n][j:])
        return x
    quotient = {}
    for x in depth:
        if isinstance(x, tuple) and x[0] not in rows:
            continue
        e = edges.get((x, 0))
        # Source and goal are singleton fibers, so only a branch can merge.
        view = (depth[x], x == goal, e is not None,
                (coarse(e[0]), e[1], e[2], e[3], True) if e else None)
        check(quotient.setdefault(coarse(x), view) == view, "suffix quotient")
    observed = {}
    for (x, a), (y, cost, change, diagonal, j) in edges.items():
        check(depth[y] == depth[x]+change and min(depth[x], depth[y]) >= 0, "prefix")
        check(all(0 <= 1-z*z for z in diagonal), "Gram diagonal")
        key = (x if fault != "fiber" else source, a)
        deco = (depth[x], y, cost, True)
        check(observed.setdefault(key, deco) == deco, "fiber")
        check(prices[y] <= prices[x]+cost, "dual slope")
        # Left inverse and the dual Young contact on a basis and a dense vector.
        for vec in [tuple(F(i+1) for i in range(dim))] + [
                tuple(F(i == k) for i in range(dim)) for k in range(dim)]:
            nxt = tuple(a*b for a, b in zip(diagonal, vec))
            saved = vec[j] if fault != "journal" else F(0)
            prior = tuple(t/z if z else saved for z, t in zip(diagonal, nxt))
            check(vec == prior, "journal")
            gap = sum(z*z for z in vec)-sum(z*z for z in nxt)
            check(gap == sum((1-z*z)*b*b for z, b in zip(diagonal, vec))
                  and gap >= 0, "dissipation")
            dual = tuple(F(i-1) for i in range(dim))
            def dot(v, w):
                return sum(r*s for r, s in zip(v, w))
            adj = tuple(r*s for r, s in zip(diagonal, dual))
            check(dot(nxt, dual) == dot(vec, adj), "transpose")
            for probe in (vec, adj):
                rem = dot(probe, probe) + dot(adj, adj) - 2*dot(probe, adj)
                check(rem == sum((v-w)**2 for v, w in zip(probe, adj))
                      and (rem == 0) == (probe == adj), "contact")
    reached = {source}
    finishes = {}
    for n, row in rows.items():
        x, action, bill, slack, ledger = source, n, 0, 0, 0
        prod = unit
        while (x, action) in edges:
            y, cost, change, diagonal, j = edges[x, action]
            reached.add(y)
            bill += cost
            slack += cost+prices[x]-prices[y]
            ledger += change
            prod = tuple(p*d for p, d in zip(prod, diagonal))
            check(slack == bill-prices[y] and ledger == depth[y], "path")
            check(sum(p != 0 for p in prod) == dim-j, "journal rank")
            x, action = y, 0
        if x == goal:
            check(slack >= 0 and (slack == 0) == (n == threshold), "rigidity")
            finishes[n] = bill
        else:
            check(x == (n, blocked[n][0]-1) and blocked[n][1] < 0, "obstruction")
        check((n in finishes) == (min(row) >= 0), "native equivalence")
    check(reached == set(depth), "reachable only")
    check(finishes.get(threshold) == min(finishes.values()) == threshold, "saturation")
    check(any(diag == unit for _, _, _, diag, _ in edges.values()), "gain contact")
    check(name not in PROFILES, "profile duplicate")
    PROFILES[name] = (threshold, len(edges), len(blocked))


def drop_table():
    for drop in range(5):
        gain = F(2 if drop == 2 else 1)
        obs = (0, 0) if drop == 3 else (0, 1)
        record = obs
        data = {(x, a): (1, 1 if drop == 1 else 1-x,
                         0 if drop == 4 and not a else 1-x)
                for x, a in itertools.product(range(2), repeat=2)}
        a1 = all(y == x+delta and min(x, y) >= 0
                 for (x, _), (y, delta, _) in data.items())
        # Young remainder (u-v)^2, contact u=v. Both operators are scalar.
        a2 = gain*gain <= 1
        view = {}
        a3 = True
        a4 = True
        for (x, a), (y, _, cost) in data.items():
            decor = (x, x == 1, True, obs[y], cost, True)
            a3 &= view.setdefault((obs[x], a), decor) == decor
            a3 &= (record[x], gain/gain) == (x, 1)
            a4 &= y-x <= cost
        a4 &= data[0, 1][0] == data[0, 1][2] == 1
        check((a1, a2, a3, a4) == tuple(drop != i for i in range(1, 5)), "drop mask")
        failures = (data[1, 1][0] == 1 and data[1, 1][1] != 0,
                    gain**2 > 1, record[1] == record[0] and obs[1] == obs[0],
                    data[0, 0][0] == 1 and data[0, 0][2] < 1)
        check(failures == tuple(drop == i for i in range(1, 5)), "drop conclusion")


def nonnormal(k=2):
    # P = diag(1,4) and D = diag(1,1/4), T = k E12, T^2=0.
    check(4-k*k >= 0 and 1-F(k*k, 4) >= 0, "nonnormal")
    check(k*k == 4, "sharp gain")
    for x, y in itertools.product(range(-2, 3), repeat=2):
        u, v = k*y, 0
        check(x*x+4*y*y-u*u-4*v*v == x*x and k*v == 0, "Gram loss")


def journal_flag(error=0):
    # First partial isometry has rows (3,4,0)/5, e3, 0. Apply it twice.
    a, b = F(3, 5), F(4, 5)
    one = ((a, b, 0), (0, 0, 1), (0, 0, 0))
    two = p23_mul(one, one)
    lost = ((-b, a, 0), (-a*b, -b*b, a+error))
    check(p1_rank(one) == 2 and p1_rank(two) == 1, "nested image ranks")
    identity = p23_mat(3, lambda i, j: int(i == j))
    for i, transport in enumerate((one, two), 1):
        record = lost[:i]
        check(p23_mul(p23_tr(record), record) == p23_defect(transport), "journal Gram")
        stacked = transport + record
        check(p23_mul(p23_tr(stacked), stacked) == identity, "journal inverse")
    check(p23_mul((lost[0],), one) == (lost[1],), "online journal")


def exterior(a, r):
    if r == 0:
        return ((1,),)
    if r == 1:
        return a
    return ((a[0][0]*a[1][1]-a[0][1]*a[1][0],),)


def tensor(a, b):
    return tuple(tuple(u*v for u in x for v in y) for x in a for y in b)


def rank_filtration(price=1, split=False):
    eye, zero = ((1, 0), (0, 1)), ((0, 0), (0, 0))
    left, right = ((1, 0), (0, 0)), ((0, 0), (0, 1))
    pairs = [(0, eye, zero), (0, zero, eye), (price, left, right), (2, eye, eye)]
    for r in range(3):
        edges = collections.defaultdict(list)
        for fee, f, g in pairs:
            # A common word costs once and must survive on both hidden controls.
            for m in (f, g):
                diag = (m[0][0], m[1][1])
                check(all(t*t <= 1 for t in diag), "wedge Schur")
                log = [eye[i] for i, t in enumerate(diag) if not t]
                check(p1_rank(list(m)+log) == 2 and len(log) == 2-p1_rank(m),
                      "minimal records")
            e = tensor(exterior(f, r), exterior(f if split else g, r))
            edges[0].append((fee, 1, e))
        # Zero-cost wait also exercises dependence pruning on a cycle.
        d = len(e)
        basis = [tuple(int(i == j) for i in range(d)) for j in range(d)]
        edges[0].append((0, 0, tuple(basis)))
        queue = [(0, 0, v) for v in basis]
        heapq.heapify(queue)
        settled = [[], []]
        while queue:
            b, x, v = heapq.heappop(queue)
            prior = [u for _, u in settled[x]]
            if p1_rank(prior+[v]) == len(prior):
                continue
            settled[x].append((b, v))
            for fee, y, mat in edges[x]:
                w = tuple(sum(s*t for s, t in zip(row, v)) for row in mat)
                heapq.heappush(queue, (b+fee, y, w))
        check(settled[1] and settled[1][0][0] == r, "common rank price")
        for x in range(2):
            for b, v in settled[x]:
                for fee, y, mat in edges[x]:
                    small = [u for c, u in settled[y] if c <= b+fee]
                    w = tuple(sum(s*t for s, t in zip(row, v)) for row in mat)
                    check(p1_rank(small+[w]) == len(small), "filtered inclusion")
        check(min(c for c, f, g in pairs if min(p1_rank(f), p1_rank(g)) >= r) == r,
              "joint primal")


def p1_legs(rows, cap):
    n = len(rows[0])
    origin = (0,) * n
    live = {origin}
    for row in rows:
        check(len(row) == n and any(row), "leg format")
        new, edges = set(), {}
        for heights in live:
            order = sorted(range(n), key=heights.__getitem__)
            for step in set(itertools.permutations(row)):
                out = list(heights)
                for i, inc in zip(order, step):
                    out[i] += inc
                valid = all(0 <= x <= cap for x in out)
                obs = tuple(sorted(heights)), step
                image = valid, tuple(sorted(out if valid else heights))
                check(edges.setdefault(obs, image) == image, "leg fiber")
                if valid:
                    check(sum(out) == sum(heights) + sum(row), "leg ledger")

                    def d(i, j):
                        return sum(a >= i and b >= j for a, b in zip(heights, out))

                    diffs = []
                    for i, j in itertools.product(range(cap + 1), repeat=2):
                        m = d(i, j) - d(i + 1, j) - d(i, j + 1) + d(i + 1, j + 1)
                        check(m >= 0, "leg rectangle")
                        diffs.extend([j - i] * m)
                    check(sorted(diffs) == sorted(row), "leg type")
                    new.add(tuple(out))
        live = new
    return int(origin in live)


def p1_rank(rows):
    m = [list(map(F, row)) for row in rows]
    rank = 0
    for j in range(len(m[0])):
        for k in range(rank, len(m)):
            if m[k][j]:
                m[k], m[rank] = m[rank], m[k]
                v = [x / m[rank][j] for x in m[rank]]
                for i in range(rank + 1, len(m)):
                    m[i] = [x - m[i][j] * y for x, y in zip(m[i], v)]
                rank += 1
                break
    return rank


def p1_injection(scheme, shift=2):
    # L = [[1,0],[t,1]], G = transpose(L). Absorb the normalizer in beta.
    t = shift
    y, x = [[], []], [[], []]
    s, z, dec = [], [], []
    for a, b, c in scheme:
        u = a[0] + t * (a[1] + a[2]) + t * t * a[3]
        check(u != 0, "tensor chart")
        s.append(F(a[2] + t * a[3], u))
        z.append(F(a[1] + t * a[3], u))
        for i in range(2):
            y[i].append(u * (b[2 + i] - t * b[i]))
            x[i].append(u * b[i])
        dec.append((c[0], c[2], c[1] - t * c[0], c[3] - t * c[2]))

    def diag(w, v):
        return [a * b for a, b in zip(w, v)]

    def decode(v):
        return tuple(sum(diag(col, v)) for col in zip(*dec))

    check((p1_rank(dec), p1_rank(y)) == (4, 2), "tensor dimensions")
    zero = [0] * len(scheme)
    stacked = [v + zero for v in y] + [zero + v for v in y]
    for i in range(2):
        sy, zy = diag(s, y[i]), diag(z, y[i])
        diff = [a - b for a, b in zip(x[i], zy)]
        check(all(decode(v) == (0,) * 4 for v in (y[i], sy, diff)), "tensor kernel")
        check(decode(zy) == tuple(int(j == i) for j in range(4))
              and decode(diag(s, x[i])) == tuple(int(j == i + 2) for j in range(4)),
              "tensor rows")
        stacked.append(sy + diff)
    check(p1_rank(stacked) == 6 and 2 == 2 * (len(scheme) - 4 - 2), "tensor dual")


def p1_mm(one_sided=False, shift=2):
    def e(i):
        return tuple(int(j == i) for j in range(4))

    def add(a, b, k):
        return tuple(x + k * y for x, y in zip(a, b))

    def scale(v, sign):
        return tuple(sign * x for x in v)

    def sign(v):
        check(any(v), "tensor zero term")
        return 1 if next(x for x in v if x) > 0 else -1

    def normal(term):
        a, b, c = term
        return scale(a, sign(a)), scale(b, sign(b)), scale(c, sign(a) * sign(b))

    cells = list(itertools.product(range(4), repeat=3))
    target = tuple(int(i % 2 == j // 2 and j % 2 == k // 2 and k % 2 == i // 2)
                   for i, j, k in cells)

    def contract(s):
        return tuple(sum(a[i] * b[j] * c[k] for a, b, c in s) for i, j, k in cells)

    terms = [(e(2*i+j), e(2*j+k), e(2*k+i))
             for i, j, k in itertools.product(range(2), repeat=3)]
    check(contract(terms) == target, "schoolbook")
    moves = ((2, 3, 0, 1), (5, 4, 0, 1), (7, 6, 0, 1), (7, 2, 1, 1),
             (4, 6, 2, 1), (7, 6, 0, 1), (1, 0, 0, 1), (3, 0, 2, -1),
             (0, 7, 1, -1), (1, 5, 1, 1), (0, 1, 2, 0))
    for i, j, k, w in moves:
        prev = tuple(terms)
        a, b = list(terms[i]), list(terms[j])
        u, v = (k + 1) % 3, (k + 2) % 3
        for r, h in ([(k, u)] if w else [(k, u), (u, v)]):
            mult = sign(a[r]) * sign(b[r])
            b[r], b[h] = scale(b[r], mult), scale(b[h], mult)
            check(a[r] == b[r], "tensor common factor")
        if w:
            a[u] = add(a[u], b[u], w)
            if not one_sided:
                b[v] = add(b[v], a[v], -w)
            terms[j] = normal(b)
        else:
            a[v] = add(a[v], b[v], 1)
            del terms[j]
        terms[i] = normal(a)
        check(contract(terms) == target, "tensor transfer")
        check(len(terms) == len(prev) - int(w == 0), "tensor ledger")
    for leg in zip(*terms):
        check(len({tuple(i for i, x in enumerate(a) if x) for a in leg}) == 7,
              "flip isolation")
    p1_injection(terms, shift)


def p1_w(error=0):
    cells = list(itertools.product(range(2), repeat=3))
    support = [p for p in cells if sum(p) == 1]
    check(len(support) == 3 and all(any(i > j for i, j in zip(a, b))
                                   for a, b in itertools.permutations(support, 2)),
          "oblique support")
    coeff = [sum(math.prod(int(i == j) for i, j in zip(p, q)) for q in support)
             for p in cells]
    coeff[-1] += error
    a, b, c, d, e, f, g, h = coeff
    check((a*d-b*c, a*h+e*d-b*g-f*c, e*h-f*g) == (-1, 0, 0), "W pencil")
    check(a*f-b*e == -1, "W minor")
    dim = p1_rank([coeff[:4], coeff[4:]])
    root_span = p1_rank([coeff[4:]])
    check(dim + int(root_span < dim) == len(support), "W dual")
    for p, w in zip(cells, coeff):
        zero = math.prod(1 - i for i in p)
        linear = sum(p[k] * math.prod(1 - i for j, i in enumerate(p) if k != j)
                     for k in range(3))
        check(zero == int(p == (0, 0, 0)) and linear == w, "W jet")
    return dim, root_span


def p1_cap(cap):
    check(p1_legs(((0, 2), (-1, 1), (-1, -1)), cap), "leg cap")


def arithmetic():
    p1_cap(2)
    profile("leg", 0, 3, 2, lambda n: (p1_legs(((0, 2), (-1, 1), (-1, -1)), n) - 1,))
    check(not p1_legs(((0, 2), (-1, 1), (-2, 0)), 3), "leg parity")
    check(not p1_legs(((0, 1), (-2, 2), (-1, 1), (-1, 0)), 4), "leg prefix")
    p1_mm()
    profile("M222", 0, 8, 7, lambda n: (2 * (n - 4 - 2) - 2,))
    dim, roots = p1_w()
    profile("W", 0, 4, 3, lambda n: (n - dim, n - dim - int(roots < dim)))
    profile("W jet", 0, 3, 2, lambda n: (n - dim,))


def arithmetic_mutations():
    return [("leg cap", lambda: p1_cap(1)),
            ("tensor transfer", lambda: p1_mm(True)),
            ("tensor chart", lambda: p1_mm(shift=0)),
            ("W pencil", lambda: p1_w(1))]

# Exact matrix primitives for the two operator specializations.
def p23_mat(n, entry):
    return tuple(tuple(F(entry(i, j)) for j in range(n)) for i in range(n))


def p23_tr(a):
    return tuple(zip(*a))


def p23_mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in p23_tr(b))
                 for row in a)


def p23_defect(a, weight=1, cap=1):
    g = p23_mul(p23_tr(a), a)
    return p23_mat(len(a), lambda i, j: cap*(i == j)-weight*g[i][j])


def p23_leads(a):
    result, det = [], F(1)
    while a:
        d = a[0][0]
        det *= d
        result.append(det)
        if len(a) == 1:
            break
        check(d != 0, "regular leading pivots")
        a = tuple(tuple(x-r[0]*s/d for x, s in zip(r[1:], a[0][1:])) for r in a[1:])
    return tuple(result)


def p23_gap(link=1):
    m = ((F(1, 4), F(1, 4)), (F(0), F(1, 16)))
    d = ((F(1, 2), 0), (0, F(1, 4)))
    u, v = ((1, 4), (0, 1)), ((1, -4), (0, 1))
    check(p23_mul(p23_mul(v, d), p23_mul(u, d)) == m, "two pass head")
    a = p23_defect(p23_tr(m), 4)
    rows = {}
    for n, g, det, floor in [(2, F(10, 21), F(925, 112896), 12548),
                             (3, F(42, 85), F(-1891, 1849600), -1569)]:
        q = F(0)
        for _ in range(n):
            q = link**2/(F(5, 2)-q)
        check(q == g, "tail charge")
        h = p23_defect(p23_tr(m), 4, 1-q)
        check(h[0][0] > 0 and p23_leads(h)[-1] == det, "head determinant")
        def entry(i, j):
            if max(i, j) < 2:
                return a[i][j]
            return F(5, 2)*(i == j)-link*(abs(i-j) == 2)
        size = 2*(n+1)
        for t in [floor, floor+1, 0]:
            full = p23_mat(size, lambda i, j: entry(i, j)-F(t, 10**6)*(i == j))
            leads = p23_leads(full)
            if t == floor or (t == 0 and n == 2):
                check(min(leads) > 0, "full lower gap")
            else:
                check(leads[-1] < 0, "full upper gap")
        rows[3-n] = leads
        check(leads[-1] == det*F(4**(n+1)-1, 3*2**n)**2, "tail determinant")
        v = (-h[0][1], h[0][0])
        seq = [F(0), F(1)]
        for _ in range(n):
            seq.append(F(5, 2)*seq[-1]-seq[-2])
        u = tuple(x*r/seq[-1] for r in seq[:0:-1] for x in v)
        y = tuple(sum(x*z for x, z in zip(row, u)) for row in full)
        check(not any(y[2:]) and sum(x*z for x, z in zip(y, u)) == v[1]*det,
              "tail minimizer")
    profile("tail deletions", 0, 1, 1, rows.__getitem__)


def p23_triple(z, weight):
    x, y, s = z**11, z**4, F(7, 3)
    m = ((x*x, s*y*(x-y), s*s*z*(x+z-2*y)/2),
         (0, y*y, s*z*(y-z)), (0, 0, z*z))
    u = ((1, s, s*s/2), (0, 1, s), (0, 0, 1))
    v = ((1, -s, s*s/2), (0, 1, -s), (0, 0, 1))
    d = ((x, 0, 0), (0, y, 0), (0, 0, z))
    check(p23_mul(p23_mul(v, d), p23_mul(u, d)) == m, "triple product")
    return p23_defect(m, weight)


def p23_dwell(weight=4):
    # Newton interpolation of the transformed degree <= 64 determinant.
    samples = []
    for j in range(65):
        a, b, c = p23_triple(F(j, j+1), weight)
        determinant = (a[0]*(b[1]*c[2]-b[2]**2) - a[1]*(a[1]*c[2]-a[2]*b[2])
                       + a[2]*(a[1]*b[2]-a[2]*b[1]))
        samples.append((j+1)**64*determinant)
    coef = [F(0)]*65
    basis = [1]
    for j in range(65):
        factor = samples[0]/math.factorial(j)
        for i, x in enumerate(basis):
            coef[i] += factor*x
        basis = [x-j*y for x, y in zip([0]+basis, basis+[0])]
        samples = [y-x for x, y in zip(samples, samples[1:])]
    sign = lambda x: int(x > 0)-int(x < 0)
    check(list(map(sign, coef)) == [1]*26+[-1]*30+[1]*8+[-1], "dwell variations")
    rows = {}
    for t in range(33):
        z = F(32, 33)**t
        gram = p23_triple(z, weight)
        leads = p23_leads(gram)
        rows[t] = leads
        expected = {0: (-1, 1, -1), 1: (-1, -1, 1), 10: (1, 1, -1),
                    31: (1, 1, -1), 32: (1, 1, 1)}
        if t in expected:
            check(tuple(map(sign, leads)) == expected[t], "dwell inertia")
            check(sum(c*z**i*(1-z)**(64-i) for i, c in enumerate(coef)) == leads[-1],
                  "dwell reconstruction")
    profile("weighted dwell", 0, 32, 32, rows.__getitem__)


def p23_horizon(shear=F(8, 3)):
    unit = shear.numerator*pow(shear.denominator, -1, 32) % 32
    states = list(itertools.product(range(32), repeat=2))
    for k in range(1, 5):
        s = (k*unit) % 32
        horizon = 5-(math.gcd(32, s).bit_length()-1)
        check(horizon == (2, 1, 2, 0)[k-1], "dyadic threshold")
        images = [((x+s*y) % 32, y) for x, y in states]
        check(len(set(images)) == len(states) and
              [((x-s*y) % 32, y) for x, y in images] == states, "shear inverse")
        rows = {}
        for r in range(6):
            def pi(x, y):
                return x, y % (1 << r)
            cells = collections.defaultdict(collections.Counter)
            for v, w in zip(states, images):
                cells[pi(*v)][pi(*w)] += 1
            count = 1 << max(0, horizon-r)
            rows[r] = (1-max(map(len, cells.values())),)
            check(all(len(c) == count and set(c.values()) == {32//((1 << r)*count)}
                      for c in cells.values()), "fiber multiplicity")
            if r >= horizon:
                for (x, j), c in cells.items():
                    z, l = next(iter(c))
                    check(((z-s*l) % 32, l) == (x, j), "quotient inverse")
            else:
                check((s << r) % 32 != 0, "splitting pair")
            paths = {tuple((t*unit*y) % 32 for t in range(1, k+1))
                     for y in range(0, 32, 1 << r)}
            check(len(paths) == 1 << max(0, 2-r), "path threshold")
        if k == 1:
            profile("dyadic resolution", 0, 5, horizon, rows.__getitem__)


def p23_stein(link=F(1, 2), wrong_side=False):
    rows = {}
    r = F(1, 2)
    for b in [link, F(2, 3)]:
        for n in range(1, 4):
            t = p23_mat(n, lambda i, j: r*(i == j)+b*(i == j+1))
            leads = p23_leads(p23_defect(t))
            check((min(leads) > 0) == (n < 3 or b == link), "stack contraction")
            if n == 3:
                rows[int(b == link)] = leads
            for q in [F(1, 3), F(2, 3)]:
                # Solve the normalized lower shift Stein equation in reverse order.
                a = [[F(0)]*(n+1) for _ in range(n+1)]
                for i in reversed(range(n)):
                    for j in reversed(range(n)):
                        off = r*b*(a[i+1][j]+a[i][j+1])+b*b*a[i+1][j+1]
                        a[i][j] = ((1-q)*(i == j)+q*off)/(1-q*r*r)
                for adj in [False, True]:
                    shift = p23_tr(t) if adj else t
                    idx = lambda i: n-1-i if adj and not wrong_side else i
                    p = p23_mat(n, lambda i, j: a[idx(i)][idx(j)])
                    g = p23_mul(p23_mul(p23_tr(shift), p), shift)
                    rhs = p23_mat(n, lambda i, j: (1-q)*(i == j)+q*g[i][j])
                    check(p == rhs and min(p23_leads(p)) > 0, "two Stein equations")
                    # Undiscount the normalized solution and lift with J=diag(1,q).
                    gram = tuple(tuple(e/(1-q) for e in row) for row in p)
                    lift = tensor(((0, q), (1, 0)), shift)
                    form = tensor(((1, 0), (0, q)), gram)
                    pull = p23_mul(p23_tr(lift), p23_mul(form, lift))
                    check(all(form[i][j]-pull[i][j] ==
                              (int(i == j)*(1 if i < n else q))
                              for i in range(2*n) for j in range(2*n)), "Stein lift")
                    slack = p23_mat(n, lambda i, j: int(i == j)-p[i][j])
                    ok = n < 3 or b == link or q == F(2, 3)
                    check((min(p23_leads(slack)) > 0) == ok, "Stein cap")
    v = p23_mul(t, ((1,), (1,), (0,)))
    check(sum(x*x for (x,) in v) == F(74, 36) > 2, "depth three gain")
    profile("link reduction by sixths", 0, 1, 1, rows.__getitem__)


p23_cols = (tuple(1 << j for j in range(10))
            + tuple(j for j in range(3, 640) if j & (j-1)) + (0,))
p23_mask = (1 << 128)-1


def p23_syn(word):
    v = 0
    while word:
        bit = word.bit_length()-1
        v ^= p23_cols[bit]
        word ^= 1 << bit
    return v


def p23_toggle(page):
    body = page & (((1 << 629)-1) << 10)
    bits = p23_syn(body)
    return page ^ bits ^ (((body ^ bits).bit_count() % 2) << 639)


def p23_gate(page, log, key, new, reverse=False):
    start = 10+128*key
    wire = p23_toggle(page)
    old = (wire >> start) & p23_mask
    row = log & p23_mask
    wire &= ~(p23_mask << start)
    wire |= (row if reverse else row ^ new) << start
    log = ((log >> 128) ^ key) << 128
    log |= old ^ new if reverse else old
    return p23_toggle(wire), log


def p23_retrieval(limit=8, dirty=0, altered=0):
    check(len(set(p23_cols)) == len(p23_cols) == 640, "fault columns")
    check(all(x ^ y for x, y in itertools.combinations(p23_cols, 2)), "double veto")
    check(639*(1 << 629) > (1 << 638), "punctured packing")
    word = p23_toggle(1 << 10)
    check(word == (1 << 639)+(1 << 10)+3, "encoded one")
    positions = {s: i for i, s in enumerate(p23_cols)}
    for i in range(640):
        damaged = word ^ (1 << i)
        check(damaged.bit_count() % 2 == 1 and
              damaged ^ (1 << positions[p23_syn(damaged)]) == word, "single correction")
    worst = min(max(collections.Counter(f).values())
                for f in itertools.product(range(2), repeat=8))
    check(worst == 4 and F(1, worst) == F(2, 8), "two messages")
    check(min(sum(min((x ^ a).bit_count(), (x ^ b).bit_count()) for x in range(8))
              for a, b in itertools.product(range(8), repeat=2)) == 6, "key distortion")
    codes = set()
    for x in range(8):
        page = p23_toggle(1 << 638)
        undo = []
        for key in (0, 1, 2, 0):
            row = ((key+1) % 3) | (((x >> key) & 1) << 32)
            old = (page >> (10+128*key)) & p23_mask
            nxt, log = p23_gate(page, dirty, key, row)
            check((log >> 128, log & p23_mask) == (key, old), "log entry")
            check(((nxt >> (10+128*key)) & p23_mask) == row, "clean slot")
            check(nxt.bit_count() % 2 == 0 and not p23_syn(nxt), "canonical veto")
            check(p23_gate(nxt, log, key, row ^ altered, True) == (page, 0),
                  "reverse controls")
            undo.append((log, page))
            page = nxt
        cur = bits = scratch = 0
        for j in range(3):
            row = (page >> (10+128*cur)) & p23_mask
            scratch ^= row
            bits |= ((scratch >> 32) & 1) << j
            cur = scratch & ((1 << 32)-1)
            scratch ^= row
        check((cur, bits, scratch) == (0, x, 0), "committed retrieval")
        codes.add(bits % limit)
        for log, oldpage in reversed(undo):
            key = log >> 128
            row = (page >> (10+128*key)) & p23_mask
            page, blank = p23_gate(page, log, key, row, True)
            check((page, blank) == (oldpage, 0), "LIFO recovery")
    check(len(codes) == 8, "labels injective")
    profile("retrieval messages", 1, 8, 8, lambda m: (m-len(codes),))


def physics():
    p23_gap()
    p23_dwell()
    p23_horizon()
    p23_stein()
    p23_retrieval()


def physics_mutations():
    return [
        ("tail charge", lambda: p23_gap(0)),
        ("dwell variations", lambda: p23_dwell(1)),
        ("dyadic threshold", lambda: p23_horizon(F(4, 3))),
        ("stack contraction", lambda: p23_stein(F(1))),
        ("two Stein equations", lambda: p23_stein(wrong_side=True)),
        ("clean slot", lambda: p23_retrieval(dirty=1)),
        ("reverse controls", lambda: p23_retrieval(altered=1)),
        ("labels injective", lambda: p23_retrieval(limit=7)),
    ]


def p4_log(x):
    # Integrate a geometric expansion through degree 30.
    x = F(x)
    check(x > 0, "log.domain")
    if x < 1:
        lo, hi = p4_log(1 / x)
        return -hi, -lo
    z = (x - 1) / (x + 1)
    lo = sum(2 * z**k / k for k in range(1, 32, 2))
    return lo, lo + 2 * z**33 / (33 * (1 - z*z))


def p4_entropy(u=F(3, 5), credit=F(17, 32)):
    r, s = F(33, 64), F(31, 64)
    w = (r, s*r, s*s*u, s*s*(1-u))
    check(max(w) == r and sum(w) == 1 and min(w) > 0, "entropy.law")
    for j in range(4):
        tail = sum(w[j:])
        check(2*w[j] > tail, "entropy.retry")
        for v in w[j+1:]:
            check(all(2**h * v * r**(h-1) <= tail for h in range(1, 7)),
                  "entropy.descendant")
    L, U = p4_log(2)
    E = sum(F(1, math.factorial(i)) for i in range(10))
    check(F(367, 1000) < 1/(E + F(11, 10*math.factorial(10)))
          <= 1/E < F(368, 1000), "entropy.exp")
    kl = 6 * sum(v*p4_log(4*v)[1] for v in w)
    check(kl < F(5, 4) < F(4, 3) < 3*L - 2/E, "entropy.strict")
    check(7 + 6 * sum(i*v for i, v in enumerate(w)) == F(121621, 10240),
          "entropy.attempts")
    a, b = F(7, 20), 3*L/4
    check(9*a*a > 1 and a*a < F(1, 8) and 3*U < 4, "entropy.count")
    check(credit == (3*F(3, 4)-1)/2 - F(3, 32), "entropy.credit")
    margins = (2*b-U, 2*b*a - F(3, 10)*p4_log(F(10, 3))[1],
               b*(a+F(4, 8))-1/E, credit*L-1/E)
    check(min(margins) > 0, "entropy.cases")
    return (kl + 2/E - 3*L,), margins


def p4_times(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def p4_sum(zs):
    zs = tuple(zs)
    return tuple(sum(z[j] for z in zs) for j in range(2))


def p4_circle(ts=tuple(range(7)), shift=2, base=16):
    one, zero = (F(1), F(0)), (F(0), F(0))
    nodes = [(F(1-t*t, 1+t*t), F(2*t, 1+t*t)) for t in ts]
    check(len(set(nodes)) == len(nodes) == 7, "ramsey.nodes")
    check(all(a*a+b*b == 1 and b/(1+a) == t for (a, b), t in zip(nodes, ts)),
          "ramsey.circle")
    def power(z, k):
        if k < 0:
            return power((z[0], -z[1]), -k)
        result = one
        for _ in range(k):
            result = p4_times(result, z)
        return result
    ranks = []
    weights = []
    det = one
    for j, (a, b) in enumerate(nodes):
        x, y = one
        for k, (c, d) in enumerate(nodes):
            if k < j:
                det = p4_times(det, (a-c, b-d))
            if k != j:
                x, y = p4_times((x, y), (a-c, b-d))
        check(det != zero, "ramsey.rank")
        ranks.append(j+1)
        weights.append(p4_times(power((a, b), shift), (x/(x*x+y*y), -y/(x*x+y*y))))
    moments = [p4_sum(p4_times(w, power(z, k)) for z, w in zip(nodes, weights))
               for k in range(-2, 5)]
    check(moments == [zero]*6 + [one], "ramsey.moments")
    check(F(7, base) < F(1, 2), "ramsey.colors")
    # Jets at u=e1, v=e2 with skew planar part and arbitrary normal velocity.
    squares = []
    for a, b in nodes:
        jet = [p4_sum(((v, 0), p4_times((t, 0), power((a, b), 2))))
               for v, t in zip((1-2*b, 3+2*a, -5+a-3*b), (-b, a, 0))]
        squares.append(p4_sum(p4_times(v, v) for v in jet))
    check(p4_sum(p4_times(w, y) for w, y in zip(weights, squares)) == one,
          "ramsey.jet")
    return ranks


def p4_matrix(subtract=0):
    # h = 1. The final row and column blocks each have eight positions.
    S = tuple(tuple((i-32) >> (63-j) & 1 if i >= 32 and j >= 59 else int(i != j)
                    for j in range(64)) for i in range(64))
    for lines in (S, tuple(zip(*S))):
        check(len(set(lines)) == 64 and min(map(sum, lines)) >= 48, "matrix.anchor")
    # Row order minus root, leaves, plus root, dummy. Columns start with dummy.
    rm, leaves, rp, dr = tuple(range(2)), (2, 3), (4, 5), (6, 7)
    dc, cp, tips, cm = tuple(range(2)), (2, 3), (4, 5), (6, 7)
    modes = [(leaves, rp, dc, cp), (rm, leaves, dc, cm)]
    for row, col in zip(leaves, tips):
        modes.extend([((row,), dr, cp, (col,)), ((row,), dr, (col,), cm)])
    check(all(not set(x).intersection(y) and not set(a).intersection(b)
              for x, y, a, b in modes), "matrix.role")
    pattern = (1, 0, 1, 1)
    def bit(i, j, edits):
        if i in dr and j in tips:
            return int((i-6)*2 + j-4 >= edits)
        return int(i in dr or j in dc or (i in rp+leaves and j in cp)
                   or (i in leaves and j in tips and i-2 <= j-4))
    # An anchor coordinate stands for the same offset in each group.
    protects = set()
    for x, y in itertools.product(range(2), repeat=2):
        z = (x+y) % 2
        rows, cols = (x, x, z, x, x), (y, y, y, z, y)
        for i, a in enumerate(rows):
            for j, b in enumerate(cols):
                if i in (0, 4) or j in (0, 1) or (i in (1, 3) and j in (2, 4)):
                    key = (i, a, j, b)
                    check(key not in protects, "matrix.disjoint")
                    protects.add(key)
        for up, um, v in itertools.product(range(2), repeat=3):
            check(pattern in ((1, up, 1, 1), (1, 0, 1, um),
                              (up, v, 1, 1), (v, um, 1, 1)), "matrix.propagate")
    counts = []
    for edits in range(5):
        copies = 0
        for mode in modes:
            for r, s, c, d in itertools.product(*mode):
                data = tuple(bit(i, j, edits) for i in (r, s) for j in (c, d))
                copies += int(r < s and c < d and data == pattern)
        counts.append(copies * 2**128)
    check(counts == [2**129 * (4-e) for e in range(5)], "matrix.profile")
    check(next(e for e, v in enumerate(counts) if not v) == 4-subtract, "matrix.edits")
    return counts


def p4_metric(radix=3, scale=3):
    for a, b in ((F(1), F(1)), (F(17, 16), F(7, 5)), (F(9, 2), F(10))):
        s, B = math.ceil(24*a), math.ceil(b)
        h = 3**(s-1)
        r = 2*B*h*s*s
        check(r > 2*B and F(B*h*s*s, r) == F(1, 2), "metric.exponents")
        check(max(F(2, s), F(24, s)) <= 1/a, "metric.polar")
        levels = [radix**j-1 for j in range(s+1)]
        check(all(3*i+2 == j for i, j in zip(levels, levels[1:]))
              and levels[-2] == h-1, "metric.radii")
    # Restrict to the first four multiples of the first basis tensor. All first
    # coordinates of the normalized slot vectors are 1, so evaluation reads k.
    s = 24
    test = range(4)
    rows = [tuple(sum(F(int(k == l), s) for _ in range(s)) for l in test) for k in test]
    check(all(max(abs(scale*(x-y)) for x, y in zip(v, w)) > 2
              for v, w in itertools.combinations(rows, 2)), "metric.packing")
    lam = (F(-7, 19), F(5, 19), F(6, 19), F(-1, 19))
    check(sum(map(abs, lam)) == 1 and min(map(abs, lam)) > F(1, s), "metric.pivots")
    # Evaluate the rounding error multiplied by H, using 2^18 = 1 modulo 19.
    h = 3**(s-1)
    r = 2*h*s*s
    u18 = s*h*pow(r, h, 18) % 18
    check(pow(2, 18, 19) == 1, "metric.period")
    H19 = s*s*pow(2, u18, 19) % 19
    scaled = [(x*H19) % 1 for x in lam]
    check(all(0 < v < 1 for v in scaled), "metric.signed")
    check(max(sum(v*z for v, z in zip(scaled, row)) for row in rows) / (s*s) < F(4, s),
          "metric.code")
    return rows


def combinatorics():
    boundary = p4_entropy()
    profile("GaussianFiniteEntropy", 2, 3, 3, lambda n: boundary[n-2])
    ranks = p4_circle()
    profile("EuclideanRamsey", 1, 7, 7, lambda n: (ranks[n-1]-7,))
    counts = p4_matrix()
    profile("MatrixRemoval", 0, 4, 4, lambda n: (-counts[n],))
    rows = p4_metric()
    profile("MetricEntropyDuality", 0, 4, 4, lambda n: (n-len(rows),))


def combinatorics_mutations():
    return [
        ("entropy.descendant", lambda: p4_entropy(F(33, 64))),
        ("entropy.credit", lambda: p4_entropy(credit=F(1, 2))),
        ("ramsey.nodes", lambda: p4_circle((0, 1, 2, 3, 4, 5, 0))),
        ("ramsey.moments", lambda: p4_circle(shift=0)),
        ("ramsey.colors", lambda: p4_circle(base=14)),
        ("matrix.edits", lambda: p4_matrix(1)),
        ("metric.radii", lambda: p4_metric(2)),
        ("metric.packing", lambda: p4_metric(scale=2)),
    ]

SOURCES = {
    "refs/pillar1_shtuka_bedrock/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md": "30ecc527a55082aaa5c343ecc54f2434a10a8818c87edd81b5c279b4ce9c596e",
    "refs/pillar1_fmm_tensor/FMM_OBLIQUE_TENSOR_COMPLEXITY_THEORY.md": "35669e3ac04205eebbba24c06625c12c393028c8bc22922e5295a120872329f3",
    "refs/pillar2_blowup_resolution/UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md": "841485cda1ccfea3ae568fcec67cddfdc3aa53223d8bd1418b00f67886b1d8ed",
    "refs/pillar2_ns388_gr390/NS388_GR390_ANALYTIC_FRONTIER.md": "b86636df6c7c593ef5b01e485e421ffd755999fa29d1b97ceb218136db8dd369",
    "refs/pillar3_egha/EGHA_POST_TRANSFORMER_THEORY.md": "0a4491b52167d5b7d9ca9467885458974c16f314209cc30e2a75b9676a39dfc6",
    "refs/pillar3_stein_deconv/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md": "b8952305bd1d7ed3d1554b85cc9e9581c9bc488c2d9f5a714238d58f26448993",
    "refs/pillar4_comparator_titans/COMPARATOR_TITANS_SOLVES.md": "343b4971872a4391d6db42a5ee02322372bfc8d38ca1511b9884c604f4ba24df",
    "refs/pillar4_comparator_w2/COMPARATOR_WAVE2_SOLVES.md": "96babef4f754d78df99b290879fd73d0c8b4fd14984c6771a0f3087a41feefc5",
}

REQUIRED = ("balance cycle_zero dual_step two_sided sharp_uniform lift_word rollback "
            "global_uniform_conservation price_bound sharp_threshold "
            "reset_A1 reset_A2 reset_A3 reset_A4 drop_A1_counterexample drop_A2_counterexample drop_A3_counterexample "
            "drop_A4_counterexample guarded_bit_specialization shtuka_specialization").split()


def lean_structure(raw):
    # Parse the declaration outline and delimiter structure of this restricted file.
    check(raw.startswith("import Mathlib\n") and "uncompiled_source" in raw, "Lean header")
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|extern|native_decide|opaque)\b", raw),
          "Lean holes")
    check(not any(x in raw for x in ('/-', '-/', '"', '#', '«', '»')), "Lean syntax")
    code = re.sub(r"--[^\n]*", "", raw)
    stack = []
    closes = dict(zip(")]}⟩", "([{⟨"))
    for c in code:
        if c in closes.values():
            stack.append(c)
        elif c in closes:
            check(stack and stack.pop() == closes[c], "Lean balance")
    check(not stack, "Lean balance")
    forest, space, decl = [], [], None
    for ln in code.splitlines():
        if not ln.strip():
            continue
        if ln[0].isspace():
            check(decl is not None, "Lean layout")
            decl[2].append(ln)
            continue
        head, name, *_ = ln.split()
        decl = None
        if head == "namespace":
            space.append(name)
        elif head == "end":
            check(space and space.pop() == name, "Lean namespace")
        elif head in ("structure", "def", "theorem"):
            decl = [head, name, [ln], tuple(space)]
            forest.append(decl)
        else:
            check(head == "variable" or ln == "import Mathlib", "Lean command")
    check(not space and code.count("import ") == 1, "Lean namespace")
    names = {(h, n) for h, n, _, _ in forest}
    check(len(names) == len(forest) and all(("structure", n) in names
          for n in ["GQTS", "A1", "A2", "A3", "A4"]), "Lean structures")
    check(all(("theorem", n) in names for n in REQUIRED), "Lean theorems")
    for head, _, block, ns in forest:
        check(ns in (("Keystone",), ("Keystone", "GQTS")), "Lean scope")
        if head == "theorem":
            check(re.search(r":=\s*by\s+\S", "\n".join(block)), "Lean proof")
    check(hashlib.sha256(raw.encode("utf-8")).hexdigest() ==
          "b1ce96e618f71f5bcf3f4e8cd7a74a3cbb609a9afadeff63ebac74a5f1807aa2", "Lean source edition")
    return len(forest)


def source_hygiene():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), "Python check")
        if isinstance(node, ast.Constant):
            check(type(node.value) not in (float, complex), "Python literal")
    for rel, digest in SOURCES.items():
        file = ROOT / rel
        if (ROOT / "refs").is_dir():
            check(file.is_file(), "missing reference")
            check(hashlib.sha256(file.read_bytes()).hexdigest() == digest, "reference drift")
    return (ROOT / "KeystoneMasterTheorem.lean").read_text(encoding="utf-8")


def mutations(raw):
    def branch(fault, n=1):
        profile("mutant", 0, 2, n, lambda i: (i-1, 1), fault)
    items = arithmetic_mutations()+physics_mutations()+combinatorics_mutations()
    items += [
        ("prefix", lambda: branch("delta")),
        ("Gram diagonal", lambda: branch("force")),
        ("fiber", lambda: branch("fiber")),
        ("journal", lambda: branch("journal")),
        ("reachable only", lambda: branch("phantom")),
        ("dual slope", lambda: branch("", 2)),
        ("saturation", lambda: branch("", 0)),
        ("journal Gram", lambda: journal_flag(1)),
        ("nonnormal", lambda: nonnormal(3)),
        ("sharp gain", lambda: nonnormal(1)),
        ("common rank price", lambda: rank_filtration(price=0)),
        ("common rank price", lambda: rank_filtration(split=True)),
        ("Lean holes", lambda: lean_structure(raw.replace("linarith", "sorry", 1))),
        ("Lean theorems", lambda: lean_structure(raw.replace("drop_A4_counterexample", "lost"))),
        ("Lean source edition", lambda: lean_structure(raw.replace("linarith", "skip", 1))),
        ("Lean balance", lambda: lean_structure(raw+")")),
        ("Lean namespace", lambda: lean_structure(raw.replace("end Keystone", "end X"))),
    ]
    for expected, trial in items:
        try:
            trial()
        except ValueError as error:
            check(error.args == (expected,), "wrong rejection "+str(error)+" vs "+expected)
        else:
            raise ValueError("escaped "+expected)
    return len(items)


def main():
    raw = source_hygiene()
    count = lean_structure(raw)
    drop_table()
    nonnormal()
    rank_filtration()
    journal_flag()
    arithmetic()
    physics()
    combinatorics()
    check(len(PROFILES) == 13, "coverage")
    matched = mutations(raw)
    print("PASS baseline and four independent drops | nonnormal gain squared 4")
    print("PASS simultaneous ranks 0 1 2 | prices 0 1 2 | filtered inclusions")
    for name, (n, edges, failures) in PROFILES.items():
        print(f"PASS {name} | threshold {n} | edges {edges} | obstructions {failures}")
    print(f"PASS {matched} matched rejections | {count} Lean declarations | uncompiled_source")


if __name__ == "__main__":
    main()
