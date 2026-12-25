"""Exact six-draw certificate and pricing replay. Python standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, lcm
from operator import neg
from math import comb
from pathlib import Path
import json


class Invalid(ValueError):
    pass


def check(condition, name):
    if not condition:
        raise Invalid(name)


rejections = Counter()


def reject(name, operation):
    try:
        operation()
    except Invalid as e:
        check(str(e) == name, "unexpected rejection")
        rejections[name] += 1
        return
    raise Invalid("accepted mutation " + name)


V = range(6)
PAIRS = list(combinations(V, 2))
BIT = {(i, j): 1 << k for k, (a, b) in enumerate(PAIRS)
       for i, j in ((a, b), (b, a))}
# 0, 1 condition on the root pair. 2 uses four unconditional roots.
KINDS = (0, 1, 2)


def orbits():
    triangles = [BIT[i, j] + BIT[j, k] + BIT[i, k]
                 for i, j, k in combinations(V, 3)]
    graphs = {m for m in range(32768) if all(m & t != t for t in triangles)}
    check(len(graphs) == 5789, "triangle sieve")
    moves = [(p, [BIT[p[i], p[j]] for i, j in PAIRS]) for p in permutations(V)]
    seen, counts, cols = set(), Counter(), []
    for m in sorted(graphs):
        if m in seen:
            continue
        edges = [i for i in range(15) if m >> i & 1]
        aut = []
        for p, row in moves:
            h = sum(row[i] for i in edges)
            seen.add(h)
            if h == m:
                aut.append(p)
        covered = set()
        for s in range(64):
            if s in covered:
                continue
            masks = {sum(1 << p[i] for i in V if s >> i & 1) for p in aut}
            if 63-s not in covered:
                cols.append((m, s))
            covered.update(masks)
            counts[s.bit_count()] += 1
    check(seen == graphs and [counts[i] for i in range(7)] ==
          [38, 111, 231, 271, 231, 111, 38], "ordered orbits")
    check(len(cols) == 538, "flip quotient")
    return cols


@lru_cache(None)
def flag(m, i, j):
    # Label-free five-point type with i distinguished and j omitted.
    return min(sum(1 << h for h, e in enumerate(combinations((i,) + p, 2))
                   if m & BIT[e])
               for p in permutations([x for x in V if x not in (i, j)]))


def statistics(m, s):
    mono = [(i, j) for i, j in PAIRS
            if m & BIT[i, j] and not (s >> i ^ s >> j) & 1]
    h = sum(len({a, b, c, d}) == 4 for (a, b), (c, d) in combinations(mono, 2))
    total = Counter(flag(m, i, j) for i, j in permutations(V, 2))
    good = Counter(flag(m, i, j) for a, b in mono for i, j in ((a, b), (b, a)))
    return h, total, good


def bits(m, v, roots):
    return sum(1 << k for k, r in enumerate(roots) if m & BIT[v, r])


def tables(m):
    out = [Counter() for _ in KINDS]
    for i, j in PAIRS:
        if m & BIT[i, j]:
            rest = [r for r in V if r != i and r != j]
            for n in (2, 4):
                for roots in permutations(rest, n):
                    t = int(bool(m & BIT[roots])) if n == 2 else 2
                    pair = tuple(sorted((bits(m, i, roots), bits(m, j, roots))))
                    out[t][pair] += 1
    # LHS in units of 1/720. Each unordered edge gives 12 or 24 root orders.
    for key, value in out[2].items():
        check(value % 2 == 0, "root multiplicity")
        out[2][key] //= 2
    return out


def mass(t, d):
    return (1-d, d, Q(1))[t]


class Model:
    def __init__(self):
        self.cols = orbits()
        data = [statistics(*c) for c in self.cols]
        keys = sorted(set().union(*(a for _, a, _ in data)))
        check(len(keys) == 35, "stationarity types")
        self.count = [m.bit_count() for m, _ in self.cols]
        self.h = [h for h, _, _ in data]
        self.total = [[a[t] for _, a, _ in data] for t in keys]
        self.good = [[b[t] for _, _, b in data] for t in keys]
        self.tab = {m: tables(m) for m, _ in self.cols}
        self.n = len(data)

    def cut(self, rule):
        t, s = rule
        check(t in KINDS and len(s) == (16 if t == 2 else 4)
              and all(x in ((-1, 1) if t == 2 else (-1, 0, 1)) for x in s),
              "cut alphabet")
        prices = {m: sum(w*(1+s[i]*s[j]) for (i, j), w in tab[t].items())
                  for m, tab in self.tab.items()}
        return [prices[m] for m, _ in self.cols]

    def aggregate(self, weights, t):
        z = Counter()
        for col, w in weights.items():
            z[self.cols[col][0]] += w
        out = Counter()
        for m, w in z.items():
            for k, v in self.tab[m][t].items():
                out[k] += w*v
        return out

    def equations(self, d, f):
        # Each pair consists of one integer coefficient row and its RHS.
        rows = [([1]*self.n, 1), ([d.denominator*x for x in self.count], 15*d.numerator)]
        a, b = (2*f).as_integer_ratio()
        rows.extend(([b*x-a*y for x, y in zip(g, l)], 0)
                    for g, l in zip(self.good, self.total))
        rows.append(([b*b*x for x in self.h], 45*a*a))
        return rows


def price(tab, t):
    """Minimum sum w(1+s_i s_j). Branch on cells, bound each free cell
    against the fixed ones, then drop the nonnegative free/free cross terms."""
    size = 16 if t == 2 else 4
    check(all(w >= 0 for w in tab.values()), "negative flag mass")
    order = sorted(range(size), key=lambda i: -sum(w for k, w in tab.items() if i in k))
    diag = [tab[i, i] for i in order]
    allowed = [(-1, 0, 1) if t != 2 and d else (-1, 1) for d in diag]
    cross = [[tab[tuple(sorted((i, j)))] for j in order] for i in order]
    best, sol, nodes = 2*sum(tab.values()) + 1, None, 0
    labels = [0]*size

    def search(k, cost, free, flipped):
        nonlocal best, sol, nodes
        nodes += 1
        if k == size:
            if cost < best:
                best, sol = cost, tuple(labels)
            return
        lower = cost
        for i, (a, b) in enumerate(free, k):
            lower += min(a+b*x+diag[i]*(1+x*x) for x in allowed[i])
        if lower >= best:
            return
        a, b = free[0]
        for delta, s in sorted((a+b*x+diag[k]*(1+x*x), x) for x in allowed[k]
                               if flipped or x <= 0):
            labels[order[k]] = s
            child = [(u+cross[i][k], v+cross[i][k]*s)
                     for i, (u, v) in enumerate(free[1:], k+1)]
            search(k+1, cost+delta, child, flipped or s != 0)

    search(0, 0, [(0, 0)]*size, False)
    check(sol is not None and best == sum(w*(1+sol[i]*sol[j]) for (i, j), w in tab.items()),
          "price attainer")
    return best, sol, nodes


def eliminate(row, pivot, j):
    if not row[j]:
        return row
    a, b = pivot[j], row[j]
    g = gcd(a, b)
    a, b = a//g, b//g
    out = [a*x-b*y for x, y in zip(row, pivot)]
    g = gcd(*out)
    return [x//g for x in out] if g > 1 else out


class Master:
    """Integer simplex. Variables are the orbit masses, T = 720 times the
    competitor floor and nonnegative slacks. Each row has its own scale."""
    def __init__(self, model, d, f):
        self.n = model.n
        self.pivots = 0
        eq = model.equations(d, f)
        self.rows = [a+[0, b] for a, b in eq]
        self.basic = [-1]*len(eq)
        self.obj = [-sum(col) for col in zip(*self.rows)]
        self.optimize()
        check(self.obj[-1] == 0, "phase one")
        for i, j in enumerate(self.basic):
            if j < 0:
                k = next(k for k, v in enumerate(self.rows[i][:-1]) if v)
                self.pivot(i, k)
        # Start with one Boolean rule assigning a constant side.
        self.obj = [0]*model.n + [-1, 0]
        self.rules = []
        self.append(model, d, (2, (-1,)*16))
        self.optimize()

    def pivot(self, i, j):
        self.pivots += 1
        check(self.pivots < 5000, "pivot limit")
        p = self.rows[i]
        if p[j] < 0:
            p = list(map(neg, p))
        self.basic[i] = j
        self.rows = [p if k == i else eliminate(r, p, j) for k, r in enumerate(self.rows)]
        self.obj = eliminate(self.obj, p, j)

    def optimize(self):
        while min(self.obj[:-1]) < 0:
            j = self.obj.index(min(self.obj[:-1]))
            _, _, i = min((Q(r[-1], r[j]), self.basic[i], i)
                          for i, r in enumerate(self.rows) if r[j] > 0)
            self.pivot(i, j)

    def append(self, model, d, rule):
        check(rule not in self.rules, "repeat column")
        a, b = mass(rule[0], d).as_integer_ratio()
        row = [-b*x for x in model.cut(rule)]+[a]+[0]*len(self.rules)+[b, 0]
        for r, j in zip(self.rows, self.basic):
            r.insert(-1, 0)
            row = eliminate(row, r, j)
        self.obj.insert(-1, 0)
        self.basic.append(len(row)-2)
        self.rows.append(row)
        self.rules.append(rule)

    def reoptimize(self):
        while any(r[-1] < 0 for r in self.rows):
            i = next(i for i, r in enumerate(self.rows) if r[-1] < 0)
            _, _, j = min((Q(self.obj[j], -x), x, j) for j, x in enumerate(self.rows[i][:-1])
                       if x < 0)
            self.pivot(i, j)
        check(min(self.obj[:-1]) >= 0, "dual simplex")

    def solution(self):
        sol = {j: Q(r[-1], r[j]) for j, r in zip(self.basic, self.rows)}
        check(min(sol.values()) >= 0 and min(self.obj[:-1]) >= 0, "restricted optimum")
        z = {j: v for j, v in sol.items() if j < self.n and v}
        return z, sol[self.n]


def generate(model, d, f):
    master = Master(model, d, f)
    nodes = 0
    while True:
        z, floor = master.solution()
        den = lcm(*(x.denominator for x in z.values()))
        weights = {i: int(w*den) for i, w in z.items()}
        choices = []
        for t in KINDS:
            v, s, count = price(model.aggregate(weights, t), t)
            nodes += count
            choices.append((Q(v, den)/mass(t, d), (t, s)))
        value, rule = min(choices)
        if value >= floor:
            check(value == floor, "pricing closure")
            break
        if len(master.rules) == 1:
            master.pivot(master.basic.index(model.n), model.n+1)
            master.append(model, d, rule)
            master.optimize()
            continue
        master.append(model, d, rule)
        master.reoptimize()
    active = [r for i, r in enumerate(master.rules) if master.obj[model.n+1+i]]
    return master, z, floor, active, nodes


def cramer(matrix, rhs):
    """Return det and det times solution by fraction-free elimination."""
    a = [list(row)+[x] for row, x in zip(matrix, rhs)]
    n, sign, prev = len(a), 1, 1
    for k in range(n):
        if not a[k][k]:
            i = next(i for i in range(k+1, n) if a[i][k])
            a[k], a[i] = a[i], a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k+1, n):
            b = a[i][k]
            for j in range(k+1, n+1):
                a[i][j] = (p*a[i][j] - b*a[k][j])//prev
        prev = p
    det = prev*sign
    sol = [0]*n
    for i in reversed(range(n)):
        rem = a[i][-1]*det - sum(a[i][j]*sol[j] for j in range(i+1, n))
        sol[i], r = divmod(rem, a[i][i])
        check(r == 0, "Cramer division")
    return det, sol


def linear(poly, a, b):
    return [a*x+b*y for x, y in zip(poly+[0], [0]+poly)]


def interpolate(samples):
    # Lagrange at 1,...,n with a common factor (n-1)! left in.
    n = len(samples)
    out = [[0]*n for _ in samples[0]]
    for k, row in enumerate(samples, 1):
        p = [(-1)**(n-k)*comb(n-1, k-1)]
        for i in range(1, n+1):
            if i != k:
                p = linear(p, -i, 1)
        for q, v in zip(out, row):
            for i, w in enumerate(p):
                q[i] += v*w
    # Remove common monomial and content. All identities are checked below.
    while not any(p[-1] for p in out):
        for p in out:
            p.pop()
    while not any(p[0] for p in out):
        for p in out:
            p.pop(0)
    g = gcd(*(x for p in out for x in p))
    return [[x//g for x in p] for p in out]


def evaluate(poly, x):
    value = 0
    for a in reversed(poly):
        value = value*x+a
    return value


def block(m, d, cuts, x):
    # d=a/b. Unknowns b*z over support, T=720*floor.
    b = d.denominator
    rows = [[1]*m.n, m.count]
    rows.extend([u-2*x*v for u, v in zip(g, l)] for g, l in zip(m.good, m.total))
    rows.append(m.h)
    rows.extend([[-v for v in m.cut(r)] for r in cuts])
    last = [0]*38+[int(b*mass(t, d)) for t, _ in cuts]
    rhs = [b, 15*d.numerator]+[0]*35+[180*b*x*x]+[0]*len(cuts)
    return rows, last, rhs


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def proposal(m, d, cuts, basis):
    samples = []
    for x in range(1, 16):
        rows, last, rhs = block(m, d, cuts, x)
        a = [[r[j] for j in basis]+[v] for r, v in zip(rows, last)]
        det, p = cramer(a, rhs)
        det2, y = cramer(zip(*a), [0]*len(basis)+[1])
        check(det == det2, "transpose determinant")
        samples.append([det]+p+y)
    return interpolate(samples)


def project(poly, lo, scale):
    # Coefficients of (scale*(1+u))^degree times p((lo+(lo+1)u)/(scale*(1+u))).
    k = len(poly)-1
    out = [poly[-1]]
    for j in range(1, k+1):
        a = poly[k-j]*scale**j
        out = [w+a*comb(j, i) for i, w in enumerate(linear(out, lo, lo+1))]
    return out


def residual(t, den):
    q = [x-720*y for x, y in zip(t+[0], [0]+den)]
    while not q[0]:
        q.pop(0)
    while not q[-1]:
        q.pop()
    g = gcd(*q)
    return [x//g for x in q]


def prove(m, d, cuts, basis, polys, lo, expected):
    scale, b = 10**15, d.denominator
    n = len(basis)
    check(len(cuts) == 5 and n == 42 and len(set(basis)) == n and
          all(0 <= j < m.n for j in basis), "basis size")
    check(len(polys) == 1+2*(n+1) and len(set(map(len, polys))) == 1, "dimensions")
    if project(polys[0], lo, scale)[0] < 0:
        polys = [[-x for x in p] for p in polys]
    # Check polynomial identities independently at degree+1 points or more.
    for x in range(len(polys[0])+2):
        vals = [evaluate(p, x) for p in polys]
        den, z, t, y = vals[0], vals[1:n+1], vals[n+1], vals[n+2:]
        rows, last, rhs = block(m, d, cuts, x)
        check(all(sum(r[j]*w for j, w in zip(basis, z))+v*t == h*den
                  for r, v, h in zip(rows, last, rhs)), "primal identity")
        check(dot(last, y) == den and dot(rhs, y) == t and
              all(sum(r[j]*w for r, w in zip(rows, y)) == 0 for j in basis),
              "dual identity")
    q = residual(polys[n+1], polys[0])
    check(q == expected, "price polynomial")
    signs = project(q, lo, scale)
    check(signs[0] > 0 > signs[-1] and
          sum(a*b < 0 for a, b in zip(signs, signs[1:])) == 1 and all(signs),
          "isolating interval")
    # Every coefficient on the projective interval is checked for positivity.
    proj = [project(p, lo, scale) for p in polys]
    node_count = 0
    for vals in zip(*proj):
        den, z, t, y = vals[0], vals[1:n+1], vals[n+1], vals[n+2:]
        check(den > 0 and min(z) == 0 and sum(v > 0 for v in z) == 41,
              "positive support")
        weights = dict(zip(basis, z))
        for k in KINDS:
            v, _, nodes = price(m.aggregate(weights, k), k)
            node_count += nodes
            check(v >= int(b*mass(k, d))*t, "primal separation")
        check(min(y[38:]) > 0 and y[1] > 0, "dual signs")
        check(sum(w*((r[0] == 0)-(r[0] == 1)) for r, w in zip(cuts, y[38:])) >= 0,
              "density slope")
        # For larger F, the trivial all-zero rule implies F <= d/4.
        check(b*(60*max(y[2:37])+90*d*max(0, y[37])) < 720*den, "price slope")
    # For a linear row times a dual polynomial, convolve with (1+u).
    r0 = block(m, d, cuts, 0)[0]
    r1 = block(m, d, cuts, 1)[0]
    u0 = [linear(p, scale, scale) for p in proj[n+2:]]
    u1 = [linear(p, lo, lo+1) for p in proj[n+2:]]
    for a, c in zip(zip(*u0), zip(*u1)):
        for v0, v1 in zip(zip(*r0), zip(*r1)):
            check(dot(v0, a)+sum((v-u)*w for u, v, w in zip(v0, v1, c)) >= 0,
                  "dual reduced cost")
    return node_count, proj


CASES = [
    (Q(3197, 10000), Q(28, 425), 65883625269464,
     [127002708, 8011717212, -228294209655, 1220092485076, 2355289643112,
      -74545612028728, 534087059769328, -1669765987339296, 1857123717557760]),
    (Q(5, 16), Q(241, 3696), 65205639333393,
     [123930, 295755, -51166980, 252645062, 546155412, -6863416976,
      43260846752, -179663296384, 259634031360])
]


def induced(m, vertices):
    return sum(1 << k for k, e in enumerate(combinations(vertices, 2)) if m & BIT[e])


def flag_pairs(graphs):
    # Uniform ordered embedding, with permutations internal to each wing
    # identified in its code. Cross edges between wings are ignored.
    pairs = {}
    for i, g in enumerate(graphs):
        for p in permutations(V):
            for k in (0, 2, 4):
                r = p[:k]
                key = k, induced(g, r)
                mid = (6+k)//2
                a, b = (min(induced(g, r+q) for q in permutations(wing))
                        for wing in (p[k:mid], p[mid:]))
                pairs.setdefault(key, Counter())[i, a, b] += 1
    out = {}
    for key, row in pairs.items():
        codes = sorted({a for _, a, _ in row})
        out[key] = (len(codes), [(i, codes.index(a), codes.index(b), w)
                                 for (i, a, b), w in row.items()])
    return out


def square_columns(blocks, terms):
    columns = []
    for k, h, u in terms:
        n, entries = blocks[k, h]
        check(len(u) == n and all(type(x) is int for x in u), "square vector")
        col = [0]*38
        for i, a, b, w in entries:
            col[i] += w*u[a]*u[b]
        columns.append(col)
    return columns


def certify_combo(columns, target, r, positive):
    # Solve a full-rank minor then verify all 38 entries, including omissions.
    den, w = cramer(list(zip(*columns))[:r], target[:r])
    if den < 0:
        den, w = -den, [-x for x in w]
    check(den > 0 and all(v > 0 for v in w[:positive]), "square signs")
    check(all(dot(row, w) == den*v for row, v in zip(zip(*columns), target)),
          "square identity")
    return [Q(x, den) for x in w]


# Canonical four-root graphs, in lexicographic pair-bit order.
ROOTS = (0, 1, 3, 7, 12, 13, 30)
MATCH_RULE = tuple(1 if i.bit_count() == 2 else -1 for i in range(16))


def matching_cut(adj, edges):
    # XOR translation fixes root zero. Type 12 has edges 03 and 12.
    tab = Counter()
    costs = Counter()
    for tail in product(range(16), repeat=3):
        roots = (0,) + tail
        if sum(1 << k for k, (i, j) in enumerate(combinations(roots, 2))
               if i in adj[j]) != 12:
            continue
        cells = [sum(1 << k for k, r in enumerate(roots) if r in a) for a in adj]
        costs[sum(MATCH_RULE[cells[i]] == MATCH_RULE[cells[j]] for i, j in edges)] += 1
        for i, j in edges:
            tab[tuple(sorted((cells[i], cells[j])))] += 1
    check(costs == {8: 30}, "matching costs")
    best, _, _ = price(tab, 2)
    check(Q(best, 2*30*16**2) == Q(1, 32), "matching optimum")

    def attains(s):
        check(sum(w*(1+s[i]*s[j]) for (i, j), w in tab.items()) == best,
              "matching rule")

    attains(MATCH_RULE)
    reject("matching rule", lambda: attains((1,) + MATCH_RULE[1:]))
    print("Induced 2K2: 480 ordered roots, 8 monochromatic edges each, price 1/32")


def positive_definite(a):
    # Positive pivots suffice here. Scale Schur complements by positive integers.
    check(a == list(map(list, zip(*a))), "flag symmetry")
    while a:
        pivot = a[0][0]
        check(pivot > 0, "flag pivot")
        a = [[pivot*x-row[0]*y for x, y in zip(row[1:], a[0][1:])] for row in a[1:]]
        if a:
            g = gcd(*(x for row in a for x in row)) or 1
            a = [[x//g for x in row] for row in a]


def root_tables(graphs):
    # All four-vertex types occur on adding two isolates and relabelling.
    types = {min(induced(g, p) for p in permutations(r))
             for g in graphs for r in combinations(V, 4)}
    check(types == set(ROOTS), "four-root types")
    tables = []
    for g in graphs:
        count = Counter()
        tabs = {h: Counter() for h in ROOTS}
        for p in permutations(V):
            r, (i, j) = p[:4], p[4:]
            h = induced(g, r)
            if h in tabs:
                count[h] += 1
                if g & BIT[i, j]:
                    tabs[h][tuple(sorted((bits(g, i, r), bits(g, j, r))))] += 1
        tables.append((count, tabs))
    return tables


def upper_price(tables, blocks, rules, squares):
    check(len(rules) == 5 and len(squares) == 33 and
          all(type(w) is int and w > 0 for w, *_ in rules+squares), "dual weights")
    check(all(h in ROOTS and len(s) == 16 and
              all(type(x) is int and x in (-1, 1) for x in s)
              for _, h, s in rules), "root rule")
    cols = square_columns(blocks, [row[1:] for row in squares])
    ratios = []
    for (count, tabs), vals in zip(tables, zip(*cols)):
        # Ordered endpoints give four times the unordered price in units of 1/720.
        a = 4*dot(vals, [row[0] for row in squares])
        b = 0
        for w, h, s in rules:
            a += w*sum(v*(1+s[i]*s[j]) for (i, j), v in tabs[h].items())
            b += 4*w*count[h]
        check(b > 0, "dual denominator")
        ratios.append(Q(a, b))
    check(len(ratios) == 38 and max(ratios) ==
          Q(1439239867102465721211261, 30829263991528490352508928), "root dual")
    return max(ratios)


def conditioned(m, graphs, blocks, data):
    tables = root_tables(graphs)
    rules, squares = data['upper_rules'], data['upper_squares']
    upper = upper_price(tables, blocks, rules, squares)
    bad = [[0, *rules[0][1:]], *rules[1:]]
    reject("dual weights", lambda: upper_price(tables, blocks, bad, squares))
    bad = [[2*rules[0][0], *rules[0][1:]], *rules[1:]]
    reject("root dual", lambda: upper_price(tables, blocks, bad, squares))

    nums, basis = data['masses'], data['lift']
    check(len(nums) == 38 and all(type(x) is int and x > 0 for x in nums)
          and sum(nums) == 10**13, "root masses")
    check(len(basis) == len(set(basis)) == 74 and
          all(type(i) is int and 0 <= i < m.n for i in basis), "root basis")
    den = sum(nums)
    d = Q(sum(g.bit_count()*v for g, v in zip(graphs, nums)), 15*den)
    f = Q(11671, 250000)
    check(d == Q(4320901249043, 15000000000000) and
          Q(1, 25) < f < upper < Q(46684212, 10**9) < Q(3, 64), "conditioned bracket")
    check(len(blocks) == 44, "flag block count")
    for n, entries in blocks.values():
        a = [[0]*n for _ in range(n)]
        for i, u, v, w in entries:
            a[u][v] += nums[i]*w
        positive_definite(a)
    reject("flag pivot", lambda: positive_definite([[1, 2], [2, 1]]))
    prices = {}
    for h in ROOTS:
        tab = Counter()
        count = 0
        for weight, (counts, tabs) in zip(nums, tables):
            count += weight*counts[h]
            for k, v in tabs[h].items():
                tab[k] += weight*v
        check(count > 0, "root mass")
        prices[h] = Q(price(tab, 2)[0], 4*count)
    check(min(prices, key=prices.get) == 7 and
          min(prices.values()) == Q(4070075932607, 87183528532284) > f and
          prices[12] == Q(1607307776897, 34360860245520), "root prices")

    # Lift the 38 unlabelled masses to labelled stationarity and price variance.
    rows = [[int(m.cols[i][0] == g) for i in basis] for g in graphs]
    eqs = m.equations(d, f)[2:]
    rows.extend([row[i] for i in basis] for row, _ in eqs)
    det, p = cramer(rows, nums+[den*b for _, b in eqs])
    if det < 0:
        det, p = -det, [-x for x in p]
    check(det > 0 and min(p) > 0 and
          all(dot(r, p) == v*det for r, v in zip(rows, nums)), "label lift")
    weights = dict(zip(basis, p))
    check_law(m, weights, d, f)
    disjoint = sum(weights.get(i, 0)*(comb(m.count[i], 2)-a)
                   for i, a in enumerate(wedges(m)))
    gap = Q(disjoint, 45*sum(p)) - d*d
    check(gap == Q(62680306140642491584151, 225000000000000000000000000),
          "disjoint edge gap")
    print("Conditioned: 5 rules + 33 squares, upper", upper)
    print("74-orbit law, density", d, "lower", f, "minimum four-root price", min(prices.values()))
    print("44 positive definite unlabelled blocks, matching price", prices[12])
    print("Disjoint edge excess over density squared", gap)


def read_certificate(source):
    def noninteger(_):
        raise Invalid("noninteger certificate")

    return json.loads(source, parse_float=noninteger, parse_constant=noninteger)


def sdp(m):
    path = Path(__file__).with_name('six_flag_squares.json')
    data = read_certificate(path.read_text(encoding='utf-8'))
    reject("noninteger certificate", lambda: read_certificate("[1.0]"))
    graphs = sorted(m.tab)
    blocks = flag_pairs(graphs)
    ind = [int(g == 692) for g in graphs]
    dens = [16*g.bit_count()-75 for g in graphs]
    nonedge = [720-48*g.bit_count() for g in graphs]
    rule = m.cut((0, (-1, 1, 1, 1)))
    cost = [rule[m.cols.index((g, 0))] for g in graphs]
    fixed = square_columns(blocks, data['fixed'])+[ind, dens]
    check(len(fixed) == 37, "fixed square count")
    target = [135*v-2816*c for v, c in zip(nonedge, cost)]
    w = certify_combo(fixed, target, 37, 36)
    check(w[-1] > 0, "density coefficient")
    # Equality determines the unlabelled law by normalization.
    det, _ = cramer(list(zip(*(fixed+[[1]*38]))), [0]*38)
    check(det != 0, "uniqueness")
    bad = target[:]
    bad[-1] += 1
    reject("square identity", lambda: certify_combo(fixed, bad, 37, 36))
    reject("square signs", lambda: certify_combo(fixed, [-x for x in target], 37, 36))
    window = square_columns(blocks, data['window'])
    check(len(window) == 37, "window square count")
    upper = certify_combo(window+[[-x for x in nonedge]], [-x for x in cost], 38, 38)[-1]
    check(Q(48047775, 10**9) < upper < Q(48047776, 10**9), "window certificate")
    print("SDP 35 squares + orbit 692: unique marginal at 5/16, optimum 135/2816")
    print("SDP 37 squares: window upper < 0.048047776")
    conditioned(m, graphs, blocks, data["conditioned"])


def competitors(edges, adj):
    prices = []
    n = len(adj)
    for k in KINDS:
        tab = Counter()
        if k != 2:
            roots = [(i, j) for i, j in product(range(n), repeat=2)
                     if int(j in adj[i]) == k]
            for i, j in roots:
                cells = [int(i in a)+2*int(j in a) for a in adj]
                for x, y in edges:
                    tab[tuple(sorted((cells[x], cells[y])))] += 1
            den = 2*n*n*len(roots)
        else:
            # One iid root pattern per endpoint pair, tensorized four times.
            d = len(adj[0])
            for i, j in product(range(16), repeat=2):
                if not i & j:
                    a = (i | j).bit_count()
                    tab[tuple(sorted((i, j)))] += len(edges)*d**a*(n-2*d)**(4-a)
            den = 2*n**6
        best, _, _ = price(tab, k)
        # Independent exhaustive control for all ternary and Boolean rules.
        choices = product((-1, 0, 1), repeat=4) if k != 2 else (
            (-1,)+s for s in product((-1, 1), repeat=15))
        check(best == min(sum(w*(1+s[i]*s[j]) for (i, j), w in tab.items())
                          for s in choices), "oracle comparison")
        prices.append(Q(best, den))
    return prices


def variance(prices, f):
    check(sum(p*w for p, w in prices) == f and
          sum(p*p*w for p, w in prices) == f*f, "labelled variance")


def clebsch():
    n = 16
    directions = (1, 2, 4, 8, 15)
    adj = [{i ^ t for t in directions} for i in range(n)]
    edges = [(i, j) for i, j in combinations(range(n), 2) if j in adj[i]]
    check(len(edges) == 40 and all(not (adj[i] & adj[j]) for i, j in edges),
          "Clebsch graph")
    def parity(a):
        return sum(((a & i).bit_count() % 2) << i for i in range(n))

    def degrees(s):
        return [sum(1-((s >> i ^ s >> j) & 1) for j in adj[i]) for i in range(n)]

    def mono(s):
        return sum(degrees(s))//2

    check(Counter(sum((-1)**((a & t).bit_count()) for t in directions)
                  for a in range(16)) == {5: 1, 1: 10, -3: 5}, "spectrum")
    check(min(mono(s) for s in range(32768)) == 8, "true cut")
    check(max(s.bit_count() for s in range(65536)
              if all(not ((s >> i) & (s >> j) & 1) for i, j in edges)) == 5,
          "independence")
    check(degrees(parity(7)) == [1]*n and degrees(parity(1)) == [3]*n, "old masks")
    f = Q(3, 64)
    old = [(Q(mono(parity(a)), 256), w) for a, w in ((7, Q(3, 4)), (1, Q(1, 4)))]
    check(sum(p*w for p, w in old) == f and
          sum((p-f)**2*w for p, w in old) == Q(3, 4096), "old variance")
    reject("labelled variance", lambda: variance(old, f))
    check(5*5 >= 2*f*256 and Q(5, 16) > 4*f, "local tests")
    matching_cut(adj, edges)
    prices = competitors(edges, adj)
    check(prices == [Q(135, 2816), Q(27, 512), Q(215, 4096)], "competitor minima")
    check(min(prices) > f > Q(1, 22) > Q(2, 47) > Q(1, 25) > Q(8, 256),
          "threshold order")
    s = 0x18e7
    check(mono(s) == 12 and max(degrees(s)) == 2, "stable cut")
    variance([(Q(mono(s), 256), 1)], f)
    # Eleven equal clones per point. Amount of label one in each class.
    s = parity(7) ^ 3
    check(mono(s) == 12 and mono(s ^ 64) == 15, "two flips")
    counts = [11*(s >> i & 1) for i in range(16)]
    counts[6] += 1 if counts[6] == 0 else -1

    def lifted(c):
        return sum(c[i]*c[j]+(11-c[i])*(11-c[j]) for i, j in edges)

    best = min(prices)
    check(lifted(counts) == 1485 and Q(lifted(counts), 176**2) == best, "clone cost")
    variance([(Q(lifted(counts), 176**2), 1)], best)
    check(25 >= 512*best, "clone ball")
    for c, copies, target in (([s >> i & 1 for i in range(n)], 1, f),
                              ([0x18e7 >> i & 1 for i in range(n)], 1, f),
                              (counts, 11, best)):
        # Translate the classes and translate cyclically inside all classes.
        means = []
        for i, a in product(range(n), range(copies)):
            total = 0
            for t, b in product(range(n), range(copies)):
                side = (a+b) % copies < c[i ^ t]
                total += sum(c[j ^ t] if side else copies-c[j ^ t] for j in adj[i])
            means.append(Q(total, (n*copies)**2))
        check(set(means) == {2*target}, "pointwise stationarity")
    reject("stable cut", lambda: check(max(degrees(parity(1))) <= 2, "stable cut"))
    print("Clebsch minimum 1/32, old variance 3/4096, stable 3/64, clone", best)
    print("Nonedge, edge, four roots:", *prices)


def check_law(m, weights, d, f):
    den = sum(weights.values())
    check(den > 0 and min(weights.values()) >= 0, "probability")
    for r, target in m.equations(d, f):
        check(sum(r[i]*w for i, w in weights.items()) == den*target, "law equality")
    out = []
    for k in KINDS:
        v, _, _ = price(m.aggregate(weights, k), k)
        out.append(Q(v, 720*den)/mass(k, d))
    check(min(out) >= f, "law cut")
    return out


def wedges(m):
    return [sum(comb(sum(bool(g & BIT[i, j]) for i in V if i != j), 2)
                for j in V) for g, _ in m.cols]


def rank_three(m):
    # Solve 38 equations for 37 background probabilities and one scale.
    background = [0, 4, 12, 25, 27, 36, 46, 66, 106, 123, 136, 138, 187, 204,
                  218, 219, 239, 252, 288, 309, 323, 340, 341, 372, 392, 394,
                  405, 469, 475, 489, 501, 515, 519, 523, 524, 534, 535]
    planted = {71: 4, 147: 2, 171: 8, 224: 2, 241: 6, 249: 4, 266: 4, 304: 4,
               355: 4, 368: 8, 379: 6, 407: 4, 491: 8, 495: 8, 516: 4}
    d, f = Q(5, 16), Q(3, 64)
    eqs = m.equations(d, f)
    a = [[r[i] for i in background]+[sum(r[i]*w for i, w in planted.items())]
         for r, _ in eqs]
    det, p = cramer(a, [v for _, v in eqs])
    if det < 0:
        det, p = -det, [-v for v in p]
    weights = dict(zip(background, p[:-1]))
    weights.update({i: p[-1]*w for i, w in planted.items()})
    check(sum(weights.values()) == det and Q(p[-1], det) == Q(165375, 57134152),
          "planted scale")
    prices = check_law(m, weights, d, f)
    check(prices == [Q(378800, 7141769), Q(820505, 14283538), Q(12436125, 228536608)],
          "planted minima")
    check(sum(w*wed for w, wed in zip((weights.get(i, 0) for i in range(m.n)), wedges(m)))
          < 60*d*d*det, "outside full SDP")
    altered = dict(weights)
    altered[0] += 1
    reject("law equality", lambda: check_law(m, altered, d, f))

    # Condition on an ordered path 0-1-2-3 with label one. Average the
    # global label flip explicitly. Recover the full single-extension block.
    tab = Counter()
    for i, w in weights.items():
        g, s = m.cols[i]
        for p in permutations(V):
            r = p[:4]
            if induced(g, r) != 41:  # edges 01,12,23
                continue
            for h in (s, 63-s):
                if all(h >> j & 1 for j in r):
                    pair = tuple((h >> j & 1, bits(g, j, r)) for j in p[4:])
                    tab[pair] += w
    groups = ((0,), (1, 8), (2, 4), (5, 10), (9,))
    vectors = [(1, 0, 0), (1, 1, -1), (0, 1, 0), (0, 1, 1), (1, 0, 1)]
    gram = [[dot(a, b) for b in vectors] for a in vectors]
    check(min(map(min, gram)) >= 0 and cramer(vectors[:3], [0]*3)[0] != 0, "DNN rank")
    total = sum(tab.values())
    check(total > 0 and sum(map(sum, gram)) == 19, "path event")
    expected = {}
    for i, j in product(range(5), repeat=2):
        for a, b in product(groups[i], groups[j]):
            if gram[i][j]:
                expected[(0, a), (0, b)] = Q(total*gram[i][j], 19*len(groups[i])*len(groups[j]))
    check(dict(tab) == expected, "path block")
    horn = [[-1 if (i-j) % 5 in (1, 4) else 1 for j in range(5)] for i in range(5)]

    def separate(a):
        check(sum(dot(x, y) for x, y in zip(a, horn)) == -1, "Horn pairing")

    separate(gram)
    square = [[v*v for v in row] for row in gram]
    reject("Horn pairing", lambda: separate(square))
    # Nonnegative rank-one factors for the entrywise square. Each weighted
    # outer product is completely positive, including a rational weight.
    factors = [(Q(1, 2), v) for v in [(1, 2, 0, 0, 0), (0, 2, 1, 0, 0),
                                       (0, 0, 1, 2, 0), (1, 0, 0, 0, 2)]]
    factors.append((1, (0, 0, 0, 1, 1)))
    for i, j in product(range(5), repeat=2):
        diag = [0, 5, 0, 1, 1][i] if i == j else 0
        check(square[i][j] == diag+sum(w*v[i]*v[j] for w, v in factors), "square CP")
    print("Separate 52-orbit LP law: rank 3, Horn pairing -1, Hadamard square CP")


def certify_lp(m, d, f, lo, q):
    master, weights, floor, cuts, nodes = generate(m, d, f)
    check(len(master.rules) == 6 and len(cuts) == 5 and len(weights) == 41, "pool size")
    b = d.denominator
    basis = sorted(j for j in master.basic if j < m.n)
    polys = proposal(m, d, cuts, basis)
    count, proj = prove(m, d, cuts, basis, polys, lo, q)
    # Cross-check the rational probe, independent of tableau bookkeeping.
    vals = [evaluate(p, f) for p in polys]
    check(vals[43] == floor*vals[0] and
          all(v == b*vals[0]*weights.get(j, 0) for v, j in zip(vals[1:43], basis)),
          "basis continuation")
    den = lcm(*(w.denominator for w in weights.values()))
    prices = check_law(m, {j: int(den*w) for j, w in weights.items()}, d, f)
    check(min(prices) == floor/720, "rational probe")
    wedge = wedges(m)
    for vals in zip(*proj):
        check(sum(wedge[j]*v for j, v in zip(basis, vals[1:43])) <
              60*d*d*b*vals[0], "negative degree variance")
    mutated = [p[:] for p in polys]
    mutated[1][0] += 1
    reject("primal identity", lambda: prove(m, d, cuts, basis, mutated, lo, q))
    mutated = [p[:] for p in polys]
    mutated[-1][0] += 1
    reject("dual identity", lambda: prove(m, d, cuts, basis, mutated, lo, q))
    reject("price polynomial", lambda: prove(m, d, cuts, basis, polys, lo, q[:-1]))
    print("LP", d, "6 rules, 5 active, 41 masses, pricing nodes", nodes, "+", count)
    print("root in", lo, lo+1, "/ 10^15; coefficients low to high", *q)
    print("basis", *basis)


def main():
    rejections.clear()
    m = Model()
    print("5789 graphs, 1031 ordered orbits, 538 after flip, 35 stationarity types")
    reject("cut alphabet", lambda: m.cut((2, (0,)*16)))
    reject("negative flag mass", lambda: price(Counter({(0, 1): -1}), 0))
    clebsch()
    rank_three(m)
    sdp(m)
    for case in CASES:
        certify_lp(m, *case)
    check(sum(rejections.values()) == 19 and len(rejections) == 16, "tamper coverage")
    print("Tamper checks:", sum(rejections.values()), "rejected,", len(rejections), "distinct modes")
    print("PASS")


if __name__ == "__main__":
    main()
