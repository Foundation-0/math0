"""Offline exact arithmetic, exhaustive finite checks and negative controls."""

import ast
import hashlib
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "705b1140b0304b24d97eefed47e21ea42359774f2d0b30ff413d634b2ffd5135"


class Rejection(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Rejection(message)


def identity(data):
    need(hashlib.sha256(data).hexdigest() == PIN, "archive changed")


def reject(fn, *args):
    try:
        fn(*args)
    except Rejection:
        return 1
    raise Rejection("negative control survived")


def bad_number(_):
    raise Rejection("nonintegral input")


def load():
    raw = ROOT.joinpath("seeds.json").read_bytes()
    identity(raw)
    obj = json.loads(raw, parse_float=bad_number, parse_constant=bad_number)
    need(
        raw == (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode(),
        "canonical data",
    )
    return raw, obj


def autocorr(v, k):
    return sum(a * b for a, b in zip(v, v[k:]))


def radical_above(num, x, y, lower):
    t = lower * (x + y) - num
    return t <= 0 or t * t <= 4 * lower * lower * x * y


def square_bound(sos):
    need(len(sos) == 2 and all(g > 0 and len(v) == 157 for g, v in sos), "square shape")
    coeff = [
        sum(g * autocorr(v, k) for g, v in sos) * (1 if k == 0 else 2)
        for k in range(157)
    ]
    a, b = coeff[:2]
    s = sum(coeff[1:])
    need(b > a > 0 and min(coeff) >= 0, "polynomial feasibility")
    need(radical_above(s, b, a, F(34488145976, 10**9)), "upper witness floor")
    need(not radical_above(s, b, a, F(34488145977, 10**9)), "upper witness")
    return 156


def line(z):
    if z is None:
        return F(1), F(0)
    d, c, atoms = z["d"], z["cap"], z["atoms"]
    need(2 <= d <= 540 and c > 0 and len(atoms) > 0, "measure shape")
    q = [((i + 1) * (d + 1 - i)) ** 2 for i in range(d + 1)]
    h = [autocorr(q, k) for k in range(d + 1)]
    den, unit = 1 << 50, 1 << 160
    total, first = 0, 0
    sums = [0] * (d + 1)
    for x, w in atoms:
        need(abs(x) <= den and w > 0, "atom")
        total += w
        first += x * w
        u, v = unit, x * (unit // den)
        for k in range(2, d + 1):
            u, v = v, (2 * x * v // den) - u
            sums[k] += w * v
    # Unit rounding errors propagate by U_j, of magnitude at most j+1.
    for k in range(2, d + 1):
        need((sums[k] + k * k * total) * h[k] <= c * unit * h[0], "higher moment")
    return 1 - F(first * h[1], den * c * h[0]), F(total, c)


def envelope(measures):
    lines = [line(z) for _, z in measures]
    need(len(lines) == 10, "measure count")
    old = F(862203, 25000)
    start = F(1)
    for (end, _), (s, b) in zip(measures, lines):
        y = F(end, 10**11)
        need(
            start < y <= 2
            and all(radical_above(s * x - b, x, 1, old) for x in (start, y)),
            "old interval",
        )
        start = y
    need(start == 2, "end")
    order = [0, 1, 2, 4, 5, 6, 7, 8, 9]
    pts = [F(1)]
    for i, j in zip(order, order[1:]):
        s, b = lines[i]
        t, c = lines[j]
        need(t > s, "slopes")
        pts.append(F(c - b, t - s))
    pts.append(F(2))
    L = F(3448812211044, 10**11)
    for i, l, r in zip(order, pts, pts[1:]):
        s, b = lines[i]
        need(l < r, "cover order")
        for x in (l, r):
            need(all(s * x - b >= t * x - c for t, c in lines), "inactive envelope")
            need(radical_above(s * x - b, x, 1, L), "improved interval")
    x = pts[6]
    need(
        all(not radical_above(s * x - b, x, 1, L + F(1, 10**11)) for s, b in lines),
        "envelope sharp digit",
    )
    return x, pts


P = [[F(1)], [F(1)]]
for k in range(1, 26):
    x = [F(0)] * (k % 2) + P[-1]
    P.append([F((2 * k + 1) * v - k * w, k + 1) for v, w in zip(x, P[-2] + [F(0)] * 2)])


def evalp(p, a):
    v = 0
    for x in reversed(p):
        v = v * a + x
    return v


def K(a):
    return [
        sum(
            (2 * k + 1) * p[i] * evalp(p, a)
            for k, p in enumerate(P[:25])
            if k % 2 == 0 and len(p) > i
        )
        for i in range(13)
    ]


def inner(f, g, n, t=0):
    return sum(
        x * y * F(1, 2 * (i + j + t) + 1)
        for i, x in enumerate(f)
        for j, y in enumerate(g)
    ) - F(2, n) * sum(f) * sum(g)


def band(l, h, size=16):
    j = K(1)
    p = [x + F(2, l - 650) * y for x, y in zip(P[-1], j + [0])]
    lo, hi = 0, 2300
    while lo + 1 < hi:
        i = (lo + hi) // 2
        if evalp(p, 1 - F(i, 100000)) < 0:
            hi = i
        else:
            lo = i
    a = 1 - F(hi, 100000)
    g = []
    for x in p[:0:-1]:
        g.insert(0, x + (a * g[0] if g else 0))
    v = K(a)
    f = [
        x + max(F(2, h - 650) * sum(v), -evalp(P[24], a) + F(1, 100000)) * y
        for x, y in zip(v, j)
    ]
    t = [sum(f[m] * comb(m, k) * a ** (m - k) for m in range(k, 13)) for k in range(13)]
    need(len(g) == len(f) == 13 and 0 < a < 1, "degrees")
    need(inner(g, g, l, 1) > a * inner(g, g, l), "force a nonpolar height")
    need(min(t) > 0, "Taylor signs")
    need(size * t[0] ** 2 > h * inner(f, f, h), "multiplicity cut")
    return hi


def poles():
    return [band(l, l + 24) for l in range(676, 1326, 25)]


def small_design():
    # Q[phi], phi^2=phi+1. Use cyclic shifts of (0,±1,±phi).
    def mul(x, y):
        a, b = x
        c, d = y
        return a * c + b * d, a * d + b * c + b * d

    def power(u, m):
        r = (1, 0)
        for _ in range(m):
            r = mul(r, u)
        return r

    def odd_double(n):
        v = 1
        for i in range(n, 0, -2):
            v *= i
        return v

    pts = set()
    for i, j in product((-1, 1), repeat=2):
        p = ((0, 0), (i, 0), (0, j))
        pts.update(p[k:] + p[:k] for k in range(3))
    need(len(pts) == 12 < 15, "icosahedron")
    for ex in product(range(6), repeat=3):
        if sum(ex) > 5:
            continue
        s, t = 0, 0
        for p in pts:
            r = (1, 0)
            for x, k in zip(p, ex):
                r = mul(r, power(x, k))
            s += r[0]
            t += r[1]
        factor = F(12, odd_double(sum(ex) + 1))
        for k in ex:
            factor *= 0 if k % 2 else odd_double(k - 1)
        need((s, t) == mul((factor, 0), power((2, 1), sum(ex) // 2)), "sphere moment")
    return 56


def memory(flag):
    # Data 0..3. X,Z check ancillas 4,5 and optional flag qubits 6,7.
    n = 8 if flag else 6
    gates = []
    for i in range(4):
        gates.append((4, i))
        if flag and i in (0, 2):
            gates.append((4, 6))
    for i in range(4):
        gates.append((i, 5))
        if flag and i in (0, 2):
            gates.append((7, 5))

    def close(x, z, tail):
        for a, b in tail:
            x ^= ((x >> a) & 1) << b
            z ^= ((z >> b) & 1) << a
        return (x & 15, z & 15, (z >> 4) & 1, (x >> 5) & 1, (x >> 6) & 1, (z >> 7) & 1)

    def fail(s):
        x, z, *bits = s
        return (
            not any(bits)
            and x.bit_count() % 2 == z.bit_count() % 2 == 0
            and (x not in (0, 15) or z not in (0, 15))
        )

    # Verify both ideal parity readouts, the quiet flags and all data basis actions.
    for x, z in product(range(16), repeat=2):
        need(
            close(x, z, gates) == (x, z, z.bit_count() % 2, x.bit_count() % 2, 0, 0),
            "ideal map",
        )
    events = []
    for t in range(len(gates) + 2):
        pair = gates[t - 1] if 1 <= t <= len(gates) else ()
        for loc in ([pair] if pair else []) + [(q,) for q in range(n) if q not in pair]:
            for terms in product(range(4), repeat=len(loc)):
                if not any(terms):
                    continue
                x = sum((a & 1) << q for a, q in zip(terms, loc))
                z = sum((a >> 1) << q for a, q in zip(terms, loc))
                events.append(((t, loc), close(x, z, gates[t:])))
    hits = sum(fail(e) for _, e in events)
    if hits:
        return 1, len(events), hits
    for (i, a), (j, b) in combinations(events, 2):
        if i != j and fail([u ^ v for u, v in zip(a, b)]):
            return 2, len(events), 0
    raise Rejection("no two-location witness")


PRODUCTS = [
    ((1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1)),
    ((0, 0, 1, 1), (1, 0, 0, 0), (0, 0, 1, -1)),
    ((1, 0, 0, 0), (0, 1, 0, -1), (0, 1, 0, 1)),
    ((0, 0, 0, 1), (-1, 0, 1, 0), (1, 0, 1, 0)),
    ((1, 1, 0, 0), (0, 0, 0, 1), (-1, 1, 0, 0)),
    ((-1, 0, 1, 0), (1, 1, 0, 0), (0, 0, 0, 1)),
    ((0, 1, 0, -1), (0, 0, 1, 1), (1, 0, 0, 0)),
]


def tensor(terms):
    count = 0
    for i, j, k in product(range(4), repeat=3):
        hit = int(i % 2 == j // 2 and k == 2 * (i // 2) + j % 2)
        need(sum(a[i] * b[j] * c[k] for a, b, c in terms) == hit, "ordered contraction")
        count += hit
    need(count == 8 and len(terms) == 7, "length")
    return count, len(terms)


def circuits():
    # One state per set of distinct available two-input truth tables.
    states = {frozenset([3, 5])}
    out = []
    for depth in range(5):
        seen = set().union(*states)
        out.append(sorted(set(range(16)) - seen))
        nxt = set()
        if depth == 4:
            break
        for s in states:
            values = (
                {x ^ 15 for x in s}
                | {x & y for x, y in combinations(s, 2)}
                | {x | y for x, y in combinations(s, 2)}
            )
            nxt.update(s | {x} for x in values - s)
        states |= nxt
    need(out[3] == [6, 9] and out[4] == [], "gate enumeration")
    # Single-output formula trees do not share internal nodes.
    trees = [{3, 5}]
    for k in range(1, 6):
        v = {15 ^ x for x in trees[k - 1]}
        for i in range(k):
            for x, y in product(trees[i], trees[k - 1 - i]):
                v.update((x & y, x | y))
        trees.append(v)
    need(6 in trees[4] and not any(6 in t for t in trees[:4]), "formula control")

    def fits(n):
        q = (n - 1).bit_length() ** 2
        return q + (q + 1).bit_length() <= n

    need(not fits(41) and all(fits(n) for n in range(42, 257)), "counting fit")
    return [16 - len(x) for x in out]


def paircheck(p, n):
    need(
        len(p) == 2
        and all(len(x) == n and set(x) == {-1, 1} and sum(x) == 1 for x in p),
        "pair",
    )
    for k in range(1, n):
        need(
            sum(v * x[(i + k) % n] for x in p for i, v in enumerate(x)) == -2,
            "cyclic lag",
        )
    return n


def obstruction():
    # Norm descent in F3[x] modulo 1+x+...+x^4.
    def norm(x):
        r = [0] * 5
        for i, j in product(range(4), repeat=2):
            r[(i - j) % 5] += x[i] * x[j]
        return tuple((v - r[4]) % 3 for v in r[:4])

    zeros = [x for x in product(range(3), repeat=4) if not any(norm(x))]
    need(zeros == [(0, 0, 0, 0)], "norm descent")
    card = []
    for i, j, k in combinations(range(1, 12), 3):
        s = (0, i, -i, j, -j, k, -k)
        card.append(len({(u - v) % 23 for u, v in product(s, repeat=2)}))
    need((len(card), max(card)) == (165, 21), "even supports")
    return len(zeros), max(card)


LAYOUT = (
    (1, 2, 4, 3, 6, 5, 8, 7),
    (-2, 1, 3, -4, 5, -6, 7, -8),
    (-4, -3, 1, 2, -8, 7, 6, -5),
    (-3, 4, -2, 1, 7, 8, -5, -6),
    (-6, -5, 8, -7, 1, 2, -4, 3),
    (-5, 6, -7, -8, -2, 1, 3, 4),
    (-8, -7, -6, 5, 4, -3, 1, 2),
    (-7, 8, 5, 6, -3, -4, -2, 1),
)


def weighing(words, w):
    need(
        len(words) == 8 and all(len(x) == 23 and set(x) <= set("+-0") for x in words),
        "alphabet",
    )
    a = [[{"+": 1, "-": -1, "0": 0}[x] for x in s] for s in words]

    def even(v):
        return all(x == v[-j] for j, x in enumerate(v))

    need(
        not even(a[0]) and not even(a[2]) and even([x + y for x, y in zip(a[0], a[2])]),
        "skew cancellation",
    )
    need(a[1] == a[3] and all(even(a[i]) for i in (1, 3, 4, 5, 6, 7)), "paired words")
    rows = []
    for u, pattern in enumerate(LAYOUT):
        for i in range(23):
            pos = neg = 0
            for v, t in enumerate(pattern):
                for j in range(23):
                    k = j - i if abs(t) <= 2 else -1 - j - i
                    if abs(t) > 2 and min(u, v) >= 2:
                        k = -k
                    val = a[abs(t) - 1][k % 23] * (1 if t > 0 else -1)
                    pos = 2 * pos + (val == 1)
                    neg = 2 * neg + (val == -1)
            need((pos | neg).bit_count() == w, "weight")
            for p, q in rows:
                need(
                    ((p & pos) | (q & neg)).bit_count()
                    == ((p & neg) | (q & pos)).bit_count(),
                    "Gram",
                )
            rows.append((pos, neg))
    return w


def pair_law():
    # Normalized spherical moments of 1 + (1/2)delta(-1) + (5/2)delta(1/2).
    for d in (5, 6, 7, 9, 10):
        v = [F(1), F(1, 2)]
        for k in range(1, 5):
            v.append(F((2 * k + d - 2) * v[-1] - 2 * k * v[-2], 2 * (k + d - 2)))
        need(all(2 + (-1) ** k + 5 * x >= 0 for k, x in enumerate(v)), "low moments")
        mass = F(0)
        moment = F(1)
        for j in range(4):
            mass += F(comb(3, j) * 3**j, 64) * moment
            moment *= F(2 * j + 1, d - 1 + 2 * j)
        need(mass < F(1, 5), "harmonic tail")
    x, y, z = F(-1), F(1, 2), F(1, 2)
    need(1 + 2 * x * y * z - x * x - y * y - z * z == -1, "triple determinant")
    # Discrete translation-invariant analogue. A pair may differ on six bits.
    support = [v for v in range(256) if v.bit_count() == 6]
    fourier = [
        28 + 2 * sum((-1) ** ((x & a).bit_count()) for x in support) for a in range(256)
    ]
    need(len(support) == 28 and min(fourier) == 0 and fourier[0] == 84, "Fourier")
    need(
        max((x ^ y).bit_count() for x, y in combinations(support, 2)) == 4, "no clique"
    )
    return min(fourier), max(fourier)


def flags():
    # Two flags on an 8 by 8 chart at fixed resolution.
    q = 8
    joint = {(h, (h - l) % q) for h, l in product(range(q), repeat=2)}
    need(len(joint) == q * q, "joint law")
    mass = sum((a - b) ** 2 for a, b in joint)
    need(F(mass, q * q) == F(21, 2), "coordinate discrepancy")
    for n in range(1, 5):
        d = 2**n
        intrinsic = {(a, b) for a, b in product(range(d), repeat=2)}
        amb = {((a + b) % d, (b - a) % d) for a, b in intrinsic}
        glued = {((a + b) % d, ((b - a) - (a + b)) // 2 % d) for a, b in intrinsic}
        need(len(amb) * 2 == len(glued) == d * d, "trace and difference")
    return len(joint), len(amb), len(glued)


def stream():
    x, y = (1, 0, 2), (0, 2, 1)

    def act(s, w):
        for a in w:
            s = (x, y)[a][s]
        return s

    need((act(0, [0, 1]), act(0, [1, 0])) == (2, 1), "order")
    count = 0
    for w in product(range(2), repeat=8):
        vec = [F(1), F(0), F(0)]
        state = 0
        for a in w:
            move = (x, y)[a]
            state = move[state]
            vec = [sum(vec[i] for i in range(3) if move[i] == j) for j in range(3)]
            need(vec[state] == 1 and sum(vec) == 1, "one-hot comparison")
            count += 1
    need(count == 2048, "prefix checks")
    return count


def rows(matrix, n, diag):
    need(
        len(matrix) == n
        and all(len(r) == n and r[i] == diag for i, r in enumerate(matrix)),
        "graph order",
    )
    need(
        all(matrix[i][j] == matrix[j][i] in "01" for i, j in combinations(range(n), 2)),
        "adjacency",
    )
    return [sum(1 << i for i, c in enumerate(r) if c == "1") for r in matrix]


def graph(matrix):
    g = rows(matrix, 56, "0")
    need(sum(v.bit_count() for v in g) == 608, "edge count")
    hist = {}
    for a, b in combinations(range(56), 2):
        need((g[a] & g[b]).bit_count() <= 2, "codegree")
        if (g[a] >> b) & 1:
            continue
        # A new edge i-j creates one copy with centres i,k for each old
        # saturated pair i,k with k adjacent to j. Count old edges per copy.
        degree = {}
        copies = 0
        for i, j in [(a, b), (b, a)]:
            for k, x in enumerate(g):
                common = x & g[i]
                if k == i or not (x >> j) & 1 or common.bit_count() != 2:
                    continue
                block = [(j, k)]
                while common:
                    bit = common & -common
                    common -= bit
                    v = bit.bit_length() - 1
                    block.extend(((k, v), (i, v)))
                for u, v in block:
                    e = min(u, v) * 56 + max(u, v)
                    degree[e] = degree.get(e, 0) + 1
                copies += 1
        cap = max(degree.values(), default=0)
        need(copies > 5 * cap, "deletion bound")
        hist[copies, cap] = hist.get((copies, cap), 0) + 1
    need(
        hist
        == {
            (22, 3): 512,
            (19, 3): 192,
            (20, 3): 192,
            (22, 4): 192,
            (18, 3): 128,
            (16, 3): 20,
        },
        "edge classes",
    )
    return sorted(hist.items())


def ramsey(matrix):
    n = 42
    one = rows(matrix, n, "-")
    full = (1 << n) - 1
    zero = [full ^ v ^ (1 << i) for i, v in enumerate(one)]

    def cliques(adj, m, k):
        if k == 0:
            yield 0
            return
        while m.bit_count() >= k:
            bit = m & -m
            m -= bit
            for rest in cliques(adj, m & adj[bit.bit_length() - 1], k - 1):
                yield bit | rest

    index = [[[] for _ in range(n)] for _ in range(2)]
    counts = []
    for c, adj in enumerate((zero, one)):
        need(not any(cliques(adj, full, 5)), "old clique")
        sets = list(cliques(adj, full, 4))
        counts.append(len(sets))
        for s in sets:
            for i in range(n):
                if s >> i & 1:
                    index[c][i].append(s)
    nodes = 0

    def extend(p, z, o):
        nonlocal nodes
        nodes += 1
        while p:
            i, c = p.pop()
            if (z | o) >> i & 1:
                if (z, o)[1 - c] >> i & 1:
                    return False
                continue
            if c:
                o |= 1 << i
            else:
                z |= 1 << i
            for q in index[c][i]:
                if (z, o)[1 - c] & q:
                    continue
                r = q & ~(z | o)
                if not r:
                    return False
                if not r & (r - 1):
                    p.append((r.bit_length() - 1, 1 - c))
        u = full ^ (z | o)
        if not u:
            return True
        i = (u & -u).bit_length() - 1
        return extend([(i, 0)], z, o) or extend([(i, 1)], z, o)

    need(counts == [1141, 1172] and not extend([], 0, 0) and nodes == 1251, "extension")
    return counts, nodes


def mutation_suite(raw, j):
    # Exhaust every one-bit change in the input archive. Cache a common prefix.
    prefix = hashlib.sha256()
    edits = 0
    view = memoryview(raw)
    for i, b in enumerate(raw):
        for k in range(8):
            state = prefix.copy()
            state.update(bytes([b ^ (1 << k)]))
            state.update(view[i + 1 :])
            need(state.hexdigest() != PIN, "bit edit")
            edits += 1
        prefix.update(view[i : i + 1])
    tests = (
        reject(identity, raw[:-1])
        + reject(identity, raw + b" ")
        + reject(bad_number, "1e1")
    )
    for key, n in (("pair", 147), ("extra", 195)):
        p = j[key]
        for row in p:
            for i, x in enumerate(row):
                row[i] = -x
                tests += reject(paircheck, p, n)
                row[i] = x
            a, b = row.index(1), row.index(-1)
            row[a], row[b] = -1, 1
            tests += reject(paircheck, p, n)
            row[a], row[b] = 1, -1
    for w, v in j["weights"].items():
        tests += reject(weighing, v, int(w) - 1)
        tests += reject(weighing, [v[0][::-1]] + v[1:], int(w))
    for i, t in enumerate(PRODUCTS):
        tests += reject(tensor, PRODUCTS[:i] + PRODUCTS[i + 1 :])
        for r in range(3):
            for k in range(4):
                p = [list(v) for v in t]
                p[r][k] += 1
                tests += reject(tensor, PRODUCTS[:i] + [p] + PRODUCTS[i + 1 :])
    for fn, key in ((ramsey, "ramsey"), (graph, "graph")):
        v = j[key]
        tests += reject(fn, [v[0][0] + str(1 - int(v[0][1])) + v[0][2:]] + v[1:])
    for i, (_, z) in enumerate(j["measures"]):
        if i:
            tests += reject(line, dict(z, cap=1))
            tests += reject(line, dict(z, atoms=[[2**50 + 1, 1]]))
            tests += reject(line, dict(z, atoms=[[1, -1]]))
    tests += reject(envelope, j["measures"][:-1])
    tests += reject(vk, j["vk"], 1132686566782374)
    tests += reject(band, 1301, 1325, 15)
    tests += reject(square_bound, [[0, v] for _, v in j["squares"]])
    tests += reject(square_bound, [[1, [-1 if k % 2 else 1 for k in range(157)]]] * 2)
    identity((json.dumps(j, sort_keys=True, separators=(",", ":")) + "\n").encode())
    return edits, tests


def check_source():
    for name in (Path(__file__).name, "run_r4.py"):
        tree = ast.parse(ROOT.joinpath(name).read_text())
        for n in ast.walk(tree):
            need(
                not isinstance(n, (ast.Assert, ast.Div)),
                "unchecked assertion or division",
            )
            if isinstance(n, ast.Constant):
                need(
                    type(n.value).__name__ not in ("float", "complex"),
                    "inexact literal",
                )
            if isinstance(n, ast.Name):
                need(
                    n.id not in ("float", "complex", "eval", "exec"),
                    "inexact or dynamic primitive",
                )


def trig(x, m):
    term = x**m
    value = term
    for j in range(1, 19):
        k = 2 * j + m
        term *= -x * x * F(1, k * (k - 1))
        value += term
    return value - term, value


def vk(sos, angle):
    need(all(g > 0 and len(v) == 61 for g, v in sos), "directional square")
    a = [
        sum(w * autocorr(v, k) for w, v in sos) * (1 if k == 0 else 2)
        for k in range(61)
    ]
    need(min(a) >= 0 and a[1] > a[0] > 0, "directional signs")
    r, s = F(a[1], a[0]), F(sum(a[1:]), a[0])
    bound = F(267, 80) ** 2 * s * s * (1 + s)
    for side in range(2):
        t = F(angle + side, 10**15)
        need(1 < t < F(3, 2), "angle")
        l, h = trig(t, 1)
        u, v = trig(t, 0)
        if side == 0:
            need(l**3 > r * (h - t * u), "root left")
            need(bound > F(48158307610, 10**9) ** 3 * v**6, "constant left")
        else:
            need(h**3 < r * (l - t * v), "root right")
            need(bound < F(48158307611, 10**9) ** 3 * u**6, "constant right")
    return angle


def selection():
    # The two truth tables each fail the gate budget. Only one is least.
    candidates = ["0110", "1001"]
    prefix = ""
    for _ in range(4):
        prefix += "0" if any(x.startswith(prefix + "0") for x in candidates) else "1"
    need(prefix == "0110", "canonical missing function")
    return prefix


def indexed_queries():
    # Read all eight positions of every prefix, then allow prefixes to differ
    # before the query. No two different histories can share a state.
    histories = list(product(range(2), repeat=8))
    answers = {tuple(h[i] for i in range(8)) for h in histories}
    need(len(answers) == 256 > 2**7, "state lower bound")
    # Exact 3-way branching of an invertible dense rational layer on one-hot inputs.
    # Left multiply the transition matrices by the same invertible readout.
    mat = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
    symbols = ((1, 0, 2), (0, 2, 1))
    for w in histories:
        s = 0
        state = [1, 0, 0]
        for token in w:
            p = symbols[token]
            logits = [sum(row[p[j]] * state[j] for j in range(3)) for row in mat]
            s = p[s]
            need(logits == [1 + (k == s) for k in range(3)], "dense equivalence")
            state = [v - 1 for v in logits]
    return len(answers)


def cyclic(n, offsets):
    # For a rejected factor the distance field may be a certified upper bound.
    rows = [sum(1 << ((i + d) % n) for d in offsets) for i in range(n)]
    pivot = []
    for col in range(n):
        k = len(pivot)
        z = next((j for j in range(k, n) if rows[j] >> col & 1), None)
        if z is None:
            continue
        rows[z], rows[k] = rows[k], rows[z]
        for i in range(n):
            if i != k and rows[i] >> col & 1:
                rows[i] ^= rows[k]
        pivot.append(col)
    free = [j for j in range(n) if j not in pivot]
    words = [0]
    for j in free:
        x = (1 << j) + sum(1 << p for i, p in enumerate(pivot) if rows[i] >> j & 1)
        words.extend([v ^ x for v in words])
        if x.bit_count() < 12:
            return len(free), x.bit_count()
        if len(words) > 512:
            raise Rejection("unexpected kernel dimension")
    return len(free), min((v.bit_count() for v in words[1:]), default=0)


def two_axes():
    counts = []
    for n in range(25, 28):
        for w in (2, 3, 4):
            count = high = 0
            for extra in combinations(range(1, n), w - 1):
                k, d = cyclic(n, (0,) + extra)
                count += 1
                high += int(k >= 6)
                need(k < 6 or d < 12, "smaller separate-axis survivor")
            counts.append((count, high))
    need(
        sum(x for x, _ in counts) == 7900 and sum(y for _, y in counts) == 73,
        "coverage",
    )
    need(
        [
            cyclic(n, t)
            for n, t in [
                (12, (0, 1)),
                (28, (0, 1, 2, 11)),
                (13, (0, 1)),
                (63, (0, 1, 8)),
            ]
        ]
        == [(1, 12), (6, 12), (1, 13), (8, 26)],
        "product factors",
    )
    for w in (5, 6):
        left = (1, w)
        right = tuple(range(2, w))
        mirror = lambda v: w + 1 - v
        need(
            set(left).isdisjoint(right) and set(map(mirror, right)) == set(right),
            "schedule matching",
        )
        for a, b in product(left, right):
            need((a < mirror(b)) == (b < mirror(a)), "order")
            need(a != mirror(b) and b != mirror(a), "collision")
    return counts


def main():
    check_source()
    raw, j = load()
    plain, monitored = memory(False), memory(True)
    need((plain, monitored) == ((1, 252, 4), (2, 444, 0)), "fault result")
    print("Memory", plain, monitored)
    print("Cyclic support counts and dimension survivors", two_axes())
    print("Icosahedral moments", small_design(), "pole bands", poles())
    print("Tensor", tensor(PRODUCTS))
    print("Degree", square_bound(j["squares"]), "Landau [34.48812211044,34.488145977)")
    x, points = envelope(j["measures"])
    print("Binding coordinate", x)
    print("Switches rounded down in 10^-13 units", [int(a * 10**13) for a in points])
    print("Angle in quadrillionths", vk(j["vk"], 1132686566782373))
    print("Circuit counts", circuits(), selection())
    print("Norm zeros and difference cap", obstruction())
    print("Pairs", paircheck(j["pair"], 147), paircheck(j["extra"], 195))
    print("Weighing", [weighing(v, int(w)) for w, v in j["weights"].items()])
    print("Fourier extrema", pair_law())
    print("Extension", ramsey(j["ramsey"]))
    print("Repair classes", graph(j["graph"]))
    print("Flag cells and quotient sizes", flags())
    print("Ordered transitions and query classes", stream(), indexed_queries())
    print("Rejected archive bit edits and separate controls", mutation_suite(raw, j))
    print("PASS")


if __name__ == "__main__":
    main()
