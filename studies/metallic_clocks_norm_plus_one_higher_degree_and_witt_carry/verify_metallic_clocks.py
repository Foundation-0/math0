#!/usr/bin/env python3
"""Exact replay for norm +1 metallic clocks, higher-degree gap laws, and prime-power Witt carry.

Outputs a JSON certificate on stdout. Use --probe NAME for a focused check.
All arithmetic is exact (int/Fraction). No floats, no bare asserts.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, isqrt, prod
import os
from pathlib import Path
import stat
import sys


class MathematicalFailure(ValueError):
    pass


def check(ok, *context):
    if not ok:
        raise MathematicalFailure(context)


def checked_path(path):
    current = Path("/")
    raw = Path(path)
    for part in (raw if raw.is_absolute() else Path.cwd().joinpath(raw)).parts[1:]:
        current = current.joinpath(part)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise ValueError("path.symlink")
        if part == "..":
            current = current.parent.parent
    return current


def checked_root(path):
    checked_path(sys.argv[0])
    root = checked_path(path)
    if not root.is_dir():
        raise ValueError("path.root")
    for name in ("TMPDIR", "TEMP", "TMP"):
        if value := os.environ.get(name):
            raw = Path(os.path.abspath(value))
            if raw.is_relative_to(root):
                raise ValueError("path.temp_inside")
            try:
                actual = checked_path(value)
            except FileNotFoundError:
                continue
            if actual.is_relative_to(root):
                raise ValueError("path.temp_inside")
    return root


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det([r[:j] + r[j + 1:] for r in a[1:]])
               for j, x in enumerate(a[0]))


def smith(a):
    n = len(a)
    divisors = [1]
    for size in range(1, n + 1):
        sets = list(combinations(range(n), size))
        divisors.append(gcd(*(det([[a[i][j] for j in cols] for i in rows])
                              for rows in sets for cols in sets)))
    factors = tuple(y // x for x, y in zip(divisors, divisors[1:]))
    check(prod(factors) == abs(det(a)) > 0)
    check(all(y % x == 0 for x, y in zip(factors, factors[1:])))
    return factors


def returns(k, step, limit):
    columns = [tuple(int(i == j) for i in range(k)) for j in range(k)]
    for n in range(1, limit + 1):
        columns = list(map(step, columns))
        mat = [[x - int(i == j) for j, x in enumerate(col)]
               for i, col in enumerate(columns)]
        yield n, smith(mat)


def kernel(q, factors):
    return prod(gcd(q, h) for h in factors)


def cycles(f):
    seen = set()
    for v in f:
        if v in seen:
            continue
        path, index = [], {}
        while v in f and v not in seen:
            index[v] = len(path)
            path.append(v)
            seen.add(v)
            v = f[v]
        if v in index:
            yield path[index[v]:]


def fixed(hist, n):
    return sum(d * h for d, h in hist.items() if n % d == 0)


def histstr(h):
    return ' '.join(f'{n}x{h[n]}' for n in sorted(h) if h[n]) or '-'


def residue(v, q):
    return tuple(x % q for x in v)


# ---------------------------------------------------------------------------
# H1: norm +1 quadratic clocks
# ---------------------------------------------------------------------------

def h1_compute():
    """Run all H1 checks. Returns (rows, return_tests)."""
    rows = []
    tests = 0
    for m in range(3, 19):
        delta = m * m - 4

        def fl(a, b):
            s = isqrt(b * b * delta)
            return (2 * a + m * b + (s if b >= 0 else -s - 1)) // 2

        def mul(v):
            a, b = v
            return -b, a + m * b

        factors = list(returns(2, mul, 48))
        prev, curr = 0, 1
        for n, ds in factors:
            nxt = m * curr - prev
            g = gcd(curr, prev + 1)
            check(ds == (g, (nxt - prev - 2) // g), "h1.smith", m, n)
            prev, curr = curr, nxt
        for q in range(1, 33):
            def step(v):
                a, b = mul(v)
                d = fl(a, b) // q
                check(0 <= d < m, "h1.digit", m, q, v)
                return a - q * d, b

            def domain(v):
                a, b = v
                high = fl(a + q * (m - 1), b - q) >= 0
                u, w = a + m * b, -b
                return fl(-u, -w) >= 0 and fl(u - q * high, w + q) >= 0

            f, inside = {}, set()
            for b in range(-2 * q, 2 * q + 1):
                start = -fl(0, b)
                for a in range(start, start + q):
                    v = a, b
                    f[v] = step(v)
                    if domain(v):
                        inside.add(v)
            cs = list(cycles(f))
            check(inside == {v for c in cs for v in c}, "h1.cycles", m, q)
            hist = Counter(map(len, cs))
            tail = (q * (1 - m), q)
            check(f[tail] == tail and f[(0, 0)] == (0, 0), "h1.tail", m, q)
            check(hist[1] == 1 + gcd(q, m - 2), "h1.age1", m, q)
            check(fl(-m + 1, 1) == 0 and mul((1 - m, 1)) == (-1, 1), "h1-fixed", m, q)
            check({v for v in inside if v[1] == 0} == {(0, 0)}, "h1.y0", m, q)
            check({v for v in inside if residue(v, q) == (0, 0)} == {tail, (0, 0)},
                  "h1.zero_class", m, q)
            check(Counter(residue(v, q) for v in inside) ==
                  Counter(product(range(q), repeat=2)) + Counter([(0, 0)]),
                  "h1.residue_multiset", m, q)
            for a, b in inside:
                digit = fl(-a - m * b, b) // q
                pre = m * (a + q * digit) + b, -a - q * digit
                check(pre in inside and f[pre] == (a, b), "h1.inverse", m, q, (a, b))
                if (a, b) != tail:
                    prev = a + m * b - q * int(fl(a + q * (m - 1), b - q) >= 0)
                    check(fl(-prev, b - q) < 0, "h1.open_bottom", m, q, (a, b))
            torus = {v: residue(mul(v), q) for v in product(range(q), repeat=2)}
            th = Counter(map(len, cycles(torus)))
            check(hist == th + Counter([1]), "h1.hist_plus_one", m, q)
            for n, ds in factors:
                check(fixed(hist, n) == 1 + kernel(q, ds) == 1 + fixed(th, n),
                      "h1.return", m, q, n)
                tests += 1
            if (m, q) in [(3, 1), (3, 2), (3, 5), (4, 6), (5, 9), (8, 12), (18, 32)]:
                rows.append({
                    "m": m, "q": q, "N": len(inside),
                    "hist": histstr(hist),
                    "fixed": [fixed(hist, n) for n in (1, 2, 3, 6, 12, 24, 48)],
                })
    return rows, tests


# ---------------------------------------------------------------------------
# H2: Tribonacci / Tetranacci
# ---------------------------------------------------------------------------

def multi(v):
    t = v[-1]
    return (t,) + tuple(a + t for a in v[:-1])


class Bonacci:
    def __init__(self, k):
        self.k = k
        self.s = 1 << 200
        self.powers = self.isolate(self.s)
        self.cache = {}

    def isolate(self, s):
        def poly(x):
            return x**self.k - sum(x**j * s**(self.k - j) for j in range(self.k))
        lo, hi = s, 2 * s
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if poly(mid) < 0:
                lo = mid
            else:
                hi = mid
        check(poly(lo) < 0 < poly(hi), "h2.isolate", self.k)
        return [(lo**j // s**(j - 1), -((-hi**j) // s**(j - 1))) for j in range(1, 68)]

    def floor(self, b):
        if b in self.cache:
            return self.cache[b]
        if not any(b):
            return 0
        s, powers = self.s, self.powers
        while True:
            lo = sum(x * (l if x > 0 else h) for x, (l, h) in zip(b, powers))
            hi = sum(x * (h if x > 0 else l) for x, (l, h) in zip(b, powers))
            if lo // s == (hi - 1) // s:
                self.cache[b] = lo // s
                return lo // s
            s *= s
            powers = self.isolate(s)

    def box(self):
        k, s = self.k, self.s
        check(10 * self.powers[0][0] > (18 if k == 3 else 19) * s, "h2.box_beta", k)
        if k == 4:
            def poly(x):
                return x**4 - x**3 - x**2 - x - 1
            check(poly(Fraction(-4, 5)) > 0 > poly(Fraction(-3, 4)), "h2.quartic_root")
            check(40 * 49 < 36 * 57, "h2.quartic_modulus")
        tr = [k, 1, 3, 7][:k]
        while len(tr) < 2 * k - 1:
            tr.append(sum(tr[-k:]))
        H = [tr[i:i + k] for i in range(k)]
        D = det(H)
        adj = [[(-1)**(i + j) * det([r[:i] + r[i + 1:] for r in H[:j] + H[j + 1:]])
                for j in range(k)] for i in range(k)]
        check(D in (-44, -563), "h2.trace_det", k)
        powers = [(s, s)] + self.powers
        bounds = []
        for i, row in enumerate(adj):
            check(sum(map(abs, row)) < 2 * abs(D), "h2.adj_rows", k, i)
            low = high = 0
            v = (1,) + (0,) * (k - 1)
            for j in range(64):
                lo = hi = 0
                for a, (l, h) in zip(row, powers[j:]):
                    lo += min(-a * l, -a * h)
                    hi += max(-a * l, -a * h)
                den = -D * s
                if j == 0:
                    low, high = min(0, lo), max(0, hi)
                low += min(0, lo - den * v[i])
                high += max(0, hi - den * v[i])
                v = multi(v)
            tail = Fraction(42 * 6**64, 7**64)
            l = Fraction(low, den) - tail
            h = Fraction(high, den) + tail
            check(-2 < l <= h < 2, "h2.bounds", k, i)
            bounds.append((l * 100 // 1, -(-h * 100 // 1)))
        return bounds

    def step(self, v, q):
        w = multi(v)
        d = (w[0] + self.floor(w[1:])) // q
        check(0 <= d <= 1, "h2.digit", self.k, q, v)
        return (w[0] - d * q,) + w[1:]

    def strip(self, v, q):
        return 0 <= v[0] + self.floor(v[1:]) < q

    def graph(self, q, bounds):
        ranges = [range(l * q // 100 + 1, -(-h * q // 100)) for l, h in bounds[1:]]
        for b in product(*ranges):
            first = -self.floor(b)
            for a in range(first, first + q):
                v = (a,) + b
                yield v, self.step(v, q)


A, B, C, D = (2, -1, 0), (0, 2, -1), (1, -2, 1), (2, 1, -1)
GAPS = (A, B, C, D)


def add(a, b, scale=1):
    return tuple(x + scale * y for x, y in zip(a, b))


def gap_proof(base):
    V = {v for v in product(range(-3, 4), repeat=3)
         if any(v[1:]) and base.floor(v[1:]) + v[0] in (-1, 0)}
    sizes = [len(V)]
    while True:
        edges = [(v, add(multi(v), (e, 0, 0), -1))
                 for v in V for e in (-1, 0, 1)]
        W = {v for v, w in edges if w in V} & {w for v, w in edges if w in V}
        if W == V:
            break
        V = W
        sizes.append(len(V))
    check(V == set(GAPS) | {tuple(-x for x in a) for a in GAPS}, "h2.gap_set", sizes)
    check(all(base.strip(v, 1) for v in GAPS), "h2.gap_strip")
    check([(u, v) for u in GAPS for v in GAPS if add(u, v) in GAPS] ==
          [(A, B), (B, A)], "h2.gap_sum")
    check(multi(A) == B and multi(B) == add((1, 0, 0), D, -1), "h2.gap_mult_AB")
    check(multi(C) == add((1, 0, 0), B) and multi(D) == add((1, 0, 0), A, -1),
          "h2.gap_mult_CD")
    check(sizes == [26, 16, 10, 8], "h2.pruning_sizes", sizes)
    check(all(base.strip(multi(v), 1) for v in (A, B, D)), "h2.gap_strip_multi")
    check(multi(multi(multi(A))) == (1, 0, 0), "h2.gap_A_cubed")
    expected = {(A, B, 0), (A, tuple(-x for x in C), 1),
                (B, tuple(-x for x in D), 1), (C, B, 1),
                (D, tuple(-x for x in A), 1)}
    check({(v, w, multi(v)[0] - w[0]) for v, w in edges
           if v in GAPS and w in V} == expected, "h2.gap_transitions")
    check(2 * 3 * 8 + 16 < 3**4, "h2.growth_bound")
    return sizes


def pair_defect(q, graph):
    f, flip = {}, set()
    for x, u in graph.items():
        for gap in GAPS:
            y = add(x, gap, q)
            if y not in graph:
                continue
            v = graph[y]
            w = add(v, u, -1)
            check(all(t % q == 0 for t in w), "h2.pair_div", q, x, gap)
            w = tuple(t // q for t in w)
            if w in GAPS:
                f[x, gap] = u, w
            else:
                neg = tuple(-t for t in w)
                if neg in GAPS:
                    f[x, gap] = v, neg
                    flip.add((x, gap))
    plus, minus = Counter(), Counter()
    for path in cycles(f):
        offset = (0, 0, 0)
        start = path[0][0]
        image = start
        for x, gap in path:
            y, new_gap = f[x, gap]
            h = add(multi(x), y, -1)
            options = {(A, B): [(0, 0, 0), (1, 0, 0)], (A, C): [C],
                       (B, D): [D], (C, B): [(0, 0, 0)], (D, A): [A]}
            check(h in [tuple(q * a for a in v) for v in options[gap, new_gap]],
                  "h2.pair_affine", q, x, gap)
            offset = add(multi(offset), h)
            image = multi(image)
        check(add(image, offset, -1) == start, "h2.pair_closed", q)
        target = minus if sum(v in flip for v in path) % 2 else plus
        target[len(path)] += 1
    if q % 2 == 0:
        check(plus[3] >= 1, "h2.triple_present", q)
        plus[3] -= 1
    return +plus, +minus


def h2_census(base, q, bounds, factors):
    """Run census for one (k, q). Returns (row_dict, tsv_lines)."""
    k = base.k
    graph = dict(base.graph(q, bounds))
    cs = list(cycles(graph))
    lengths = {v: len(c) for c in cs for v in c}
    hist = Counter(map(len, cs))
    fibers = defaultdict(list)
    for v in lengths:
        fibers[residue(v, q)].append(v)
        check(base.strip(v, q), "h2.strip", k, q, v)
    sizes = Counter(map(len, fibers.values()))
    check(len(fibers) == q**k, "h2.fiber_count", k, q)
    torus = {v: residue(multi(v), q) for v in product(range(q), repeat=k)}
    th = Counter(map(len, cycles(torus)))
    check(hist[1] == 1 and th[1] == gcd(q, k - 1), "h2.fixed", k, q)
    if q == k - 1:
        check(len(lengths) > q**k, "h2.obstruction", k, q)
    for z, vs in fibers.items():
        check({graph[v] for v in vs} == set(fibers[torus[z]]), "h2.fiber_map", k, q, z)
    plus = minus = Counter()
    if k == 3:
        t = int(q % 2 == 0)
        check(max(sizes) <= 3 and sizes[3] == t, "h2.fiber_size", q)
        if t:
            triple = [(-3, 0, 1), (1, -2, 1), (1, 2, -1)]
            triple = [tuple(a * (q // 2) for a in v) for v in triple]
            check(set(fibers[q // 2, 0, q // 2]) == set(triple), "h2.triple_fiber", q)
            check([graph[v] for v in triple] == triple[1:] + triple[:1],
                  "h2.triple_cycle", q)
        plus, minus = pair_defect(q, graph)
        check(len(lengths) == q**3 + 2 * t + sum(d * h for H in (plus, minus)
                                                  for d, h in H.items()),
              "h2.total", q)
        predicted = th.copy()
        predicted[1] -= t
        predicted[3] += t
        predicted.update(plus)
        for d, h in minus.items():
            predicted[d] -= h
            predicted[2 * d] += h
        check(all(v >= 0 for v in predicted.values()) and +predicted == hist,
              "h2.predicted", q)
    for n, ds in factors:
        K = kernel(q, ds)
        check(K == fixed(th, n), "h2.kernel", k, q, n)
        if k == 3:
            correction = (3 * int(n % 3 == 0) - 1) * t + fixed(plus, n)
            correction += sum(d * h * (-1 if n // d % 2 else 1)
                              for d, h in minus.items() if n % d == 0)
            check(fixed(hist, n) == K + correction, "h2.corrected_return", q, n)
    row = {
        "k": k, "q": q, "N": len(lengths),
        "fib": histstr(sizes), "cycles": histstr(hist),
        "pair_plus": histstr(plus) if k == 3 else "n/a",
        "pair_minus": histstr(minus) if k == 3 else "n/a",
    }
    lines = []
    for v in sorted(lengths):
        line = [k, q, *v, *([""] * (4 - k)), lengths[v], *graph[v], *([""] * (4 - k))]
        lines.append('\t'.join(map(str, line)) + '\n')
    return row, lines


def h2_compute():
    """Run all H2 checks. Returns (cert_dict, tsv_data)."""
    header = 'k\tq\ta\tb\tc\td\tperiod\tnext_a\tnext_b\tnext_c\tnext_d\n'
    all_lines = [header]
    census_rows = []
    box_bounds = {}
    pruning_sizes = None
    transient = None
    for k, limit in ((3, 16), (4, 5)):
        base = Bonacci(k)
        bounds = base.box()
        box_bounds[str(k)] = [[int(l), int(h)] for l, h in bounds]
        if k == 3:
            pruning_sizes = gap_proof(base)
            x = (26, 0, 0)
            path = [x]
            for _ in range(125):
                path.append(base.step(path[-1], 27))
            check(path[117] == add(x, (-2, -1, 1), 27), "h2.transient_diff")
            check(len(set(path[:125])) == 125 and path[125] == path[8],
                  "h2.transient_period")
            transient = {"preperiod": 8, "period": 117, "difference": [-2, -1, 1]}
        factors = list(returns(k, multi, 120))
        for q in range(1, limit + 1):
            row, lines = h2_census(base, q, bounds, factors)
            census_rows.append(row)
            all_lines.extend(lines)
    data = ''.join(all_lines).encode('ascii')
    check(len(all_lines) - 1 == 19571, "h2.state_rows", len(all_lines) - 1)
    digest = sha256(data).hexdigest()
    check(digest == '9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1',
          "h2.states_sha", digest)
    cert = {
        "box": box_bounds,
        "gap_pruning_sizes": pruning_sizes,
        "gap_pruning_stable_at": 8,
        "census": census_rows,
        "periodic_states": {"sha256": digest, "rows": 19571},
        "transient_26_27": transient,
    }
    return cert, data


# ---------------------------------------------------------------------------
# H3: prime-power Witt carry
# ---------------------------------------------------------------------------

def val(x, p):
    check(x != 0, "h3.val_zero")
    s = 0
    while x % p == 0:
        x //= p
        s += 1
    return s


def lucas(m, n, mod=0):
    a, b = 1, 0
    for bit in bin(n)[2:]:
        a, b = a * a + b * b, b * (2 * a + m * b)
        if bit == '1':
            a, b = b, a + m * b
        if mod:
            a, b = a % mod, b % mod
    return a, b


def order(m, p):
    a, b = 1, 0
    for n in range(1, 4 * p + 1):
        a, b = b, (a + m * b) % p
        if (a, b) == (1, 0):
            return n
    raise MathematicalFailure(("h3.order", m, p))


def level(m, n, p):
    a, b = lucas(m, n)
    return tuple(val(d, p) for d in smith([[a - 1, b], [b, a + m * b - 1]]))


def lift_test(m, p, pi, W, rank):
    def moves(q):
        return {(x, y): (y, (x + m * y) % q) for x, y in product(range(q), repeat=2)}
    base = {v: len(c) for c in cycles(moves(p)) for v in c}
    r, s, t = W
    counts, retained = Counter(), Counter()
    powers = {l: lucas(m, l, p * p) for l in set(base.values())}
    for c in cycles(moves(p * p)):
        for at, (x, y) in enumerate(c):
            v = (x % p, y % p)
            l = base[v]
            check(pi % l == 0, "h3.lift_period", m, p, v)
            j = len(c) // l
            check(len(c) == l * j, "h3.lift_len", m, p, v)
            a, b = powers[l]
            X, Y = v
            u, w = (x - X) // p, (y - Y) // p
            i, h = ((a - 1) * X + b * Y) // p, (b * X + (a + m * b - 1) * Y) // p
            lifted = (X + p * ((i + a * u + b * w) % p),
                      Y + p * ((h + b * u + (a + m * b) * w) % p))
            check(lifted == c[(at + l) % len(c)], "h3.lift_step", m, p, v)
            check(c[(at + pi) % len(c)] == ((x + p * (r * X + s * Y)) % (p * p),
                                           (y + p * (s * X + t * Y)) % (p * p)),
                  "h3.lift_pi", m, p, v)
            keep = ((i + (a - 1) * u + b * w) % p == 0 and
                    (h + b * u + (a + m * b - 1) * w) % p == 0)
            check(keep == (j == 1), "h3.lift_keep", m, p, v)
            retained[v] += keep
            fixed_pi = (r * x + s * y) % p == 0 and (s * x + t * y) % p == 0
            check(fixed_pi == (pi % len(c) == 0), "h3.lift_fixed", m, p, v)
            check((pi * p) % len(c) == 0, "h3.lift_pip", m, p, v)
            counts[fixed_pi] += 1
    for (x, y), l in base.items():
        a, b = lucas(m, l)
        ds = smith([[a - 1, b], [b, a + m * b - 1]])
        index = sum(d % p == 0 for d in ds)
        check(retained[x, y] in (0, p**index), "h3.retained", m, p, (x, y))
        if p % 2 and (m * m + 4) % p == 0 and (x or y) and l < pi:
            check(l == 4 and retained[x, y] == (p if (m * m + 4) % (p * p) == 0 else 0),
                  "h3.ramified_short", m, p, (x, y))
    check(counts[True] == p**(4 - rank), "h3.lift_count", m, p)
    return counts[True]


def h3_compute():
    primes = [p for p in range(2, 252) if all(p % d for d in range(2, isqrt(p) + 1))]
    counts, first = Counter(), {}
    zero_by_m = defaultdict(list)
    witness_rows = []
    rows_set = {(1, 2), (1, 3), (1, 5), (2, 2), (2, 13), (2, 31), (3, 13),
                (3, 241), (4, 2), (4, 3), (5, 11), (9, 3), (11, 5)}
    direct = 0
    for p in primes:
        for m in range(1, 25):
            pi = order(m, p)
            delta = m * m + 4
            a, b = lucas(m, pi)
            check(a % p == 1 and b % p == 0, "h3.order_mod", m, p)
            r, s = (a - 1) // p % p, b // p % p
            t = (r + m * s) % p
            W = r, s, t
            rank = 2 if (r * t - s * s) % p else int(any(W))
            levels = level(m, pi, p)
            check(rank == levels.count(1), "h3.rank_levels", m, p)
            if p == 2:
                if m % 2:
                    check(pi == 3 and rank == 2 and levels == (1, 1), "h3.p2odd", m)
                else:
                    check(pi == 2 and levels == (val(m, 2),) * 2, "h3.p2even", m)
            else:
                check((r + t) % p == 0 and pi % 2 == 0, "h3.odd_sym", m, p)
                d = val(delta, p)
                h = val(b, p)
                check(levels == (h, h + d), "h3.odd_levels", m, p)
                if d:
                    check(pi == 4 * p and rank == 1 and h == 1, "h3.ramified", m, p)
                else:
                    chi = 1 if pow(delta, (p - 1) // 2, p) == 1 else -1
                    check((2 * (p - chi)) % pi == 0 and rank in (0, 2), "h3.unramified", m, p)
                    check((lucas(m, p - chi, p * p)[1] == 0) == (rank == 0),
                          "h3.rank0_equiv", m, p)
            for j in (1, 2, 3):
                target = tuple(hh + j for hh in levels)
                if p == 2 and m % 4 == 2:
                    target = j + 1, j + 2
                if p <= 13:
                    check(level(m, pi * p**j, p) == target, "h3.growth", m, p, j)
                else:
                    Q = p**7
                    u, v = lucas(m, pi * p**j, Q)
                    g = gcd(Q, u - 1, v)
                    check(g == p**min(7, target[0]), "h3.trunc_g", m, p, j)
                    check(gcd(Q * Q, (u - 1) * (u - 1 + m * v) - v * v, Q * g) ==
                          p**sum(min(7, hh) for hh in target), "h3.trunc_det", m, p, j)
            for e in (2, 3, 4):
                jump = max(0, e - levels[0])
                check(lucas(m, pi * p**jump, p**e) == (1, 0), "h3.ord_pe", m, p, e)
                if jump:
                    check(lucas(m, pi * p**(jump - 1), p**e) != (1, 0),
                          "h3.ord_pe_min", m, p, e)
            counts[rank] += 1
            if not rank:
                zero_by_m[m].append(p)
            first.setdefault(rank, (p, m))
            if (m, p) in rows_set:
                witness_rows.append({
                    "m": m, "p": p, "pi": pi, "carry": list(W),
                    "rank": rank, "valuations": list(levels),
                    "fixed": p**(4 - rank),
                })
            if p <= 7 or (m, p) in {(2, 13), (3, 13), (5, 11)}:
                direct += p**4
                lift_test(m, p, pi, W, rank)
    check(first == {0: (2, 4), 1: (5, 1), 2: (2, 1)}, "h3.first", first)
    check(not zero_by_m[1] and zero_by_m[2][:2] == [13, 31] and zero_by_m[3][0] == 241,
          "h3.zero_by_m")
    check(zero_by_m[4][:2] == [2, 3], "h3.zero_m4")
    check(counts == {0: 40, 1: 28, 2: 1228} and direct == 146715, "h3.counts")
    return {
        "rank_counts": {str(k): v for k, v in sorted(counts.items())},
        "first_by_rank": {str(k): list(v) for k, v in sorted(first.items())},
        "direct_lifts": direct,
        "witnesses": witness_rows,
    }


# ---------------------------------------------------------------------------
# Part 4: rational scaling
# ---------------------------------------------------------------------------

def rational_compute():
    half_orbit = []
    period5 = None
    transitions = 0
    for a, b in [(3722, 2705), (3, 2), (4, 3), (7, 2), (11, 6)]:
        beta = Fraction(a, b)
        check(gcd(a, b) == 1, "rational.coprime", a, b)
        n = 1
        while a**(n - 1) * (a - b) <= b**n:
            n += 1
        x = Fraction(b**n, a**n - b**n)
        y = x
        for j in range(n):
            y *= beta
            d = y // 1
            check(d == int(j == n - 1), "rational.block", a, b, j)
            y -= d
        check(x == y, "rational.period", a, b)
        if a == 3722:
            check(n == 5 and x == Fraction(144822602370940625, 569479361199149007),
                  "rational.period5")
            period5 = {"n": n, "numerator": str(x.numerator), "denominator": str(x.denominator)}
            y = Fraction(1, 2)
            for j in range(7):
                half_orbit.append({"step": j, "numerator": str(y.numerator),
                                   "denominator": str(y.denominator)})
                if j:
                    check(y.denominator == b**j, "rational.half_den", j)
                y = beta * y % 1
        for q in range(1, 21):
            for h in range(q):
                x = Fraction(h, q)
                for _ in range(32):
                    y = beta * x % 1
                    expected_den = (b * x.denominator //
                                    (gcd(a, x.denominator) * gcd(b, x.numerator)))
                    check(y.denominator == expected_den, "rational.den", a, b, h, q)
                    x = y
                    transitions += 1
    check(transitions == 33600, "rational.transitions", transitions)
    return {
        "transitions": transitions,
        "period5": period5,
        "half_orbit": half_orbit,
    }


# ---------------------------------------------------------------------------
# Probe functions for mutation testing
# ---------------------------------------------------------------------------

def probe_h1_fl():
    """H1: exact floor of a + b*beta for the norm +1 quadratic.

    Uses the identity floor(x) + floor(-x) = -1 for irrational x, plus
    known boundary values floor(beta) = m-1 and floor(-beta) = -m.
    """
    for m in range(3, 19):
        delta = m * m - 4

        def fl(a, b):
            s = isqrt(b * b * delta)
            return (2 * a + m * b + (s if b >= 0 else -s - 1)) // 2

        check(fl(0, 0) == 0, "h1.fl.zero", m)
        check(fl(1, 0) == 1, "h1.fl.one", m)
        check(fl(0, 1) == m - 1, "h1.fl.beta", m)
        check(fl(0, -1) == -m, "h1.fl.neg_beta", m)
        for b in range(-50, 51):
            for a in range(-50, 51):
                expected = -1 if b != 0 else 0
                check(fl(a, b) + fl(-a, -b) == expected, "h1.fl.neg", m, a, b)


def probe_h1_smith():
    """H1: Smith factors of M_+^n - I match the closed form."""
    for m in range(3, 19):
        def mul(v):
            a, b = v
            return -b, a + m * b
        factors = list(returns(2, mul, 48))
        prev, curr = 0, 1
        for n, ds in factors:
            nxt = m * curr - prev
            g = gcd(curr, prev + 1)
            check(ds == (g, (nxt - prev - 2) // g), "h1.smith", m, n)
            prev, curr = curr, nxt


def probe_h1_plus_one():
    """H1: F_q(n) = K(q,n) + 1 at every age."""
    for m in (3, 4, 5, 8, 18):
        delta = m * m - 4

        def fl(a, b):
            s = isqrt(b * b * delta)
            return (2 * a + m * b + (s if b >= 0 else -s - 1)) // 2

        def mul(v):
            a, b = v
            return -b, a + m * b

        factors = list(returns(2, mul, 48))
        for q in (1, 2, 5, 6, 9, 12, 32):
            def step(v):
                a, b = mul(v)
                d = fl(a, b) // q
                return a - q * d, b

            def domain(v):
                a, b = v
                high = fl(a + q * (m - 1), b - q) >= 0
                u, w = a + m * b, -b
                return fl(-u, -w) >= 0 and fl(u - q * high, w + q) >= 0

            f, inside = {}, set()
            for b in range(-2 * q, 2 * q + 1):
                start = -fl(0, b)
                for a in range(start, start + q):
                    v = a, b
                    f[v] = step(v)
                    if domain(v):
                        inside.add(v)
            hist = Counter(map(len, cycles(f)))
            torus = {v: residue(mul(v), q) for v in product(range(q), repeat=2)}
            th = Counter(map(len, cycles(torus)))
            check(hist == th + Counter([1]), "h1.plus_one_hist", m, q)
            for n, ds in factors:
                check(fixed(hist, n) == 1 + kernel(q, ds), "h1.plus_one", m, q, n)


def probe_h2_box():
    """H2: box coefficient bounds for k=3,4."""
    for k in (3, 4):
        base = Bonacci(k)
        bounds = base.box()
        expected = {3: [(-154, 102), (-125, 122), (-64, 110)],
                    4: [(-172, 105), (-179, 145), (-129, 128), (-76, 109)]}[k]
        check([(int(l), int(h)) for l, h in bounds] == expected, "h2.box", k)


def probe_h2_gaps():
    """H2: four-gap pruning classification."""
    base = Bonacci(3)
    sizes = gap_proof(base)
    check(sizes == [26, 16, 10, 8], "h2.gaps", sizes)


def probe_h2_triple():
    """H2: unique triple at even q."""
    base = Bonacci(3)
    bounds = base.box()
    for q in (2, 4, 6):
        graph = dict(base.graph(q, bounds))
        cs = list(cycles(graph))
        lengths = {v: len(c) for c in cs for v in c}
        fibers = defaultdict(list)
        for v in lengths:
            fibers[residue(v, q)].append(v)
        triple = [(-3, 0, 1), (1, -2, 1), (1, 2, -1)]
        triple = [tuple(a * (q // 2) for a in v) for v in triple]
        check(set(fibers[q // 2, 0, q // 2]) == set(triple), "h2.triple", q)
        check([graph[v] for v in triple] == triple[1:] + triple[:1], "h2.triple_cycle", q)


def probe_h2_census():
    """H2: census totals for cubic q=1..16 and quartic q=1..5."""
    expected_cubic = {1: 1, 2: 10, 3: 27, 4: 70, 5: 125, 6: 218, 7: 343, 8: 518,
                      9: 729, 10: 1002, 11: 1341, 12: 1734, 13: 2197, 14: 2752,
                      15: 3375, 16: 4102}
    expected_quartic = {1: 1, 2: 26, 3: 89, 4: 286, 5: 625}
    for k, limit, expected in ((3, 16, expected_cubic), (4, 5, expected_quartic)):
        base = Bonacci(k)
        bounds = base.box()
        factors = list(returns(k, multi, 120))
        for q in range(1, limit + 1):
            row, _ = h2_census(base, q, bounds, factors)
            check(row["N"] == expected[q], "h2.census_N", k, q, row["N"])


def probe_h2_states():
    """H2: periodic states table hash and row count."""
    _, data = h2_compute()
    check(len(data.splitlines()) == 19572, "h2.states_lines")
    check(sha256(data).hexdigest() ==
          '9f01cf227fb0c7dba0f471d32bc3e5234f2c0f0d25bdc9bc0a2efa261c8351a1',
          "h2.states_sha")


def probe_h3_order():
    """H3: matrix order modulo p."""
    for m, p, expected in ((1, 2, 3), (2, 2, 2), (4, 2, 2), (1, 3, 8), (4, 3, 8),
                           (9, 3, 2), (1, 5, 20), (11, 5, 20), (5, 11, 24),
                           (2, 13, 28), (3, 13, 52), (2, 31, 30), (3, 241, 484)):
        check(order(m, p) == expected, "h3.order", m, p)


def probe_h3_rank():
    """H3: carry rank classification at witness primes."""
    for m, p, expected_rank in ((1, 2, 2), (2, 2, 2), (4, 2, 0), (1, 3, 2), (4, 3, 0),
                                 (9, 3, 0), (1, 5, 1), (11, 5, 1), (5, 11, 0),
                                 (2, 13, 0), (3, 13, 1), (2, 31, 0), (3, 241, 0)):
        pi = order(m, p)
        a, b = lucas(m, pi)
        r, s = (a - 1) // p % p, b // p % p
        t = (r + m * s) % p
        rank = 2 if (r * t - s * s) % p else int(any((r, s, t)))
        check(rank == expected_rank, "h3.rank", m, p, rank)


def probe_h3_levels():
    """H3: Smith valuations at the order."""
    for m, p, expected in ((1, 2, (1, 1)), (2, 2, (1, 1)), (4, 2, (2, 2)),
                           (1, 3, (1, 1)), (4, 3, (2, 2)), (9, 3, (2, 2)),
                           (1, 5, (1, 2)), (11, 5, (1, 4)), (5, 11, (2, 2)),
                           (2, 13, (2, 2)), (3, 13, (1, 2)), (2, 31, (2, 2)),
                           (3, 241, (2, 2))):
        pi = order(m, p)
        check(level(m, pi, p) == expected, "h3.levels", m, p)


def probe_h3_lifts():
    """H3: direct orbit enumeration over all p^4 vectors."""
    total = 0
    primes = [p for p in range(2, 252) if all(p % d for d in range(2, isqrt(p) + 1))]
    for p in primes:
        if p > 7:
            continue
        for m in range(1, 25):
            pi = order(m, p)
            a, b = lucas(m, pi)
            r, s = (a - 1) // p % p, b // p % p
            t = (r + m * s) % p
            W = r, s, t
            rank = 2 if (r * t - s * s) % p else int(any(W))
            total += p**4
            lift_test(m, p, pi, W, rank)
    for m, p in ((2, 13), (3, 13), (5, 11)):
        pi = order(m, p)
        a, b = lucas(m, pi)
        r, s = (a - 1) // p % p, b // p % p
        t = (r + m * s) % p
        W = r, s, t
        rank = 2 if (r * t - s * s) % p else int(any(W))
        total += p**4
        lift_test(m, p, pi, W, rank)
    check(total == 146715, "h3.lifts_total", total)


def probe_rational_den():
    """Part 4: denominator formula den(Tx) = bq / (gcd(a,q) gcd(b,h))."""
    for a, b in [(3722, 2705), (3, 2), (4, 3), (7, 2), (11, 6)]:
        beta = Fraction(a, b)
        for q in range(1, 21):
            for h in range(q):
                x = Fraction(h, q)
                for _ in range(32):
                    y = beta * x % 1
                    expected = (b * x.denominator //
                                (gcd(a, x.denominator) * gcd(b, x.numerator)))
                    check(y.denominator == expected, "rational.den", a, b, h, q)
                    x = y


def probe_rational_period5():
    """Part 4: period-5 counterexample at scale 3722/2705."""
    a, b = 3722, 2705
    beta = Fraction(a, b)
    n = 1
    while a**(n - 1) * (a - b) <= b**n:
        n += 1
    check(n == 5, "rational.n5", n)
    x = Fraction(b**n, a**n - b**n)
    check(x == Fraction(144822602370940625, 569479361199149007), "rational.x5")
    y = x
    for j in range(n):
        y *= beta
        d = y // 1
        check(d == int(j == n - 1), "rational.digits", j)
        y -= d
    check(x == y, "rational.returns")
    y = Fraction(1, 2)
    for j in range(1, 7):
        y = beta * y % 1
        check(y.denominator == b**j, "rational.half_growth", j)


PROBES = {
    "h1-fl": probe_h1_fl,
    "h1-smith": probe_h1_smith,
    "h1-plus-one": probe_h1_plus_one,
    "h2-box": probe_h2_box,
    "h2-gaps": probe_h2_gaps,
    "h2-triple": probe_h2_triple,
    "h2-census": probe_h2_census,
    "h2-states": probe_h2_states,
    "h3-order": probe_h3_order,
    "h3-rank": probe_h3_rank,
    "h3-levels": probe_h3_levels,
    "h3-lifts": probe_h3_lifts,
    "rational-den": probe_rational_den,
    "rational-period5": probe_rational_period5,
}


def certificate():
    h1_rows, h1_tests = h1_compute()
    h2_cert, _ = h2_compute()
    h3_cert = h3_compute()
    rational_cert = rational_compute()
    return {
        "h1": {"rows": h1_rows, "return_tests": h1_tests},
        "h2": h2_cert,
        "h3": h3_cert,
        "rational": rational_cert,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    parser.add_argument("--probe", choices=sorted(PROBES))
    args = parser.parse_args()
    try:
        checked_root(args.root)
    except (ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")
    if args.probe:
        try:
            PROBES[args.probe]()
        except MathematicalFailure as error:
            reason = error.args[0]
            if isinstance(reason, tuple):
                reason = reason[0]
            print(json.dumps({"rejected": str(reason)}, sort_keys=True))
            return 42
        print(json.dumps({"passed": args.probe}, sort_keys=True))
        return 0
    try:
        cert = certificate()
    except MathematicalFailure as error:
        parser.exit(1, f"mathematical: {error}\n")
    print(json.dumps(cert, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
