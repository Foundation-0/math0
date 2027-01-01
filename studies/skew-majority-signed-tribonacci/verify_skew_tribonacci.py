#!/usr/bin/env python3
"""Exact checks for skew graphs and odd orders. Use --cones for all order 3 cells.

Graphs store one signed coefficient per undirected edge. Histories start
with the newest value. The recurrence takes the minus branch at zero.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache, total_ordering
from itertools import combinations, product
from math import gcd, isqrt
import sys


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def sign(x):
    return (x > 0) - (x < 0)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def period(start, step, limit):
    v = start
    for j in range(1, limit+1):
        v = step(v)
        if v == start:
            return j
    raise ArithmeticError(("no return", start, limit))


@total_ordering
@dataclass(frozen=True, eq=False)
class Quad:
    """The additive group of Q(sqrt(17)), ordered by exact squaring."""
    a: int | F
    b: int | F = 0

    def __hash__(self):
        return hash((self.a, self.b)) if self.b else hash(self.a)

    def __eq__(self, other):
        if isinstance(other, Quad):
            return (self.a, self.b) == (other.a, other.b)
        return self.b == 0 and self.a == other

    def __add__(self, other):
        if isinstance(other, Quad):
            return Quad(self.a + other.a, self.b + other.b)
        return Quad(self.a + other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __rmul__(self, k):
        return Quad(k*self.a, k*self.b)

    def __lt__(self, other):
        d = self - other
        if not d.b or d.a * d.b >= 0:
            return (d.a or d.b) < 0
        return sign(d.a) * (d.a * d.a - 17 * d.b * d.b) < 0

    def __abs__(self):
        return -self if self < 0 else self


ROOT = Quad(0, 1)
TINY = F(1, 10**60)


# Graphs ---------------------------------------------------------------------
WAVE = (1, 1, -1, 1, 1, -1, -1, -1)
PHASE = {WAVE[i:] + WAVE[:i]: i for i in range(8)}


def local(triple):
    x, y, u = triple
    return (y, -x, u) if y > 0 else (y, u, -x)


def fields(edges, weights, spins):
    out = [0] * len(spins)
    for (i, j), b in zip(edges, weights):
        out[i] += b * spins[j]
        out[j] -= b * spins[i]
    return tuple(out)


def sweep(edges, state):
    x, b = state
    one = (1,) * len(x)
    bx, b1 = fields(edges, b, x), fields(edges, b, one)
    y = tuple(map(sign, bx))
    by = fields(edges, b, y)
    check(all(y) and all(b1) and all(by), "unexpected tie")
    c = tuple(-w if y[i] == y[j] == -1 else w for (i, j), w in zip(edges, b))
    cy, c1 = fields(edges, c, y), fields(edges, c, one)
    check(all((c1[i], cy[i]) == ((b1[i], by[i]) if s > 0 else (by[i], b1[i]))
              for i, s in enumerate(y)), "row exchange")
    gain = sum(map(abs, cy + c1)) - sum(map(abs, bx + b1))
    check(gain == sum(abs(v) + s*v for v, s in zip(by, x)), "skew gain")
    if gain == 0:
        for i, s in enumerate(y):
            check(local((x[i], s, sign(b1[i]))) == (s, sign(cy[i]), sign(c1[i])),
                  "two steps")
    return y, c


def graph_cycle(edges, cycle):
    p = len(cycle)
    check(p in (8, 16), "full period", p)
    phases = []
    for trace in zip(*(s for s, _ in cycle)):
        check(trace[:8] in PHASE and trace == trace[:8] * (p//8), "wave", trace)
        ph = PHASE[trace[:8]]
        phases.append(ph)
        check(all(trace[(t+4) % p] == (-1)**(t+ph)*trace[t] for t in range(p)),
              "four steps")
    delta = tuple(-1 if (phases[i]-phases[j]) % 4 == 2 else 1 for i, j in edges)
    check(p == (16 if -1 in delta else 8), "period doubling")
    for t, (_, b) in enumerate(cycle):
        check(cycle[(t+8) % p][1] == tuple(r*w for r, w in zip(delta, b)),
              "eight steps")
    return p


def census(edges, seeds):
    known, counts = {}, Counter()
    for start in seeds:
        state, path, pos = start, [], {}
        while state not in known and state not in pos:
            pos[state] = len(path)
            path.append(state)
            state = sweep(edges, state)
        p = known[state] if state in known else graph_cycle(edges, path[pos[state]:])
        for v in path:
            known[v] = p
        counts[p] += 1
    return counts


def variant(matrix, x, order=(), old=False, mask=1):
    """Dense control with optional in-place vertex updates or old-spin flips."""
    v = list(x)
    for i in order or range(len(x)):
        v[i] = 1 if dot(matrix[i], v if order else x) > 0 else -1
    u = x if old else v
    rows = [list(r) for r in matrix]
    for i, j in combinations(range(len(x)), 2):
        if mask & (1 << (2*(u[i] > 0) + (u[j] > 0))):
            rows[i][j] *= -1
            rows[j][i] *= -1
    return tuple(map(tuple, rows)), tuple(v)


def graphs():
    u = (1, 1, 1)
    triples = []
    for _ in range(8):
        triples.append(u)
        u = local(u)
    check(u == triples[0] and len(set(triples)) == len(PHASE) == 8 and
          tuple(t[0] for t in triples) == WAVE, "local permutation")
    check([sum(WAVE[t] == WAVE[(t+j) % 8] == -1 for t in range(8))
           for j in range(8)] == [4, 2, 1, 2, 2, 2, 1, 2], "parity")

    def complete(n):
        return tuple(combinations(range(n), 2))

    small = [(2, complete(2)), (4, ((0, 1), (0, 2), (0, 3))), (4, complete(4)),
             (6, ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5))),
             (6, tuple(product(range(3), range(3, 6)))),
             (6, complete(3) + tuple(combinations(range(3, 6), 2)) +
              ((0, 3), (1, 4), (2, 5)))]
    totals = Counter()
    for n, edges in small:
        totals.update(census(edges, ((v[:n], v[n:]) for v in
                                     product((-1, 1), repeat=n+len(edges)))))
    check(sum(totals.values()) == 68744, "census")
    # Paley graph of order 61, path, bipartite and dense graphs.
    residues = {a*a % 61 for a in range(1, 61)}
    large = [(61, tuple((i, j) for i, j in complete(61) if (j-i) % 61 in residues)),
             (31, tuple((i, i+1) for i in range(30))),
             (30, tuple(product(range(11), range(11, 30)))),
             (22, complete(22)), (9, complete(9)), (3, complete(3))]
    weighted = Counter()
    for n, edges in large:
        for k in range(6):
            # Distinct powers of two dividing row entries rule out all ties.
            b = tuple((-1)**(i*j+k+j) * (2*10**(40+(j+k*i) % 50)+1) * (1 << r)
                      for r, (i, j) in enumerate(edges))
            x = tuple((-1)**((i*i+k*i+1) % 7) for i in range(n))
            weighted.update(census(edges, [(x, b)]))
            check(fields(edges, b, x) == fields(edges[::-1], b[::-1], x), "order")
    check(set(weighted + totals) == {8, 16}, "sharpness")
    plus = (1,)*3
    for q in (0, 1):
        b = ((0, 2, -q), (-q, 0, 2), (2, -q, 0))
        check(variant(b, plus) == (b, plus), "directed fixed point")
    tri = ((0, 1, -1), (-1, 0, 1), (1, -1, 0))
    check(period((tri, (-1,)*3), lambda v: variant(*v), 2) == 2, "ties")
    edge = ((0, 1), (-1, 0))
    for order in ((0, 1), (1, 0)):
        v = variant(edge, (1, -1), order)
        v = variant(*v, order)
        check(period(v, lambda y: variant(*y, order), 2) == 2, "in place")
    neg = ((0, -1), (1, 0)), (-1, -1)
    check(period(neg, lambda y: variant(*y, old=True), 4) == 4, "old edges")
    check(period(neg, lambda y: variant(*y, mask=3), 6) == 6, "ordered truth table")
    print("Graphs unweighted", sorted(totals.items()), "weighted", sorted(weighted.items()),
          "controls asymmetric/directed=1 ties/in-place=2 old=4 ordered-mask3=6")


# Recurrence ---------------------------------------------------------------------
def identity(d):
    return tuple(tuple(int(i == j) for i in range(d)) for j in range(d))


def advance(m, s):
    """Multiply by A_s on the left, taking the minus branch at zero."""
    row = tuple(sum(z[::2]) - sum(z[1::2]) for z in zip(*m))
    return (row if s > 0 else tuple(-v for v in row),) + m[:-1]


def signsum(v):
    r = sum(v[::2]) - sum(v[1::2])
    return (r if v[0] > 0 else -r,) + v[:-1]


def direct(v, bound):
    start = v
    m = identity(len(v))
    values = []
    for _ in range(bound):
        values.append(v[0])
        m = advance(m, sign(v[0]))
        v = signsum(v)
        if v == start:
            check(tuple(dot(a, v) for a in m) == v, "matrix product")
            return len(values), 0 in values, m
    raise ArithmeticError(("return bound", start, bound))


def split(rays, form):
    """Cut a relatively open cone. The generating list may be redundant."""
    side = {1: [], 0: [], -1: []}
    for v in rays:
        a = dot(v, form)
        side[sign(a)].append((a, v))
    if not side[1] or not side[-1]:
        yield int(bool(side[1])) - int(bool(side[-1])), rays
        return
    wall = {v for _, v in side[0]}
    for p, u in side[1]:
        for q, v in side[-1]:
            w = tuple(p*y-q*x for x, y in zip(u, v))
            g = gcd(*w)
            wall.add(tuple(x//g for x in w))
    yield 0, tuple(sorted(wall))
    for s in (-1, 1):
        yield s, tuple(sorted(wall.union(v for _, v in side[s])))


I3 = identity(3)


def fixes(m, rays):
    return all(tuple(dot(row, v) for row in m) == v for v in rays)


def cells(rays, hist=(I3,), word=""):
    m = hist[-1]
    if word and fixes(m, rays):
        yield word, rays, hist
        return
    check(len(word) < 64, "unclosed cone", word)
    for s, sub in split(rays, m[0]):
        yield from cells(sub, hist + (advance(m, s),), word + "0+-"[s])


def strata(hist, rays):
    """Intersect the relative interior with every possible earlier fixed space."""
    n = len(hist)-1
    for j in range(1, n+1):
        if n % j:
            continue
        q = rays
        for a, b in zip(hist[j], I3):
            row = tuple(i-k for i, k in zip(a, b))
            q = next((r for s, r in split(q, row) if s == 0), ())
            if not q:
                break
        if q and not any(fixes(hist[k], q) for k in range(1, j) if j % k == 0):
            yield j, q


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def dimension(rays):
    if len(rays) == 1:
        return 1
    normal = cross(*rays[:2])
    return 3 if any(dot(normal, r) for r in rays) else 2


def rotations(w):
    return {w[i:]+w[:i] for i in range(len(w))}


# Integer enclosures for spherical area, in units of 1/S radians.
S = 10**16


def small_atan(q):
    """Alternating series at q/S <= 1/2. Each term costs <1 unit, tail <1."""
    check(0 <= q <= S//2, "atan argument")
    return sum((-1)**k * (q**(2*k+1) // ((2*k+1)*S**(2*k))) for k in range(32))


# Machin's formula. Flooring S/239 costs at most one extra unit.
PI = 16*small_atan(S//5) - 4*small_atan(S//239)  # error < 700 units


@lru_cache(None)
def arc(t, d):
    """atan(t/sqrt(d)). Error < 1200 units by the 1-Lipschitz bound."""
    if t < 0:
        return -arc(-t, d)
    if t*t > d:
        return PI//2 - arc(d, d*t*t)
    q = isqrt(S*S*t*t//d)
    if 2*q <= S:
        return small_atan(q)
    return PI//4 - small_atan(S*(S-q)//(S+q))


def solid_angle(rays, forms):
    # Gauss-Bonnet on the unit sphere: subtract exterior angles of adjacent facets.
    facets = {v: {r for r in rays if dot(r, v) == 0} for v in forms}
    facets = {v: face for v, face in facets.items() if len(face) >= 2}
    area, corners = 2*PI, 0
    for u, v in combinations(facets, 2):
        if facets[u] & facets[v]:
            corners += 1
            t = dot(u, v)
            area -= PI//2 - arc(t, dot(u, u)*dot(v, v)-t*t)
    check(3 <= corners == len(facets) <= 4 and area > 0, "spherical polygon")
    return area  # error < 10000 units


def cones(verbose):
    counts, area, words = Counter(), Counter(), defaultdict(set)
    for signs in product((-1, 0, 1), repeat=3):
        if not any(signs):
            continue
        axes = tuple(tuple(s*x for x in a) for s, a in zip(signs, I3) if s)
        for w, r, h in cells(axes):
            k, n = dimension(r), len(w)
            check(("0" in w) == (k < 3), "wall", w)
            check((h[-1] == I3) == (n in (4, 36, 44, 52)), "product", w)
            parts = list(strata(h, r))
            for p, q in parts:
                counts[k, n, p, dimension(q)] += 1
            if verbose:
                print("cell", k, w, "generators", r, "M", h[-1],
                      "earlier fixed loci", [(p, q) for p, q in parts if p < n])
            if k == 3:
                words[n].add(w)
                forms = {tuple((x if s == "+" else -x) for x in m[0])
                         for m, s in zip(h, w)}
                check(len(forms) == (4 if n == 4 else 12), "generic magnitudes")
                area[n] += solid_angle(r, forms)
    expected = {(3, 4): 1, (3, 36): 9, (3, 44): 44, (3, 52): 52, (2, 24): 24,
                (2, 28): 28, (2, 44): 44, (2, 52): 104, (1, 16): 16,
                (1, 28): 28, (1, 52): 52}
    target = {(k, n, n, k): c for (k, n), c in expected.items()}
    target.update({(3, 4, 1, 1): 1, (3, 36, 9, 1): 9})
    check(counts == target, "period strata", counts)
    check(abs(sum(area.values())-4*PI) < 1100000, "sphere coverage")
    for n in sorted(words):
        w = min(words[n])
        check(words[n] == rotations(w), "rotation class")
        # Every numerator has <=52 cells. Certify common floor in ppm.
        lo = (area[n]-520000)*10**6//(4*(PI+700))
        hi = (area[n]+520000)*10**6//(4*(PI-700))
        check(lo == hi, "area enclosure", n)
        print("Recurrence d=3", n, w, "rotations", len(words[n]), "floor(ppm)", lo)
    print("Recurrence cells by (dimension,return)", sorted(expected.items()),
          "shorter rays 1xP1 9xP9")


def masks(r, full):
    """Spatial period r of the heights. Quotient only by cyclic rotation."""
    for v in product((1, 2) if full else (0, 1, 2), repeat=r):
        if not any(v) or all(s == 2 for s in v) or min(rotations(v)) != v:
            continue
        if any(s == 1 and not v[i-1] for i, s in enumerate(v)):
            continue
        if r % 2 == 0:
            # Each parity must contribute a nonzero height with a non-high successor.
            ends = {i % 2 for i, s in enumerate(v) if s and v[(i+1) % r] != 2}
            if len(ends) < 2:
                continue
            # Two opposite slots would have equal heights and shorter period.
            if v.count(0) == r-2 and v[:r//2] == v[r//2:]:
                continue
        yield v


def heights(v):
    """Construct a strict integer witness with primitive spatial period len(v)."""
    r = len(v)
    h = [0 if s == 0 else 100+i for i, s in enumerate(v)]
    for j in range(r):
        i = (v.index(min(v))+j) % r
        if v[i] == 2:
            h[i] += 3*h[i-1]
    if r % 2 == 0:
        delta = sum(h[::2])-sum(h[1::2])
        if delta:
            i = next(i for i in range(int(delta > 0), r, 2)
                     if v[i] and v[(i+1) % r] != 2)
            w = [0]*r
            for j in range(r):
                w[i-j] = 1 << (r-j)
                if v[i-j] != 1:
                    break
            scale = abs(sum(w[::2])-sum(w[1::2]))
            h = [scale*x + abs(delta)*y for x, y in zip(h, w)]
    if len(rotations(tuple(h))) < r:
        # Keep balance by marking two non-antipodal positive slots.
        h = [8*x for x in h]
        if r % 2:
            h[next(i for i in range(r) if v[i])] += 1
        else:
            a, b = next((i, j) for i in range(0, r, 2) for j in range(1, r, 2)
                        if v[i] and v[j] and 2*abs(i-j) != r)
            h[a] += 1
            h[b] += 1
    check(len(rotations(tuple(h))) == r, "primitive", v)
    check(all((x == 0 if not s else x > 0 and sign(x-2*h[i-1]) == 2*s-3)
              for i, (x, s) in enumerate(zip(h, v))), "height witness", v, h)
    check(r % 2 or sum(h[::2]) == sum(h[1::2]), "balance")
    return tuple(h)


def generic(n):
    """For fixed comparison mask a whole sweep is a permutation of n bits."""
    spec = set()
    for v in masks(n, True):
        heights(v)
        switches = []
        for i in range(n):
            tests = 1 << ((i-1) % n)
            if v[i-1] == 1:
                tests |= 1 << ((i-2) % n)
            switches.append((tests, 1 << i))
        seen = bytearray(1 << n)
        for start in range(1 << n):
            if seen[start]:
                continue
            e, length = start, 0
            while not seen[e]:
                seen[e] = 1
                for tests, toggle in switches:
                    if not (e & tests):
                        e ^= toggle
                length += n
            check(e == start, "reversibility")
            spec.add(length)
    return spec


def every_period(n):
    """Direct companion recurrence on a representative of each (r,mask,bits).

    When a nonpositive entry exists the heights and bits are unique, so
    returning requires spatial alignment of the heights followed by bit
    equality. Keeping one witness of each height type is then exhaustive.
    """
    # Positive lists rotate. A 2-periodic alternating-balanced list is constant.
    spec = {r for r in range(1, n+1) if n % r == 0 and r != 2}
    for r in range(1, n+1):
        if n % r or r == 2:
            continue
        for mask in masks(r, False):
            h = heights(mask)*(n//r)
            visited = set()
            for e in product(*[(0, 1) if x else (0,) for x in h]):
                slots = tuple((2*e[i]-1)*x + 2*e[i-1]*h[i-1] for i, x in enumerate(h))
                if min(slots) > 0:
                    continue
                start = slots[:0:-1]
                if start in visited:
                    continue
                a, p = start, 0
                while a not in visited:
                    visited.add(a)
                    a = signsum(a)
                    p += 1
                    check(p <= n*(1 << n), "bit bound")
                check(a == start and p % r == 0, "anchored return", h, start, p)
                spec.add(p)
    return spec


def odd_orders():
    maxima = {3: (4, 52), 5: (16, 366), 7: (63, 2008), 9: (251, 10190),
              11: (943, 47808)}
    for d, pair in maxima.items():
        n = d+1
        spec = generic(n)
        check((len(spec), max(spec)) == pair, "generic spectrum", d)
        print("Recurrence d", d, "generic count/max", pair,
              sorted(spec) if d <= 7 else "")
        if d > 7:
            continue
        full = every_period(n)
        check(spec <= full and len(full) == {3: 9, 5: 31, 7: 95}[d]
              and max(full) == max(spec), "exceptional spectrum")
        print("  additional periods", sorted(full-spec))
        for start, expected, wall in [((-1,)*d, {3: 9, 5: 46, 7: 129}[d], False),
                                      ((0,)+(-1,)*(d-1), {3: 16, 5: 48, 7: 256}[d], True)]:
            p, hit, m = direct(start, max(full))
            check(p == expected and hit == wall and m != identity(d), "exception", start)
            if not hit:
                power = identity(d)
                for _ in range(p % n):
                    power = advance(power, 1)
                check(m == power, "all-negative product", d)
            print("  witness", start, "P", p, "zero", hit, "nonidentity")
        v = {3: (-7, -3, -1), 5: (-31, -15, -7, -3, -1),
             7: (-63, -31, -15, -7, -3, -1, -1)}[d]
        for eps in (0, TINY, Quad(0, TINY)):
            check(direct((v[0]+eps,)+v[1:], max(spec)) == (max(spec), False, identity(d)),
                  "maximal cone", v)
    check(direct((0, -1, -1), 16)[2] == ((-1, 0, 0), (-4, 5, -4), (-4, 4, -3)),
          "period sixteen")


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--cones"]), "usage: verify_skew_tribonacci.py [--cones]")
    graphs()
    cones("--cones" in sys.argv)
    odd_orders()
