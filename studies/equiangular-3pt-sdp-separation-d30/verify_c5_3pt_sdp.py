"""Exact certificates for the one-anchor equiangular-line SDP. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt
import json
import sys


class Failure(Exception):
    """The first argument is a stable diagnostic identifier."""


def need(ok, tag):
    if not ok:
        raise Failure(tag)


def exact(x):
    return type(x) in (int, F)


def ldl(matrix, tag="ldl"):
    """Unpivoted symmetric Schur steps. A zero pivot requires a zero residual row."""
    size = len(matrix)
    need(size and all(len(r) == size for r in matrix), tag + ".shape")
    need(all(exact(v) for r in matrix for v in r), tag + ".type")
    need(all(matrix[j][i] == v for i, row in enumerate(matrix)
             for j, v in enumerate(row)), tag + ".symmetry")
    a = [list(r) for r in matrix]
    rank = 0
    for i in range(size):
        row = a[i]
        p = row[i]
        need(p >= 0, tag + ".negative")
        if not p:
            need(not any(row[i + 1:]), tag + ".null")
            continue
        rank += 1
        for j in range(i + 1, size):
            if row[j]:
                ratio = F(row[j], p)
                for k in range(j, size):
                    a[j][k] -= ratio * row[k]
    return rank


def outer(v):
    return [[i*j for j in v] for i in v]


def dot(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


def harmonic(m, t, stop):
    """Normalized Gegenbauer polynomials on the sphere in R^m."""
    p = [F(1), F(t)]
    for j in range(2, stop + 1):
        p.append(F((2*j + m - 4)*t*p[-1] - (j - 1)*p[-2], j + m - 3))
    return p


def lift(m, x, y, stop):
    """Homogeneous recurrence in the residual dot product and the squared radii product."""
    p = [F(1), F(x)]
    for k in range(2, stop + 1):
        p.append(F((m + 2*k - 4)*x*p[-1] - (k - 1)*y*p[-2], m + k - 3))
    return p


# Sparse Z[a,d]. No polynomial library, sampling or interpolation.
class Poly:
    def __init__(self, terms):
        self.t = {ij: c for ij, c in terms.items() if c}

    @staticmethod
    def cast(v):
        if isinstance(v, Poly):
            return v
        need(type(v) is int, "poly.scalar")
        return Poly({(0, 0): v})

    def __add__(self, other):
        r = self.t.copy()
        for key, c in Poly.cast(other).t.items():
            r[key] = r.get(key, 0) + c
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        r = Counter()
        for (i, j), c in self.t.items():
            for (k, h), e in Poly.cast(v).t.items():
                r[i+k, j+h] += c*e
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, k):
        need(type(k) is int and k >= 0, "poly.power")
        result = Poly.cast(1)
        for _ in range(k):
            result = result * self
        return result


def transformed(p):
    """Clear (1+z)^deg_d after a=5+w, d=(a+(a^2-2)z)/(1+z)."""
    w, z = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    a = 5 + w
    e = max(j for i, j in p.t)
    u = a + (a*a - 2)*z
    r = sum(c*a**i*u**j*(1+z)**(e-j) for (i, j), c in p.t.items())
    need(min(r.t.values()) > 0 and (0, 0) in r.t, "poly.sign")
    return (len(r.t), max(r.t.values()), sum(r.t.values()))


def clear_p(m, u, sign):
    """C_k = P_k(sign/u) u^k (m-1)...(m+k-3), k>=1."""
    c = [1, sign]
    den = [1, 1]
    for k in range(2, 6):
        factor = 1 if k == 2 else m+k-4
        c.append(sign*(m+2*k-4)*c[-1] - (k-1)*u*u*factor*c[-2])
        den.append(den[-1]*(m+k-3))
    return c, den


def universal():
    a, d = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    v = a*a-d
    h = a*a*(d-1)  # (R-1) v
    bp, bm = (a+1)**2*(d-a), (a-1)**2*(d+a)
    need(not (bp+bm-2*(h-v)).t, "poly.mass")
    c, g = clear_p(d, a, 1)
    pos, den = clear_p(d-1, a+1, 1)
    neg, _ = clear_p(d-1, a-1, -1)
    def pair(k):
        return v*a**k*g[k] + h*c[k]

    def anchor(k):
        return (2*v*(a*a-1)**k*den[k] + bp*(a-1)**k*pos[k]
                + bm*(a+1)**k*neg[k])

    need(not pair(2).t, "poly.pair2")
    need(not anchor(1).t, "poly.anchor1")
    need(not anchor(2).t, "poly.anchor2")
    # E (t^2+(1-t^2)Z^2)^3 at t=1/(a-1), Z a coordinate on S^(d-3).
    r = (a-1)**2 - 1
    scale = (d-2)*d*(d+2)
    moment = scale + 3*r*d*(d+2) + 9*r*r*(d+2) + 15*r**3
    tail = v*(a-1)**6*scale - h*moment
    data = [transformed(p) for p in (pair(4), anchor(3), anchor(4), anchor(5), tail)]
    need(data == POLY_PIN, "poly.inventory")
    return data


POLY_PIN = [(46, 446161104, 2574028800), (36, 845538048, 3941481600),
            (62, 787678713216, 5076628300800), (114, 989441122931712, 7832512235520000),
            (67, 4608357416, 27729128448)]


# d, optimum, conditional plus and minus counts, pair multiplier, sibling study ceiling,
# parity route, and clique sizes of a sign graph at floor(R).
ROWS = """
14 96/5 32/5 54/5 91/5 18 P 9,5
15 360/17 128/17 198/17 343/17 21 - 10,5,2
16 256/11 96/11 138/11 245/11 23 - 11,5,2
17 51/2 10 27/2 49/2 25 - 12,5,2
18 864/31 352/31 450/31 833/31 27 - 13,5,2
19 152/5 64/5 78/5 147/5 29 D 15,4,2
20 960/29 416/29 486/29 931/29 32 P 16,5,2
21 36 16 18 35 36 - 17,5,4
22 352/9 160/9 58/3 343/9 38 P 19,5
23 552/13 256/13 270/13 539/13 41 D 21,3,2
24 1152/25 544/25 558/25 1127/25 45 P 23,2,2
25 50 24 24 49 50 - 25
26 1248/23 608/23 594/23 1225/23 53 P 26,5,2
27 648/11 320/11 306/11 637/11 58 - 28,4,3
28 64 32 30 63 64 - 25,11,11
29 348/5 176/5 162/5 343/5 68 C 33,5
30 1440/19 736/19 666/19 1421/19 75 - 26,21,4,4
31 248/3 128/3 38 245/3 81 Z 39,4,3
32 1536/17 800/17 702/17 1519/17 89 D 43,2
33 99 52 45 98 98 P 31,28,12,4
34 544/5 288/5 246/5 539/5 108 - 51,3,2
35 120 64 54 119 120 - 35,29,25
36 1728/13 928/13 774/13 1715/13 131 U 62,2
37 148 80 66 147 148 - 58,30,6,6
38 1824/11 992/11 810/11 1813/11 164 K 76,9,3
39 936/5 512/5 414/5 931/5 186 P 86,9,4
40 640/3 352/3 94 637/3 212 P 98,9,2
"""
CONTROLS = {21: 36, 25: 50, 28: 64, 35: 120}
GAPS = {14: 18, 19: 29, 20: 32, 22: 38, 23: 41, 24: 45, 26: 53,
        29: 68, 31: 81, 32: 89, 33: 98, 36: 131, 38: 164, 39: 186, 40: 212}
DEGREE = 64


def load_rows():
    rows = {}
    for line in ROWS.strip().splitlines():
        dim, n, plus, minus, w, bound, route, blocks = line.split()
        d = int(dim)
        need(d not in rows, "table.duplicate")
        rows[d] = (F(n), F(plus), F(minus), F(w), int(bound), route,
                   tuple(map(int, blocks.split(","))))
    need(list(rows) == list(range(14, 41)), "table.range")
    return rows


def dual(d, n, w):
    """Coefficient identities on the entire support, including the free antipode."""
    p = harmonic(d, F(1, 7), 2)[2]
    need(w*p == -1 and 1+w == n, "dual.coefficients")
    for c in (1, 2):
        need(ldl([[F(w, c)]], "dual.psd") == 1, "dual.rank")
        need(F(w, c)*c == n-1, "dual.scale")
    # R - M/2 = (w/2)(1+e+p z) + (R/2)(1-e) where M=1+e+z.
    a, b = F(w, 2), F(n, 2)
    need((a+b, a-b, a*p) == (n-F(1, 2), -F(1, 2), -F(1, 2)), "dual.free")
    ldl([[a, 0], [0, b]], "dual.freepsd")
    # Even without the antipode cap as a separate inequality, degrees 1 and 3 imply it.
    odd = harmonic(d, F(1, 7), 3)
    u = F(-odd[3], odd[1]-odd[3])
    need(0 < u < 1 and u*odd[1]+(1-u)*odd[3] == 0, "dual.odd")
    ldl([[b*u, 0], [0, b*(1-u)]], "dual.oddpsd")


def check_row(d, row):
    n, plus, minus, w, bound, route, _ = row
    need(n*(49-d) == 48*d, "table.relative")
    need(plus >= 0 and minus >= 0 and plus+minus == n-2, "table.mass")
    need(7*plus == 4*(n-8) and 7*minus == 3*(n+6), "table.split")
    dual(d, n, w)
    need(bound == GAPS.get(d, n//1) == n//1-int(route != "-"), "table.ceiling")
    need((d in GAPS) == (n//1 > bound), "table.separation")
    if d in CONTROLS:
        need(n == bound == CONTROLS[d], "table.control")


def distribution(n, plus, minus, c):
    """Units of 1/7. Each atom is an ordered count divided by M=c*n."""
    h = n-1
    pairs = {7: F(1), 1: F(c*h, 2), -1: F(c*h, 2)}
    if c == 2:
        pairs[-7] = F(1)
    t = {(7, 7, 7): F(1)}
    for v, mass in pairs.items():
        if v != 7:
            for key in set(permutations((7, v, v))):
                t[key] = mass
    if c == 2:
        for key in permutations((-7, 1, -1)):
            t[key] = h
    for i, j, k in product((-1, 1), repeat=3):
        count = plus if i*j*k == 1 else minus
        t[i, j, k] = F(c*c*h*count, 4)
    return pairs, t


def marginals(n, c, pairs, t):
    m = c*n
    need(len(t) == (15 if c == 1 else 24), "triples.count")
    need(set(pairs) == ({7, 1, -1} if c == 1 else {7, 1, -1, -7}), "pairs.support")
    need(pairs[7] == 1 and pairs.get(-7, 0) == c-1 and sum(pairs.values()) == m, "pairs.mass")
    need(all(v >= 0 for v in pairs.values()), "pairs.negative")
    for (i, j, k), mass in t.items():
        need(mass >= 0, "triples.negative")
        need(all(t.get(p) == mass for p in permutations((i, j, k))), "triples.symmetry")
        need({i, j, k} <= set(pairs) and 343+2*i*j*k >= 7*(i*i+j*j+k*k), "triples.gram")
    for v, mass in pairs.items():
        need(t[7, v, v] == mass, "triples.repeat")
        need(sum(x for (i, j, k), x in t.items() if i == v) == m*mass, "triples.marginal")
    if c == 2:
        need(all(t.get((-i, -j, k)) == mass for (i, j, k), mass in t.items()), "triples.antipodal")
    off = sum(x for key, x in t.items() if 7 not in key)
    card = [[F(1), m-1], [m-1, m-1+off]]
    need(ldl(card, "card") == 1, "card.rank")
    return len(t)


def shell(d, n, plus, minus, c, values, tally, stop):
    pairs, t = distribution(n, plus, minus, c)
    tally["atoms"] += marginals(n, c, pairs, t)
    h = n-1
    levels = list(pairs)
    where = {v: i for i, v in enumerate(levels)}
    matrices = [[[F(0) for _ in levels] for _ in levels] for _ in range(stop+1)]
    cache = {}
    for (i, j, k), mass in t.items():
        x, y = F(7*k-i*j, 49), F((49-i*i)*(49-j*j), 2401)
        if (x, y) not in cache:
            cache[x, y] = lift(d-1, x, y, stop)
        for l, val in enumerate(cache[x, y]):
            matrices[l][where[i]][where[j]] += mass*val
    pair = {v: harmonic(d, F(v, 7), stop) for v in levels}
    for l, mat in enumerate(matrices):
        a = sum(pairs[v]*pair[v][l] for v in levels)
        expected = c*(1+h*pair[1][l]) if l % 2 == 0 else 2-c
        need(a == expected, "pair.identity")
        ldl([[a]], "pair.psd")
        rank = ldl(mat, "shell.psd")
        tally["shell"] += 1
        tally["pair"] += 1
        tally["shell_rank"] += rank
        signs = [0 if abs(v) == 7 else v for v in levels]
        if l == 0:
            ref = outer(list(pairs.values()))
            alt = outer(signs)
            target = [[r + F((2-c)*h*s, 4) for r, s in zip(row, extra, strict=True)]
                      for row, extra in zip(ref, alt, strict=True)]
        else:
            u = [abs(s)*s**l for s in signs]
            v = [s*t0 for s, t0 in zip(signs, u, strict=True)]
            f = h*F(48, 49)**l
            target = [[F(f*(c*c*values[l]*x*y+(2-c)*z*w), 4)
                       for y, w in zip(u, v, strict=True)] for x, z in zip(u, v, strict=True)]
        need(mat == target, "shell.identity")


def anchored(d, n, plus, minus, tally, stop):
    """Two-graph quotient. Standard and constant spaces of interchangeable labels."""
    pos = harmonic(d-1, F(1, 8), stop)
    neg = harmonic(d-1, F(-1, 6), stop)
    zonal = harmonic(d, F(1, 7), stop)
    h = n-1
    values = []
    for k in range(stop+1):
        off = F(plus*pos[k] + minus*neg[k], n-2)
        val = 1+(n-2)*off
        ldl([[val, 0], [0, 1-off]], "seidel.psd")
        need((1-off)+(n-1)*off == val, "seidel.label")
        # Switch the anchor row to +1 before averaging the original harmonic Gram matrix.
        # Test the anchor and neighbor sum, then the neighbor contrast.
        p = zonal[k]
        r = F(p*(plus+(-1)**k*minus), n-2)
        block = [[1, h*p], [h*p, h*(1+(n-2)*r)]]
        ldl(block, "star.psd")
        ldl([[1-r]], "star.contrast")
        if k == 1:
            need(block[1][1]-(h*p)**2 == F(48*h*val, 49), "star.schur")
        tally["star"] += 1
        values.append(val)
        tally["seidel"] += 1
    need(values[0] == n-1, "seidel.mass")
    need(ldl(outer([1, n-1]), "seidel.zero") == 1, "seidel.zero_rank")
    return values


def clique_count(n, parts):
    """Negative edges are precisely the edges internal to the disjoint cliques."""
    need(all(type(k) is int and k >= 2 for k in parts) and sum(parts) <= n, "graph.partition")
    total = sum(comb(k, 3) + (n-k)*comb(k, 2) for k in parts)
    # Count a second way from the signed adjacency eigenvalue-free trace expansion.
    edges = sum(comb(k, 2) for k in parts)
    wedges = sum(k*comb(k-1, 2) for k in parts)
    triangles = sum(comb(k, 3) for k in parts)
    need(total == (n-2)*edges - 2*wedges + 4*triangles, "graph.triangles")
    need(0 <= total <= comb(n, 3) and (n % 2 or total % 2 == 0), "graph.parity")
    return total


def model(d, row, tally, stop=DEGREE):
    check_row(d, row)
    r, b, q, _, _, _, parts = row
    n = r//1
    count = clique_count(n, parts)
    neg = F(6*count, n*(n-1))
    for m, plus, minus in ((r, b, q), (F(n), n-2-neg, neg)):
        need(plus+minus == m-2 and min(plus, minus) >= 0, "seidel.distribution")
        vals = anchored(d, m, plus, minus, tally, stop)
        if m == r:
            need(vals[1:3] == [0, 0], "seidel.tight")
        for c in (1, 2):
            shell(d, m, plus, minus, c, vals, tally, stop)
            tally["codes"] += 1
    tally["dimensions"] += 1
    return count


def fourth(m, x):
    z = x*x
    return z*z + F(2*z*(1-z), m-1) + F(3*(1-z)**2, (m-1)*(m+1))


def interval(d, n):
    low = F(n-50, 7)
    high = F(2204+50*n-F(2304*(n-1), d-1), 14)
    return low, high


def spectral_case(d, n):
    """All nonnegative spectra of S+7I with the two traces and rank <= d."""
    gap = 48*d - (49-d)*n
    low, high = interval(d, n)
    need(gap >= 0 and high-low == F(24*gap, 7*(d-1)), "hybrid.width")
    center = F(n+48, 7)
    need(d*center**2-7*n*center == F(center*gap, 7), "hybrid.variance")
    need(21*n*(n-1)+343*n-7*n*center**2 == -n*(n-1)*low, "hybrid.cubic")
    limit = F(24*n*(n-1), center*(d-1))
    surplus = limit**2 - n*(n+48)
    need(limit > 0 and surplus > 0, "hybrid.norm")
    p, q = harmonic(d-1, F(1, 8), 3), harmonic(d-1, F(-1, 6), 3)
    def block(j, s):
        return 1+F((n-2+s)*p[j]+(n-2-s)*q[j], 2)

    need(block(1, low) == 0 and p[1] > q[1], "hybrid.first")
    need(block(2, high) == 0 and p[2] < q[2], "hybrid.second")
    third = block(3, min(high, F(n-2)))
    need(p[3] < q[3] and third > 0, "hybrid.third")
    return third, surplus


def hybrid(rows):
    audit = []
    tail = []
    for d, (r, _, _, _, _, _, parts) in rows.items():
        tail.append(1-(r-2)*fourth(d-1, F(1, 6)))
        tail.append(1-(r-1)*fourth(d, F(1, 7)))
        n = r//1
        t = clique_count(n, parts)
        s = n-2-F(12*t, n*(n-1))
        low, high = interval(d, n)
        need(low <= s <= high, "graph.interval")
        for k in range(d, n+1):
            audit.append(spectral_case(d, k))
    need(len(audit) == 1353, "hybrid.coverage")
    need(min(tail) == F(28031, 196992), "hybrid.tail")
    need(min(x for x, y in audit) == F(4809, 19456), "hybrid.min3")
    need(min(y for x, y in audit) == F(548828, 961), "hybrid.min_norm")
    return len(audit)


def construction(d):
    """Rebuild the four Seidel matrices, with no input files."""
    if d == 25:
        field = list(product(range(7), repeat=2))
        squares = {((x*x-y*y) % 7, 2*x*y % 7) for x, y in field if x or y}
        need(len(squares) == 24, "control.field")
        points = [None] + field
        def sign(u, v):
            if u is None or v is None:
                return 1
            diff = ((u[0]-v[0]) % 7, (u[1]-v[1]) % 7)
            return 1 if diff in squares else -1
    else:
        k = 4 if d == 35 else 3
        def form(x):
            base = sum(((x >> (2*i)) & 3) == 3 for i in range(k))
            return (base + ((x & 3).bit_count() if d == 21 else 0)) % 2

        points = [i for i in range(1 << (2*k)) if d == 28 or form(i)]
        def sign(u, v):
            return 2*form(u ^ v)-1

    return [[0 if i == j else sign(i, j) for j in points] for i in points]


def control(d, s):
    n = CONTROLS[d]
    need(len(s) == n and all(len(row) == n for row in s), "control.size")
    need(all(x == s[j][i] and abs(x) == int(i != j) for i, row in enumerate(s)
             for j, x in enumerate(row)), "control.seidel")
    lam = F(n-1, 7)
    need(lam.denominator == 1 and 7*n == (7+lam)*d, "control.trace")
    b, q = F(4*(n-8), 7), F(3*(n+6), 7)
    for i in range(n):
        for j in range(i):
            x = dot(s[i], s[j])
            need(x == (lam-7)*s[i][j], "control.square")
            need(n-2+x*s[i][j] == 2*b and n-2-x*s[i][j] == 2*q, "control.triples")
    gram = [[v+7*int(i == j) for j, v in enumerate(row)] for i, row in enumerate(s)]
    need(ldl(gram, "control.gram") == d, "control.rank")
    return n


# Independent replay of the finite sibling study comparison. Coefficients are descending.
def power_sums(p, top):
    """Newton sums for a polynomial including its leading coefficient."""
    g = len(p)-1
    sums = [g]
    for j in range(1, top+1):
        x = j*p[j] if j <= g else 0
        x += sum(p[i]*sums[j-i] for i in range(1, min(g+1, j)))
        sums.append(F(-x, p[0]))
    return sums


def real_roots(p):
    """Hermite form for roots multiplied by the leading coefficient."""
    g = len(p)-1
    if g < 2:
        return True
    if g == 2:
        return p[1]**2 >= 4*p[0]*p[2]
    a = [1] + [v*p[0]**(j-1) for j, v in enumerate(p) if j]
    sums = [g]
    for k in range(1, 2*g-1):
        s = k*a[k] if k <= g else 0
        sums.append(-s-sum(a[j]*sums[k-j] for j in range(1, min(k, g+1))))
    # Fraction-free LDL, also valid for repeated roots.
    h = [sums[i:i+g] for i in range(g)]
    prev = 1
    for i, row in enumerate(h):
        pivot = row[i]
        if pivot < 0 or (pivot == 0 and any(row[i:])):
            return False
        if pivot:
            for j in range(i+1, g):
                for k in range(j, g):
                    q, r = divmod(pivot*h[j][k]-row[j]*row[k], prev)
                    need(r == 0, "hermite.division")
                    h[j][k] = q
            prev = pivot
    return True


def possible_degree(g, lead, delta):
    if g == 0:
        return delta == 0 and lead == 1
    # At most 1/4 per negative y in absolute value. AM-GM on positive y.
    for neg in range(g+1):
        pos = g-neg
        available = delta + F(neg, 4)
        if available < 0:
            continue
        if pos == 0:
            if delta < 0 and lead**2 >= 4**neg:
                return True
        elif lead**2 * available**pos >= 4**neg * pos**pos:
            return True
    return False


def extensions(g, squares, prefix):
    """Bound the next coefficient by RMS and prune by Rolle's theorem."""
    j = len(prefix)
    if j > g:
        if prefix[-1] and sum(prefix):
            yield prefix
        return
    bound2 = (prefix[0]*comb(g, j))**2 * F(squares, g)**j
    box = isqrt(bound2//1)
    mult = [comb(g-i, g-j) for i in range(j+1)]
    partial = [a*b for a, b in zip(prefix, mult[:-1], strict=True)]
    for v in range(-box, box+1):
        if real_roots(partial+[v]):
            yield from extensions(g, squares, prefix+(v,))


def factors(g, lead, delta):
    if not g:
        yield (1,)
        return
    # -delta < sum x < g+delta follows by summing x^2 and (x-1)^2.
    for t in range((-lead*delta)//1+1, -((-lead*(g+delta))//1)):
        if lead == 2 and t % 2 == 0:
            continue
        mean_sum = F(t, lead)
        squares = delta+mean_sum
        if squares <= 0 or g*squares < mean_sum**2:
            continue
        c2 = F(lead*(mean_sum**2-squares), 2)
        if c2.denominator != 1:
            continue
        if g == 1:
            if c2 == 0 and t not in (0, lead):
                yield (lead, -t)
        else:
            prefix = (lead, -t, int(c2))
            if real_roots([a*comb(g-i, g-2) for i, a in enumerate(prefix)]):
                yield from extensions(g, squares, prefix)


def candidates(d, n, m, delta):
    lead = 1+n % 2
    for g in range(d+1):
        if not possible_degree(g, lead, delta):
            continue
        for p in factors(g, lead, delta):
            s = power_sums(p, max(4, 2*g))
            ones = F(7*n, 2)-d*m-s[1]
            zeros = d-g-ones
            if min(zeros, ones) < 0 or ones.denominator != 1:
                continue
            need(s[2]-s[1] == delta, "parity.trace")
            if g:
                need(p[-1] and sum(p) and real_roots(p), "parity.factor")
                ldl([[s[i+j] for j in range(g)] for i in range(g)], "parity.hermite")
            yield p, int(zeros), int(ones), s


def strictly_positive(s, coeff):
    """Test f(root)>0 for every real root using coefficients of prod(z+f(root))."""
    e, powers = [1], [0]
    poly = [1]
    for k in range(1, s[0]+1):
        temp = [0]*(len(poly)+len(coeff)-1)
        for j, x in enumerate(poly):
            for i, y in enumerate(coeff):
                temp[i+j] += x*y
        poly = temp
        powers.append(dot(poly, s[:len(poly)]))
        e.append(F(sum((-1)**(i-1)*powers[i]*e[k-i] for i in range(1, k+1)), k))
    return min(e) > 0


def obstruction(d, n, m, delta, route, spec):
    p, zeros, ones, s = spec
    c = 2*m-7
    kappa = n-1-7*c
    # Each exceptional eigenvalue of (S+7I)/2 is m+x.
    need(strictly_positive(s, [m, 1]), "parity.spectrum")
    tau = 2*(m*delta+s[3]-s[2])
    if route == "P":
        need(n % 2 == 1 and p == (2, -1) and 2*m+1 == -4*tau < n, "parity.first")
        return -4*tau
    if route == "C":
        need(n % 2 == 1 and strictly_positive(s, [0, -1, 1]), "parity.cubic_sign")
        need(4*tau < n, "parity.cubic_trace")
        return 4*tau
    if route == "D":
        need(n % 4 == 2 and delta == 0 and p == (1,), "parity.odd_setup")
        alpha = kappa//2
        gamma, rho = (alpha, ones) if alpha % 2 else (7-alpha, zeros)
        need(gamma % 2 == 1 and rho*(n+gamma**2-1) > gamma**2*n, "parity.odd")
        return rho*(n+gamma**2-1)-gamma**2*n
    if route == "Z":
        theta = 2*m+2
        cost = 2*theta-4
        need(n % 2 == 0 and kappa == 4 and n > 2*cost and tau < n, "parity.zero_setup")
        need(strictly_positive(s, [0, -1, 1]), "parity.zero_sign")
        slacks = []
        for other in range(0, cost+1, 2):
            for within in range(0, cost-other+1, 4):
                across = cost-within
                if (across-other) % 8 == 0 and 2*across+within >= 4*(c+2):
                    slacks.append(2*n-other-tau-2*ones*(1+within//4))
        need(slacks and min(slacks) > 0, "parity.zero_profile")
        return (ones, tau, len(slacks), min(slacks))
    if route == "U":
        need(n % 2 == 0 and 14-kappa == 2, "parity.unit_setup")
        # F1 = 2(m+x)(1-x).
        trace = 4*(zeros*m*m+dot([m*m, 2*m*(1-m), (1-m)**2-2*m, 2*m-2, 1], s[:5]))
        need(2*trace < n*n, "parity.unit")
        return trace
    need(route == "K" and n % 2 and kappa == 3, "parity.residue_setup")
    trace = 16*(ones*(m+1)**2+m*m*s[2]+2*m*s[3]+s[4])
    slack = F(3*n*n-trace, 2*n)
    need(slack > 0 and strictly_positive(s, [slack, 4*m, 4]), "parity.residue")
    return slack


SPECTRUM_COUNTS = {14: 1, 19: 1, 20: 0, 22: 0, 23: 1, 24: 0, 26: 0,
                   29: 2, 31: 3, 32: 1, 33: 0, 36: 44, 38: 32, 39: 0, 40: 0}
LEDGER_PIN = "d52d2b569fec9ed2b2cdb2a9406c6287cb68395605c45d7faaa89238ca3311ff"


def parity(rows):
    ledger, counts, decisions = [], {}, {}
    for d, (r, _, _, _, goal, route, _) in rows.items():
        if route == "-":
            continue
        n = r//1
        need(n == goal+1 and n*(50-d) > 48*(d-1), "parity.span")
        m = 7*n//(2*d)
        delta = F(n*(n+48), 4) - F((2*m+1)*7*n, 2) + d*m*(m+1)
        cases = list(candidates(d, n, m, delta))
        counts[d] = len(cases)
        need(len(set(t[0] for t in cases)) == counts[d], "parity.duplicate")
        need(counts[d] == SPECTRUM_COUNTS.get(d), "parity.count")
        results = []
        for spec in cases:
            out = obstruction(d, n, m, delta, route, spec)
            results.append(out)
            ledger.append((d, n, m, str(delta), route, spec[:3], str(out)))
        decisions[d] = results
    need(counts == SPECTRUM_COUNTS and len(ledger) == 85, "parity.coverage")
    need(sorted(decisions[29]) == [45, 57], "parity.29")
    need(decisions[31] == [(9, 32, 24, 8), (6, 44, 24, 32), (7, 38, 24, 26)], "parity.31")
    need(max(decisions[36]) == 8208, "parity.36")
    need((min(decisions[38]), max(decisions[38])) == (F(14869, 165), F(19477, 165)), "parity.38")
    digest = sha256(json.dumps(ledger, separators=(",", ":")).encode()).hexdigest()
    need(digest == LEDGER_PIN, "parity.ledger")
    return len(ledger)


# A second enumeration specific to 75 lines. Use y=2x-1, not x, and Rolle/Sturm.
def sturm_real(p):
    """Test real-rootedness including multiplicities, via signed pseudo-remainders."""
    if len(p) <= 2:
        return True
    r = [c*(len(p)-1-i) for i, c in enumerate(p[:-1])]
    seq = [list(p), r]
    while True:
        left, right = seq[-2:]
        while len(left) >= len(right):
            scale = abs(right[0])
            mult = left[0]*(1 if right[0] > 0 else -1)
            left = [v*scale for v in left]
            for j, v in enumerate(right):
                left[j] -= mult*v
            while left and left[0] == 0:
                left.pop(0)
        if not left:
            break
        seq.append([-v for v in left])
    minus = [row[0]*(-1)**(len(row)-1) for row in seq]
    plus = [row[0] for row in seq]
    return changes(minus)-changes(plus) == len(p)-len(seq[-1]) and sturm_real(seq[-1])


def changes(values):
    nonzero = [v for v in values if v]
    return sum(x*y < 0 for x, y in zip(nonzero, nonzero[1:]))


def centered_factors():
    # H(Y)=2^(g-1) p((Y+1)/2); sum Y^2 = 15+g. H_1 and H_2 fix the trace.
    out = set()
    for g in range(1, 6):
        cap = 15+g
        level = [(2,)]
        for j in range(1, g+1):
            bound = isqrt(comb(g, j)**2 * cap**j // g**j)
            step = 2**(j-1)
            keep = []
            for p in level:
                shift = comb(g, j)+sum(p[i]*2**(i-1)*comb(g-i, j-i) for i in range(1, j))
                for coef in range(-((bound+shift)//step), (bound-shift)//step+1):
                    ycoef = shift+step*coef
                    if j == 1 and (coef % 2 == 0 or (g == 1 and ycoef*ycoef != cap)):
                        continue
                    if j == 2 and (g+p[1])**2-2*ycoef != cap:
                        continue
                    q = p+(coef,)
                    if sturm_real([a*comb(g-i, g-j) for i, a in enumerate(q)]):
                        keep.append(q)
            level = keep
        out.update(p for p in level if p[-1] and sum(p))
    return out


def local_cut(spec):
    p, zeros, ones, s = spec
    g = len(p)-1
    shifted = [sum(a*comb(g-j, i) for j, a in enumerate(p)) for i in range(g+1)]
    k = changes(p)-changes(shifted)
    # k roots in (0,1) by Descartes, exact for real-rooted polynomials.
    need(0 <= k <= 2 and p[-1] and sum(p), "local.roots")
    tr = 8*(8*F(15, 4)+s[3]-s[2])
    need(tr.denominator == 1, "local.integral")
    residue = int(tr)*3 % 8  # inverse of 75 modulo 8 is 3
    need(residue in (1, 5), "local.residue")
    need(strictly_positive(s, [8, 1]), "local.positive")
    # Cross-check the manuscript's earlier global Rayleigh cut at kappa_1=3.
    trace_m2 = 16*(64*zeros+dot([64, -112, 33, 14, 1], s[:5]))
    slack = F(3*75**2-trace_m2, 150)
    old = slack > 0 and strictly_positive(s, [slack+32, -28, -4])
    if tr == 327:
        need(p == (2, -7, 5, -1) and residue == 5, "local.special_factor")
        need(tuple(2*u-v for u, v in zip((1, -3, 1, 0), (0, 1, -3, 1), strict=True)) == p,
             "local.factorization")
        # Q(4x^2-12x+4) supported on x=1/2, a simple root.
        x = F(1, 2)
        value = 8*(8+x)*x*(x-1)*(4*x*x-12*x+4)
        need(value == 17 < 75 and (9*9+6*9+4) % 2 == 1, "local.special_trace")
        route = "isolated"
        certificate = int(value)
    elif residue == 5:
        # Negative diagonal entries are -3. The negative part has trace < 18k for k>0.
        limit = max(0, 6*k-1)
        need(tr < 375-8*limit, "local.negative_budget")
        route = "budget"
        certificate = limit
    else:
        need(k <= 1 and strictly_positive(s, [F(5, 4), -F(9, 4), 1]), "local.interval")
        need(p == (2, -5) or strictly_positive(s, [F(5, 2), -1]), "local.maximum")
        lower = F(675-tr, 8)
        need(lower.denominator == 1 and lower >= 45+3*k, "local.size")
        slacks = []
        for size in range(int(lower), 76):
            excess = 18*k
            # Sum over the selected rows of M^2. Use Cauchy on the negative part of M.
            upper = 110*size + 5*(size+excess)
            bottom = 75*size+2*size*size-F(4*size*(size+excess), 5)
            slacks.append(bottom-upper)
        need(slacks and min(slacks) > 0, "local.subset")
        route = "subset"
        certificate = str(min(slacks))
    return (p, zeros, ones, int(tr), residue, k, old, route, certificate)


LOCAL_PIN = "29b1ef022aa7f9243283f800ff78aa50d462def17f64b36a1908c6ae363a12ad"


def dimension30():
    n, d, m = 75, 30, 8
    delta = F(n*(n+48)-14*(2*m+1)*n, 4)+d*m*(m+1)
    need(delta == F(15, 4) and (49-d)*n <= 48*d and (50-d)*n > 48*(d-1), "local.parameters")
    need(n-1+49 == 123 != 17*7 and n % 8 == 3 and 77-(n-1) == 3, "local.constants")
    need([g for g in range(d+1) if possible_degree(g, 2, delta)] == [1, 2, 3, 4, 5], "local.degrees")
    # Check the two univariate identities at five distinct points (degree <=4).
    for x in range(-2, 3):
        q = 8*(8+x)*x*(x-1)
        v = 4*(8+x)*(1-x)
        need(v*v == 32*v+(14+2*x)*q and q+2*(8+x) == 2*(8+x)*(2*x-1)**2, "local.identity")
    cases = list(candidates(d, n, m, delta))
    independent = centered_factors()
    need(len(cases) == len(independent) == 32 and {s[0] for s in cases} == independent, "local.coverage")
    results = [local_cut(spec) for spec in cases]
    need(len(set(r[0] for r in results)) == len(results) == 32, "local.visited")
    need(sum(r[6] for r in results) == 18, "local.old")
    need(Counter(r[7] for r in results) == {"isolated": 1, "budget": 17, "subset": 14}, "local.routes")
    groups = {}
    for r in results:
        groups.setdefault((r[4], r[5], r[7]), []).append(r[3])
    stats = sorted((a, b, len(v), max(v), route) for (a, b, route), v in groups.items())
    need(stats == [(1, 0, 8, 315, "subset"), (1, 1, 6, 291, "subset"),
                   (5, 0, 4, 303, "budget"), (5, 1, 10, 303, "budget"),
                   (5, 2, 1, 327, "isolated"), (5, 2, 3, 279, "budget")], "local.table")
    need([min(F(r[8]) for r in results if r[7] == "subset" and r[5] == k)
          for k in (0, 1)] == [630, F(318, 5)], "local.margins")
    digest = sha256(json.dumps(results, separators=(",", ":")).encode()).hexdigest()
    need(digest == LOCAL_PIN, "local.digest")
    return dict(d=30, excluded=n, ceiling=n-1, spectra=len(results), global_excluded=18,
                routes=dict(Counter(r[7] for r in results)), ledger_sha256=digest,
                columns=["factor", "zeros", "ones", "trace_Q", "residue", "k", "global_K",
                         "route", "certificate"], ledger=results, summary=stats)


def matched_moments(rows):
    """Separate sign graph and formal spectrum, matched only through degree three."""
    tests = [
        (30, [-7]*45 + [9]*9 + [11]*20 + [14], rows[30][-1], 32055),
        (32, [-7]*57 + [11]*12 + [13]*18 + [16, 17], (35, 16, 10, 5, 4), 53034),
    ]
    matches = []
    for d, spectrum, parts, count in tests:
        n = len(spectrum)
        need(n == 75+(d-30)*7 and n == rows[d][4], "match.size")
        need(min(spectrum) == -7 and spectrum.count(-7) == n-d, "match.rank")
        need(sum(spectrum) == 0 and sum(x*x for x in spectrum) == n*(n-1), "match.traces")
        need(sum(x % 2 == 0 for x in spectrum) == 1, "match.integrality")
        need(count == clique_count(n, parts), "match.graph")
        trace = sum(x**3 for x in spectrum)
        need(trace == n*(n-1)*(n-2)-12*count, "match.cubic")
        low, high = interval(d, n)
        need(low <= F(trace, n*(n-1)) <= high, "match.interval")
        c = d-21
        q = [(x+7)*(x-c)*(x-c-2) for x in spectrum]
        m = [(x+7)*(c+2-x) for x in spectrum]
        need(min(q) == 0 and sum(q) >= n and sum(m) == 3*n, "match.trace_cut")
        need(dot(m, m) >= 3*n*n+2*n*min(m), "match.rayleigh")
        matches.append([d, n, count, trace])
    return matches


def family():
    # Finite regression for the elementary infinite family in the report.
    result = []
    for a in range(5, 200, 2):
        h = (a*a-1) & -(a*a-1)
        u = (a*a-1)//h
        d = a*a-h
        n = u*d
        c = a*(u-1)
        need(h*u == a*a-1 and h >= 8 and u % 2 and u >= 3, "family.factor")
        need(a <= d <= a*a-2 and n*(a*a-d) == d*(a*a-1), "family.relative")
        need(c == F(n-1, a) and c % 2 == 0 and n % 2 == 1, "family.parity")
        result.append((a, d, n))
    need(len(result) == 98 and result[1] == (7, 33, 99), "family.coverage")
    return len(result)


PIN = {"dimensions": 27, "codes": 108, "shell": 7020, "pair": 7020,
       "shell_rank": 10398, "seidel": 3510, "star": 3510, "atoms": 2106}


def inventory(tally):
    need(DEGREE == 64 and dict(tally) == PIN, "audit.tally")


def verify():
    rows = load_rows()
    systems = [(d, control(d, construction(d))) for d in CONTROLS]
    need(systems == [(21, 36), (25, 50), (28, 64), (35, 120)], "audit.controls")
    data = universal()
    tally = Counter()
    tables = []
    for d, row in rows.items():
        t = model(d, row, tally)
        tables.append([d, *map(str, row[:4]), row[4], row[5], t])
    inventory(tally)
    total = hybrid(rows)
    coverage = parity(rows)
    need(len(GAPS) == 15 and set(GAPS) == set(SPECTRUM_COUNTS), "audit.gaps")
    new = dimension30()
    need(new["ceiling"]+1 == rows[30][4] == rows[30][0]//1, "audit.improvement")
    return dict(status="PASS", new=new, matched=matched_moments(rows), tally=dict(tally), controls=systems, degree=DEGREE,
                universal=data, family_regression=family(), spectral_sizes=total,
                spectra=coverage, manuscript_gaps=len(GAPS), separations=len(GAPS)+1, ledger_sha256=LEDGER_PIN,
                columns=["d", "R", "b", "q", "dual", "manuscript", "route", "negative_triangles"],
                rows=tables)


def main(args):
    if args in (["-h"], ["--help"]):
        print("usage: verify_c5_3pt_sdp.py")
        return 0
    if args:
        print("usage: verify_c5_3pt_sdp.py", file=sys.stderr)
        return 2
    try:
        result = verify()
    except Failure as err:
        print("FAIL", err, file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
