"""Standalone certificate checker. No imports from the search or harness."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BOX = "56d8240a47affdcdb954d0690611a61994e755c112fda483a5042ca27fcbc23d"
PAIRS = tuple(combinations(range(5), 2))
TRIPLES = tuple(combinations(range(5), 3))
HITS = Counter()


class Invalid(ValueError):
    pass


def equal(label, actual, expected):
    if actual != expected or type(actual) is not type(expected):
        raise Invalid(label)
    HITS[label] += 1


def dot(v, w):
    return sum(x*y for x, y in zip(v, w, strict=True))


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def norm(t, n):
    return min(t % n, (-t) % n)


def witness(values, denominator, p, q):
    return q * min(norm(x, denominator) for x in values) == p*denominator


def interval(speeds, p, q, m, d):
    equal("line-domain", d > 0 and q > 0 and 0 < 2*p <= q and 0 < m < d, True)
    equal("line-point", witness([m*a for a in speeds], d, p, q), True)
    # All intervals are scaled by q. Sort by exact left endpoint.
    intervals = sorted((Q(j*q-p, a), Q(j*q+p, a))
                       for a in speeds for j in range(a+1))
    right = 0
    for lo, hi in intervals:
        if lo > right:
            break
        right = max(right, hi)
    equal("interval-cover", right >= q, True)
    return len(intervals)


@lru_cache(None)
def cuts(rows):
    # Dual multipliers grouped by last index. Each rules out an entire
    # prefix of floor choices for a strict improvement.
    out = [[] for _ in rows]
    for i, j in combinations(range(len(rows)), 2):
        u, v = rows[i], rows[j]
        if not det(u, v):
            k = int(u[0] == 0)
            out[j].append((i, i, v[k], 0, -u[k]))
    for i, j, k in combinations(range(len(rows)), 3):
        u, v, w = rows[i], rows[j], rows[k]
        c = det(v, w), det(w, u), det(u, v)
        if all(c):
            out[k].append((i, j, *c))
    for k, group in enumerate(out):
        for i, j, a, b, c in group:
            equal("circuit", (a*rows[i][0]+b*rows[j][0]+c*rows[k][0],
                              a*rows[i][1]+b*rows[j][1]+c*rows[k][1], c != 0),
                  (0, 0, True))
    return out


def plane(rows, p, q, x, y, d):
    equal("plane-domain", q > 0 and 0 < 2*p <= q and 0 <= x < d and 0 <= y < d, True)
    equal("plane-point", witness([a*x+b*y for a, b in rows], d, p, q), True)
    if 2*p == q:
        # The two inequalities of any single band add to 2d <= 1.
        return 1
    rows = tuple(sorted(set(rows), key=lambda v: (abs(v[0])+abs(v[1]), v)))
    bands = [range(2*(min(a, 0)+min(b, 0))+1, 2*(max(a, 0)+max(b, 0)), 2)
             for a, b in rows]
    dual = cuts(rows)
    data = [[(i, j, a*q, b*q, c*q, (q-2*p)*(abs(a)+abs(b)+abs(c)))
             for i, j, a, b, c in group] for group in dual]
    weight = [prod(map(len, bands[t+1:])) for t in range(len(rows))]
    stack = [()]
    covered = pieces = 0
    while stack:
        prefix = stack.pop()
        t = len(prefix)
        for l in bands[t]:
            for i, j, a, b, c, gap in data[t]:
                if abs(a*prefix[i]+b*prefix[j]+c*l) >= gap:
                    covered += weight[t]
                    pieces += 1
                    break
            else:
                if t+1 < len(rows):
                    stack.append(prefix+(l,))
    equal("cell-volume", covered, prod(abs(a)+abs(b) for a, b in rows))
    return pieces


def box_keys():
    # Construct orbits independently using multisets and generators.
    alphabet = [(a, b) for a in range(4) for b in range(-3, 4) if a or b > 0]
    def orient(a, b):
        return max((a, b), (-a, -b))
    for r in combinations_with_replacement(alphabet, 5):
        if all(det(r[0], u) == 0 for u in r):
            continue
        if r > tuple(sorted(orient(a, -b) for a, b in r)):
            continue
        if r > tuple(sorted(orient(b, a) for a, b in r)):
            continue
        if r <= tuple(sorted(orient(-b, a) for a, b in r)):
            yield r


def verify_box(raw):
    stream = iter(raw.decode("ascii").splitlines())
    def read():
        row = next(stream, "").split()
        return row[0] if row else "", tuple(map(int, row[1:]))
    found, values = set(), Counter()
    intervals = cells = lines = 0
    for s in combinations(range(1, 17), 4):
        if gcd(*s) == 1:
            tag, w = read()
            equal("line-key", (tag, w[:4], len(w)), ("L", s, 8))
            intervals += interval(s, *w[4:])
            found.add(Q(*w[4:6]))
            lines += 1
    primary = len(found)
    for _ in range(24):
        tag, w = read()
        s = w[:4]
        equal("extra-key", tag == "E" and len(w) == 8 and min(s) > 0 and gcd(*s) == 1
              and tuple(sorted(set(s))) == s and Q(*w[4:6]) not in found, True)
        intervals += interval(s, *w[4:])
        found.add(Q(*w[4:6]))
    for rows in box_keys():
        tag, w = read()
        equal("plane-key", (tag, w[:10], len(w)), ("P", sum(rows, ()), 15))
        cells += plane(rows, *w[10:])
        m = Q(*w[10:12])
        equal("four-speed-match", m in found, True)
        values[m] += 1
    equal("ledger-end", next(stream, None), None)
    equal("ledger-bytes", sha256(raw).hexdigest(), BOX)
    result = lines, primary, len(found), sum(values.values()), len(values), min(values), values[Q(1, 4)]
    equal("ledger-census", result, (1745, 68, 92, 25038, 78, Q(1, 4), 729))
    return dict(lines=lines, extras=24, intervals=intervals, planes=sum(values.values()),
                values=len(values), covers=cells)


def first_bound(a):
    A, s = dot(a, a), sum(a)
    if s == 3 and A == 5:
        x, square, cap = (Q(1, 2),)*3 + (Q(3, 8), Q(5, 16)), Q(5, 256), Q(30)
    else:
        shift = Q(s % 2, 2*s)
        x = tuple(Q(1, 2)-shift*int(bool(t)) for t in a)
        square = Q(1, 96) if s == 3 else (Q(1, 4)-shift)**2
        cap = Q(7, 12*square)
    equal("ball-center", dot(a, x).denominator, 1)
    equal("ball-slack", all(Q(1, 4) <= u <= Q(3, 4) and
          (min(u, 1-u)-Q(1, 4))**2*A >= square*(A-z*z)
          for u, z in zip(x, a, strict=True)), True)
    equal("ball-cutoff", cap*square >= Q(7, 12), True)
    return cap


def parents():
    for a in combinations_with_replacement(range(5), 5):
        A = dot(a, a)
        if not (3 <= sum(a) and A <= 16 and gcd(*a) == 1):
            continue
        H = first_bound(a)
        budget = int(H+Q(A, 4))
        if 4*H <= 3*A:
            continue
        queue = [((), budget)]
        while queue:
            b, rest = queue.pop()
            n = len(b)
            if n < 5:
                upper = isqrt(rest)
                lower = b[-1] if n and a[n] == a[n-1] else (-upper if a[n] else 0)
                queue.extend((b+(u,), rest-u*u) for u in range(upper, max(lower,-upper)-1, -1))
                continue
            K, B = dot(a, b), budget-rest
            if B < A or not 0 <= 2*K <= A or A*B-K*K >= H*A:
                continue
            reverse = tuple(sorted((x, -y if x else y) for x, y in zip(a, b)))
            if not K and tuple(zip(a, b)) > reverse:
                continue
            minors = [a[i]*b[j]-b[i]*a[j] for i, j in PAIRS]
            if gcd(*minors) != 1:
                continue
            if any(not any(v and t not in ij for ij, v in zip(PAIRS, minors)) for t in range(5)):
                continue
            if sum(x == y == 0 for x, y in zip(a, b)) >= 2:
                continue
            yield a, b


def kernel(a, b):
    # Eliminate each equation by integral column operations.
    vectors = [tuple(int(i == j) for j in range(5)) for i in range(5)]
    for constraint in (a, b):
        pivot, *others = vectors
        vectors = []
        for v in others:
            while (t := dot(constraint, v)):
                q = dot(constraint, pivot)//t
                pivot, v = v, tuple(x-q*y for x, y in zip(pivot, v))
            vectors.append(v)
        equal("pivot", abs(dot(constraint, pivot)), 1)
    while True:
        vectors.sort(key=lambda w: dot(w, w))
        for i, j in combinations(range(3), 2):
            v, w = vectors[i], vectors[j]
            l, m = dot(v, v), dot(v, w)
            if 2*abs(m) > l:
                k = (2*m+l)//(2*l)
                vectors[j] = tuple(y-k*x for x, y in zip(v, w))
                break
        else:
            break
    rows = list(zip(*vectors))
    minors = [dot(rows[i], cross(rows[j], rows[k])) for i, j, k in TRIPLES]
    equal("basis-kernel", [dot(v, r) for r in (a, b) for v in vectors], [0]*6)
    equal("basis-index", gcd(*minors), 1)
    return vectors


def segment(v, a, b, cert):
    # In scaled coordinates x=1/2+z/4. Verify the entire segment
    # via all determinant inequalities on its midpoint.
    d, r, s = cert
    equal("segment-parity", (d > 0, (r-sum(a)) % 2, (s-sum(b)) % 2), (True, 0, 0))
    radii = [d-2*abs(z) for z in v]
    equal("segment-radius", min(radii) >= 0, True)
    cols = tuple(zip(a, b))
    equal("segment-facets", all(2*d*abs(u*s-w*r) <=
          sum(abs(u*t-w*l)*z for (l, t), z in zip(cols, radii)) for u, w in cols), True)


def boxes(a, b, basis):
    cols = tuple(zip(a, b))
    norms = [tuple(abs(det(u, w)) for w in cols) for u in cols]
    widths = list(map(sum, norms))
    offsets = []
    for r in range(sum(a) % 2, sum(a)//2+1, 2):
        for s in range(-sum(map(abs, b))//2, sum(map(abs, b))//2+1):
            if (s-sum(b)) % 2:
                continue
            margins = [w-2*abs(det(u, (r, s))) for w, u in zip(widths, cols)]
            if all(not w or m > 0 for w, m in zip(widths, margins)):
                offsets.append((r, s, margins))
    if not offsets:
        return ()
    result = []
    for v in basis:
        cost = [2*dot(n, tuple(map(abs, v))) for n in norms]
        floor = 2*max(map(abs, v))
        cert = min((max([floor]+[(c+m-1)//m for c, m in zip(cost, gaps) if m]), r, s)
                   for r, s, gaps in offsets)
        segment(v, a, b, cert)
        result.append(cert)
    return tuple(result)


GRID = tuple(product(range(4), repeat=3))
MOD = {h: tuple(i for i, t in enumerate(GRID) if dot(h, t) % 4 == 0) for h in GRID}


def grid_table(rows):
    good = [all(dot(t, w) % 4 for w in rows) for t in GRID]
    return {h: next((i for i in group if good[i]), None) for h, group in MOD.items()}


def coordinates(rows, h):
    a, b, c = h
    g = gcd(a, b)
    if not g:
        return tuple((x, y) for x, y, z in rows)
    l, m = a//g, b//g
    s = (-c*pow(l, -1, abs(m))) % abs(m) if m else -c
    t = (-c-l*s)//m if m else 0
    equal("child-basis", cross((m, -l, 0), (s, t, g)), (-a, -b, -c))
    return tuple((x*m-y*l, x*s+y*t+z*g) for x, y, z in rows)


def is_graph(forms):
    special = [(x, y) for x, y in forms if not (x % 4 or y % 4)]
    if len(special) != 1:
        return False
    ordinary = set(forms)-set(special)
    if len(ordinary) != 4:
        return False
    signed = ordinary | {(-a, -b) for a, b in ordinary}
    for a, b in ordinary:
        for c, d in signed:
            if abs(a*d-b*c) == 1 and (a+c, b+d) in signed and (a+2*c, b+2*d) in signed:
                equal("graph-rows", signed, {(u*e, v*e) for e in (-1, 1)
                      for u, v in ((a,b), (c,d), (a+c,b+d), (a+2*c,b+2*d))})
                return True
    return False


def quarter_point(forms):
    for d in (3, 5, 6, 8):
        for x in range(d//2+1):
            for y in range(d):
                if all(4*norm(x*a+y*b, d) >= d for a, b in forms):
                    return x, y, d
    for (a, b), (c, d) in combinations(forms, 2):
        q = 4*abs(a*d-b*c)
        for i in range(1, q, 4):
            for j in range(1, q, 2):
                x, y = (i*d-j*b) % q, (j*a-i*c) % q
                if all(q <= 4*((u*x+v*y) % q) <= 3*q for u, v in forms):
                    return x, y, q
    return 0, 0, 1


def leaf(rows, table, h):
    i, j, k = h
    index = table[i % 4, j % 4, k % 4]
    if index is not None:
        t = GRID[index]
        equal("grid-kernel", (i*t[0]+j*t[1]+k*t[2]) % 4, 0)
        # Check the ambient witness anew, independently of table lookup.
        x, y, z = t
        equal("grid-point", all((a*x+b*y+c*z) % 4 != 0 for a,b,c in rows), True)
        return "grid", index
    forms = coordinates(rows, h)
    if (0, 0) in forms:
        return "improper", forms.index((0, 0))
    for l, (a, b) in enumerate(forms):
        if sum(a*y == b*x for x, y in forms) >= 3:
            return "support", l
    if is_graph(forms):
        return "graph", forms
    x, y, d = quarter_point(forms)
    equal("leaf-point", d > 0 and all(d <= 4*((a*x+b*y) % d) <= 3*d for a, b in forms), True)
    return "point", (x, y, d)


def flags():
    counts, record = Counter(), sha256()
    critical = []
    for a, b in parents():
        basis = kernel(a, b)
        certs = boxes(a, b, basis)
        record.update(repr((a, b, basis, certs)).encode())
        counts["parents"] += 1
        if not certs:
            critical.append((a, b))
            continue
        rows = tuple(zip(*basis))
        table = grid_table(rows)
        (x, *_), (y, *_), (z, *_) = certs
        for h in product(range(x), range(1-y, y), range(1-z, z)):
            if h <= (0, 0, 0) or gcd(*h) != 1:
                continue
            name, datum = leaf(rows, table, h)
            record.update(repr((h, name, datum)).encode())
            counts[name] += 1
    equal("critical", critical, [((0, 0, 1, 1, 1), (0, 1, -1, 0, 1))])
    return dict(counts), record.hexdigest()


def vertices_3(constraints):
    for (a, i), (b, j), (c, k) in combinations(constraints, 3):
        d = dot(a, cross(b, c))
        if not d:
            continue
        v = tuple(Q(i*x+j*y+k*z, d) for x, y, z in
                  zip(cross(b, c), cross(c, a), cross(a, b)))
        if all(dot(u, v) <= n for u, n in constraints):
            yield v


CORNERS = (((-1,-1), (-1,1), (3,-1)), ((-1,0), (-1,2), (3,-2)))


def triangles():
    # Certify all six floor patterns, including the limiting bases d=0.
    for j, k in product(range(2), range(3)):
        inequalities = [((0, 0, -1), 0)]
        for (a, b), m in zip(((1,0), (0,1), (1,1), (1,2)), (0,0,j,k)):
            inequalities.extend([((-a,-b,1), -m), ((a,b,1), m+1)])
        got = set(vertices_3(inequalities))
        h = k if j == 0 else 2-k
        if h not in (0, 1):
            equal("empty-triangle", all(v[2] == 0 for v in got), True)
            continue
        u, v = 1, 1+h
        wanted = {(Q(u,4), Q(v,4), Q(1,4))}
        wanted.update((Q(u+x,4), Q(v+y,4), Q(0)) for x, y in CORNERS[h])
        if j:
            wanted = {(1-x, 1-y, d) for x, y, d in wanted}
        equal("triangle-polytope", got, wanted)
    # The two centers vanish under the added form exactly in one residue class.
    equal("center-residues", [(a,b) for a,b in product(range(4), repeat=2)
          if (a+b) % 4 == (a+2*b) % 4 == 0], [(0, 0)])
    # |p| <= 1 and |p+q| <= 1 suffice to bound this finite test.
    def size(a, b):
        return max(abs(a*x+b*y) for pair in CORNERS for x,y in pair)
    equal("minimum-M", min(size(a,b) for a in range(-1,2) for b in range(-2,3)
                           if (a,b) != (0,0)), 2)
    # Affine functions of j>=0 for the even and odd constructions.
    for a, b, target in (((0,0), (1,1), (2,2)), ((1,0), (2,1), (3,2))):
        forms = [(e*(a[0]*x+b[0]*y), e*(a[1]*x+b[1]*y))
                 for g in CORNERS for x,y in g for e in (-1,1)]
        equal("M-envelope", target in forms and all(u <= target[0] and v <= target[1]
                                                    for u,v in forms), True)
    # Critical parent in parameters (f, X, Y).
    param = ((1,0,0),(0,1,2),(0,0,1),(0,1,0),(0,-1,-1))
    equal("critical-map", [dot(row, v) for row in ((0,0,1,1,1),(0,1,-1,0,1))
                          for v in zip(*param)], [0]*6)
    equal("critical-chart", abs(dot(param[0],cross(param[2],param[3]))), 1)


def affine(fn):
    # Recover coefficients of a known affine expression in one variable.
    return fn(0), fn(1)-fn(0)


def families():
    # k=1+j. At t=k/(4k+1), residues of 1,2,3,4k have numerators
    # k,2k,3k,-k. Compare coefficients including the quadratic identity.
    equal("even-residues", [(affine(lambda j: a*(1+j)-(1+j)), affine(lambda j: 3*(1+j)+1-a*(1+j))) for a in (1,2,3)], [((0,0),(3,2)), ((1,1),(2,1)), ((2,2),(1,0))])
    # Maximum of 3t-(1+d) at t=(1-d)/2 for d=1/5+j.
    equal("third-band", affine(lambda j: 3*Q(1-(Q(1,5)+j),2)-1-(Q(1,5)+j)),
          (Q(0), Q(-5,2)))
    # k/(4k+1) = 1/4 - 1/[4(4k+1)], so 4k*epsilon = k/(4k+1).
    equal("graph-contact", affine(lambda k: (4*k+1)-1), (0,4))
    # Odd family. Each parameter is (intercept,slope) for s>=0.
    for h, center in enumerate((1, 2)):
        vals = [affine(lambda s: 8*u-(4*s+3)*v) for u,v in CORNERS[h]]
        expected = ((-11,-4), (27,4)) if not h else ((-14,-8),(30,8))
        equal("odd-envelope", (tuple(map(min, zip(*vals))), tuple(map(max, zip(*vals))),
              all(e in vals for e in expected)), (*expected, True))
        r = (8-center*3) % 4
        equal("odd-centers", (r, (-4*center) % 4), ((1, 2)[h], 0))
        for dist, bound in zip((r, 4-r), (tuple(-t for t in expected[0]), expected[1])):
            gaps = tuple(z*dist-y for z,y in zip((15,4), bound))
            equal("odd-first", (min(gaps) >= 0, gaps == (0,0)), (True, h == 1 and dist == 2 and bound == (30,8)))
    equal("odd-value", affine(lambda s: (15+4*s)-1), affine(lambda s: 2*(2*s+7)))
    # Rational first contact on c_3+epsilon*(3,-2) and the exceptional odd index.
    equal("odd-primitive", [gcd(3+4*s,8) for s in range(2)], [1,1])
    equal("odd-integer", affine(lambda s: Q(8-2*(4*s+3)+2,4)), (Q(1),Q(-2)))
    interval((1,7,8,15), 5,22, 7,22)
    # Contact obstruction in the source is discrete.
    cyclic = [min(norm(a*i,14) for a in (1,2,3)) for i in range(14)]
    equal("discrete-contact", (max(cyclic), [i for i,v in enumerate(cyclic) if v==3]), (3,[3,11]))


def parity():
    # A primitive rank-three parametrization spans F_2^3.
    count = 0
    cases = sha256()
    for rows in combinations_with_replacement(range(8), 6):
        if any(all((a & u).bit_count() % 2 == 0 for a in rows) for u in range(1,8)):
            continue
        count += 1
        cases.update(bytes(rows))
        possible = True
        exceptions = 0
        for a,b in combinations(rows, 2):
            if a != b and sum(c in (0,a^b) for c in rows)-int(0 in (a,b)) != 1:
                if a and b or exceptions:
                    possible = False
                    break
                exceptions += 1
        equal("parity-elimination", possible, False)
    equal("spanning-census", count, 1218)
    # Two nonconstant partitions separate some common pair. Reduce to
    # indices witnessing nonconstancy, at most four labels in each partition.
    labels = tuple(product(range(4),repeat=2))
    for row in combinations_with_replacement(labels, 4):
        if len({x for x,y in row}) > 1 and len({y for x,y in row}) > 1:
            cases.update(bytes(sum(row, ())))
            equal("separated-pair", any(a != c and b != d for (a,b),(c,d)
                  in combinations(row,2)), True)

    equal("pattern-binding", cases.hexdigest(), '52177c085c0f3d78133e63e977938cc49fe81c10d54428f32f4d95d9ef4302f5')

def polynomials():
    # Sparse integer polynomial arithmetic for the flag and sequence identities.
    from collections import defaultdict
    def poly(terms):
        z = defaultdict(int)
        for c, word in terms:
            z[''.join(sorted(word))] += c
        return {w:c for w,c in z.items() if c}
    def mul(a,b):
        return [(c*d,x+y) for c,x in a for d,y in b]
    def sub(a,b):
        return poly(a+[(-c,x) for c,x in b])
    equal("rounding", (1-Q(1,4), sum(Q(4,3)**i for i in range(3)),
          (1+Q(4,3))*Q(1,4)), (Q(3,4), Q(37,9), Q(7,12)))
    equal("root-cap", int(4*Q(37,9)), 16)
    m,b,f,u,v = [(1,'M')], [(1,'b')], [(1,'f')], [(1,'u')], [(1,'v')]
    equal("peak-bound", sub(mul(f,m+b),mul(b,f)), poly(mul(f,m)))
    equal("peak-monotone", sub(mul(m+u,m+b),mul(m,m+u+b)), poly(mul(b,u)))
    equal("peak-slope", sub(mul(f,m+b+v),mul(f,m+b)), poly(mul(f,v)))
    equal("peak-gap", sub(mul(f,m+b),mul(f,m)), poly(mul(f,b)))
    k,one = [(1,'k')],[(1,'')]
    four = [(4,'k')]
    equal("even-contact", sub(mul(four,k),mul(k,four+one)), {'k':-1})
    # On 1/4-epsilon <= t <= 1/4 the largest deviation from the integer k
    # after multiplication by 4k is exactly 4k epsilon.
    equal("graph-solve", sub(mul([(4,'k')],one),four+one), {'':-1})
    # With M=Q B+u and B=b+v, (M+b)-Q f b stays positive for f<=1/2.
    q = [(1,'Q')]
    left = mul(q,b+v)+u+b
    equal("dominance", sub(mul([(2,'')],left),mul(q,b)),
          poly([(1,'Qb'),(2,'Qv'),(2,'u'),(2,'b')]))
    # A signed difference is g*w. If g*A+s*N=1 and N*t, g*w.t
    # are integral, then w.t=A*(g*w.t)+s*w.(N*t) is integral.
    eg = [(1,'gA'), (1,'Ns')]
    equal("slice-bezout", sub(mul(eg,[(1,'wx'),(1,'yz')]),
          [(1,'Agwx'),(1,'Agyz'),(1,'swNx'),(1,'syNz')]), {})
    # Equality of two parameter coordinates forms a primitive kernel circle.
    equal("slice-kernel", sub([(1,'ab')], [(1,'ba')]), {})
    # In centered units the two endpoints are z +/- 2*v/d.
    equal("midpoint", sub(mul([(1,'d')],[(1,'R')]),[(2,'vR')]),
          poly(mul([(1,'d'),(-2,'v')],[(1,'R')])))
    # 3-speed parity argument and the two-support threshold.
    equal("half-arcs", (2*Q(1,4),2*(1-2*Q(1,4))), (Q(1,2),Q(1)))
    equal("odd-grid", affine(lambda j: 4*(1+j)-(3+2*j)), (1,2))
    # At t=1/4 or t=1/(4c) the good odd entries can be shifted together.
    equal("half-shift", [norm(2*i+1,4) for i in (0,1)], [1,1])


FLAG_COUNTS = {'parents':3276, 'improper':15678, 'support':53494,
               'grid':344575, 'point':78910, 'graph':136}
FLAG_SHA = "88bfd0fcfefa5aefbfbaf95b544f29ef2129cb27b9391ab287732a6199b7f21b"


def census_check(counts, digest):
    equal("flag-counts", counts, FLAG_COUNTS)
    equal("flag-binding", digest, FLAG_SHA)


def audit():
    HITS.clear()
    cuts.cache_clear()
    triangles()
    families()
    parity()
    polynomials()
    result = verify_box(ROOT.joinpath("witnesses.txt").read_bytes())
    equal("dual-counts", (result["intervals"], result["covers"]), (67878,797767))
    counts, digest = flags()
    census_check(counts, digest)
    return {"box":result, "flags":counts, "transcript":digest}


def guard(hits):
    data = json.dumps(dict(hits), sort_keys=True).encode()
    if sha256(data).hexdigest() != SITE_SHA:
        raise Invalid("execution-counts")


SITE_SHA = "fdc7dc9e8752d3512ac0ba5b1d81f468269b3f2a8be7a141e0d06fdd9e5d7116"


def parse(argv=None):
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument("--check", action="count", default=0)
    args = p.parse_args(argv)
    if args.check > 1:
        p.error("duplicate --check")


def main():
    parse()
    result = audit()
    guard(HITS)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
