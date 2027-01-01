#!/usr/bin/env python3
"""Independent integer audit. Python 3.10 or later.

Reads the pinned CERTIFICATES.json beside this script by default, so the
study folder is self-contained. Pass --upstream-dir DIR to read the
certificate from another checkout instead.

No upstream program is loaded. The spectral route uses a prefix graph, Newton
identities twice, and lexicographic necklace tests. The census route enumerates
a finite box of lattice points and deletes all transient vertices.
An exact dyadic interval is always used for a real comparison.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import argparse
import json
from math import comb, gcd, lcm
from pathlib import Path


STUDY_DIR = Path(__file__).resolve().parent
CERT_NAME = 'CERTIFICATES.json'
UPSTREAM_SUBDIR = Path('studies').joinpath(
    'pisot_clock_lefschetz_defect_and_metallic_rigidity')


def resolve_source(upstream_dir):
    """Locate the pinned certificate without any absolute host path."""
    if upstream_dir is None:
        return STUDY_DIR.joinpath(CERT_NAME)
    base = Path(upstream_dir).resolve()
    direct = base.joinpath(CERT_NAME)
    if direct.is_file():
        return direct
    return base.joinpath(UPSTREAM_SUBDIR).joinpath(CERT_NAME)


S = 1 << 192
AGES = 24


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def same(x, y, detail):
    require(x == y, (detail, x, y))


def exact_quot(a, b):
    q, r = divmod(a, b)
    require(r == 0, (a, b))
    return q


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def powers(a, total):
    b = identity(len(a))
    for _ in range(total):
        b = multiply(b, a)
        yield b


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


class Base:
    """x^d = sum c_i x^i. Coordinates are always in ascending powers."""
    def __init__(self, c):
        self.c, self.d = tuple(c), len(c)
        d = self.d
        require(c[0] != 0 and sum(c) > 1, ('zero root or no bracket', c))
        self.M = [[int(i == j+1) if j < d-1 else c[i] for j in range(d)]
                  for i in range(d)]
        # f(1)<0 and f(1+sum |c_i|)>0. Recover a sign-changing interval.
        lo, hi = S, S*(1+sum(map(abs, c)))
        while hi > lo+1:
            r = (lo+hi)//2
            if r**d > sum(x*r**i*S**(d-i) for i, x in enumerate(c)):
                hi = r
            else:
                lo = r
        self.lo = [lo**i//S**(i-1) for i in range(1, d)]
        self.hi = [-((-hi**i)//S**(i-1)) for i in range(1, d)]
        self.steps = 0
        if d == 1:
            return
        # On the kernel of evaluation at beta, nonconstant coordinates
        # transform by A. Row i, column j of A^n = M^n_ij - beta^j M^n_i0.
        # Its eigenvalues are the other d-1 roots. This also certifies
        # irreducibility, since a monic factor with all roots small is impossible.
        for n, m in enumerate(powers(self.M, 160), 1):
            bounds = [sum(max(abs(v*S-row[0]*t) for t in (l, h))
                          for v, l, h in zip(row[1:], self.lo, self.hi))
                      for row in m[1:]]
            if 4*max(bounds) < S:
                self.steps = n
                break
        require(self.steps, ('no contraction witness', c))

    def floor(self, v):
        a = sum(x*t for x, t in zip(v, self.lo))
        err = sum(abs(x)*(h-l) for x, h, l in zip(v, self.hi, self.lo))
        y = (a-err)//S
        same(y, (a+err)//S, 'ambiguous dyadic comparison')
        return y

    def times_beta(self, u):
        return [v + u[-1]*c for c, v in zip(self.c, [0]+list(u[:-1]))]

    def expansion(self):
        x, seen, digits = (1,)+(0,)*(self.d-1), {}, []
        while x not in seen:
            seen[x] = len(digits)
            t, *v = self.times_beta(x)
            a = t+self.floor(v)-int(not any(v))
            digits.append(a)
            x = (t-a, *v)
        return digits, seen[x]

    def bounds(self, blocks=6):
        # Periodic v/q = sum_{j>=0} A^j e_1 x_{-1-j}, 0 <= x < 1.
        # Bound residual blocks by ||A^steps||_inf < 1/4.
        d, k = self.d-1, self.steps
        lower, upper = [0]*d, [0]*d
        a, b = [0, 1]+[0]*(d-1), [1]+[0]*d
        tail = 0
        for j in range((blocks+1)*k):
            h = 0
            for i in range(d):
                p, r = a[i+1]*S-b[i+1]*self.lo[0], a[i+1]*S-b[i+1]*self.hi[0]
                if j < blocks*k:
                    lower[i] += min(0, p, r)
                    upper[i] += max(0, p, r)
                else:
                    h = max(h, abs(p), abs(r))
            tail += h
            a, b = self.times_beta(a), self.times_beta(b)
        tail = (4*tail+2)//3
        return [(l-tail, h+tail) for l, h in zip(lower, upper)]


def gaps(b, expected):
    # A positive gap has coordinates (-floor(v),v). Multiplication by
    # beta modulo 1 and possible reversal give two successor candidates.
    # Count the graph surviving deletion of sinks and sources.
    radius = [(h-l)//S for l, h in b.bounds()]
    require(len(expected['bounds']) == len(radius) and
            all(r < h <= r+2 for h, r in zip(expected['bounds'], radius)),
            'unsafe or excessively loose gap box')
    edges = {}
    for v in product(*(range(-r, r+1) for r in radius)):
        if any(v):
            w = tuple(b.times_beta([-b.floor(v), *v])[1:])
            edges[v] = {w, tuple(-j for j in w)}
    alive = set(edges)
    while True:
        nxt = alive.intersection(z for v in alive for z in edges[v])
        nxt = {v for v in nxt if edges[v] & nxt}
        if nxt == alive:
            break
        alive = nxt
    same(len(alive), expected['positive_gaps'], 'gap graph')


def census(b, q):
    """A full finite directed graph on all candidate periodic states."""
    c, d = b.c, b.d
    require(abs(c[0]) == 1 and q >= 1, 'unit and positive modulus required')
    spans = [range(-((-q*l)//S), q*h//S+1) for l, h in b.bounds()]
    # v indexes one block of q states (t,v) with t+floor(v) in [0,q).
    # At the next step, v' is determined, t' is c_0 v_last modulo q.
    box = list(product(*spans))
    rows = {v: (i*q, b.floor(v)) for i, v in enumerate(box)}
    next_id = []
    for v, (_, f) in rows.items():
        u, i, *tail = b.times_beta([-f, *v])
        for j in range(i, i+q):
            dest = rows.get((j, *tail))
            next_id.append(-1 if dest is None else dest[0]+(dest[1]+u)%q)

    # Mark each forward orbit with its starting index. A repeat in the
    # current orbit identifies its cycle. Earlier orbits are never revisited.
    from array import array
    seen = array('i', [-1])*len(next_id)
    states, classes, fibres = Counter(), Counter(), Counter()
    for i in range(len(next_id)):
        if seen[i] != -1:
            continue
        j = i
        while j != -1 and seen[j] == -1:
            seen[j] = i
            j = next_id[j]
        if j == -1 or seen[j] != i:
            continue
        start, length = j, 0
        while True:
            k, r = divmod(j, q)
            v = box[k]
            u = r-rows[v][1]
            fibres[tuple(t%q for t in (u, *v))] += 1
            length += 1
            j = next_id[j]
            if j == start:
                break
        states[length] += 1
    same(len(fibres), q**d, 'surjectivity')
    primitive, pool = Counter(), set(fibres)
    while pool:
        u = next(iter(pool))
        n, y = 0, u
        while True:
            pool.remove(y)
            same(fibres[y], fibres[u], 'fibre transport')
            if fibres[y] > 1:
                primitive[q//gcd(q, *y)] += fibres[y]-1
            n += 1
            y = tuple(x%q for x in b.times_beta(y))
            if y == u:
                break
        classes[n] += 1
    return dict(P=sum(fibres.values()), fibres=hist(Counter(fibres.values())),
                class_cycles=hist(classes), state_cycles=hist(states),
                primitive_defect=hist(primitive))


def hist(counter):
    return [[k, v] for k, v in sorted(counter.items()) if v]


def newton(traces):
    """Coefficients of det(I-zX) from tr(X^j)."""
    f = [1]
    for j in range(1, len(traces)+1):
        f.append(exact_quot(-sum(a*t for a, t in zip(reversed(f), traces)), j))
    return f


def poly(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i+j] += u*v
    return r


def inverse_column(m):
    """Solve (M^n-I)u=e_0 over Q. The denominator is the least saturated q."""
    d = len(m)
    a = [[Fraction(x-int(i == j)) for j, x in enumerate(row)]
         + [Fraction(int(i == 0))] for i, row in enumerate(m)]
    for j in range(d):
        i = next(i for i in range(j, d) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [Fraction(t, a[j][j]) for t in a[j]]
        for i in range(d):
            if i != j:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    q = lcm(*(row[-1].denominator for row in a))
    return q, [int(row[-1]*q) for row in a]


def subgroup(keys, q):
    # Start with 0. Every new generator translates the old subgroup
    # by successive multiples until a coset repeats.
    zero = (0,)*len(next(iter(keys)))
    group = {zero}
    for v in keys:
        if v not in group:
            old, u = tuple(group), v
            while u not in group:
                for t in old:
                    w = tuple((a+b)%q for a, b in zip(t, u))
                    if w not in keys:
                        return False
                    group.add(w)
                u = tuple((a+b)%q for a, b in zip(u, v))
    return zero in keys


def necklaces(n, k):
    """Lexicographically maximal representatives with their orbit size."""
    w = [k-1]*(n+1)

    def step(i, period):
        if i > n:
            if n%period == 0:
                yield tuple(w[1:]), period
            return
        w[i] = w[i-period]
        yield from step(i+1, period)
        for t in range(w[i-period]-1, -1, -1):
            w[i] = t
            yield from step(i+1, i)
    yield from step(1, 1)


def word_test(b, n, digits, pre, norm, denominator, fixed, expected):
    # Compare the largest rotation against d*. Once m+n+p digits
    # agree the two tails agree forever by the Fine-Wilf lemma.
    p = len(digits)-pre
    cutoff = pre+n+p
    boundary = tuple((digits[:pre]+digits[pre:]*(n//p+2))[:cutoff])
    q, u = denominator
    counts, tested = Counter(), 0
    k = digits[0]+1
    for w, orbit in necklaces(n, k):
        tested += orbit
        if (w*(cutoff//n+1))[:cutoff] >= boundary:
            continue
        a = [0]*b.d
        for t in w:
            a = [x+t*y for x, y in zip(b.times_beta(a), u)]
        for _ in range(orbit):
            counts[tuple(z%q for z in a)] += 1
            a = b.times_beta(a)
    same(tested, k**n, 'necklace coverage')
    same(sum(counts.values()), fixed, 'word count')
    h = Counter(counts.values())
    h[0] = norm-len(counts)
    require(h[0] >= 0, 'negative number of empty classes')
    check = subgroup(counts, q)
    same(dict(hist=hist(h), image_is_subgroup=check if len(counts) <= 400 else None),
         expected, ('necklace fibres', b.c, n))


def prefix_counts(digits, pre):
    # One tight edge advances to the next prefix, loose digits reset to 0.
    # Remove the single all-tight periodic orbit.
    p = len(digits)-pre
    graph = [[0]*len(digits) for _ in digits]
    for i, x in enumerate(digits):
        graph[i][0] = x
        graph[i][i+1 if i+1 < len(digits) else pre] += 1
    return [trace(m)-p*int(n%p == 0) for n, m in enumerate(powers(graph, AGES), 1)]


def spectral(b, row=None):
    digits, pre = b.expansion()
    d, p = b.d, len(digits)-pre
    fixed = prefix_counts(digits, pre)
    parry = [1]+[-t for t in digits]
    for i in range(pre+1):
        parry[i+p] -= 1 if i == 0 else -digits[i-1]
    f = [1]+[-t for t in reversed(b.c)]
    g = []
    for i in range(len(parry)-d):
        g.append(parry[i]-sum(a*t for a, t in zip(reversed(g), f[1:])))
    same(poly(f, g), parry, 'factorization')
    while g[-1] == 0:
        g.pop()
    matrices = list(powers(b.M, AGES*d))
    traces = [trace(m) for m in matrices]
    chars = [newton(traces[n-1:n*d:n]) for n in range(1, AGES+1)]
    same(chars[0], f, 'characteristic polynomial')
    norm = [-sum(t) for t in chars]
    require(min(norm) > 0, 'sign of det(I-M^n)')
    exterior = []
    top, bot = [1]*p, g
    for k in range(2, d+1):
        count = comb(d, k)
        require(count <= AGES, 'insufficient exterior traces')
        ext = newton([(-1)**k*t[k] for t in chars[:count]])
        exterior.append(ext)
        if k%2:
            top = poly(top, ext)
        else:
            bot = poly(bot, ext)
    e = [x-y for x, y in zip(fixed, norm)]
    # E_n is the logarithmic derivative data. Rebuild Z as exp(sum E_n z^n/n).
    z = [1]
    for n in range(1, AGES+1):
        z.append(exact_quot(sum(a*t for a, t in zip(reversed(z), e)), n))
    same(poly(z, bot)[:AGES+1], (top+[0]*AGES)[:AGES+1], 'defect zeta')
    if d == 1:
        same(e, [0]*AGES, 'integer')
    elif d == 2:
        # Norm +b gives d*=(a-1)(a-1-b)^infty.
        # Norm -b gives d*=(a,b-1)^infty.
        x = -b.c[0]
        same(e, [x**n-int(x < 0)*(-1)**n for n in range(1, AGES+1)], 'quadratic')
    if row is not None:
        predicted = dict(label=row['label'], c=list(b.c), G1=g, norm=norm, fixed=fixed,
                         E=e, exterior=exterior, pre=pre, per=p, contraction_steps=b.steps,
                         dstar=''.join(map(str, digits)), words=row['words'])
        same(predicted, row, 'spectral')
        den = [inverse_column(m) for m in matrices[:AGES]]
        lengths = [n for n in range(1, AGES+1) if (digits[0]+1)**n <= 70000]
        same(set(row['words']), set(map(str, lengths)), 'word coverage')
        for n in lengths:
            word_test(b, n, digits, pre, norm[n-1], den[n-1], fixed[n-1], row['words'][str(n)])
        return [q for q, u in den]
    return e


def forbidden(token):
    raise ValueError(('forbidden JSON number', token))


def unique(pairs):
    result = dict(pairs)
    same(len(result), len(pairs), 'duplicate key')
    return result


def strict_types(x):
    if isinstance(x, dict):
        for k, v in x.items():
            if k == 'image_is_subgroup':
                require(v is None or type(v) is bool, ('subgroup flag', v))
            else:
                strict_types(v)
    elif isinstance(x, list):
        for v in x:
            strict_types(v)
    else:
        require(type(x) in (str, int), ('unexpected JSON value', x))


def decode(raw):
    x = json.loads(raw, object_pairs_hook=unique, parse_float=forbidden,
                   parse_constant=forbidden)
    strict_types(x)
    return x


def schedule():
    # The inputs are pinned independently so omissions are detected.
    data = {}
    def add(label, c, last=0, *extra):
        data[label] = (c, [*range(1, last+1), *extra])
    for n in (2, 3, 10):
        add('integer '+str(n), (n,))
    for m, q in enumerate((16, 12, 10, 10, 0, 0), 1):
        add(f'metallic m={m}', (1, m), q, *((18, 24) if m == 1 else ()))
    for m, q in enumerate((12, 10, 8, 0), 3):
        add(f'norm+1 m={m}', (-1, m), q)
    add('nonunit x^2=2x+2', (2, 2))
    add('nonunit x^2=4x-2', (-2, 4))
    add('tribonacci', (1, 1, 1), 16, 22, 28)
    add('plastic x^3=x+1', (1, 1, 0), 12, 19)
    add('x^3=x^2+1', (1, 0, 1), 11)
    add('x^3=3x^2-1', (-1, 0, 3), 8)
    add('x^3=2x^2+x-1', (-1, 1, 2), 8, 13)
    add('x^3=2x^2+1', (1, 0, 2), 6)
    add('x^3=x^2+2x+1', (1, 2, 1), 6)
    add('x^3=2x^2+x+1', (1, 1, 2), 6)
    add('nonunit x^3=2x^2+2', (2, 0, 2))
    add('tetranacci', (1,)*4, 5)
    add('x^4=x^3+1', (1, 0, 0, 1), 5)
    add('x^4=2x^3+1', (1, 0, 0, 2))
    add('pentanacci', (1,)*5)
    add('hexanacci', (1,)*6)
    return data


def returns(r, n):
    return sum(k*f for k, f in r if n%k == 0)


def compare_census(b, item, row, least, moduli):
    gaps(b, item)
    same(set(item), {'bounds', 'positive_gaps', 'census'}, 'census fields')
    same(set(item['census']), set(map(str, moduli)), 'census schedule')
    primitive, pairs = {}, 0
    for q in moduli:
        r = census(b, q)
        same(r, item['census'][str(q)], (b.c, q))
        delta = r['P']-q**b.d
        order = dict(r['primitive_defect'])
        for k in range(1, q+1):
            if q%k == 0:
                same(primitive.setdefault(k, order.get(k, 0)), order.get(k, 0), 'order')
        same(sum(order.values()), delta, 'divisor sum')
        for n, e in enumerate(least, 1):
            f, k = (returns(r[t], n) for t in ('state_cycles', 'class_cycles'))
            require(abs(f-k) <= delta, 'return bound')
            same(q%e == 0, k == row['norm'][n-1], 'saturation')
            if q%e == 0:
                pairs += 1
                same((f, f-k), (row['fixed'][n-1], row['E'][n-1]), 'saturated identity')
            if b.d == 2:
                same((delta, f-k), (int(b.c[0] < 0),)*2, 'quadratic return')
            if b.c[0] == 1 and b.d == 2:
                u, v = 0, 1
                for _ in range(n):
                    u, v = v, u+b.c[1]*v
                # U_{n-1}=v-mu. The second Smith factor is determinant / first.
                g = gcd(u, v-b.c[1]*u-1)
                same(k, gcd(q, g)*gcd(q, exact_quot(row['norm'][n-1], g)), 'return grid')
                if b.c == (1, 1) and n == 24:
                    same(g, 144, 'golden grid')
    return pairs


def plastic_test(b, row, least):
    # Question 3. Equal least moduli for two ages do not imply equal |E|.
    for n, q, e, double, surplus in ((11, 23, 0, -44, 44), (12, 35, -4, -20, 220)):
        same((least[n-1], least[2*n-1]), (q, q), 'least modulus')
        same((row['E'][n-1], row['E'][2*n-1]), (e, double), 'signed pair')
        r = census(b, q)
        delta = r['P']-q**3
        same(delta, surplus, 'plastic surplus')
        require(delta >= abs(double) > abs(e), 'failure of equality')
        for t in (n, 2*n):
            same(returns(r['state_cycles'], t), row['fixed'][t-1], 'plastic F')
            same(returns(r['class_cycles'], t), row['norm'][t-1], 'plastic K')
        print(f"plastic n={n},{2*n} least_q={q} E={e},{double} P={r['P']} "
              f"Delta={delta} primitive={r['primitive_defect']} fibres={r['fibres']}")


def witnesses():
    def orbit(b, q, point, length):
        u = point
        result = []
        for _ in range(length):
            t, *v = u
            require(0 <= t+b.floor(v) < q, 'state interval')
            result.append(u)
            a, *w = b.times_beta(u)
            u = (a-q*((a+b.floor(w))//q), *w)
        same(u, point, 'cycle closure')
        same(len(set(result)), length, 'least period')
        return result
    orbit(Base((-1, 0, 3)), 1, (-2, -2, 1), 1)
    p = orbit(Base((1, 1, 0)), 5, (1, -1, 2), 8)
    same(p[4], (1, 4, -3), 'exchange')
    same(len({tuple(v%5 for v in x) for x in p}), 4, 'class period')
    # Subtract 1 from the representative (beta^2-1)/2 to enter [0,1).
    t = orbit(Base((1, 1, 1)), 2, (-3, 0, 1), 3)
    same(len({tuple(v%2 for v in x) for x in t}), 1, 'fixed class')


def tables(rows, units):
    """Check the thirteen saturation rows as printed, plus section 7."""
    tri, pla = 'tribonacci', 'plastic x^3=x+1'
    cubic, quartic = 'x^3=x^2+1', 'x^4=x^3+1'
    table = [
        (tri, 3, 2, 2, 2, 2), (tri, 4, 16, 4, -5, 6),
        (tri, 6, 28, 14, 8, 8), (tri, 10, 484, 22, -41, 42),
        (pla, 4, 5, 5, -4, 4), (pla, 9, 19, 19, -9, 9),
        (pla, 13, 27, 3, 13, 13), (pla, 14, 64, 4, -14, 14),
        (cubic, 5, 11, 11, -5, 5), (cubic, 7, 8, 2, 7, 7),
        ('x^3=3x^2-1', 2, 3, 3, 5, 5), ('tetranacci', 4, 3, 3, 8, 8),
        (quartic, 5, 1, 1, 5, 5),
    ]

    def delta(label, q):
        return units[label]['census'][str(q)]['P']-q**len(rows[label]['c'])

    for label, n, norm, q, e, surplus in table:
        s, r = rows[label], units[label]['census'][str(q)]
        same((s['norm'][n-1], s['E'][n-1], delta(label, q)), (norm, e, surplus), 'table')
        same(returns(r['class_cycles'], n), norm, 'table saturation')
    same(sum(abs(e) == surplus for *_, e, surplus in table), 11, 'sharp rows')
    same(rows[tri]['words']['4']['hist'], [[0, 5], [1, 11]], 'non-subgroup witness')
    for label, q, v in ((pla, 3, 13), (pla, 4, 14), (pla, 5, 4), (pla, 19, 9),
                        (tri, 14, 6), (tri, 7, 0)):
        primitive = dict(units[label]['census'][str(q)]['primitive_defect'])
        same(primitive.get(q, 0), v, 'primitive example')
    require(delta(tri, 11) > 0, 'prime example')
    for label, q, v in (('x^3=3x^2-1', 1, 1), ('x^3=2x^2+x-1', 13, 170),
                        (cubic, 9, 58), (quartic, 4, 155)):
        same(delta(label, q), v, 'surplus example')
    for label, disc in ((tri, -44), (pla, -23)):
        c, b, a = (-x for x in rows[label]['c'])
        same(a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c, disc, 'discriminant')
    print("section_6_saturation_rows=13 sharp=11 section_7_finite_witnesses=PASS")


def stress():
    # Both signs of quadratic norm, including the minimal admissible trace.
    cases = [(i,) for i in range(2, 21)]
    for k in range(1, 13):
        for r in range(4):
            cases.extend(((k, k+r), (-k, k+2+r)))
    cases.extend((x, 0, m) for x in (2, -2) for m in range(3, 9) if m+x > 1)
    for c in cases:
        b = Base(c)
        e = spectral(b)
        same(not any(e), len(c) == 1 or (len(c) == 2 and c[0] == 1), ('rigidity', c))
        if len(c) == 3:
            digits, pre = b.expansion()
            same(pre, 2 if c[0] < 0 else 0, ('non-simple', c, digits))
    print(f"stress={len(cases)} integer=19 quadratic=96 cubic_nonunit=11 ages={AGES}")


def mutants(rows):
    # Each mutated object goes to the same semantic check as its source.
    from copy import deepcopy
    killed = []

    def reject(tag, operation):
        try:
            operation()
        except ValueError:
            killed.append(tag)
            return
        raise ValueError(('surviving mutant', tag))

    for tag, raw in (('bool-count', '{"P":true}'), ('integer-flag', '{"image_is_subgroup":1}'),
                     ('duplicate', '{"P":1,"P":1}'), ('numeric-exponent', '[1e0]'), ('NaN', '[NaN]')):
        reject(tag, lambda: decode(raw))
    for tag, c in (('base-one', (1,)), ('reducible-integer', (0, 3)),
                   ('unit-circle', (3, 2)), ('two-expanding', (-4, 4, 3))):
        reject(tag, lambda: Base(c))
    for tag, label, key, i, delta in (
            ('signed-norm', 'tribonacci', 'norm', 0, -4),
            ('omit-period', 'tribonacci', 'fixed', 2, 3),
            ('absolute-E', 'tribonacci', 'E', 3, 10),
            ('wrong-cofactor', 'plastic x^3=x+1', 'G1', 1, 1),
            ('norm-minus-one', 'x^3=3x^2-1', 'E', 0, -1),
            ('false-metallic', 'norm+1 m=3', 'E', 0, -1),
            ('endpoint', 'integer 2', 'fixed', 0, 1)):
        row = deepcopy(rows[label])
        row[key][i] += delta
        reject(tag, lambda: spectral(Base(row['c']), row))
    row = deepcopy(rows['tribonacci'])
    row['words']['4']['image_is_subgroup'] = True
    reject('subgroup', lambda: spectral(Base(row['c']), row))
    row = deepcopy(rows['x^3=2x^2+x-1'])
    row['pre'] = 0
    reject('simple-only', lambda: spectral(Base(row['c']), row))
    r = census(Base((1, 1, 1)), 4)
    r['P'] -= 1
    reject('surplus', lambda: same(census(Base((1, 1, 1)), 4), r, 'census mutant'))
    reject('nonunit-clock', lambda: census(Base((2, 2)), 2))
    print(f"mutants killed={len(killed)} " + ','.join(killed))


def main(argv=None):
    from hashlib import sha256
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-dir', default=None,
                        help='directory holding CERTIFICATES.json, or a '
                             'checkout with the upstream studies/ layout')
    args = parser.parse_args(argv)
    raw = resolve_source(args.upstream_dir).read_bytes()
    obj = decode(raw)
    same(set(obj), {'spectral', 'census'}, 'top-level keys')
    plan = schedule()
    same([s['label'] for s in obj['spectral']], list(plan), 'spectral labels')
    rows = {s['label']: s for s in obj['spectral']}
    same(set(obj['census']), {k for k, (_, qs) in plan.items() if qs}, 'unit labels')
    count, pairs, lengths = 0, 0, 0
    for label, (c, qs) in plan.items():
        row = rows[label]
        b = Base(c)
        least = spectral(b, row)
        lengths += len(row['words'])
        if qs:
            pairs += compare_census(b, obj['census'][label], row, least, qs)
            count += len(qs)
        if c == (1, 1, 0):
            plastic_test(b, row, least)
    same((len(rows), len(obj['census']), count, pairs), (29, 17, 167, 327), 'coverage')
    # Pin incidental choices such as the precise slack of the gap boxes.
    # Their mathematical safety was checked directly above.
    same(sha256(raw).hexdigest(),
         '7026f998daba7b4a4ac2b859d2e46543f1f616df90aa6078d24466ef6a690eec',
         'certificate provenance')
    print(f"spectral={len(rows)} ages={AGES} word_histograms={lengths} "
          f"units={len(obj['census'])} moduli={count} saturated={pairs}")
    witnesses()
    tables(rows, obj['census'])
    stress()
    mutants(rows)
    print("PASS independent exact Pisot clock audit")


if __name__ == '__main__':
    main()
