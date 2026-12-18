"""Finite Property B certificates. See contacts.md for the two probability bounds."""

import json
from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt, lcm


# Numbers of edges to exclude. The resulting lower bounds are one larger.
EXCLUDE = ((5, 32), (6, 66), (7, 134), (8, 275), (9, 564))
SCALE = 10**10


def ceiling(x):
    return -(-x.numerator // x.denominator)


def gamma_floor(n, m, v):
    """Least feasible ordered singleton count, or m(m-1)+1 if impossible."""
    w = n - 1
    tail = comb(v - n, w)
    target = v * comb(v - 1, w) * tail
    terms = []
    for k in range(v):
        left, right = comb(k, w), comb(v - 1 - k, w)
        terms.append((n * m * min(left, right) * tail, left * right))

    lo, hi = 0, m * (m - 1) + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if sum(min(c, mid * p) for c, p in terms) < target:
            lo = mid
        else:
            hi = mid
    return hi


def multiply(f, g):
    result = [0] * (len(f) + len(g) - 1)
    for j, b in enumerate(g):
        if b:
            for i, a in enumerate(f):
                result[i + j] += a * b
    return result


def integral(f):
    """Integrate over [0,1]. Group denominators to keep intermediate lcms small."""
    total = Q(0)
    for j in range(0, len(f), 32):
        block = f[j:j + 32]
        den = lcm(*range(j + 1, j + len(block) + 1))
        num = sum(a * (den // i) for i, a in enumerate(block, j + 1))
        total += Q(num, den)
    return total


def reflect(f):
    return [(-1)**i * sum(a * comb(j, i) for j, a in enumerate(f) if j >= i)
            for i in range(len(f))]


def block(w, kind):
    """Return the no-left and neither-side polynomials for one component."""
    left = [0] * (3 * w - 1)
    left[w] = {'single': 1, 'pair': 2, 'star': 3, 'path': 3}[kind]
    if kind == 'pair':
        left[2*w - 1] = -1
    if kind in ('star', 'path'):
        left[2*w - 1] = -3 if kind == 'star' else -2
        left[2*w] = 0 if kind == 'star' else -1
        left[3*w - 2] = 1
    while left[-1] == 0:
        left.pop()
    avoid = [-a for a in left]
    avoid[0] += 1
    neither = [a - b for a, b in zip(avoid, reflect(left))]
    if kind == 'path':
        for j in range(w + 1):
            neither[w + j] += 2 * (-1)**j * comb(w, j)
    return avoid, neither


@cache
def singles(w, m):
    # Integral of (1-x^w)^d follows by integration by parts.
    _, step = block(w, 'single')
    joint, marginal = [1], Q(1)
    values = [Q(0)]
    for d in range(1, m + 1):
        joint = multiply(joint, step)
        marginal *= Q(w * d, w * d + 1)
        values.append(1 - 2 * marginal + integral(joint))
    return tuple(values)


@cache
def grouped(w, stars, paths, pairs, isolated):
    a, b = [1], [1]
    for kind, count in (('star', stars), ('path', paths),
                        ('pair', pairs), ('single', isolated)):
        left, both = block(w, kind)
        for _ in range(count):
            a, b = multiply(a, left), multiply(b, both)
    return 1 - 2 * integral(a) + integral(b)


def link_bound(n, m, v, d, mode):
    w = n - 1
    if mode == 'singles':
        return singles(w, m)[d]
    packing = (v - 1) // w
    if mode == 'pairs':
        t = max(0, (d - packing + 1) // 2)
        return grouped(w, 0, 0, t, d - 2*t)
    bounds = []
    for triples in range(d // 3 + 1):
        remaining = d - 3 * triples
        t = max(0, remaining - packing)
        if 2 * t <= remaining:
            for stars in range(triples + 1):
                bounds.append(grouped(w, stars, triples - stars, t, remaining - 2*t))
    return max(bounds)


def majorant(values, excess, budget):
    """Find a rational upper quadratic via the upper hull of the secant slopes."""
    c = values[0]
    hull = []
    for j, p in enumerate(values[1:], 1):
        x, y = j - 1, Q(p - c, j)
        while len(hull) > 1:
            u, s = hull[-2]
            z, t = hull[-1]
            if (y - t) * (z - u) < (t - s) * (x - z):
                break
            hull.pop()
        hull.append((x, y))
    b = 0
    for (u, s), (z, t) in zip(hull, hull[1:]):
        if t <= s:
            break
        if z * excess >= budget:
            b = ceiling((t - s) / (z - u))
            break
    a = max((ceiling(y) - b * x for x, y in hull), default=0)
    return a, b, c


def row(n, m, v):
    d0 = (v + n - 3) // (n - 1)
    excess = m * n - v * d0
    if excess < 0:
        return {'v': v, 'mode': 'degree'}, 1
    g = gamma_floor(n, m, v)
    data = {'v': v, 'gamma': g}
    if g > m * (m - 1):
        return dict(data, mode='order'), 1
    moment = (n - 1) * m * (m - 1) - (n - 2) * g
    budget = moment - v * d0 * (d0 - 1) - 2 * d0 * excess
    if budget < 0:
        return dict(data, mode='moment'), 1
    if (n, v) == (5, 21):
        mode = 'triples'
    elif n == 6 or (n, v) == (5, 20):
        mode = 'pairs'
    else:
        mode = 'singles'

    values = []
    for j in range(min(m - d0, excess) + 1):
        if j * (j - 1) > budget:
            break
        values.append(ceiling(SCALE * link_bound(n, m, v, d0 + j, mode)))
    a, b, c = majorant(values, excess, budget)
    for j, p in enumerate(values):
        if p > c + j * a + j * (j - 1) * b:
            raise ValueError(f'bad majorant at n={n}, v={v}, j={j}')
    total = v * c + a * excess + b * budget
    if b < 0 or total >= SCALE:
        raise ValueError(f'no separation at n={n}, v={v}, scaled total={total}')
    data.update(mode=mode, a=str(Q(a, SCALE)), b=str(Q(b, SCALE)),
                c=str(Q(c, SCALE)), bound=str(Q(total, SCALE)))
    return data, len(values) + 2


def build():
    result, checks = {}, 0
    for n, m in EXCLUDE:
        last = (1 + isqrt(1 + 4 * m * n * (n - 1))) // 2
        rows = []
        for v in range(2 * n - 1, last + 1):
            witness, count = row(n, m, v)
            rows.append(witness)
            checks += count
        result[str(n)] = {'m': m, 'rows': rows}
    # This integer profile defeats the pair relaxation but is excluded by triples.
    profile = [5] * 13 + [11] + [12] * 7
    mass = sum(link_bound(5, 32, 21, d, 'pairs') for d in profile)
    if (len(profile) != 21 or sum(profile) != 160 or gamma_floor(5, 32, 21) > 880
            or sum(d * (d - 1) for d in profile) > 4 * 32 * 31 - 3 * 880
            or mass != Q(27395150703507599, 27382523717448900) or mass <= 1):
        raise ValueError('pair relaxation witness failed')
    checks += 1
    return result, checks


def make_certificate():
    return build()[0]


def verify(certificate):
    expected, checks = build()
    if json.dumps(certificate, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError('Property B certificate differs from the recomputed dual')
    return checks
