"""Exact column-moment obstructions for one restricted family of block Grams."""
from collections import Counter
from csv import DictReader
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, lcm
from pathlib import Path


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def feasible(profiles, target):
    # Phase I simplex with integer rows. Reject only with a directly checked separator.
    d, n = len(target), len(profiles)
    signs = [1 if t >= 0 else -1 for t in target]
    rows = []
    for i, sign in enumerate(signs):
        unit = [int(j == i) for j in range(d)]
        rows.append([p[i]*sign for p in profiles] + unit + unit + [abs(target[i])])
    basis = list(range(n, n+d))
    cost = [sum(col) for col in zip(*rows)]
    cost[n:n+d] = [0]*d
    rows.append(cost)
    while rows[-1][-1]:
        j = next((k for k, a in enumerate(rows[-1][:n+d]) if a > 0), -1)
        if j < 0:
            vec = [s*q for s, q in zip(signs, rows[-1][n+d:-1])]
            if dot(vec, target) <= 0 or any(dot(vec, p) > 0 for p in profiles):
                raise ArithmeticError("unverified separation")
            return False
        i = min((k for k in range(d) if rows[k][j] > 0),
                key=lambda k: (Fraction(rows[k][-1], rows[k][j]), basis[k]))
        basis[i] = j
        a = rows[i]
        for k, b in enumerate(rows):
            if i != k and b[j]:
                row = [a[j]*x - b[j]*y for x, y in zip(b, a)]
                g = gcd(*row) or 1
                rows[k] = [x//g for x in row]
    return True


@cache
def moments(m, count):
    if count == 0:
        return [(0, 0)]
    return sorted({(s+j, t+j*j) for s, t in moments(m, count-1)
                   for j in range(-m, m+1, 2)})


def test(n, parts, a, u, v):
    groups = sorted(Counter(parts).items())
    if any(a+v*m <= 0 and r >= 2 for m, r in groups):
        return 'nonpositive'  # difference of two equal block indicators
    if any(a+v*m <= 0 for m, _ in groups):
        return 'unresolved'
    scale = lcm(*(a+m*v for m, _ in groups))
    den = [scale//(a+m*v) for m, _ in groups]
    f = scale + u*sum(m*r*p for (m, r), p in zip(groups, den))
    profiles = []

    def visit(i, x, y, z):
        if i == len(groups):
            # c^T G^{-1} c = 1 with denominators cleared
            if ((n-a)*scale-v*y)*f == a*u*x*x:
                profiles.append([1] + [t for s, t in z]
                                + [s*w for j, (s, t) in enumerate(z) for w, _ in z[:j+1]])
            return
        for s, t in moments(*groups[i]):
            if i or s >= 0:  # global negation leaves the entire profile invariant
                visit(i+1, x+s*den[i], y+t*den[i], z+[(s, t)])
    visit(0, 0, 0, [])
    if not profiles:
        return 'empty'
    target = ([n] + [m*r*(a+(v+u)*m) for m, r in groups]
              + [m*r*(a+v*m)*(j == k) + u*m*r*b*h
                 for j, (m, r) in enumerate(groups) for k, (b, h) in enumerate(groups[:j+1])])
    for i, value in enumerate(target):
        if min(p[i] for p in profiles)*n > value or max(p[i] for p in profiles)*n < value:
            return 'range'
    if not feasible(profiles, target):
        return 'separator'
    if n == 45:
        if (groups != [(2, 21), (3, 1)] or (u, v) != (1, -4)
                or sorted(profiles) != sorted([[1, 36, 1, 36, 6, 1], [1, 84, 9, 324, 54, 9],
                                               [1, 36, 9, 196, -42, 9]])
                or target != [45, 1764, 117, 3444, 126, 117]):
            raise ArithmeticError("unexpected order-45 profile")
        return 'see_BLOCKS.md'
    return 'unresolved'


def enumerate_blocks(n, best, u, v):
    a = n-u-v

    def gram(left, parts, prod, total):
        if not left:
            g = a**(n-len(parts))*(prod + u*total)
            if g > best**2 and g % (1 << (2*n-2)) == 0 and isqrt(g)**2 == g:
                yield parts, test(n, parts, a, u, v)
            return
        for m in range(parts[-1] if parts else 1, left+1):
            f = a+v*m
            yield from gram(left-m, parts+[m], prod*f, total*f+m*prod)

    yield from gram(n, [], 1, 0)


if __name__ == '__main__':
    with Path(__file__).with_name('records.csv').open() as stream:
        records = {int(r['n']): int(r['best']) for r in DictReader(stream)}
    print('n,v,square,nonpositive,empty,range,separator,see_BLOCKS.md,unresolved')
    for n in [23, 27, 29, 31, 33, 35, 39, 43, 45]:
        u = 1 if n % 4 == 1 else -1
        for v in ([-4, 4] if u == 1 else [4]):
            stats = Counter(code for parts, code in enumerate_blocks(n, records[n], u, v))
            print(n, v, sum(stats.values()), *(stats[k] for k in
                  ['nonpositive', 'empty', 'range', 'separator', 'see_BLOCKS.md', 'unresolved']),
                  sep=',')
