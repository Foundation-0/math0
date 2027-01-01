"""Exact higher-sum covers, radix multiplicities and separation estimates."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def rows(filename):
    groups = {}
    for line in Path(__file__).with_name(filename).read_text(encoding='ascii').splitlines():
        k, m, *ps = map(int, line.split())
        require(ps and len(set(ps)) == len(ps), (k, m))
        groups.setdefault(k, []).append((m, ps))
    return groups


def prime(x):
    return x >= 2 and all(x % j for j in range(2, isqrt(x)+1))


def membership(k, p, m):
    require(p > 3 and prime(p) and pow(12, m, p) == 1, (p, m))
    # Find a generator of the full image of the power map.
    d = (p-1)//gcd(k, p-1)
    factors = []
    left, f = d, 2
    while f*f <= left:
        if left % f == 0:
            factors.append(f)
            while left % f == 0:
                left //= f
        f += 1
    if left > 1:
        factors.append(left)
    for x in range(1, p):
        generator = pow(x, k, p)
        if all(pow(generator, d//r, p) != 1 for r in factors):
            break
    admissible = bytearray(p)
    admissible[0] = 1
    y = 1
    for _ in range(d):
        admissible[y] = 1
        y = y*generator % p
    require(y == 1 and admissible.count(1) == d+1, (p, d))
    return admissible


def refine(k, old, m, ps, parents):
    require(old < m and m % old == 0, (old, m))
    steps = {i: range(i, m, old) for row in parents for i in row}
    lifted = {a for choices in steps.values() for a in choices}
    tests = [(p, membership(k, p, m), {i: pow(12, i, p) for i in lifted}) for p in ps]
    result = set()
    for row in parents:
        if old == 1:
            tuples = combinations_with_replacement(range(m), len(row))
        else:
            tuples = product(*(steps[i] for i in row))
        for t in tuples:
            for p, mask, values in tests:
                if len(t) == 4:
                    a, b, c, d = t
                    z = 1+values[a]+values[b]+values[c]+values[d]
                else:
                    a, b, c, d, e = t
                    z = 1+values[a]+values[b]+values[c]+values[d]+values[e]
                if not mask[z % p]:
                    break
            else:
                result.add(tuple(sorted(t)))
    return result


def exclusions():
    data = rows('upper_witnesses.txt')
    require(sorted(data) == [17, 19, 23, 29, 31, 37, 43, 53], 'exponents')
    for k, levels in sorted(data.items()):
        require(prime(k), k)
        for s in (5, 6):
            candidates, prev = {(0,)*(s-1)}, 1
            counts = []
            for m, ps in levels:
                if not candidates:
                    break
                candidates = refine(k, prev, m, ps, candidates)
                counts.append(len(candidates))
                prev = m
            require(not candidates, (k, s, prev, len(candidates)))
            print('exponent', k, 'sum', s, 'counts', *counts)


def residuals():
    data = rows('sparse_periods.txt')
    require(set(data) == {3, 4}, 'powers')
    for k, prev, n, end in ((3, 1080, 32, 522882672492838007750400000),
                            (4, 2160, 35, 119217249328367065767091200000)):
        require(len(data[k]) == n, k)
        candidates = {(0, 0, 0, 1)} if k == 4 else {
            (0, 0, 1, 1), (0, 1, 540, 541), (1, 540, 540, 541)}
        for m, ps in data[k]:
            candidates = refine(k, prev, m, ps, candidates)
            h = m//2
            want = {(0, 0, 0, 1)} if k == 4 else {
                (0, 0, 1, 1), (0, 1, h, h+1), (1, h, h, h+1)}
            require(candidates == want, (k, m, len(candidates)))
            prev = m
        require(prev == end and prev % 2 == 0, k)
        print('exponent', k, 'levels', n, 'final period', prev, 'rows', sorted(candidates))
    require({4, 7}.isdisjoint(pow(i, 3, 9) for i in range(9)), 'cubes')
    require(13 not in {pow(i, 4, 16) for i in range(16)}, 'quartics')
    require(4**10 > 16*3**10, 'sign bound')


def separation():
    # Upper endpoints from the certified four-term interval table.
    # Compare changes in logarithms via six positive exponential terms.
    for z, target in ((F(41, 100), F(3, 2)), (F(52, 100), F(5, 3))):
        term = total = F(1)
        for j in range(1, 6):
            term *= z/j
            total += term
        require(total > target, 'logarithmic correction')
    require(sum(2*F(6, 7)**j/j for j in range(1, 33, 2)) > F(5, 2), 'height')
    points = [(4327, 949141870933, 1000), (4327, 998725325558, 1000),
              (5000, 991165983703, 8750), (7369, 612058131566, 364180),
              (7369, 635776703004, 364180)]
    for q, a, floor in points:
        bound = F(a, 10**12)
        gap = 1 - bound - (41*bound+52)/(250*q-200)
        require(gap > F(floor, 10**6), (q, gap))
        print('interior gap at', q, 'exceeds', gap*10**12//1, 'trillionths')
    modulus = 12**144
    extra = [q for q in range(4949, 5000) if prime(q)]
    require(len(extra) == 8, extra)
    for q in extra:
        d = pow(q, -1, modulus//3)
        for c in range(1, 128):
            t = 1 + 12**c
            x = pow(t, d, modulus)
            require(x >= 12**128 and pow(x, q, modulus) == t, (q, c))
    print('additional inversions', len(extra)*127)


def one_carry():
    for b in range(2, 13):
        for r in range(b, 2*b-1):
            counts = {}
            for a in range(r+1):
                for c in range(r-a+1):
                    for d in range(r-a-c+1):
                        n = a+b*(c+b*(d+b*(r-a-c-d)))
                        if n < b**4:
                            counts[n] = counts.get(n, 0)+1
            for n in range(1, b**4):
                digits = [n//b**i % b for i in range(4)]
                s = sum(digits)
                want = int(s == r)
                if s == r-b+1:
                    want = sum(t > 0 for t in digits[1:])
                require(counts.get(n, 0) == want, (b, r, n))
    print('first carry multiplicities through radix 12 passed')


if __name__ == '__main__':
    exclusions()
    residuals()
    separation()
    one_carry()
    print('PASS')
