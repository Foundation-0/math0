"""Recreate the input data, including four concrete one-sided sieve and lift examples."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt, prod, lcm
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent


def gap(n):
    mod = lcm(*range(1, n+1))
    pool = [[0], [0]]
    for j in range(1, n+1):
        half = pool[j % 2]
        half.extend([x + mod//j for x in half])
    v = sorted(set(pool[0]))
    best = mod
    for u in pool[1]:
        i = bisect_right(v, mod-u)
        for j in range(max(0, i-2), min(i+1, len(v))):
            e = abs(u + v[j] - mod)
            if e:
                best = min(best, e)
    return list(Fraction(best, mod).as_integer_ratio())


def prime(p):
    return p > 1 and all(p % z for z in range(2, isqrt(p)+1))


def lift(k, start, size):
    primes = [p for p in range(start, start+500) if prime(p)][:size]
    D = prod(primes)
    lookup = {}
    for p in primes:
        vals = {0: []}
        for j in range(1, k+1):
            new = {}
            for v, subset in vals.items():
                new[(v - (D//p)*pow(j, -1, p)) % p] = subset+[p*j]
            vals = new | vals
        lookup[p] = vals
    m = next(z for z in range(1, min(10**6, D)) if
             all(z % p in lookup[p] for p in primes))
    result = [n for p in primes for n in lookup[p][m % p]]
    t = 1 - Fraction(m, D) - sum(Fraction(1, n) for n in result)
    B = 1 << (k-1).bit_length()
    for ell in range(3, k+1, 2):
        if not prime(ell):
            continue
        q = ell
        while q*ell <= k:
            q *= ell
        r = t*q*B**2
        value = r.numerator*pow(r.denominator, -1, q) % q
        for j in range(value.bit_length()):
            if value >> j & 1:
                n = q * B**2 >> j
                result.append(n)
                t -= Fraction(1, n)
    last = t*B**2
    if last.denominator != 1 or not 0 < last < B**2:
        raise ArithmeticError('dyadic remainder out of range')
    for j in range(last.numerator.bit_length()):
        if last.numerator >> j & 1:
            result.append(B**2 >> j)
    return [k, primes, m, sorted(result)]


def write():
    rows = [list(map(int, row.split())) for row in
            (BASE/'explore/certificate.txt').read_text().splitlines()]
    events = [(i, j) for i in range(len(rows)) for j in (1, 2, 3)]
    events.sort(key=lambda t: Fraction(269, 250)**t[0]*t[1])
    steps = []
    cost = 0
    for i, j in events:
        cost += rows[i][5+j]
        steps.append([i, j, cost])
    data = dict(gaps=[gap(n) for n in range(1, 33)],
                lifts=[lift(*args) for args in [(4, 11, 6), (6, 43, 10),
                                               (8, 191, 11), (11, 997, 15)]],
                rows=[r[:6] for r in rows], steps=steps, rate=[2031811, 2500000])
    out = '{\n' + ',\n'.join('  '+json.dumps(k)+': '+json.dumps(v)
                            for k, v in data.items()) + '\n}\n'
    (BASE/'certificate.json').write_text(out)


if __name__ == '__main__':
    write()
