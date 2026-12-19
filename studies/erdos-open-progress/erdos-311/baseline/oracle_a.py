"""Verifier A uses congruence search, backward recursion and interval arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import json
import sys


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def object_map(pairs):
    value = dict(pairs)
    check(len(pairs) == len(value), 'duplicate JSON key')
    return value


def invalid(_):
    raise ValueError('noninteger numeric token')


def vector(xs, size=None, low=0):
    check(type(xs) is list and (size is None or len(xs) == size), 'wrong length')
    check(all(type(v) is int and v >= low for v in xs), 'unexpected entry')


def is_prime(n):
    if n < 2 or (n % 2 == 0 and n != 2):
        return False
    d = 3
    while d*d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def possible(weights):
    s = {0}
    for x in weights:
        s |= {y+x for y in s}
    return s


def minimum(n, answer):
    """Group disjoint multiples of maximal prime powers > sqrt(n).
    Sieve signed numerators by CRT. Finish with exact subset-sum sets."""
    vector(answer, 2, 1)
    a, b = answer
    L = lcm(*range(1, n+1))
    check(gcd(a, b) == 1 and L % b == 0 and a <= b, 'invalid fraction')
    bound = a*(L//b)
    pool = set(range(1, n+1))
    choices = []
    for p in range(n, 1, -1):
        if not is_prime(p):
            continue
        q = p
        while q*p <= n:
            q *= p
        if q*q <= n:
            continue
        part = set(range(q, n+1, q))
        check(part <= pool, 'overlapping blocks')
        pool -= part
        by_residue = {}
        for s in possible(L//d for d in part):
            by_residue.setdefault(s % p, set()).add(s)
        choices.append((p, by_residue))
    remainder = possible(L//d for d in pool)
    candidates, step = [0], 1
    for p, bucket in choices:
        if step > 2*bound:
            break
        inv = pow(step, -1, p)
        candidates = [x+step*((r-x)*inv % p) for x in candidates for r in bucket]
        step *= p
    signed = (m for x in candidates
              for m in range(x-((x+bound)//step)*step, bound+1, step) if m)
    for m in sorted(signed, key=abs):
        sets = [bucket.get(m % p, ()) for p, bucket in choices]
        if any(L+m-sum(t) in remainder for t in product(*sets)):
            check(abs(m) == bound, 'a closer nonzero value exists')
            return
    raise ValueError('claimed minimum unattainable')


def lift(entry):
    k, ps, m, den = entry
    vector([k, m], 2, 1)
    vector(ps, low=k+1)
    vector(den, low=1)
    check(k >= 2 and ps and ps == sorted(set(ps)) and all(map(is_prime, ps)), 'primes')
    D = prod(ps)
    check(m < D and den and sorted(set(den)) == den, 'lift range or uniqueness')
    core = set(den)
    for p in ps:
        part = {n for n in den if n % p == 0}
        check(part <= core and all(n <= k*p for n in part), 'cofactor')
        core -= part
        unit = prod(n//p for n in part)
        numerator = sum(unit//(n//p) for n in part)
        check(((D//p)*numerator+m*unit) % p == 0, 'failed local lift')
    for n in core:
        d = n
        while d % 2 == 0:
            d //= 2
        check(n <= 4*k**3 and d <= k, 'core height')
    T = lcm(D, *den)
    check(sum(T//n for n in den) == (D-m)*(T//D), 'failed global lift')


def layer(rows, stages):
    choices = [((0,), (0, 2), (0, 1, 2, 3), (None,))[s] for s in stages]

    @lru_cache(None)
    def search(i, y, z):
        if i < 0:
            return 0
        a, b, c, d, e, f = rows[i]
        best = 0
        for x in choices[i]:
            cost = search(i-1, x, y) + a*(x != 0)
            if x is None or y is None or x != y:
                cost += b
            if x is None or z is None or x != z:
                cost += c
            if None in (x, y, z):
                cost += d+e+f
            else:
                cost += d*(x != y+z) + e*(x+z != y) + f*(x+y != z)
            best = max(best, cost)
        return best
    return search(len(rows)-1, 0, 0)


def records(rows, steps, rate):
    vector(rate, 2, 1)
    check(rate == [2031811, 2500000], 'wrong rate')
    r = Q(*rate)
    lo, hi = Q(43, 40), Q(1077, 1000)
    upper = Q(5, 2)/r-2
    check(Q(3, 4) < r and lo < upper < hi, 'pair bootstrap')
    check(4*r*hi + 4*r < Q(34, 3), 'triple monotonicity')
    check(2*r*lo**2 + (4*r-Q(34, 3))*lo + 9*r-Q(1, 2) > 0, 'triple bootstrap')
    check(len(rows) == 15 and len(steps) == 45, 'record dimensions')
    A = [0]*17
    for i, v in enumerate(rows):
        vector(v, 6)
        A[i] += v[0]
        A[i+1] += v[1]
        A[i+2] += sum(v[2:])
    check(sum(A) == 376 and A[15:] == [0, 0], 'degree or form support')
    D = [0]*15
    stage = [0]*15
    prior = 0
    frontier = {lo: Q(0), hi: Q(0)}
    for event in steps:
        vector(event, 3)
        i, j, cost = event
        check(i < 15 and 1 <= j <= 3 and stage[i]+1 == j, 'bad transition')
        for q in frontier:
            check(frontier[q] < j*q**i, 'wrong order')
            frontier[q] = j*q**i
        stage[i] = j
        check(layer(rows, stage) == cost and cost >= prior, 'wrong local maximum')
        D[i] += (cost-prior)*(6//j)
        prior = cost
    check(prior == 376 and stage == [3]*15, 'incomplete')
    signed_terms = [(u*v*(j-i-1), 28-i-j) for i, u in enumerate(D)
                    for j, v in enumerate(A[:15])]
    check(sum(a*(lo if a > 0 else hi)**b for a, b in signed_terms) > 791814, 'derivative')
    def ratio(q):
        return sum(u*q**(14-i) for i, u in enumerate(D)) / sum(
            6*v*q**(15-i) for i, v in enumerate(A[:15]))
    check(ratio(upper) < r, 'endpoint test')
    left = Q(107607351984172, 10**14)
    right = left + Q(1, 10**14)
    check(ratio(left) < 5/(2*(left+2)) < Q(81272439812448,10**14)
          and ratio(right) > 5/(2*(right+2)), 'root bracket')


def verify(path):
    data = json.loads(Path(path).read_bytes(), object_pairs_hook=object_map,
                      parse_float=invalid, parse_constant=invalid)
    check(type(data) is dict and set(data) == {'rows','steps','rate','gaps','lifts'}, 'schema')
    check(all(type(t) is list for t in data.values()), 'root field type')
    check(len(data['lifts']) == 4 and len(data['gaps']) == 32, 'missing examples')
    records(data['rows'], data['steps'], data['rate'])
    for test in data['lifts']:
        lift(test)
    for n, value in enumerate(data['gaps'], 1):
        minimum(n, value)


if __name__ == '__main__':
    try:
        verify(sys.argv[1])
    except (ValueError, TypeError, IndexError, ArithmeticError, OSError) as fail:
        print('REJECT', fail, file=sys.stderr)
        sys.exit(1)
    print('PASS')
