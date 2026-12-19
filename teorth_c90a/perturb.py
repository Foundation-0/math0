"""Bound increases in the Bellman value by conditioning on the old divisor."""
from fractions import Fraction as F
from math import isqrt
from collections import defaultdict

UNIT = 10**35


def schedule(c):
    limit = c['P_1']
    prime = bytearray(b'\1') * (limit+1)
    for r in range(2, isqrt(limit)+1):
        if prime[r]:
            prime[r*r::r] = bytes((limit-r*r)//r+1)
    band = 0
    rows = {}
    for p in range(37, limit+1):
        if not prime[p]:
            continue
        if p <= c['P_R']:
            a, b = c['deltas_num'][len(rows)], c['delta_scale']
        else:
            while c['mid_breaks'][band] < p:
                band += 1
            a, b = c['mid_deltas_num'][band], c['mid_deltas_den']
        if not (0 < a < b and (b-a)*p > b):
            raise ValueError("invalid distortion")
        rows[p] = a, b
    if len(rows)+len(c['P0']) != 664579:
        raise ValueError("wrong prime count")
    return rows


def future(rows, targets):
    """Iterate the quadratic cost of all future stages. Round upward once per q."""
    bound = UNIT // 50000000
    budgets = {}
    for q in reversed(rows):
        if q in targets:
            budgets[q] = F(bound, UNIT)
        if q <= min(targets):
            break
        a, b = rows[q]
        den = 4*a*(b-a)*(q-1)**2
        extra = b*b*UNIT + 4*a*b*(3*q-1)*bound
        bound += (extra+den-1)//den
    return budgets


def savings(rows, p, m, budget, base):
    """Discarded probability has zero saving. Apply the proper-divisor threshold."""
    a, b = rows[p]
    cut = (F(a, b) + F(sum(m % i == 0 for i in range(1, m)), p))*(p-1)
    cap = (cut.numerator-1)//cut.denominator
    beta = F(b, b-a)*budget*(F(1, p)+F(3*p-1, (p-1)**2))
    cap = min(cap, isqrt((beta.denominator-1)//beta.numerator))
    pmf = {1: UNIT}
    for q in base + [q for q in rows if q < p]:
        shift = 0
        while m % q == 0:
            m //= q
            shift += 1
        if q in rows and not shift:
            x, y = rows[q]
        else:
            x, y = 0, 1
        mass = [(shift+1, (UNIT * (q*(y-x)-y))//(q*(y-x)))]
        den = (y-x)*q
        while True:
            den *= q
            w = (UNIT*y*(q-1))//den
            if not w:
                break
            mass.append((shift+len(mass)+1, w))
        after = defaultdict(int)
        for h, v in pmf.items():
            for d, w in mass:
                if h*d > cap or w*v < UNIT:
                    break
                after[h*d] += w*v//UNIT
        pmf = after
    if m != 1 or sum(pmf.values()) > UNIT:
        raise ValueError("bad conditioning")
    return sum(v*max(0, 1-h*h*beta) for h, v in pmf.items()) / F(UNIT)


def charges(c, rows):
    costs = {13090: F(1, 13090)}
    factors = {n: max(p for p in range(37,n+1) if p in rows and n % p == 0)
               for n in range(13082, 13100) if n != 13090}
    if len(set(factors.values())) != 17:
        raise ValueError("repeated stage")
    budgets = future(rows, set(factors.values()))
    for n, p in factors.items():
        if n % (p*p) == 0:
            raise ValueError("repeated large prime")
        a, b = rows[p]
        full = F(b, (b-a)*n)
        for r in range(37, n//p+1):
            if r in rows and (n//p) % r == 0:
                x, y = rows[r]
                full *= F(y, y-x)
        costs[n] = full*(1-savings(rows, p, n//p, budgets[p], c['P0']))
    return costs
