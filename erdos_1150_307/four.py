"""Exclude every four-prime side with at most 64 primes opposite it."""
import json
from fractions import Fraction as Q
from math import isqrt, prod


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % a for a in range(2, isqrt(p) + 1))]


def cumulative(seq):
    sums = [Q(0)]
    for p in seq:
        sums.append(sums[-1] + Q(1, p))
    return sums


def constant(x):
    """Uniform rational separation from the finite continued fraction."""
    a, b = x.as_integer_ratio()
    largest = 0
    while b:
        digit, rem = divmod(a, b)
        largest = max(largest, digit)
        a, b = b, rem
    return largest + 2


def cores(ps):
    mass = cumulative(ps[:69])
    check(mass[58] < 2 < mass[59] and mass[69] < 3, 'mass')
    check(prod(ps[:59]) > 3 * 10**110, 'primorial')
    eps = Q(1, 10**12)
    odd = Q(1, 3) + Q(1, 5) + Q(1, 7) + eps
    check(odd < 1 and odd + 1/odd > mass[69], 'odd member')
    check((Q(1, 2) + Q(2, 61) + eps) * (mass[65] - Q(1, 2)) < 1,
          'first prime cutoff')
    found = []
    for p in ps:
        if not 2 < p <= 60:
            continue
        check((Q(1, 2) + Q(1, p) + Q(1, 3000) + eps)
              * (mass[66] - Q(1, 2) - Q(1, p)) < 1, ('second cutoff', p))
        for r in ps:
            if not p < r <= 3000:
                continue
            d, u = 2*p*r, p*r + 2*(p+r)
            # Any excluded primes beyond this prefix do not affect the maximum.
            pool = [q for q in ps[:90] if d*u % q]
            check(len(pool) >= 64 and d*d*10**20 < u*10**55, (d, u))
            if cumulative(pool[:64])[-1] > Q(d, u) - Q(1, 10**20):
                found.append((p, r))
    return found


def penultimate(pool, target):
    """Reject a 62-prime subsum in (target - 3/10^12, target)."""
    scale = 10**25
    weights = [scale//p for p in pool]
    prefix = [0]
    for weight in weights:
        prefix.append(prefix[-1] + weight)
    hi = int(target * scale)
    lo = hi - 3 * (scale//10**12) - 62
    check(prefix[61] + scale//pool[-1] < lo, 'finite cutoff')
    # Every actual sum in the interval has floor-weight sum in [lo, hi].
    def visit(start, left, a, b):
        if left == 1:
            check(a > 0, 'last denominator')
            # Even allowing composite denominators, floor(scale/x) in [a,b]
            # requires scale/(b+1) < x <= scale/a.
            check(scale//(b+1) == scale//a, ('interval', a, b))
            return 1
        count = 0
        for i in range(start, len(pool)-left+1):
            if prefix[i+left] - prefix[i] < a:
                break
            count += visit(i+1, left-1, a-weights[i], b-weights[i])
        return count
    return visit(0, 62, lo, hi)


def family(pool, d, u, n, k, h):
    """Cover all choices of the h omissions and k-n+h insertions."""
    e = k-n+h
    base = pool[:n]
    extras = cumulative(pool[n:n+e])
    initial = cumulative(base)
    threshold = Q(d, u) - Q(1, 10**20)
    kept = initial[n-h]
    if kept + extras[e] <= threshold:
        return None
    M = prod(base)
    H = prod(base[n-h:])
    caps = []
    for i in range(e):
        gap = threshold - kept - extras[i]
        caps.append((e-i)//gap if gap > 0 else None)
    small = prod(min(c or 10**5, 10**5) for c in caps)
    check(M > constant(initial[n])*d*d*u*H**3*small, ('small', d, k, h))
    if not e or kept + extras[e-1] + Q(1, 10**5) <= threshold:
        return 0
    if n == 62 and k == 64:
        caps[-2] = min(caps[-2] or 10**12, 10**12)
    check(all(caps[:-1]), ('finite caps', d, k, h))
    X = prod(caps[:-1])
    budget = initial[n] + extras[e-1] + Q(1, 10**5) - threshold
    # Branch on the largest omitted primes. A partial list changes the
    # reference sum and removes its denominators from the error estimate.
    def cover(end, missing, room, D, alpha):
        if initial[end] - initial[end-missing] >= room:
            return 0
        bound = prod(base[end-missing:end])
        C = constant(alpha)
        if u*D > 2*C*C*d*d*bound**5*X**3:
            return 1
        check(missing > 0, ('large', d, k, h, D, C, X))
        total = 0
        for i in range(end-1, missing-2, -1):
            if initial[i+1] - initial[i+1-missing] >= room:
                break
            q = base[i]
            total += cover(i, missing-1, room-1/Q(q), D//q, alpha+1/Q(q))
        return total
    return cover(n, h, budget, M, Q(d, u)-initial[n])


def solve(verbose=False):
    ps = primes(16000)
    results = []
    for p, r in cores(ps):
        check(p == 3, ('first factor', p))
        d, u = 6*r, 5*r+6
        pool = [q for q in ps if d*u % q]
        sums = cumulative(pool[:64])
        target = Q(d, u)
        n = next(j for j in range(65) if sums[j] > target - Q(1, 10**20))
        check(62 <= n <= 64 and sums[n] > target, ('prefix', r))
        if n == 62:
            count = penultimate(pool, target)
            if verbose:
                print('prefixes', r, count, flush=True)
        for k in (62, 64):
            if k < n:
                continue
            branches = [family(pool, d, u, n, k, h) for h in range(n+1)]
            feasible = [i for i, b in enumerate(branches) if b is not None]
            results.append([r, k, n, max(feasible)])
            if verbose:
                print(results[-1], [branches[i] for i in feasible], flush=True)
    return {'cases': results, 'cap': 10**12, 'minimum': 70}


if __name__ == '__main__':
    print(json.dumps(solve(), sort_keys=True))
