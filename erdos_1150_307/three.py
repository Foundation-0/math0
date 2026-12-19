"""Three primes on one side require at least 210 on the other."""
from fractions import Fraction
from math import isqrt, prod
import json


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def prefilter(ps):
    def mass(values):
        return sum(Fraction(1, p) for p in values)

    total = mass(ps[:212])
    check(mass(ps[:58]) < 2 and total < 3, 'mass limits')
    check(prod(ps[:59]) > 3*10**110, 'product limit')
    epsilon = Fraction(1, 10**12)
    odd = mass([3, 5]) + epsilon
    check(odd < 1 and odd + 1/odd > total, 'odd side')
    for p in (5, 7, 11, 13, 17):
        exclude = 2*p*(p+2) if p < 17 else 2
        allowed = [q for q in ps if exclude % q][:208]
        check(len(allowed) == 208 and
              (mass([2, p]) + epsilon)*mass(allowed) < 1, p)


def separates(a, b, z, tails, limit):
    """Euclidean remainders give min |ay-bx| over 1 <= y <= z.

    As z grows, resume at the first denominator exceeding the last cap.
    """
    small, large = a % b, b
    past, current = 0, 1
    for left in range(tails, -1, -1):
        while current <= z:
            if small == 0:
                return False
            digit, rem = divmod(large, small)
            past, current = current, digit*current + past
            large, small = small, rem
        if left:
            z *= ((left+1)*b*z)//large
    return large > limit


def verify():
    ps = [x for x in range(2, 4000)
          if all(x % y for y in range(2, isqrt(x)+1))]
    prefilter(ps)
    pool = ps[3:]
    n = 205
    cut = 10**7
    scale = 10**35
    prefix = [0]
    for x in pool:
        prefix.append(prefix[-1] + scale//x)
    core = prod(pool[:n])
    numerator = 6*core - 5*sum(core//x for x in pool[:n])
    goal = 6*scale//5
    check(prefix[n] > goal and
          prefix[n-1] + 4*(scale//cut) + 208 < goal - scale//10**20,
          'threshold and tail count')

    def trial(k, j, h):
        e = k-n+h-j
        low = goal - scale//10**20 - j*(scale//cut) - k
        if prefix[n-h] + prefix[n+e] - prefix[n] < low:
            return False
        X = 1
        for i in range(e):
            need = low - prefix[n-h] - prefix[n+i] + prefix[n]
            X *= min(cut, (e-i)*scale//need) if need > 0 else cut

        def cover(end, left, room, D, A):
            # The remaining omissions must fit in the reciprocal budget.
            if prefix[end]-prefix[end-left] > room:
                return
            H = prod(pool[end-left:end])
            if separates(A, 5*D, H*X, j, 36*H*H):
                return
            check(left > 0, ('uncovered', k, j, h, D))
            for i in range(end-1, left-2, -1):
                if prefix[i+1]-prefix[i+1-left] > room:
                    break
                p = pool[i]
                new = D//p
                check((A+5*new) % p == 0, 'reference reduction')
                cover(i, left-1, room-scale//p, new, (A+5*new)//p)

        cover(n, h, prefix[n+e]-low, core, numerator)
        return True

    cases = []
    for k in (206, 208):
        for j in range(k-n+1):
            possible = [h for h in range(n+1) if trial(k, j, h)]
            cases.append([k, j, max(possible)])
    return {'minimum': 213, 'cases': cases}


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True))
