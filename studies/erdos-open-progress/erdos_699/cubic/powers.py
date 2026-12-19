"""Self-contained exact verifier. Supply powers of 2 via prime factor hints."""
from collections import Counter
from functools import lru_cache
import json
from math import prod, isqrt, gcd
from pathlib import Path
import sys


hints = {int(n): row for n, row in json.loads(Path(__file__).with_name('hints.json').read_text()).items()}


@lru_cache(maxsize=None)
def prime(p):
    if p == 2:
        return True
    if p < 3 or p%2 == 0:
        return False
    fs = factors(p-1)
    for q in set(fs):
        for a in range(2, min(512, p)):
            if pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1:
                break
        else:
            raise ArithmeticError(('missing prime proof', p, q))
    return True


@lru_cache(maxsize=None)
def factors(m):
    if m == 1:
        return ()
    fs = hints[m]
    if not fs or not all(type(q) is int and 2 <= q <= m for q in fs):
        raise ArithmeticError(('out of range', m))
    if prod(fs) != m or not all(prime(p) for p in fs):
        raise ArithmeticError(('bad factorization', m))
    return tuple(fs)


def blocks(exponent):
    parts = {}
    total = Counter()
    for d in range(1, exponent+1):
        if exponent % d == 0:
            parts[d] = ((1 << d)-1)//prod(parts[e] for e in parts if d%e == 0)
            total.update(factors(parts[d]))
    mods = [p**a for p, a in sorted(total.items())]
    if prod(mods) != (1 << exponent)-1:
        raise ArithmeticError(('M mismatch', exponent))
    return mods


def residue_check(mods, n):
    # Independent direct CRT for the range used in the proof.
    m, vals = 1, [0]
    for q in mods:
        a = pow(m, -1, q)
        vals = [v + ((b-v)*a % q)*m for v in vals for b in range(3)]
        m *= q
    if len(vals) != 3**len(mods) or 2*m + 2 != n:
        raise ArithmeticError(('incorrect coverage', n))
    for v in vals:
        j = m + v if v <= 1 else v
        if j >= 4 and j*(n-j)%(n-1) == 0:
            raise ArithmeticError(('CRT candidate', n, j))
    return len(vals)


def quadratic_check(mods, n):
    M = (n-2)//2
    lam = gcd(3, n-1)
    options = [1]
    for q in mods:
        options += [z*q for z in options]
    tests = 0
    for B in options:
        A = M//B
        r0 = lam*pow(A, -1, B*B)%(B*B)
        # Include zero when r0=0, but this never reconstructs J >= 4.
        for r in range(r0, 1 + lam*n*n//(4*A*(n-1)), B*B):
            if A*r <= lam:
                continue
            tests += 1
            value, rem = divmod(A*r*(n-1), lam)
            if rem:
                continue
            diff = n*n - 4*value
            root = isqrt(diff)
            if root*root == diff and (n-root)%2 == 0:
                j = (n-root)//2
                if 4 <= j <= n//2 and j*(j-1)*(j-2)%M == 0:
                    raise ArithmeticError(('quadratic candidate', n, j))
    return len(options), tests


def main():
    bound = int(sys.argv[1])
    rows = count = count_b = tests = 0
    if bound < 85:
        raise ValueError('proof requires h through 85')
    for h in range(3, bound+1):
        n = 1 << h
        mods = blocks(h-1)
        crt = 0
        if h % 2 and h <= 85:
            crt = residue_check(mods, n)
        b, r = quadratic_check(mods, n)
        rows += 1
        count += crt
        count_b += b
        tests += r
        print(h, len(mods), crt, b, r, flush=True)
    print('h from 3 through', bound, 'rows', rows, 'verified primes', prime.cache_info().currsize)
    print('CRT residues for h odd through 85', count)
    print('B subsets', count_b, 'quadratics', tests, 'candidates 0')


if __name__ == '__main__':
    main()
