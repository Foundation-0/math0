"""Build two balanced, incomplete covers and count all CRT lifts exactly."""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def divisors(n):
    return sorted(k for j in range(1, isqrt(n)+1) if n % j == 0
                  for k in {j, n//j})


def eligible(d, r):
    return [k for k in divisors(d) if prime(2*r*k+1)]


D = 360
full = (1 << D)-1
bits = {(d, a): sum(1 << x for x in range(a, D, d))
        for d in divisors(D) for a in range(d)}
pool = [d for d in divisors(D) if d >= 2 and prime(2*d+1)]


def place():
    # On each parity choose a class with maximum improvement. Rank partial
    # placements first by larger hole count, then by total hole count.
    states = {(full, full): []}
    for d in pool:
        nxt = {}
        for holes, classes in states.items():
            for e in range(2):
                if d == 2 and e != 0:
                    continue
                options = [holes[e] & ~bits[d, a] for a in range(d)]
                best = min(x.bit_count() for x in options)
                for a, x in enumerate(options):
                    if x.bit_count() == best:
                        h = list(holes)
                        h[e] = x
                        nxt.setdefault(tuple(h), classes + [(e, d, a)])
        def key(h):
            counts = [x.bit_count() for x in h]
            return max(counts), sum(counts), h
        states = {h: nxt[h] for h in sorted(nxt, key=key)[:128]}
    return next(iter(states.items()))


def tree(a, d, spec):
    r, descend = spec
    if gcd(d, r) != 1 or not prime(r):
        raise ArithmeticError('label')
    choices = eligible(d, r)
    if len(choices) < r-len(descend):
        raise ArithmeticError('capacity')
    print('step', d, 'residue', a, 'prime', r, 'available', len(choices),
          'children', len(descend))
    rows = []
    for j, k in enumerate(choices[:r-len(descend)]):
        b = a + k * (((j-a)*pow(k, -1, r)) % r)
        rows.append((k*r, b % (k*r)))
    children = []
    for j, child in enumerate(descend, start=len(rows)):
        b = a + d * (((j-a)*pow(d, -1, r)) % r)
        children.append(tree(b % (r*d), r*d, child))
    return r, rows, children


def flatten(node):
    r, rows, children = node
    yield from rows
    for child in children:
        yield from flatten(child)


def labels(node):
    r, rows, children = node
    yield r
    for child in children:
        yield from labels(child)


def missed(node, x, d):
    # Count all lifts outside these rows, even when they cover beyond
    # the assigned branch. Child coordinate sets are pairwise disjoint.
    r, rows, children = node
    if any(r*d % q for q, a in rows):
        raise ArithmeticError('row period')
    return sum(prod(missed(c, y, r*d) for c in children)
               for y in range(x, x+r*d, d)
               if all(y % q != a for q, a in rows))


def main():
    for d in (60, 420, 360, 3960, 75600, 6350400, 381024000):
        print('counts', d, {r: len(eligible(d, r))
                            for r in (7, 11, 13, 17, 19, 23) if d % r})
    holes, base = place()
    print('base', base)
    print('base_holes', [h.bit_count() for h in holes], 'out of', D, 'each')
    rows = [(2*d, 2*a+e) for e, d, a in base]
    specs = [(60, (7, [(11, [])])),
             (360, (13, [(17, []), (19, [(23, [])])]))]
    chosen = []
    rates = []
    for e, (d, spec) in enumerate(specs):
        h = holes[e]
        a = max(range(d), key=lambda b: (h & bits[d, b]).bit_count())
        t = tree(a, d, spec)
        chosen.extend(labels(t))
        if missed(t, a, d):
            raise ArithmeticError('target failed')
        rows.extend((2*q, 2*b+e) for q, b in flatten(t))
        total = D*prod(labels(t))
        n = sum(missed(t, x, D) for x in range(D) if h >> x & 1)
        rates.append(Fraction(n, total))
        print('parity', e, n, 'of', total, 'missed')
    if len(set(chosen)) != len(chosen):
        raise ArithmeticError('labels reused')
    if any(m < 4 or not prime(m+1) or not 0 <= a < m for m, a in rows):
        raise ArithmeticError('row')
    if len(dict(rows)) != len(rows):
        raise ArithmeticError('modulus reuse')
    L = lcm(*(m for m, a in rows))
    n = sum(rates)*L/2
    if n.denominator != 1 or not 0 < n < L:
        raise ArithmeticError('unexpected density')
    print('composite system', len(rows), 'rows', n, 'of', L, 'missed')
    print('first missed', next(x for x in range(L)
                               if all(x % m != a for m, a in rows)))
    Path('example.txt').write_text(''.join(f'{m} {a}\n' for m, a in sorted(rows)))


if __name__ == '__main__':
    main()
