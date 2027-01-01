"""Finite parts of the small digit sum theorems. Run with python3 -I -B."""
from itertools import combinations_with_replacement
from math import gcd, isqrt, prod

BASES = (6, 10, 12, 15, 18, 20, 24, 30, 36, 48)


def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)


def valuation(x, p):
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def support(b):
    f = {p: valuation(b, p) for p in (2, 3, 5) if b % p == 0}
    require(prod(p**e for p, e in f.items()) == b, b)
    return f


def two():
    solutions = []
    for b in BASES:
        f = support(b)
        # For 2*b^t, k divides each nonzero 2-by-2 minor of
        # the valuation vectors of b and 2. Use any odd prime of b.
        e = next(a for p, a in f.items() if p != 2)
        for k in range(2, e + 1):
            for t in range(k):
                if all((t*f.get(p, 0) + (p == 2)) % k == 0
                       for p in set(f) | {2}):
                    n = prod(p**((t*f.get(p, 0)+(p == 2))//k)
                             for p in set(f) | {2})
                    require(n**k == 2*b**t, n, k)
                    solutions.append((b, k, n))
        # For b+1, enumerate all nontrivial perfect powers up to 49.
        for k in range(2, (b + 1).bit_length()):
            for n in range(2, isqrt(b + 1) + 1):
                if n**k == b + 1:
                    require(gcd(*f.values()) == 1, b)
                    solutions.append((b, k, n))
        if b % 2 == 0:
            for a in range(2, b+1, 2):
                if b % a == 0 and gcd(a, b//a) == 1 and a > b//a:
                    require(5*a >= 6*(b//a), a, b)
            for u in (3, 5, 7):
                require(isqrt(b**u+1)**2 != b**u+1, b, u)
        else:
            require(b == 15, b)
    require(6**9 > 5**10, 'ratio')
    require(solutions == [(15, 2, 4), (15, 4, 2), (18, 2, 6),
                          (24, 2, 5), (48, 2, 7)], solutions)
    print('sum 2 primitive (base, exponent, root)', solutions)


# The small modulus test, keyed by (base, sum). Every listed q divides k.
MOD = {
    (6, 3): (2,), (6, 4): (4,), (10, 4): (3,), (12, 3): (5,),
    (12, 4): (5,), (15, 3): (2, 3), (15, 4): (3,), (18, 3): (2,),
    (20, 3): (2, 3), (20, 4): (3,), (24, 3): (11,), (24, 4): (11,),
    (30, 3): (2, 7), (30, 4): (4, 7), (36, 3): (2, 3), (36, 4): (3, 4)
}

# (base, applicable sums, q, period, witness primes). Use sorted residues.
ROWS = (
    (6, (3,), 5, 20, (11, 101, 241, 311, 6781)),
    (6, (3,), 7, 126, (29, 43, 127, 197, 379)),
    (12, (3,), 3, 6, (7, 13, 19, 157)),
    (12, (4,), 3, 18, (7, 13, 19, 37, 157, 1657)),
    (12, (3, 4), 4, 8, (5, 13, 29, 89, 233)),
    (12, (3, 4), 7, 14, (211, 659, 4943, 13063)),
    (15, (3,), 5, 9, (241, 541)),
    (18, (3, 4), 5, 5, (41, 2711)),
    (18, (3,), 7, 126, (43, 127, 449, 631, 2143)),
    (18, (4,), 7, 28, (29, 449, 1373, 17837, 80207)),
    (20, (3, 4), 5, 5, (11, 61, 251)),
    (20, (4,), 4, 5, (11, 61, 251)),
    (20, (3, 4), 7, 14, (29, 71)),
    (24, (3,), 3, 36, (7, 13, 19, 37, 73, 79, 127, 199)),
    (24, (3,), 4, 12, (5, 7, 13, 73, 349)),
    (24, (3,), 5, 30, (11, 31, 241, 601)),
    (24, (3,), 7, 54, (127, 379, 2017, 7561)),
    (24, (4,), 5, 60, (11, 31, 61, 241, 601, 3391, 5791, 17881)),
    (24, (4,), 7, 14, (29, 239, 28771)),
    (30, (3,), 3, 6, (7, 13, 19, 31, 67)),
    (36, (3,), 5, 5, (11, 101)),
    (36, (4,), 5, 5, (11, 101, 311)),
    (36, (3,), 7, 14, (29, 197)),
    (36, (4,), 7, 14, (29, 197, 421, 55987)),
    (48, (3,), 2, 4, (5, 7, 461)),
    (48, (3,), 7, 84, (29, 43, 71, 5209)),
    (48, (3, 4), 3, 6, (7, 13, 37, 61, 181)),
    (48, (3, 4), 5, 5, (11, 541, 911))
)


def nonunits(b, s, q):
    f = support(b)
    surviving = []
    cap = 6
    for d in range(2, s+1):
        if gcd(b, d) == 1:
            continue
        for positions in combinations_with_replacement(range(1, cap+1), s-d):
            w = d + sum(b**i for i in positions)
            v = {p: valuation(w, p) for p in f}
            require(max(v.values()) < cap, b, s, q, positions)
            for t in range(q):
                if all((e*t+v[p]) % q == 0 for p, e in f.items()):
                    surviving.append((d, positions, t))
    expected = [(3, (), q-1)] if (b, s, q) in ((24, 3, 3), (48, 3, 2)) else []
    require(surviving == expected, b, s, q, surviving)
    return surviving


def units(b, s, q, m, primes):
    rows = list(combinations_with_replacement(range(m), s-1))
    size = len(rows)
    for p in primes:
        require(p > 1 and all(p % x for x in range(2, isqrt(p)+1)), p)
        require(pow(b, m, p) == 1, b, m, p)
        allowed = {pow(x, q, p) for x in range(p)}
        digits = [pow(b, i, p) for i in range(m)]
        rows = [r for r in rows if (1 + sum(digits[i] for i in r)) % p in allowed]
    require(not rows, b, s, q, rows[:3])
    return size


def main():
    two()
    exclusions = {key: list(qs) for key, qs in MOD.items()}
    for (b, s), qs in MOD.items():
        for q in qs:
            require(s % (b-1) not in {pow(x, q, b-1) for x in range(b-1)}, b, s, q)
    require(all(x*x % 9 == 0 for x in range(0, 9, 3)), 10)
    print('base 10 sum 3 impossible by valuation at 3 modulo 9')
    total = 0
    for b, sums, q, m, primes in ROWS:
        for s in sums:
            exceptions = nonunits(b, s, q)
            size = units(b, s, q, m, primes)
            total += size
            print('b s q M', b, s, q, m, 'primes', primes,
                  'unit cells', size, 'nonunit survivors', exceptions)
            exclusions.setdefault((b, s), []).append(q)
    for b, k, n in ((24, 3, 12), (48, 2, 12), (48, 4, 24)):
        require(n**k == 3*b**(k-1), n, b, k)
    require(12**9 == 24**6 * (24 + 3), 'ninth power')
    for b in BASES:
        print('base', b, 'sum 3', sorted(exclusions.get((b, 3), [])),
              'sum 4', sorted(exclusions[b, 4]))
    print('PASS total unit cells', total)


if __name__ == '__main__':
    main()
