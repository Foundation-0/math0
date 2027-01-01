"""Check numerical witness lists without executing any code from their sources."""

from ast import Assign, Name, literal_eval, parse
from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from math import gcd, isqrt
from pathlib import Path


def certify(result, case):
    if not result:
        raise ValueError(case)


def numbers(filename, key):
    # Only literal data is read. No verifier module is imported.
    source = Path(__file__).with_name(filename).read_text(encoding="utf-8")
    for statement in parse(source).body:
        if isinstance(statement, Assign) and len(statement.targets) == 1:
            target = statement.targets[0]
            if isinstance(target, Name) and target.id == key:
                return literal_eval(statement.value)
    raise LookupError(key)


def valuation(x, p):
    n = 0
    while x and x % p == 0:
        x //= p
        n += 1
    return n


def test_modulus(base, k, m, p):
    certify(p > 3 and all(p % i for i in range(2, isqrt(p)+1)), p)
    certify(pow(base, m, p) == 1, (base, m, p))
    # Use repeated multiplication for every digit position.
    x, weights = 1, []
    for _ in range(m):
        weights.append(x)
        x = x * base % p
    return weights, p, (p-1)//gcd(k, p-1)


def passes(v, tests):
    for weights, p, h in tests:
        x = (sum(map(weights.__getitem__, v)) + 1) % p
        if x and pow(x, h, p) != 1:
            return False
    return True


def small():
    source = "verify_small_sums.py"
    coverage = {(10, 3): {2}}
    for (b, s), ks in numbers(source, "MOD").items():
        for k in ks:
            certify(all((i**k-s) % (b-1) for i in range(b-1)), (b, s, k))
            coverage.setdefault((b, s), set()).add(k)
    cells = 0
    for b, sums, k, m, ps in numbers(source, "ROWS"):
        tests = [test_modulus(b, k, m, p) for p in ps]
        for s in sums:
            coverage.setdefault((b, s), set()).add(k)
            # Cut each position at 7 independently and test integral valuations.
            left = []
            for d in range(2, s+1):
                if gcd(b, d) == 1:
                    continue
                for exps in product(range(1, 8), repeat=s-d):
                    core = d + sum(b**e for e in exps)
                    shifts = set(range(k))
                    for p in (2, 3, 5):
                        if b % p == 0:
                            certify(core % p**7, (b, core, p))
                            shifts &= {j for j in range(k)
                                       if valuation(core*b**j, p) % k == 0}
                    left.extend((d, exps, j) for j in sorted(shifts))
            exceptional = (b, s, k) in {(24, 3, 3), (48, 3, 2)}
            certify(left == ([(3, (), k-1)] if exceptional else []), (b,s,k,left))
            for v in multisets(range(m), s-1):
                certify(not passes(v, tests), (b,s,k,v))
                cells += 1
    certify(cells == 68616, cells)
    print("Small sums, unit cells", cells)
    return coverage


def higher():
    for key, k, s, counts in (
            ("CUBIC", 3, 5, [9,18,3,9,6,3]),
            ("CUBIC", 3, 6, [4,13,0]),
            ("CUBIC", 6, 5, [3,2,1,0]),
            ("CUBIC", 9, 5, [7,0]),
            ("QUARTIC", 4, 5, [1,1,1,1,1]),
            ("SEVENTH", 7, 5, [2,1,0]),
            ("SEVENTH", 7, 6, [14,3,0]),
            ("ELEVENTH", 11, 5, [132,79,0]),
            ("ELEVENTH", 11, 6, [394,465,6,0]),
            ("THIRTEENTH", 13, 5, [8,0]),
            ("THIRTEENTH", 13, 6, [19,4,0])):
        groups = numbers("verify_higher_sums.py", key)
        certify(len(groups) >= len(counts), key)
        old, survivors = 1, [(0,)*(s-1)]
        for (m, primes), expected in zip(groups, counts):
            certify(m % old == 0, m)
            tests = [test_modulus(12, k, m, p) for p in primes]
            matches = []
            for v in survivors:
                # Choose a multiset of lifts for each distinct old coordinate.
                buckets = [multisets(range(t, m, old), n) for t, n in Counter(v).items()]
                for parts in product(*buckets):
                    w = sum(parts, ())
                    if passes(w, tests):
                        matches.append(tuple(sorted(w)))
            certify(len(matches) == len(set(matches)) == expected, (k,s,m,len(matches)))
            old, survivors = m, matches
        if k == 3 and s == 5:
            certify(sorted(survivors) == [(0,0,1,1),(0,1,540,541),(1,540,540,541)], k)
        if k == 4:
            certify(survivors == [(0,0,0,1)], k)
        print("Exponent", k, "sum", s, "level sizes", *counts)


def hunt(coverage):
    seen = set()
    for b in (6,10,12,15,18,20,24,30,36,48):
        for n in range(1,50001):
            if n % b == 0:
                continue
            v = n
            for k in range(2,17):
                v *= n
                work, s = v, 0
                while work and s <= 6:
                    s += work % b
                    work //= b
                if s == 2:
                    seen.add((b,k,n))
                if s in (3,4) and (any(k % d == 0 for d in coverage.get((b,s), ()))
                                   or (s == 3 and (b == 10 or (b == 12 and k >= 3)))):
                    certify(s == 3 and (b,k,n) in {(24,3,12),(48,2,12),(48,4,24)}, (b,s,k,n))
                if b == 12 and s == 4 and k == 2:
                    z = n-1
                    while z % 12 == 0:
                        z //= 12
                    certify(z == 1 or n == 42, n)
                if b == 12 and s == 5 and k > 2:
                    certify((k,n) in {(3,3),(4,2),(6,6)}, (k,n))
                if b == 12:
                    certify(s != 6, (k,n))
    certify(seen == {(15,2,4),(15,4,2),(18,2,6),(24,2,5),(48,2,7)}, sorted(seen))
    print("Primitive search through 50000, k from 2 to 16, five sum-two triples", sorted(seen))


if __name__ == "__main__":
    scope = small()
    higher()
    hunt(scope)
