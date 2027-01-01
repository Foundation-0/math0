"""Verify prime-exponent covers for digit sums five and six in radix twelve.

Each row has exponent, period, then one or more witness primes. The unit
core is 1 plus four or five powers. Exponents are unordered, repeated
residues are allowed, and every test accepts zero as a power residue.
"""
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def prepare(q, period, p):
    require(prime(p) and p > 3 and (p - 1) % q == 0, ("witness", q, p))
    powers = [1]
    while True:
        value = (12 * powers[-1]) % p
        if value == 1:
            break
        powers.append(value)
        require(len(powers) <= period, ("order too large", period, p))
    order = len(powers)
    require(period % order == 0, ("incompatible order", period, p, order))
    return p, (p - 1) // q, powers * (period // order)


def passes_rest(indices, tests):
    for p, d, powers in tests:
        z = 1 + sum(powers[i] for i in indices)
        if pow(z, d, p) > 1:
            return False
    return True


def advance(old, previous, period, tests, size):
    p, d, x = tests[0]
    rest = tests[1:]
    keep = set()
    if not old:
        return keep

    # For a small initial modulus, precompute all allowable last digits
    # for every prefix residue. Enforcing j >= the previous index generates
    # each multiset once, including those with equal last two indices.
    if previous == 1 and p * period <= 3000000:
        allowed = [pow(z, d, p) <= 1 for z in range(p)]
        require(sum(allowed) == d + 1, ("power count", p))
        endings = [[j for j, z in enumerate(x) if allowed[(r + z) % p]]
                   for r in range(p)]
        for prefix in combinations_with_replacement(range(period), size - 1):
            r = (1 + sum(x[i] for i in prefix)) % p
            for j in endings[r]:
                if j >= prefix[-1]:
                    indices = prefix + (j,)
                    if passes_rest(indices, rest):
                        keep.add(indices)
        return keep

    # On later rows every ordered choice of lifts of a previous sorted
    # tuple is tested. Sorting only after the tests removes duplicates.
    if previous == 1:
        candidates = combinations_with_replacement(range(period), size)
    else:
        lifts = [range(i, period, previous) for i in range(previous)]
        candidates = (v for u in old for v in product(*(lifts[i] for i in u)))

    # Euler's test needs to be called at most once for each encountered
    # residue. A fresh cache per row prevents dependencies across primes.
    table = bytearray(p)
    for indices in candidates:
        if size == 4:
            a, b, c, e = indices
            residue = (1 + x[a] + x[b] + x[c] + x[e]) % p
        else:
            a, b, c, e, f = indices
            residue = (1 + x[a] + x[b] + x[c] + x[e] + x[f]) % p
        status = table[residue]
        if status == 0:
            status = 2 if pow(residue, d, p) <= 1 else 1
            table[residue] = status
        if status == 2 and passes_rest(indices, rest):
            keep.add(tuple(sorted(indices)))
    return keep


def verify():
    groups = {}
    path = Path(__file__).with_name("upper_witnesses.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        q, period, *primes = map(int, line.split())
        require(primes and len(set(primes)) == len(primes), ("primes", line))
        groups.setdefault(q, []).append((period, primes))
    require(sorted(groups) == [17, 19, 23, 29, 31, 37, 43, 53],
            "incorrect exponent coverage")
    tested = set()
    for q in sorted(groups):
        require(q >= 17 and prime(q), ("exponent", q))
        previous = 1
        survivors = {s: {(0,) * (s - 1)} for s in (5, 6)}
        for period, primes in groups[q]:
            require(period > previous and period % previous == 0,
                    ("period chain", q, previous, period))
            tests = [prepare(q, period, p) for p in primes]
            tested.update(primes)
            for s in (5, 6):
                survivors[s] = advance(survivors[s], previous, period, tests, s-1)
            print(q, period, len(survivors[5]), len(survivors[6]))
            previous = period
        for s in (5, 6):
            if survivors[s]:
                raise ArithmeticError(("nonempty cover", q, s, min(survivors[s])))
    print("Prime exponents", *sorted(groups))
    print("Verified", len(groups), "paired covers with", len(tested), "distinct witnesses.")


if __name__ == "__main__":
    verify()
