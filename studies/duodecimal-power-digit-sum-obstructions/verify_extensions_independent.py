"""Recheck three base-12 power exclusions with integer arithmetic alone."""

from itertools import product
from math import isqrt, lcm
from pathlib import Path


def primes_below(limit):
    flags = bytearray([1]) * limit
    for p in range(2, isqrt(limit - 1) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - 1 - p*p) // p + 1)
    for p in range(2, limit):
        if flags[p]:
            yield p


def factors(n):
    """Yield the distinct prime factors of n by trial division."""
    f = 2
    while f*f <= n:
        if n % f == 0:
            yield f
            while n % f == 0:
                n //= f
        f += 1
    if n > 1:
        yield n


def target_values(q, p):
    """List the qth powers in F_p, including zero."""
    if p <= 3 or (p - 1) % q or next(factors(p)) != p:
        raise ValueError(f"invalid witness p={p} for q={q}")
    # Nonzero qth powers form a cyclic subgroup of order d. Seek an
    # element whose order divides d but divides no maximal divisor d/r.
    d = (p - 1) // q
    tests = [d // r for r in factors(d)]
    for a in range(1, p):
        g = pow(a, q, p)
        if all(pow(g, t, p) != 1 for t in tests):
            break
    else:
        raise ArithmeticError(f"missing subgroup generator for {q}, {p}")
    values = [0]
    x = 1
    for _ in range(d):
        values.append(x)
        x = x*g % p
    if x != 1 or len(set(values)) != d + 1:
        raise ArithmeticError(f"wrong subgroup for {q}, {p}")
    return values


def base_cycle(p):
    """One full cycle, stopping exactly at the first return to 1."""
    cycle = [1]
    x = 12 % p
    while x != 1:
        cycle.append(x)
        x = x*12 % p
    return cycle


def initial_pairs(p, cycle, values):
    # The first lift starts with the sole pair (0, 0) modulo 1.
    index = [-1] * p
    for i, x in enumerate(cycle):
        index[x] = i
    offsets = [y - 1 for y in values]
    pairs = []
    for i, x in enumerate(cycle):
        for h in offsets:
            # -p <= h-x < p, so Python's negative indexing reduces mod p.
            j = index[h - x]
            if i <= j:
                pairs.append((i, j))
    return pairs


def lift_pairs(previous, old, new, cycle, values, p):
    order = len(cycle)
    allowed = set(values)
    result = []
    for a, b in previous:
        for i in range(a, new, old):
            v = 1 + cycle[i % order]
            # For equal residues, take only one ordering of the lifts.
            for j in range(i if a == b else b, new, old):
                if (v + cycle[j % order]) % p in allowed:
                    result.append((i, j) if i <= j else (j, i))
    return result


def lift_single(previous, old, new, cycle, values, p):
    # Each class a modulo old has exactly new // old distinct lifts.
    allowed = set(values)
    order = len(cycle)
    return [i for a in previous for i in range(a, new, old)
            if (5 + cycle[i % order]) % p in allowed]


def check_witness_rows():
    rows = {}
    path = Path(__file__).with_name("three_witnesses.txt")
    for row in path.read_text(encoding="ascii").splitlines():
        q, *primes = map(int, row.split())
        if not primes or q in rows:
            raise ValueError(f"empty or repeated row for q={q}")
        rows[q] = primes
    expected = {q for q in primes_below(4949) if q >= 11}
    if rows.keys() != expected:
        raise ValueError(f"incorrect q coverage: {rows.keys() ^ expected}")
    for q in sorted(rows):
        period = 1
        pairs = [(0, 0)]
        singles = [0] if q >= 17 else []
        for p in rows[q]:
            values = target_values(q, p)
            cycle = base_cycle(p)
            new = lcm(period, len(cycle))
            if singles:
                singles = lift_single(singles, period, new, cycle, values, p)
            if period == 1:
                pairs = initial_pairs(p, cycle, values)
            else:
                pairs = lift_pairs(pairs, period, new, cycle, values, p)
            period = new
        if singles:
            raise ValueError(f"5 + 12^i, q={q} leaves i={singles[0]} modulo {period}")
        if pairs:
            raise ValueError(f"q={q} leaves {pairs[0]} modulo {period}")
    print(f"5 + 12^i: all {sum(q >= 17 for q in rows)} primes 17 <= q <= 4948"
          f" excluded using {sum(len(rows[q]) for q in rows if q >= 17)} witnesses.")
    print(f"Three terms: all {len(rows)} primes 11 <= q <= 4948 excluded"
          f" using {sum(map(len, rows.values()))} witnesses.")


def lift_triples(survivors, old, new):
    for a, b, c in survivors:
        # Each sorted old triple represents all its permutations. Resolve
        # ties by requiring the corresponding new entries to be ordered.
        for i, j, k in product(range(a, new, old), range(b, new, old),
                               range(c, new, old)):
            if (a == b and i > j) or (b == c and j > k):
                continue
            yield tuple(sorted((i, j, k)))


def square_filter(triples, bound, p):
    squares = bytearray(p)
    for t in range((p + 1) // 2):
        squares[t*t % p] = 1
    powers = [1]
    for _ in range(1, bound):
        powers.append(powers[-1]*12 % p)
    return [(a, b, c) for a, b, c in triples
            if squares[(1 + powers[a] + powers[b] + powers[c]) % p]]


def check_four_terms():
    periods = (24, 120, 240, 720, 1440, 2880, 8640, 17280, 34560)
    bound = periods[-1]
    groups = {m: [] for m in periods}
    for p in primes_below(3_000_000):
        if p >= 5 and pow(12, bound, p) == 1:
            first = next(m for m in periods if pow(12, m, p) == 1)
            groups[first].append(p)
    survivors = [(0, 0, 0)]
    old = 1
    for m in periods:
        if m % old:
            raise ArithmeticError("incompatible periods")
        survivors = list(lift_triples(survivors, old, m))
        for p in groups[m]:
            survivors = square_filter(survivors, m, p)
        print(f"Four terms: period {m}, {len(groups[m])} new primes,"
              f" {len(survivors)} triples.")
        old = m

    # Entries are now the actual exponents. Extra primes need not have
    # orders dividing the bound. Check that the entire family survived.
    family = {(a, a, 2*a) for a in range(1, (bound + 1) // 2)}
    positive = {t for t in survivors if t[0] > 0}
    if not family <= positive:
        raise ArithmeticError("lost a known square")
    others = sorted(positive - family)
    count = len(others)
    for p in primes_below(1000):
        if p >= 5 and pow(12, bound, p) != 1 and others:
            others = square_filter(others, bound, p)
    if others:
        raise ValueError(f"unresolved triple {others[0]}")
    print(f"Four terms: excluded all {count} additional positive triples,"
          f" leaving {len(family)} of the form (m, m, 2m).")


if __name__ == "__main__":
    check_witness_rows()
    check_four_terms()
