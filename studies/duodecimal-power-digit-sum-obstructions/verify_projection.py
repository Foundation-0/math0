"""Audit the weaker test that compares exponents only modulo q."""

from math import isqrt
from pathlib import Path


def is_prime(n):
    return n > 1 and all(n % t for t in range(2, isqrt(n) + 1))


def order(p):
    n = m = p - 1
    t = 2
    while n > 1:
        if t*t > n:
            t = n
        while n % t == 0:
            n //= t
            if pow(12, m // t, p) == 1:
                m //= t
        t += 1
    return m


def offsets(q, p):
    # Construct exactly the d nonzero qth powers by finding a generator.
    d = (p - 1) // q
    for z in range(2, p):
        step = pow(z, q, p)
        group = {pow(step, i, p) for i in range(d)}
        if len(group) == d:
            return [u - 1 for u in group] + [-1]
    raise ArithmeticError(p)


def project(q, h, p):
    # For each field value in the cycle store its exponent modulo q.
    lookup = [-1] * p
    x = 1
    for i in range(h*q):
        if lookup[x] >= 0:
            raise ArithmeticError(p)
        lookup[x] = i % q
        x = 12*x % p
    if x != 1:
        raise ArithmeticError(p)
    targets = offsets(q, p)
    result = set()
    for x, i in enumerate(lookup):
        if i < 0:
            continue
        for y in targets:
            # -p <= y-x < p. Negative indices implement reduction modulo p.
            j = lookup[y - x]
            if i <= j:
                result.add((i, j))
    return result


def intersect(q, h, p, pairs):
    # Every lifting choice is local to p. Choices for previous primes
    # are forgotten. This is deliberately weaker than joint lifting.
    targets = set(offsets(q, p))
    steps = [pow(12, q*r, p) for r in range(h)]
    if len(set(steps)) != h or pow(12, q*h, p) != 1:
        raise ArithmeticError(p)
    rows = {}
    for pair in pairs:
        for i in pair:
            if i not in rows:
                x = pow(12, i, p)
                rows[i] = [x*r % p for r in steps]
    return {(i, j) for i, j in pairs
            if any((x + y) % p in targets or (x + y) % p == p - 1
                   for x in rows[i] for y in rows[j])}


def main():
    source = Path(__file__).with_name("three_witnesses.txt")
    data = [list(map(int, row.split())) for row in source.read_text(encoding="ascii").splitlines()]
    if [row[0] for row in data] != [q for q in range(11, 4949) if is_prime(q)]:
        raise ValueError("prime range")
    skipped, unresolved, no_witness = [], {}, []
    for q, *primes in data:
        eligible = []
        for p in primes:
            if p < 5 or not is_prime(p) or (p - 1) % q:
                raise ValueError((q, p))
            h, r = divmod(order(p), q)
            if r:
                skipped.append((q, p))
            else:
                eligible.append((h, p))
        if not eligible:
            no_witness.append(q)
            continue
        h, p = min(eligible, key=lambda row: row[0]*(row[1] - 1 + q))
        eligible.remove((h, p))
        live = project(q, h, p)
        for h, p in sorted(eligible):
            if not live:
                break
            live = intersect(q, h, p, live)
        if live:
            unresolved[q] = len(live)
        if q == 11:
            lifts = [(23, 1, 6), (2377, 23, 28), (3697, 34, 28)]
            if len(live) != 4 or (1, 6) not in live or [p for p, i, j in lifts] != primes:
                raise ArithmeticError("projection counterexample")
            for p, i, j in lifts:
                v = 1 + pow(12, i, p) + pow(12, j, p)
                if (i % q, j % q) != (1, 6) or pow(v, (p-1)//q, p) > 1:
                    raise ArithmeticError((p, i, j))
            print("q=11, surviving pairs", sorted(live), "example lifts", lifts)
    print("Ineligible (q, p)", skipped)
    print("No eligible witness", no_witness)
    print("Nonempty intersections among eligible rows", len(unresolved))
    print("Empty intersections", len(data) - len(unresolved) - len(no_witness))


if __name__ == "__main__":
    main()
