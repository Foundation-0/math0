"""Joint prime-order covers for three units in radix twelve."""
from math import isqrt, lcm
from pathlib import Path


def require(valid, detail):
    if not valid:
        raise ArithmeticError(detail)


def prime(x):
    return x >= 2 and all(x % i for i in range(2, isqrt(x) + 1))


def power_table(p):
    values = [1]
    z = 12 % p
    while z != 1:
        values.append(z)
        z = 12 * z % p
    return values


def allowed(p, q):
    # Nonzero q-th powers form a cyclic subgroup of size d.
    d, remainder = divmod(p-1, q)
    require(not remainder, (p, q))
    group = {0}
    for base in range(2, p):
        y = pow(base, q, p)
        if y in group:
            continue
        z = y
        while z != 1:
            group.add(z)
            z = z*y % p
        group.add(1)
        if len(group) == d+1:
            return group
    raise ArithmeticError((p, q, len(group)))


def first_pairs(p, powers, group):
    # Each table entry occurs exactly once per multiplicative period.
    lookup = {x: i for i, x in enumerate(powers)}
    pairs = set()
    for z in group:
        target = z-1
        for i, x in enumerate(powers):
            j = lookup.get((target-x) % p, -1)
            if i <= j:
                pairs.add((i, j))
    return pairs


def cover(q, witnesses):
    require(witnesses and len(set(witnesses)) == len(witnesses), q)
    period = 1
    pairs = {(0, 0)}
    for step, p in enumerate(witnesses):
        require(p > 3 and prime(p), p)
        powers, group = power_table(p), allowed(p, q)
        order = len(powers)
        new = lcm(period, order)
        if not step:
            pairs = first_pairs(p, powers, group)
        else:
            live = set()
            for a, b in pairs:
                for i in range(a, new, period):
                    partial = 1 + powers[i % order]
                    for j in range(b, new, period):
                        if (partial + powers[j % order]) % p in group:
                            live.add((i, j) if i <= j else (j, i))
            pairs = live
        period = new
    require(not pairs, (q, len(pairs)))
    return period


def main():
    source = Path(__file__).with_name("three_witnesses.txt")
    rows = [list(map(int, line.split())) for line in source.read_text(encoding="ascii").splitlines()]
    expected = [q for q in range(11, 4949) if prime(q)]
    require([row[0] for row in rows] == expected and len(expected) == 657, "prime range")
    periods = [cover(q, ps) for q, *ps in rows]
    witnesses = [p for _, *ps in rows for p in ps]
    print("prime exponents", len(rows), expected[0], expected[-1])
    print("witness entries", len(witnesses), "distinct", len(set(witnesses)),
          "largest", max(witnesses), "largest period", max(periods))
    print("PASS all pair covers empty")


if __name__ == "__main__":
    main()
