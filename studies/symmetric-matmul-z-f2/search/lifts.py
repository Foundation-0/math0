"""Check all normalized ternary sign choices on binary supports."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys


upper = list(combinations_with_replacement(range(3), 2))


def coordinate(i, j):
    return upper.index(tuple(sorted((i, j))))


ones = {(coordinate(i, t), coordinate(t, j), 3*i+j)
        for i, t, j in product(range(3), repeat=3)}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def signs(rows):
    # Each variable is 1 for a negative coefficient. Bit zero holds constants.
    # Fix the first sign of each input factor to remove two sign choices per term.
    equations = {}
    variable = {}
    count = 0
    for term, row in enumerate(rows):
        for side, support in enumerate(row):
            for index, position in enumerate(bits(support)):
                key = term, side, position
                if index == 0 and side != 2:
                    variable[key] = 0
                else:
                    count += 1
                    variable[key] = 1 << count
        for i, j, k in product(*map(bits, row)):
            parity = variable[term, 0, i] ^ variable[term, 1, j] ^ variable[term, 2, k]
            equations.setdefault((i, j, k), []).append(parity)
    if not ones <= equations.keys():
        raise ArithmeticError("missing monomial")
    pivots = {}
    for key, values in equations.items():
        if len(values) % 2 != int(key in ones):
            raise ArithmeticError("incorrect binary coefficient")
        # If m summands contribute and the goal is t, (m-t)/2 must be negative.
        constraint = (len(values) // 2) % 2
        for value in values:
            constraint ^= value
        while constraint:
            if constraint == 1:
                return
            pivot = constraint.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = constraint
                break
            constraint ^= pivots[pivot]
    free = [k for k in range(1, count+1) if k not in pivots]
    for guess in range(1 << len(free)):
        assignment = 1 | sum(1 << free[k] for k in bits(guess))
        for k in sorted(pivots):
            assignment |= ((assignment & pivots[k]).bit_count() % 2) << k
        if any(sum((-1)**((p & assignment).bit_count() % 2) for p in values)
               != int(key in ones) for key, values in equations.items()):
            continue
        def entry(r, s, i):
            if not (rows[r][s] >> i) & 1:
                return 0
            return -1 if assignment & variable[r, s, i] else 1
        yield tuple(tuple(tuple(entry(r, s, i) for i in range(width))
                          for s, width in enumerate((6, 6, 9))) for r in range(15))


def positive(v):
    return tuple(-x for x in v) if next((x for x in v if x), 0) < 0 else v


def forced(rows):
    available = {tuple(int(i == j) for i in range(6)) for j in range(6)}
    targets = set(map(positive, rows)) - available
    while True:
        # None of the ternary targets can be twice an integral form.
        sums = {positive(tuple(i + e*j for i, j in zip(x, y)))
                for x, y in combinations(available, 2) for e in (1, -1)}
        new = (sums & targets) - available
        if not new:
            return len(targets) + int(not targets <= available)
        available.update(new)


def witness(name):
    result = {}
    for line in Path("data", name + ".txt").read_text().splitlines()[:15]:
        x, y, z = [tuple({"0": 0, "+": 1, "-": -1}[p] for p in word)
                   for word in line.split()]
        if (x != positive(x)) != (y != positive(y)):
            z = tuple(-v for v in z)
        key = tuple(sum(1 << i for i, c in enumerate(row) if c) for row in (x, y, z))
        result[key] = (positive(x), positive(y), z)
    return result


def run(source, destination):
    z = witness("integer")
    b = witness("binary")
    count = lifted = 0
    saw_z = saw_b = False
    seen = set()
    with open(source, encoding="ascii") as f, open(destination, "w", encoding="ascii") as out:
        for line in f:
            seq = iter(map(int, line.split()))
            rows = tuple(zip(seq, seq, seq, strict=True))
            if len(rows) != 15 or rows in seen or tuple(sorted(rows)) != rows:
                raise ArithmeticError("invalid support list")
            seen.add(rows)
            if set(rows) == b.keys():
                saw_b = True
            lower = []
            for signed in signs(rows):
                count += 1
                if all(z.get(k) == v for k, v in zip(rows, signed)):
                    saw_z = True
                lower.append(sum(forced(side) for side in list(zip(*signed))[:2]))
            if lower:
                lifted += 1
                print(min(lower), *[w for _, _, w in rows], file=out)
    print("supports", len(seen), "liftable", lifted, "normalized lifts", count)
    if not (saw_z and saw_b and (len(seen), lifted, count) == (22736, 218, 1064)):
        raise ArithmeticError("unexpected search result")


run(*sys.argv[1:])
