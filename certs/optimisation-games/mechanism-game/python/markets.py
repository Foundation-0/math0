"""Combinatorial auctions, revenue equivalence and strict two-sided markets."""

from fractions import Fraction as F
from itertools import chain, permutations, product

from common import require


# Bundle indices are bit masks. Every item can also remain unsold (owner 0).
def bundles(owners):
    return tuple(sum(1 << k for k, who in enumerate(owners) if who == i)
                 for i in range(1, 5))


ALLOCATIONS = tuple(map(bundles, product(range(5), repeat=3)))


def welfare(table, a, omitted=None):
    return sum(row[s] for i, (row, s) in enumerate(zip(table, ALLOCATIONS[a]))
               if i != omitted)


def optimize(table, omitted=None):
    # A discarded bidder must receive nothing. Ties favor the first allocation.
    choices = (a for a, masks in enumerate(ALLOCATIONS)
               if omitted is None or masks[omitted] == 0)
    a = max(choices, key=lambda x: welfare(table, x, omitted))
    return a, welfare(table, a, omitted)


def reports(v):
    for scale in (0, F(1, 2), F(7, 8), F(9, 8), 2):
        yield tuple(scale * x for x in v)
    for target in range(1, 8):
        for price in (F(1, 2) * v[7], 2 * v[7]):
            yield tuple(price if s & target == target else 0 for s in range(8))


def auction(kind, r):
    table = [tuple(r.q() for _ in range(8)) for _ in range(4)]
    for row in table:
        require(row[0] == 0, "empty bundle")
        require(all(row[s] <= row[s | bit] for s in range(8)
                    for bit in (1, 2, 4)), "free disposal")
    win, best = optimize(table)
    require(r.integer(0, 124) == win and r.q() == best, "efficient allocation")
    if kind == "paybid":
        i = r.integer(0, 3)
        lie = tuple(r.q() for _ in range(8))
        require(all(0 <= z <= v for z, v in zip(lie, table[i])), "underbid")
        require(all(lie[s] <= lie[s | bit] for s in range(8)
                    for bit in (1, 2, 4)), "bid monotonicity")
        changed = table.copy()
        changed[i] = lie
        alt, _ = optimize(changed)
        bundle = ALLOCATIONS[alt][i]
        gain = table[i][bundle] - lie[bundle]  # Truth pays its entire value.
        require(r.integer(0, 124) == alt and r.q() == gain, "pay-bid outcome")
        require(gain > 0, "strict gain from shading")
        return

    for i, row in enumerate(table):
        _, outside = optimize(table, i)
        payment = outside - welfare(table, win, i)
        utility = row[ALLOCATIONS[win][i]] - payment
        require(r.q() == outside, "welfare without bidder")
        require(r.q() == payment, "Clarke pivot")
        require(payment >= 0 and utility >= 0, "transfer or participation")
        grid = list(reports(row))
        require(row not in grid and len(set(grid)) == 19, "distinct lies")
        for lie in grid:
            changed = table.copy()
            changed[i] = lie
            alt, _ = optimize(changed)
            price = outside - welfare(table, alt, i)
            require(r.integer(0, 124) == alt, "misreport allocation")
            require(r.q() == price, "misreport price")
            require(utility >= row[ALLOCATIONS[alt][i]] - price, "DSIC")


def myerson(r):
    n = r.integer(2, 32)
    bid, utility, second, slope, revenue = (r.q() for _ in range(5))
    # U(t) = utility*t^n integrates the win probability t^(n-1).
    require(n * utility == 1, "envelope integral")
    require(n * second == n - 1, "second-price payment integral")
    require(bid == 1 - utility == second, "payment identity")
    # Compare both coefficients of d/dr [t*r^(n-1) - bid*r^n].
    require(slope == n - 1 and n * bid == slope, "best response")
    require((n + 1) * revenue == n * bid, "expected revenue")


def ranking(r, n):
    row = tuple(r.integer(0, n - 1) for _ in range(n))
    require(len(set(row)) == n, "permutation expected")
    return row


def ranks(rows):
    return [tuple(row.index(k) for k in range(len(rows))) for row in rows]


def deferred(men, women):
    n = len(men)
    rank = ranks(women)
    proposals = [iter(row) for row in men]
    held = [None] * n
    free = list(range(n))
    while free:
        i = free.pop()
        j = next(proposals[i])
        old = held[j]
        if old is None or rank[j][i] < rank[j][old]:
            held[j] = i
            if old is not None:
                free.append(old)
        else:
            free.append(i)
    return tuple(held.index(i) for i in range(n))


def stable_set(men, women):
    left = ranks(men)
    right = ranks(women)
    n = len(men)
    for partner in permutations(range(n)):
        husband = [0] * n
        for i, j in enumerate(partner):
            husband[j] = i
        if all(left[i][partner[i]] <= left[i][j] or
               right[j][husband[j]] <= right[j][i]
               for i in range(n) for j in range(n)):
            yield partner


def matching(kind, r):
    n = r.integer(3, 8)
    require(n == 3 if kind == "roth" else n in (6, 8), "market size")
    men, women = ([ranking(r, n) for _ in range(n)] for _ in range(2))
    first, other = ranking(r, n), ranking(r, n)
    require(deferred(men, women) == first, "deferred acceptance")
    stable = list(stable_set(men, women))
    require(len(stable) == 2 and set(stable) == {first, other}, "stable set")
    require(all(row.index(first[i]) <= row.index(p[i])
                for i, row in enumerate(men) for p in stable), "men-optimality")

    # If a stable rule picks first, woman j forces other. If it picks other,
    # man i forces first. Each comparison uses the agent's true ranking.
    j = r.integer(0, n - 1)
    changed = women.copy()
    changed[j] = ranking(r, n)
    require(list(stable_set(men, changed)) == [other], "woman forces outcome")
    require(deferred(men, changed) == other, "DA on woman's report")
    require(women[j].index(other.index(j)) < women[j].index(first.index(j)),
            "woman improves")
    i = r.integer(0, n - 1)
    changed = men.copy()
    changed[i] = ranking(r, n)
    require(list(stable_set(changed, women)) == [first], "man forces outcome")
    require(men[i].index(first[i]) < men[i].index(other[i]), "man improves")


def verify(kind, r):
    if kind in ("vcg", "paybid"):
        auction(kind, r)
    elif kind == "myerson":
        myerson(r)
    else:
        matching(kind, r)


def records():
    units = (
        (0, 36, 24, 141, 6, 46, 37, 150),
        (0, 20, 41, 80, 105, 128, 145, 180),
        (0, 78, 25, 86, 37, 119, 88, 160),
        (0, 12, 44, 60, 6, 36, 140, 146),
    )
    table = [tuple(F(z, 12) for z in row) for row in units]
    win, best = optimize(table)
    data = [*chain.from_iterable(table), win, best]
    witness = []
    for i, row in enumerate(table):
        _, outside = optimize(table, i)
        witness.extend((outside, outside - welfare(table, win, i)))
        for lie in reports(row):
            changed = table.copy()
            changed[i] = lie
            alt, _ = optimize(changed)
            witness.extend((alt, outside - welfare(table, alt, i)))
    yield ("vcg", "complements", *data, *witness)
    lie = tuple(v * F(7, 8) for v in table[0])
    alt, _ = optimize([lie] + table[1:])
    mask = ALLOCATIONS[alt][0]
    yield ("paybid", "shading", *data, 0, *lie, alt, table[0][mask] - lie[mask])
    for n in (2, 4):
        k = F(n - 1, n)
        yield ("myerson", f"uniform-{n}", n, k, F(1, n), k, n - 1, F(n - 1, n + 1))

    # Each block lists men's rankings, women's rankings, both stable outcomes,
    # then the indices and reports of the manipulating woman and man.
    for n, block in (
        (3, """
        102 012 021
        012 102 102
        102 012
        0 021 0 120
        """),
        (6, """
        045123 041352 342015 340251 412053 321504
        205431 315204 412305 315042 041235 312405
        012345 410325
        0 215430 0 054123
        """),
        (8, """
        31627540 34017625 50273416 52746310 64572031 61307524 25471306 71520643
        24731560 75410362 25064173 17042563 12506473 01273564 17524036 12604753
        13504627 23507641
        1 73410562 0 31527640
        """),
    ):
        kind = "roth" if n == 3 else "matching"
        yield (kind, f"stable-{n}", n, *(int(c) for c in block if c.isdigit()))
