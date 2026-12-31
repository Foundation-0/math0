"""Exploratory optional SAT search on reflection-invariant boxes."""

import sys
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def find(w, h, d, sym, lim=32, setting=""):
    require(sym in (2, 3) and min(w, h, d) > 0, 'sym in (2, 3) and min(w, h, d) > 0')
    pool = IDPool()
    grid = list(product(range(-w, w + 1, 2), range(h + 1), range(-d, d + 1, 2)))

    def orbit(p):
        x, y, z = p
        if sym & 1:
            x = abs(x)
        if sym & 2:
            z = abs(z)
        if sym & 4:
            y = min(y, h - y)
        return (x, y, z)

    v = {p: pool.id(orbit(p)) for p in grid}
    c = []
    for i in range(3):
        c.append(list({v[p] for p in grid if p[i] == grid[0][i]}))
        c.append(list({v[p] for p in grid if p[i] == grid[-1][i]}))
    cover = {}

    def OR(L):
        L = tuple(sorted(set(L)))
        if len(L) == 1:
            return L[0]
        if L not in cover:
            t = pool.id()
            c.append([-t, *L])
            for a in L:
                c.append([-a, t])
            cover[L] = t
        return cover[L]

    used = {}

    def xor(L):
        L = list(sorted(a for a, m in Counter(L).items() if m % 2))
        if not L:
            return
        while len(L) > 2:
            R = []
            if len(L) % 2:
                R.append(L.pop())
            while L:
                a, b = L.pop(), L.pop()
                if (a, b) not in used:
                    t = pool.id()
                    c.extend([[-t, a, b], [-t, -a, -b], [t, -a, b], [t, a, -b]])
                    used[a, b] = t
                R.append(used[a, b])
            L = R
        if len(L) == 2:
            a, b = L
            c.extend([[a, -b], [-a, b]])
        else:
            c.append([-L[0]])

    xor(v.values())
    directions = defaultdict(lambda: defaultdict(set))
    for (x, y, z), (a, b, f) in combinations(grid, 2):
        i, j, k = a - x, b - y, f - z
        g = gcd(i, j, k)
        i, j, k = i // g, j // g, k // g
        if (
            (sym & 2 and k < 0)
            or (sym & 4 and j < 0)
            or (sym & 1 and not sym & 4 and j < 0 and i != 0)
        ):
            continue
        if sym & 1 and not sym & 4 and j < 0 and i == 0 and sym & 2:
            continue
        row = directions[i, j, k][(x * j - y * i, y * k - z * j, x * k - z * i)]
        row.add((x, y, z))
        row.add((a, b, f))
    for dr, lines in sorted(directions.items(), key=lambda t: len(t[1])):
        lits = []
        for L in lines.values():
            vals = [v[p] for p in L]
            lits.extend(vals)
            lits.append(OR(vals))
        xor(lits)
    # Exclude planar solutions. A set invariant under reflection in x = 0
    # with a point off it spans space as soon as its yz image spans a plane.
    if sym & 1 and sym & 2:
        for i in range(h + 1):
            c.append(list(set(v[p] for p in grid if p[1] != i)))
    if sym == 2:
        # A planar xy projection in a line meeting all four bounds is diagonal.
        for sign in (-1, 1):
            c.append(
                list(set(v[p] for p in grid if sign * h * p[0] != w * (2 * p[1] - h)))
            )
    if "cap" in setting:
        for x in range(-w, w + 1, 2):
            for y in range(h + 1):
                if (x - y) % 2 == 0:
                    c.append([-v[x, y, d]])
    if "p" in setting and "cap" not in setting:
        for x in range(-w, w + 1, 2):
            for y in range(h + 1):
                if y % 2:
                    c.append([-v[x, y, d]])
    # Count expanded orbits with a totalizer.
    c.extend(
        CardEnc.atmost(
            list(v.values()), bound=lim, vpool=pool, encoding=EncType.totalizer
        ).clauses
    )
    print((w, h, d, sym, lim, setting), len(c), pool.top, flush=True)
    with Solver(name="cadical195", bootstrap_with=c) as s:
        while s.solve():
            m = set(s.get_model())
            points = [p for p in grid if v[p] in m]
            print("hit", len(points), points, flush=True)
            if len(points) <= 26:
                break
            s.add_clause([-v[p] for p in points])
            s.append_formula(
                CardEnc.atmost(
                    list(v.values()),
                    bound=len(points) - 2,
                    vpool=pool,
                    encoding=EncType.totalizer,
                ).clauses
            )
        print("done", s.accum_stats())


if __name__ == "__main__":
    find(*map(int, sys.argv[1:6]), *sys.argv[6:])
