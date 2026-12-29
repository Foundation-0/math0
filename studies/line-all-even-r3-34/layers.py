"""Three parallel layers with identical caps. All computations are integral."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def equations(A, grid):
    n = len(grid)
    rows = defaultdict(int)
    for i, (x, y) in enumerate(grid):
        for a, b in A:
            w = absdir(2 * x - 2 * a, 2 * y - 2 * b)
            if w != (0, 0):
                rows[w] ^= 1 << i
    for (x, y), (a, b) in combinations(A, 2):
        w = absdir(x - a, y - b)
        rows[w] ^= 1 << n
        if (x + a) % 2 == (y + b) % 2 == 0 and ((x + a) // 2, (y + b) // 2) in grid:
            rows[w] ^= 1 << grid.index(((x + a) // 2, (y + b) // 2))
    rows[0, 0] = sum(1 << grid.index(p) for p in A if p in grid) ^ ((len(A) % 2) << n)
    rows[None] = (1 << n) - 1
    return rows.values()


def absdir(x, y):
    return (x, y) if (x, y) > (0, 0) else (-x, -y)


def space(A, grid):
    n = len(grid)
    piv = {}
    for t in equations(A, grid):
        while t:
            i = (t & -t).bit_length() - 1
            if i == n:
                return
            if i not in piv:
                piv[i] = t
                break
            t ^= piv[i]
    ans = []
    for j in range(n, -1, -1):
        if j in piv:
            continue
        t = 1 << j
        for i in reversed(sorted(piv)):
            t |= ((t & piv[i]).bit_count() % 2) << i
        ans.append(t & ((1 << n) - 1))
    return ans


def bad(B):
    lines = defaultdict(set)
    for (x, y), (a, b) in combinations(B, 2):
        d = gcd(x - a, y - b)
        u, v = absdir((x - a) // d, (y - b) // d)
        lines[(u, v)].add((v * x - u * y, x, y))
        lines[(u, v)].add((v * x - u * y, a, b))
    return [w for w, L in lines.items() if (len(L) - len(set(x[0] for x in L))) % 2]


def enumerate_space(V):
    t = V[0]
    yield t
    for i in range(1, 1 << (len(V) - 1)):
        t ^= V[(i & -i).bit_length()]
        yield t


def box_optimum():
    """Search every allowed nonempty cap, including all translates and degeneracies."""
    cap_sites = list(product(range(0, 7, 2), range(0, 5, 2)))
    grid = list(product(range(-1, 8), range(-1, 6)))
    dims = Counter()
    best = 35
    hits = []
    for k in range(1, 13):
        for A in combinations(cap_sites, k):
            V = space(A, grid)
            if V is None:
                continue
            dims[len(V) - 1] += 1
            for t in enumerate_space(V):
                size = t.bit_count() + 2 * k
                if size > 34:
                    continue
                B = [p for i, p in enumerate(grid) if t >> i & 1]
                if bad(B):
                    continue
                # Spanning follows here from A having three noncollinear points.
                x, y = A[0]
                require(any(
                    (a - x) * (d - y) != (b - y) * (c - x)
                    for (a, b), (c, d) in combinations(A, 2)
                ), 'any( (a - x) * (d - y) != (b - y) * (c - x) for (a, b), (c, d) in combinations(A, 2) )')
                best = min(best, size)
                hits.append((A, tuple(B)))
    return dims, best, hits


if __name__ == "__main__":
    import json
    from pathlib import Path

    freq, best, solutions = box_optimum()
    print("Box dimensions and frequencies", sorted(freq.items()))
    print(
        "Consistent systems",
        sum(freq.values()),
        "middle layers",
        sum(n << i for i, n in freq.items()),
    )
    require(best == 34, 'best == 34')
    print("Minimum", best, "number of minimizers", len(solutions))
    require(len(solutions) == 2, 'len(solutions) == 2')
    seed = json.loads(Path(__file__).with_name("seeds.json").read_text())["new"]
    ref = tuple(tuple(map(tuple, seed[k])) for k in ("A", "B"))
    reflected = tuple(tuple(sorted((x, 4 - y) for x, y in L)) for L in ref)
    require(set(solutions) == {ref, reflected}, 'set(solutions) == {ref, reflected}')
    for h in solutions:
        print("Minimizer", h)
