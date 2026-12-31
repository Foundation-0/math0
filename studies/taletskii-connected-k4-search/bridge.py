"""Exact checks for the rooted-branch invariant in BRIDGES.md.

No arguments: check the induction and bridge inequalities. With --blocks:
also check the complete output of branches.cpp on connected orders 1..10.
"""

import argparse
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, prod
import sys


# Rows describe aU + bX + cV + dR <= t. The first three coordinates
# are nonnegative. The final coefficient d is always nonpositive here.
BOUNDS = (
    (100, 0, 0, 0, 89),
    (1000, 0, 0, -500, 483),
    (1000, 0, 0, -700, 358),
    (1000, 1000, 0, 0, 1465),
    (1000, 2000, 0, 0, 2122),
    (1000, 0, 1000, 0, 1572),
    (0, 0, 1000, 0, 786),
    (3000, 0, 1000, -1000, 2382),
    (2000, 0, 1000, -700, 1772),
)
STRUCTURAL = (
    (0, 0, 0, -2, -1), (0, 0, 0, 1, 1),  # 1/2 <= R <= 1
    (0, -1, 0, 0, 0), (0, 1, -1, 0, 0), (-1, 0, 1, 0, 0),  # 0 <= X <= V <= U
)
COUNTS = (1, 1, 2, 6, 21, 112, 853, 11117, 261080, 11716571)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * val * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, val in enumerate(rows[0]) if val)


def vertices():
    """Solve all sets of four independent active constraints by Cramer's rule."""
    faces = BOUNDS + STRUCTURAL
    points = set()
    for active in combinations(faces, 4):
        h = determinant([row[:4] for row in active])
        if h == 0:
            continue
        nums = [determinant([row[:j] + row[4:] + row[j+1:4] for row in active])
                for j in range(4)]
        if h < 0:
            h, nums = -h, [-v for v in nums]
        u, x, v, r = nums
        if all(a*u + b*x + c*v + d*r <= t*h for a, b, c, d, t in faces):
            common = gcd(h, *nums)
            points.add(tuple(n // common for n in nums + [h]))
    require(len(points) == 34, "unexpected vertex count")
    return sorted(points)


def check_bounds(u, x, v, r, h, power):
    """Coordinates are (2^(power/2) * (u,x,v), r) / h, possibly upper bounds."""
    for a, b, c, d, t in BOUNDS:
        left, right = a*u + b*x + c*v, t*h - d*r
        # Both sides are nonnegative. Avoid rational powers even for odd power.
        require((left**2 << max(power, 0)) <= (right**2 << max(-power, 0)),
                ("outside polytope", (u, x, v, r, h, power), (a, b, c, d, t)))


def induction(points):
    checks = 0
    for k in range(5):
        for children in combinations_with_replacement(points, k):
            a = prod(p[0] for p in children)
            b = prod(p[1] if k == 3 else p[2] for p in children)
            r = prod(p[3] for p in children)
            h = prod(p[4] for p in children)
            check_bounds(a + (b if k >= 3 else 0), a, a + (b if k == 4 else 0),
                         h, h + r, 1)
            checks += 1
    # Only U,V,R matter for the remaining tests, so coalesce projections.
    projected = sorted({(u, v, r, h) for u, _, v, r, h in points})
    for children in combinations_with_replacement(projected, 5):
        a, b, r, h = map(prod, zip(*children))
        # With j more children every output coordinate except R is at most 1/sqrt(2).
        for j in range(4):
            require(2 * (a*890**j+b*786**j) * 2**j < (h*2**j+r) * 1000**j,
                    ("tail", children, j))
    require(2 * (890**9 + 786**9) < 1000**9, "degree >= 9")
    # R >= 1/2. The k=0 check covers every (U,X,V) <= 1/sqrt(2).
    print(f"polytope vertices={len(points)} child multisets (0..4)={checks} tail=pass")


def join(points):
    maximum = Fraction(0)
    for (u, x, v, r, h), (w, y, z, s, k) in combinations_with_replacement(points, 2):
        num = v*z + x*(w-z) + y*(u-v)
        den = r*k + s*h - r*s
        require(den > 0, "zero bridge denominator")
        maximum = max(maximum, Fraction(2*num*num, den*den))
    require(maximum < 1, ("bridge bound", maximum))
    print(f"bridge maximum Phi over polytope vertex pairs={maximum} < 1")


def recount(g, root):
    """Direct subset scan for retained profiles, independent of the DFS in branches.cpp."""
    n = ord(g[0]) - 63
    require(1 <= n <= 10 and 0 <= root < n, "invalid root or graph order")
    adj = [0] * n
    bits = "".join(f"{ord(c)-63:06b}" for c in g[1:])
    edges = 0
    for (u, v), bit in zip(((i, j) for j in range(n) for i in range(j)), bits):
        if bit == "1":
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            edges += 1
    x = y = z = ind = with_root = 0
    for s in range(1 << n):
        inside = bool(s & (1 << root))
        if all(not (s & adj[j]) for j in range(n) if s & (1 << j)):
            ind += 1
            with_root += inside
        if all((adj[j] & ~s).bit_count() >= 4 for j in range(n)
               if j != root and s & (1 << j)):
            support = (adj[root] & ~s).bit_count()
            x += not inside
            z += inside and support >= 4
            y += not inside or support >= 3
    return edges - 2*n, x, y, z, ind, with_root


def blocks():
    for n, expected in enumerate(COUNTS, 1):
        require(sys.stdin.readline().split() == ["count", str(n), str(expected)],
                f"unexpected input count for order {n}")
    total = 0
    for line in sys.stdin:
        *fields, graph, root = line.split()
        values = tuple(map(int, fields))
        require(values == recount(graph, int(root)), ("recount", line.strip()))
        e, x, y, z, i, t = values
        require(0 <= x <= x+z <= y and 0 <= 2*t <= i, "structural inequality")
        check_bounds(y, x, x+z, i-t, i, -e-1)
        total += 1
    require(total == 3461, ("frontier size", total))
    print(f"graphs={sum(COUNTS)} roots={sum(n*c for n, c in enumerate(COUNTS, 1))}"
          f" frontier recounts={total} pass")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", action="store_true", help="process branches.cpp stdin")
    args = parser.parse_args()
    pts = vertices()
    induction(pts)
    join(pts)
    if args.blocks:
        blocks()
