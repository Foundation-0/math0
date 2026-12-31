"""Recompute the certificate weights by an exact one-dimensional envelope search."""
from fractions import Fraction
from math import ceil
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def candidates(q):
    # With L fixed the largest acceptable D is a minimum of affine functions of H.
    # Between changes of the active function the objective is a ratio of affine
    # functions, so the nearest integers on either side of each change suffice.
    for line in range(q, 3*q):
        intercepts = []
        for s in range(q+1):
            e = max(0, 3*s-line)**2 // 8
            if (3*s-2*line)*s > 2*e:
                break
            intercepts.append(s**3 - s*e)
        if len(intercepts) != q+1:
            continue
        slopes = set()
        for j in range(1, q+1):
            top = max(Fraction(intercepts[j]-intercepts[i], j-i) for i in range(j))
            slopes.update((ceil(top)-1, ceil(top)))
        for slab in sorted(slopes):
            target = min(x + (q-i)*slab for i, x in enumerate(intercepts))
            if target > 0:
                yield line, slab, target


def strength(q, n, r, params):
    l, h, d = params
    cost = [d]*(r-2) + [h,l,1]
    for _ in range(n-3):
        cost = [a + (q-1)*b for a,b in zip(cost, cost[1:]+[0], strict=True)]
    return Fraction(d*q**(n-3), cost[0])


menu = {}
rows = (root / "data/bounds.tsv").read_text(encoding="ascii").splitlines()[1:]
for row in rows:
    q,n,r,prior,claimed,l,h,d = map(int, row.split())
    if q not in menu:
        menu[q] = list(candidates(q))
    score, weights = max((strength(q,n,r,w),w) for w in menu[q])
    if weights != (l,h,d) or ceil(score) != claimed or claimed <= prior:
        raise ValueError((q,n,r,score,weights))
print(f"Search reproduced {len(rows)} integer certificates.")
