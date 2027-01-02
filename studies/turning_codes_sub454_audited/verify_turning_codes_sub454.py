#!/usr/bin/env python3
"""Independent finite certificates for the turning-code audit. No external input.
The 36 integer flow vectors and the specified witness coordinates are data.
For the continuous extensions and counting proofs see the accompanying report.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial, lcm, prod
import json


def verify(truth, context):
    if not truth:
        raise ValueError(str(context))




# With rows ordered by (xy-knot, t, 2r), dense columns in certificate cycle order.
ROWS = (
    (0, 0, 0, 20, 20, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 20, 0, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 10, 10, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 0, 0, 10, 10, 0, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 20, 0, 0, 20, 20, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 20, 0, 20, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 9, 9, 0, 0, 0, 0, 0, 0, 0, 18, 15, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 18),
    (0, 0, 4, 3, 3, 4, 0, 0, 0, 0, 0, 10, 10, 8, 10, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 16, 9, 0, 0, 11, 16, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 4, 0, 14),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 32, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0),
    (0, 8, 0, 6, 6, 0, 0, 5, 5, 0, 11, 0, 6, 5, 0, 15, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 13, 0, 10, 0, 0, 0, 0, 8, 0, 6, 6, 0, 6, 0, 0, 0, 5, 5, 0, 8, 0, 0, 3, 2, 1, 1),
    (2, 6, 1, 5, 3, 3, 1, 4, 3, 3, 8, 1, 7, 3, 2, 13, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 5, 2, 12, 2, 5, 1, 0, 0, 2, 5, 2, 5, 3, 3, 3, 3, 0, 1, 4, 3, 2, 10, 4, 0, 1, 1, 0, 0),
    (3, 4, 3, 3, 0, 6, 2, 3, 0, 5, 10, 3, 3, 0, 7, 12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 3, 4, 6, 6, 4, 5, 1, 0, 0, 4, 5, 3, 4, 0, 6, 0, 5, 0, 3, 3, 0, 5, 8, 6, 0, 0, 0, 0, 0),
    (0, 3, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 9, 7, 0, 29, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 20, 0, 0, 0, 0, 0, 0, 18, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 0, 7),
    (0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 9, 3, 6, 26, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 3, 9, 4, 16, 0, 0, 2, 0, 0, 6, 13, 0, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 3, 2, 0, 5),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 14, 22, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 5, 8, 7, 10, 0, 0, 6, 0, 0, 8, 16, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0),
    (0, 3, 0, 4, 5, 0, 0, 4, 3, 0, 6, 0, 3, 4, 0, 4, 4, 3, 0, 4, 0, 5, 4, 0, 4, 6, 3, 0, 4, 3, 4, 3, 4, 4, 4, 5, 5, 0, 3, 0, 4, 0, 4, 3, 4, 5, 0, 4, 0, 4, 3, 0, 4, 0, 3, 0, 4, 4, 0, 3, 0, 0, 1, 1, 1, 0),
    (2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 4, 2, 2, 2, 2, 4, 3, 2, 2, 2, 2, 4, 2, 2, 6, 4, 1, 2, 4, 4, 3, 3, 4, 4, 4, 6, 4, 2, 1, 2, 2, 2, 2, 3, 4, 4, 2, 2, 2, 3, 2, 2, 2, 2, 4, 2, 2, 2, 2, 4, 0, 0, 0, 0, 0, 0),
    (3, 0, 4, 0, 0, 4, 4, 0, 0, 5, 5, 3, 0, 0, 4, 4, 3, 0, 3, 0, 4, 5, 0, 4, 5, 4, 0, 3, 4, 4, 3, 3, 4, 5, 4, 5, 5, 3, 0, 4, 0, 4, 0, 4, 4, 5, 4, 0, 5, 0, 0, 3, 0, 4, 3, 4, 0, 0, 4, 3, 1, 1, 0, 0, 0, 0),
    (0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 5, 8, 0, 10, 12, 1, 0, 0, 0, 0, 4, 0, 7, 8, 4, 0, 7, 9, 0, 0, 6, 7, 6, 6, 0, 0, 4, 0, 7, 0, 0, 7, 8, 0, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 0, 6),
    (0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 3, 3, 4, 6, 10, 9, 0, 0, 0, 0, 0, 3, 4, 7, 7, 2, 3, 6, 7, 0, 0, 6, 7, 6, 7, 0, 3, 2, 5, 3, 0, 0, 7, 9, 0, 6, 5, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 4),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 11, 9, 8, 0, 0, 0, 0, 0, 0, 7, 7, 6, 0, 5, 5, 5, 0, 0, 8, 7, 6, 7, 0, 5, 0, 7, 0, 0, 0, 11, 12, 0, 11, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0),
    (0, 7, 0, 10, 13, 0, 0, 11, 11, 0, 8, 0, 7, 5, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 7, 0, 0, 0, 0, 7, 0, 12, 5, 0, 12, 0, 0, 0, 11, 11, 0, 7, 0, 0, 1, 1, 1, 0),
    (2, 4, 4, 8, 6, 6, 4, 7, 6, 6, 7, 2, 4, 3, 3, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 7, 1, 0, 0, 2, 6, 7, 2, 3, 3, 5, 6, 0, 4, 8, 6, 5, 7, 1, 0, 0, 1, 0, 0),
    (4, 2, 9, 3, 0, 12, 8, 3, 0, 12, 6, 4, 1, 0, 5, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 3, 1, 4, 2, 1, 0, 0, 5, 2, 9, 3, 0, 4, 0, 12, 0, 9, 3, 0, 11, 7, 4, 0, 0, 0, 0, 0),
    (0, 2, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 13, 11, 0, 18, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 11, 0, 0, 0, 0, 0, 0, 23, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 12),
    (1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 4, 11, 5, 9, 16, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2, 4, 6, 0, 0, 5, 0, 0, 11, 14, 0, 0, 9, 11, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 3, 0, 9),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 6, 0, 22, 11, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 3, 2, 4, 3, 0, 0, 13, 0, 0, 21, 9, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0),
    (0, 6, 0, 5, 7, 0, 0, 5, 5, 0, 7, 0, 4, 4, 0, 10, 7, 1, 0, 1, 0, 2, 2, 0, 3, 2, 1, 0, 2, 4, 2, 2, 2, 3, 2, 2, 2, 0, 4, 0, 9, 0, 6, 2, 2, 2, 0, 5, 0, 6, 4, 0, 5, 0, 1, 0, 5, 5, 0, 6, 0, 0, 2, 1, 1, 1),
    (2, 4, 2, 3, 3, 3, 2, 3, 3, 3, 4, 2, 3, 2, 1, 14, 5, 1, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 3, 1, 2, 2, 3, 2, 3, 2, 2, 3, 1, 9, 2, 2, 2, 2, 2, 2, 3, 2, 4, 2, 2, 3, 3, 1, 2, 5, 2, 3, 6, 1, 0, 1, 0, 0, 0),
    (3, 2, 3, 2, 0, 7, 3, 2, 0, 5, 6, 3, 2, 0, 5, 8, 6, 0, 1, 0, 2, 2, 0, 2, 3, 3, 0, 1, 2, 2, 1, 2, 3, 3, 2, 5, 2, 3, 2, 5, 2, 4, 2, 2, 2, 2, 5, 2, 4, 2, 0, 3, 0, 5, 1, 3, 2, 0, 5, 7, 3, 1, 0, 0, 0, 0),
    (0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 19, 18, 0, 0, 0, 0, 0, 1, 0, 4, 5, 1, 0, 4, 5, 0, 0, 3, 4, 3, 3, 0, 0, 7, 0, 13, 0, 0, 3, 4, 0, 0, 14, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 0, 6),
    (0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 2, 6, 4, 7, 18, 15, 0, 0, 0, 0, 0, 1, 1, 4, 5, 0, 1, 3, 4, 0, 0, 4, 4, 3, 4, 0, 3, 5, 5, 9, 0, 0, 4, 5, 0, 5, 9, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 2, 0, 5),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 0, 12, 14, 13, 0, 0, 0, 0, 0, 0, 3, 5, 4, 0, 1, 2, 2, 0, 0, 6, 6, 4, 4, 0, 5, 4, 6, 5, 0, 0, 8, 7, 0, 9, 7, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 12, 3, 0, 0, 0, 0),
    (0, 4, 0, 11, 9, 0, 0, 9, 11, 0, 4, 0, 3, 4, 0, 2, 3, 4, 0, 4, 0, 3, 2, 0, 1, 1, 1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 3, 0, 1, 0, 2, 0, 4, 2, 2, 4, 0, 4, 0, 10, 3, 0, 10, 0, 4, 0, 9, 9, 0, 5, 0, 0, 1, 1, 1, 0),
    (2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 2, 2, 2, 2, 4, 2, 2, 5, 5, 2, 2, 5, 5, 4, 5, 5, 5, 5, 4, 0, 0, 0, 0, 0, 0),
    (4, 0, 9, 0, 0, 9, 9, 0, 0, 11, 5, 4, 0, 0, 4, 2, 2, 0, 4, 0, 5, 2, 0, 2, 1, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 0, 2, 0, 5, 0, 2, 2, 6, 4, 0, 11, 0, 0, 4, 0, 9, 4, 9, 0, 0, 9, 4, 1, 1, 0, 0, 0, 0),
    (0, 1, 0, 4, 5, 0, 0, 0, 0, 0, 0, 0, 10, 13, 0, 11, 16, 1, 0, 0, 0, 0, 3, 0, 3, 5, 2, 0, 2, 4, 0, 0, 1, 2, 1, 3, 0, 0, 2, 0, 7, 0, 0, 5, 8, 0, 0, 15, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 0, 11),
    (1, 0, 2, 1, 2, 2, 0, 0, 0, 0, 0, 6, 6, 6, 11, 9, 9, 0, 0, 0, 0, 0, 2, 2, 3, 5, 1, 1, 2, 3, 0, 0, 2, 3, 2, 3, 0, 1, 1, 4, 2, 0, 0, 8, 8, 0, 10, 9, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 1, 2, 0, 8),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 19, 8, 6, 0, 0, 0, 0, 0, 0, 7, 2, 2, 0, 2, 1, 1, 0, 0, 4, 4, 2, 3, 0, 3, 0, 4, 0, 0, 0, 16, 11, 0, 21, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 15, 5, 0, 0, 0, 0),
)



def check_a():
    # Quarter units. The three corner triangles and central triangle are
    # obtained by joining all edge midpoints.
    xy = [(0,0), (0,2), (2,2), (0,1), (1,2), (1,1)]
    cells = [(0,3,5), (3,1,4), (5,4,2), (3,4,5)]
    D = 480
    keys = list(product(range(6), range(2), range(3)))
    rows = dict(zip(keys, ROWS, strict=True))
    fine = tuple(range(12)) + (7,8)

    def sector(a):
        return fine[a] // 2

    def gap(a, b):
        return (sector(b)-sector(a)) % 6

    def rotate(t):
        return [t[i:]+t[:i] for i in range(3)]

    def enclosing(t):
        return all(0 < (fine[b]-fine[a]) % 12 < 6 for a,b,_ in rotate(t))

    # Enumerate physical bucket triples first, then put them in column order.
    good = []
    for trio in combinations(range(14),3):
        t = tuple(sorted(trio, key=fine.__getitem__))
        if enclosing(t):
            good.append(t)
    good.sort(key=lambda t:(tuple(fine[i] for i in t),t))
    verify(len(good)==60, "origin templates")
    cycles = good + [(7,13,i) if i<2 else (12,8,i) for i in range(6)]
    arcs = [rotate(c) for c in cycles]
    triples = set(sum(arcs, []))
    pairs = sorted({t[:2] for t in triples})
    verify(len(triples)==198 and len(pairs)<=198, "distinct transitions")

    def marginals(x,y,t,r):
        p = [x,1-y,y+(1-y)*t]
        p += [1-a for a in p]
        result = [s for a in p for s in (1-a,a)]
        k = r*result[8]
        result.extend([result[7]-k,k])
        result[7], result[8] = k, result[8]-k
        verify(min(result)>=0 and sum(result)==6, "invalid masses")
        return tuple(Q(a,6) for a in result)

    def projection(row):
        b = [0]*14
        e = Counter()
        for k, group in zip(row,arcs,strict=True):
            if k:
                for i,j,_ in group:
                    b[i] += k
                    e[i,j] += k
        return tuple(b),e

    close = {}
    masks = {}
    for key,row in rows.items():
        i,t,u = key
        x,y = xy[i]
        expected = marginals(Q(x,4),Q(y,4),t,Q(u,2))
        verify(all(type(v)==int and v>=0 for v in row) and sum(row)==160,key)
        bins,edges = projection(row)
        verify(bins==tuple(D*s for s in expected) and sum(edges.values())==D,key)
        masks[key] = sum(1<<j for j,a in enumerate(row) if a)
        options = [(a,b,c) for j,group in enumerate(arcs) if row[j] for a,b,c in group
                   if enclosing((a,b,c)) and {gap(a,b),gap(b,c)}=={2,3}]
        verify(options, ("opening",key))
        close[key] = min(options)

    # For t in [1,2], log t = sum_j (1-1/t)^j / j. Power floor errors
    # are <2 units by induction, so term errors are <3 units. The tail
    # after j=100 is <=2^-100/101, less than one unit at this scale.
    scale = 1 << 92

    def series(a,b):
        verify(0 <= 2*a <= b, "log series domain")
        power = scale
        total = 0
        for j in range(1,101):
            power = power*a//b
            total += power//j
        return total,total+301

    lo2,hi2 = series(1,2)

    @cache
    def log_range(k):
        verify(type(k)==int and k>0, ("log",k))
        s = k.bit_length()-1
        low,high = series(k-(1<<s),k)
        return low+s*lo2,high+s*hi2

    def ceil(p,q):
        return -((-p)//q)

    target = log_range(227)[0]-log_range(50)[1]
    e_lower = sum(Q(1,factorial(k)) for k in range(21))

    def defect(a,b,d):
        if a==b:
            return 0
        whole = ceil(b*scale*e_lower.denominator,d*e_lower.numerator)
        if a:
            return min(whole,ceil((b-a)**2*scale,8*a*d))
        return whole

    def entropy_upper(flow):
        bins,edges = projection(flow)
        n = sum(bins)
        coeff = Counter({n:n})
        for k in bins:
            coeff[k] -= k
        for k in edges.values():
            coeff[k] -= k
        for k in flow:
            coeff[k] += 3*k
        verify(sum(coeff.values())==0 and coeff[0]==0, "entropy normalisation")
        score = sum(v*log_range(k)[int(v>0)] for k,v in coeff.items() if v)
        return ceil(score,n), bins, n

    # A budget timeout cannot exclude a target. Instead check an integer
    # power-product inequality at each knot for 22/5.
    failed = []
    for key,flow in rows.items():
        bins,edges = projection(flow)
        left = (D*5)**D * prod(k**(3*k) for k in flow if k)
        right = 22**D * prod(k**k for k in (*bins,*edges.values()) if k)
        if left>right:
            failed.append(key)
    verify(failed,"no exact 4.40 witness")

    def area2(q):
        (x,y),(a,b),(s,t) = q
        return abs((a-x)*(t-y)-(s-x)*(b-y))

    verify(all(area2([xy[i] for i in c])==1 for c in cells), "root areas")
    unit = tuple(tuple(Q(int(i==j)) for i in range(3)) for j in range(3))
    interval = (Q(0),Q(1))
    physical = {}
    counts = []
    volumes = []
    worst = -scale*100
    maximum_depth = 0
    for cell,half in product(cells,range(2)):
        @cache
        def vertex(lam,t,u):
            verify(min(lam)>=0 and sum(lam)==1 and 0<=t<=1 and 0<=u<=1, "domain")
            xx,yy = (sum(v*xy[i][j] for v,i in zip(lam,cell))/4 for j in (0,1))
            rr = (u+half)/2
            mix = [(a*b*c,rows[i,j,k+half]) for (i,a),(j,b),(k,c)
                   in product(zip(cell,lam),enumerate((1-t,t)),enumerate((1-u,u))) if a*b*c]
            denom = lcm(*(a.denominator for a,_ in mix))
            weights = [(int(a*denom),row) for a,row in mix]
            flow = [sum(a*row[h] for a,row in weights) for h in range(66)]
            score,bins,n = entropy_upper(flow)
            verify(n==D*denom and bins==tuple(q*n for q in marginals(xx,yy,t,rr)),
                   "interpolation")
            location = (xx,yy,t,rr)
            if location in physical:
                other,m = physical[location]
                verify(all(a*m==b*n for a,b in zip(flow,other)),"shared face")
            else:
                physical[location] = (flow,n)
            return score,bins,n

        def volume(tri,s,t):
            return area2([v[:2] for v in tri])*(s[1]-s[0])*(t[1]-t[0])
        stack = [(unit,interval,interval,0)]
        covered = Q(0)
        passed = 0
        while stack:
            tri,ts,us,depth = stack.pop()
            verify(depth<60, "subdivision failed")
            vol = volume(tri,ts,us)
            verify(vol==Q(1,2**depth), "partition invariant")
            facts = [vertex(*p) for p in product(tri,ts,us)]
            den = lcm(*(v[2] for v in facts))
            aligned = [tuple(k*(den//n) for k in bins) for _,bins,n in facts]
            upper = max(v[0] for v in facts)-target
            upper += sum(defect(min(s),max(s),den) for s in zip(*aligned))
            if upper < 0:
                worst = max(upper,worst)
                passed += 1
                covered += vol
                maximum_depth = max(maximum_depth,depth)
                continue
            # On simplex coordinates half the L1 distance equals L-infinity.
            widths = [max(abs(a-b) for a,b in zip(tri[i],tri[(i+1)%3]))
                      for i in range(3)] + [ts[1]-ts[0],us[1]-us[0]]
            cut = widths.index(max(widths))
            if cut<3:
                i,j = cut,(cut+1)%3
                mid = tuple((a+b)/2 for a,b in zip(tri[i],tri[j]))
                for idx in (i,j):
                    sub = tri[:idx]+(mid,)+tri[idx+1:]
                    stack.append((sub,ts,us,depth+1))
            else:
                old = ts if cut==3 else us
                mid = sum(old)/2
                for sub in ((old[0],mid),(mid,old[1])):
                    stack.append((tri,sub if cut==3 else ts,us if cut==3 else sub,depth+1))
        verify(covered==1, "prism volume")
        counts.append([passed,vertex.cache_info().currsize])
        volumes.append(str(covered/8))
    verify(tuple(map(sum,zip(*counts)))==(5287,7756),counts)
    verify(worst*(1<<56) <= -155460550955*scale and worst*10**9<=-2157*scale, worst)

    # Flood the directed pair-state supports, without contracting knots.
    @cache
    def components(mask):
        adj = defaultdict(set)
        for j,group in enumerate(arcs):
            if (mask>>j)&1:
                for a,b,c in group:
                    adj[a,b].add((b,c))
        unseen = set(adj)
        groups = []
        while unseen:
            start = min(unseen)
            reached = {start}
            todo = [start]
            while todo:
                for q in adj[todo.pop()]:
                    if q not in reached:
                        todo.append(q)
                        reached.add(q)
            # Every arc lies on a directed triangle.
            verify(reached<=unseen, "one-way arc")
            groups.append(frozenset(reached))
            unseen -= reached
        return groups

    tally = Counter()
    extras = []
    for cell,half in product(cells,range(2)):
        local = list(product(cell,range(2),(half,half+1)))
        unions = [0]
        for key in local:
            unions += [old|masks[key] for old in unions]
        for subset,support in enumerate(unions[1:],1):
            size = len(components(support))
            tally[size] += 1
            if size!=1:
                extras.append([k for i,k in enumerate(local) if (subset>>i)&1])
    exception = (0,1,2)
    verify(tally=={1:32759,2:1} and extras==[[exception]], (tally,extras))
    bridges = [(13,0,5),(10,3,7)]
    comps = components(masks[exception])
    verify(all(any(w in a and rows[exception][i]>=1 for i,a in enumerate(arcs))
               for w in bridges), "missing cuts")
    verify(all(sum(t[:2] in group for t in bridges)==1 for group in comps), "SCC roots")
    verify(all(enclosing(t) and t in triples for t in [(0,5,10),(5,10,3)]), "seam")
    verify(all([gap(a,b),gap(b,c),gap(c,a)]==[2]*3 for a,b,c in bridges)
           and sector(13)%2!=sector(7)%2, "outer attachment")
    threshold = 24*D+54
    loss = 36*D+53+12+len(triples)+len(pairs)
    verify(threshold-1<19000 and 3*14<threshold and loss<=36*D+1200<19000,"K")
    verify(6*(threshold//6-8)>=24*D and 227**3 < 108*50**3 and 227**4<648*50**4,
           "threshold/base")
    return dict(knots=len(rows), entries=sum(m.bit_count() for m in masks.values()),
                marginal_checks=len(rows)*14, states=len(pairs), transitions=len(triples),
                labelled_leaves_corners=counts, geometric_corners=len(physical),
                root_volume_shares=volumes, maximum_depth=maximum_depth,
                upper_numerator=worst, upper_denominator=scale,
                upper_ceil_times_billion=ceil(worst*10**9,scale),
                infeasible_knots_for_22_over_5=failed,
                support_counts=dict(tally), distinct_supports=components.cache_info().currsize,
                exceptional=extras, closings=len(close), loss_exponent_ceiling=loss,
                lifts=live_a(rows,xy,cells,arcs,marginals,sector,close,bridges))




def live_a(rows,xy,cells,arcs,marginals,sector,close,bridges):
    """Build rooted words by prescribing a last-exit tree at each SCC.
    Regenerate points on a modular parabola in narrow angular intervals.
    """
    def det(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1])

    def rooted(counts, cut):
        # counts contains all remaining SCCs. Consume precisely the SCC
        # of cut, leaving any later SCC untouched.
        root = cut[:2]
        for j in range(3):
            a = cut[j:]+cut[:j]
            counts[a] -= 1
            verify(counts[a]>0,"lost opening")
        pred = defaultdict(set)
        for t in counts:
            if counts[t]:
                pred[t[1:]].add(t[:2])
        tree = {root:None}
        todo = [root]
        for p in todo:
            for q in sorted(pred[p]):
                if q not in tree:
                    tree[q] = p
                    todo.append(q)
        stacks = {q:[] for q in tree}
        length = 0
        for t,k in sorted(counts.items()):
            q = t[:2]
            if q in tree:
                verify(k>0 and t[1:] in tree,"cross-SCC edge")
                stacks[q].extend([t[1:]]*k)
                length += k
        for q,p in tree.items():
            if p is not None:
                stacks[q].remove(p)
                stacks[q].insert(0,p)
        letters = []
        q = root
        for _ in range(length):
            letters.append(q[0])
            p = stacks[q].pop()
            t = q+(p[1],)
            counts[t] -= 1
            verify(counts[t]>=0 and q[1]==p[0],"edge exhaustion")
            q = p
        verify(q==root and not any(stacks.values()), "rooted walk")
        return letters+list(cut)

    # Boundary rays of all twelve angular intervals, counterclockwise.
    rays = [(1,0),(2,1),(1,1),(1,2),(0,1),(-1,1)]
    rays += [(-x,-y) for x,y in rays]
    def lift(name,m,X,Y,Z,A,cell,lams):
        N = 6*m
        n = N+53
        verify(m==n//6-8 and n>=11574,"large-n regime")
        x,y,z = Q(X,m),Q(Y,m),Q(Z,m)
        t,r = (z-y)/(1-y),Q(A,m-Y)
        half = int(2*r>=1)
        u = 2*r-half
        verify(sum(lams)==1 and min(lams)>=0 and
               [sum(q*xy[i][k] for i,q in zip(cell,lams)) for k in range(2)]==[4*x,4*y],
               "live triangle")
        pops = [int(a*N) for a in marginals(x,y,t,r)]
        verify(sum(pops)==N and pops[7]==pops[13]==A, "live sector counts")
        survived = {}
        positive = 0
        for (i,a),(j,b),(k,c) in product(zip(cell,lams),enumerate((1-t,t)),enumerate((1-u,u))):
            positive += int(a*b*c>0)
            multiplicity = N*a*b*c//480
            if multiplicity:
                survived[i,j,k+half] = multiplicity
        peak = max(survived,key=survived.get)
        verify(survived[peak]>=2,"no double knot")
        counts = Counter()
        for key,mult in survived.items():
            for weight,group in zip(rows[key],arcs):
                if weight:
                    for t3 in group:
                        counts[t3] += weight*mult
        original = counts.copy()
        opening = bridges if set(survived)=={(0,1,2)} else [close[peak]]
        if name=="near_V1":
            verify(positive==12 and len(opening)==2, "near-corner dropout")
        if name=="balanced_interpolation":
            verify(len(survived)==12 and min(survived.values())==max(survived.values())==2,
                   "worst-case multiplicity")
        word = []
        for cut in opening:
            w = rooted(counts,cut)
            v = w+w[:2]
            original.subtract(zip(v,v[1:],v[2:]))
            word.extend(w)
        verify(not any(original.values()) and not any(counts.values()), "tour replay")
        verify(all(t3 in set_of_arcs for t3 in zip(word,word[1:],word[2:])), "illegal splice")
        verify(0<=N-len(word)<5760, "floor loss")
        verify(all(k<=pops[j] for j,k in Counter(word).items()), "capacity")
        # No collinear triple: reduction mod H gives (i,i^2) and H>n^3.
        H = (n+1)**4
        seen = set()
        groups = [[] for _ in pops]
        def point(j,scale):
            p,q = rays[j],rays[(j+1)%12]
            i = len(seen)+1
            v = (H*scale*(p[0]+q[0])+i, H*scale*(p[1]+q[1])+i*i)
            verify(i<=n and v not in seen and det((0,0),p,v)>0 and det((0,0),v,q)>0,
                   "physical bucket")
            seen.add(v)
            return v

        for j,k in enumerate(pops):
            for _ in range(k):
                groups[j].append(point((7,8)[j-12] if j>=12 else j, 128 if j>=12 else 1))
        verify(max(-p[1] for p in groups[7]+groups[8]) <
               min(-p[1] for p in groups[12]+groups[13]),"physical distance ordering")
        middle = [groups[j].pop() for j in word]
        pools = [[] for _ in range(6)]
        for j,g in enumerate(groups):
            pools[sector(j)].extend(g)
        for j,more in enumerate((5,7,8,10,11,12)):
            pools[j].extend(point(2*j,9) for _ in range(more))

        def peel(s,step):
            # In the chosen direction visit s+2*step then s+4*step.
            first,second = (s+2*step)%6,(s+4*step)%6
            pool = pools[first]+pools[second]+pools[s]
            lab = {p:j for j in (first,second,s) for p in pools[j]}
            def next_vertex(cur,points):
                it = iter(points)
                cand = next(it)
                for p in it:
                    if step*det(cur,cand,p)<0:
                        cand = p
                return cand
            a = min(pool)
            for _ in range(len(pool)):
                b = next_vertex(a,[p for p in pool if p!=a])
                if lab[a]==first and lab[b]==second:
                    break
                a = b
            else:
                raise ValueError("no directed hull edge")
            verify(all(step*det(a,b,p)>0 for p in pool if p not in (a,b)), "hull support")
            pool.remove(a)
            pool.remove(b)
            walk = [a,b]
            while pool:
                p = next_vertex(walk[-1],pool)
                pool.remove(p)
                walk.append(p)
            return walk if step==1 else walk[::-1]

        path = peel(sector(word[0]),-1)+middle+peel(sector(word[-1]),1)
        verify(len(path)==len(seen)==n and set(path)==seen,"spanning")
        verify(all(det(*p)>0 for p in zip(path,path[1:],path[2:])), "nonleft turn")
        return (n-2,N-len(word),len(opening))

    set_of_arcs = set(sum(arcs,[]))
    trials = []
    for i,t,j in sorted(rows):
        m = 1924
        X,Y = [a*(m//4) for a in xy[i]]
        c = next(c for c in cells if i in c)
        lam = tuple(Q(int(i==k)) for k in c)
        trials.append(lift("knot",m,X,Y,m if t else Y,j*(m-Y)//2,c,lam))
    trials.append(lift("near_V1",1999,1,2,1996,1996,cells[0],(Q(1991,1999),Q(4,1999),Q(4,1999))))
    trials.append(lift("balanced_interpolation",2856,238,476,1666,595,cells[0],(Q(1,3),)*3))
    return dict(paths=len(trials),valid_turns=sum(q[0] for q in trials),
                two_component_paths=sum(q[2]==2 for q in trials),near_V1=trials[-2],
                equal_weight_12_knot=trials[-1],largest_core_remainder=max(q[1] for q in trials))




def check_g():
    """Independent finite geometric diagnostics, with general arguments in the report."""
    from itertools import combinations, permutations, product
    from collections import Counter

    def test(v, message):
        if not v:
            raise ArithmeticError(message)

    def cross(a, b):
        return a[0] * b[1] - a[1] * b[0]

    def turn(a, b, c):
        return cross(a, b) + cross(b, c) + cross(c, a)

    # Sector relabelings including exchange of the two halves on reflection.
    relabelings = 0
    for m in range(1, 13):
        for tri in product(range(m + 1), repeat=3):
            second = tri[0], m - tri[1], tri[2]
            second += tuple(m - i for i in second)
            images = set()
            for sign, offset in product((1, -1), range(6)):
                transformed = [0] * 6
                for j, pop in enumerate(second):
                    transformed[(sign * j + offset) % 6] = pop if sign == 1 else m - pop
                images.add((transformed[0], m - transformed[1], transformed[2]))
            orbit = set(permutations(tri)) | set(permutations(m - i for i in tri))
            test(images == orbit, "sector group")
            test(any(x <= y <= z and 2 * y <= m for x, y, z in images), "uncovered orbit")
            relabelings += 1

    # Previously zero determinants become nonzero Vandermondes modulo scale.
    def perturb(points, ids):
        bound = max(abs(c) for p in points for c in p)
        scale = 16 * (1 + bound) * (max(ids) + 1) ** 4
        return [(x * scale + i, y * scale + i * i) for (x, y), i in zip(points, ids)]

    # Extracted data in sum(buckets+reserves,[]) order, zero based.
    witnesses = (
        ("V1", (1069, 1174, 1209), ((-33879, -23929), (-32063, -21799), (-27523, -16474))),
        ("V0", (765, 1636, 1728), ((-15134, 59578), (-108706, -80780), (-110380, -83291))),
        ("prime", (87, 4799, 5371), ((248865, 53506), (-55401, -35984), (-4044, -20879))),
    )
    for name, ids, pts in witnesses:
        test(turn(*pts) == 0, "missing collinearity in " + name)
        test(turn(*perturb(pts, ids)) != 0, "general position repair in " + name)

    rays = [(1, 0), (2, 1), (1, 1), (1, 2), (0, 1), (-1, 1)]
    rays += [(-x, -y) for x, y in rays]
    mid = [(x+u, y+v) for (x, y), (u, v) in zip(rays, rays[1:] + rays[:1])]
    parent = tuple(range(12)) + (7, 8)

    def encloses(a, b, c):
        return cross(a, b) > 0 and cross(b, c) > 0 and cross(c, a) > 0

    base = [t for t in combinations(range(14), 3)
            if encloses(*(mid[parent[i]] for i in sorted(t, key=parent.__getitem__)))]
    good = [tuple(sorted(t, key=parent.__getitem__)) for t in base]
    test(len(good) == 60, "angular cycle count")
    extra = [(7, 13, 0), (7, 13, 1)] + [(12, 8, j) for j in range(2, 6)]
    test(all(turn((-9, -6), (-4, -6), mid[j]) > 0 for j in range(6)), "equal-distance cut")
    # A common integral circle from Gaussian integer products.
    circle_set = {(1, 0), (0, 1), (-1, 0), (0, -1)}
    norm = 1
    for a, b in ((1, 2), (2, 3), (1, 4), (2, 5), (1, 6), (4, 5), (2, 7), (5, 6)):
        circle_set = {(a*x-c*y, a*y+c*x) for x, y in circle_set for c in (b, -b)}
        norm *= a*a + b*b
    circle = [[p for p in sorted(circle_set)
               if cross(rays[j], p) > 0 and cross(p, rays[j+1]) > 0] for j in range(6)]

    def sample(m, x, y, z, mode, rank=None):
        sizes = (m-x, x, y, m-y, m-z, z, x, m-x, m-y, y, z, m-z)
        records = []
        for j, pop in enumerate(sizes):
            for h in range(pop):
                if mode == "convex":
                    p = circle[j % 6][2*h + j//6]
                    a, b = p if j < 6 else (-p[0], -p[1])
                elif mode == "near":
                    # Near a common sector boundary, and very unequal radii.
                    p, q = rays[j], rays[(j+1) % 12]
                    s, t = (1, 10**30) if j % 2 else (10**30, 1)
                    radius = 1 << ((31*j + 47*h) % 179)
                    a, b = (radius * (s*i + t*k) for i, k in zip(p, q))
                else:
                    # Clusters on exactly one radius before perturbation.
                    high = (j == 7 and h >= rank) or (j == 8 and h >= m-y-rank)
                    a, b = (c * (16 if high else 1) for c in mid[j])
                records.append((j, a, b))
        pts = [(a, b) for j, a, b in records]
        if mode == "convex":
            test(all(a*a+b*b == norm for a, b in pts), "circle")
        else:
            pts = perturb(pts, range(1, len(pts)+1))
        # Apply an exact determinant-one shear with very poor conditioning.
        def skew(p):
            a, b = p
            return a + 10**40 * b, b
        groups = [[] for _ in range(14)]
        for (j, _, _), p in zip(records, pts):
            q = skew(p)
            test(cross(skew(rays[j]), q) > 0 and cross(q, skew(rays[(j+1)%12])) > 0,
                 "misplaced point")
            groups[j].append(q)
        for j in range(3):
            popped = groups[2*j] + groups[2*j+6]
            later = groups[2*j+1] + groups[2*j+7]
            test(len(popped) == len(later) == m, "failed median")
        test(len(set(pts)) == 6*m and (mode == "convex" or all(turn(*t) for t in combinations(pts, 3))),
             "non-general-position sample")
        joined = sorted((abs(p[1]), j, p) for j in (7, 8) for p in groups[j])
        groups[7], groups[8] = [], []
        for k, (_, j, p) in enumerate(joined):
            groups[j if k < m-y else j+5].append(p)
        a = len(groups[7])
        test(rank is None or a == rank, "distance rank")
        test([len(groups[k]) for k in (12, 8, 13)] == [m-x-a, m-y-a, a], "cut marginals")
        counts = [0, 0]
        for kind, family in enumerate((good, extra)):
            for i, j, k in family:
                for pts3 in product(groups[i], groups[j], groups[k]):
                    test(turn(*pts3) > 0, "non-left triple")
                    if kind == 0:
                        test(encloses(*pts3), "missed centre")
                    counts[kind] += 1
        return counts

    census = [(m, x, y, z, "cluster", a)
              for m in range(1, 7) for y in range(m//2 + 1)
              for x in range(y+1) for z in range(y, m+1) for a in range(m-y+1)]
    census += [(17, 1, 8, 16, "convex"), (17, 1, 8, 16, "near"),
               (13, 0, 0, 13, "near"), (13, 0, 0, 0, "convex")]
    counts = [sum(v) for v in zip(*(sample(*arg) for arg in census))]
    test(all(counts), "empty geometry stress family")

    # Fixed O only. The classes are U,A,B,C,D,U in sector order.
    old = [0, 2, 4, 7, 9, 11]
    cluster = perturb([mid[j] for j in old for _ in range(3)], range(1, 19))
    valid = {"".join("UABCDU"[j//3] for j in t)
             for t in permutations(range(18), 3) if encloses(*(cluster[j] for j in t))}
    expected = {s[i:] + s[:i] for s in ("UAC", "UBC", "UBD", "ABD", "ACD") for i in range(3)}
    test(valid == expected, "merged fixed-origin language")
    allowed = {t for t in valid if "U" in t and ("A" in t or "D" in t)}
    follow = {s: sorted(t for t in allowed
                        if (s+t)[1:4] in valid and (s+t)[2:5] in valid) for s in sorted(allowed)}
    test(follow == {"UAC": ["UAC","UBD"], "UBD": ["ACU","UBD"],
                    "ACU": ["ACU","BDU"], "BDU": ["BDU"],
                    "DUB": ["CUA","DUB"], "CUA": ["CUA"]}, "block automaton")
    paths = Counter((s, s.count("A")) for s in allowed)
    for size in range(2, 65):
        nxt = Counter()
        for (s, a), nwords in paths.items():
            for t in follow[s]:
                nxt[t, a+t.count("A")] += nwords
        paths = nxt
        if size % 2 == 0:
            m = size // 2
            test(sum(paths[s, m] for s in allowed) == m*m + 3, "barrier word count")
    return {"integer_orbits": relabelings, "gp_sector_samples": len(census),
            "enclosing_triples": counts[0], "additional_triples": counts[1],
            "C04_collinear_input_examples": [v[0] for v in witnesses],
            "fixed_centre_blocks": follow, "compressed_formula_checked_through_m": 32}


# Independent B3 audit. Turn j is bit j; 1 means R. No orientation database.
def check_b():
    from fractions import Fraction
    from itertools import combinations as choose, permutations as perm
    from math import factorial, gcd
    def test(b, msg):
        if not b:
            raise ArithmeticError("B3: " + msg)
    def patterns(n):
        # At most one switch in the signs on each increasing quadruple.
        triples = tuple(choose(range(n), 3))
        idx = dict(zip(triples, range(len(triples))))
        constraints = [[] for _ in triples]
        for quad in choose(range(n), 4):
            a,b,c,d = (idx[t] for t in choose(quad, 3))
            constraints[c].append((1<<a,1<<b))
            constraints[d].append((1<<a,1<<c))
        rows = [0]
        for j,cs in enumerate(constraints):
            nxt = []
            for row in rows:
                ok0 = ok1 = True
                for x,y in cs:
                    if row & x:
                        if not row & y:
                            ok1 = False
                    elif row & y:
                        ok0 = False
                if ok0:
                    nxt.append(row)
                if ok1:
                    nxt.append(row | 1<<j)
            rows = nxt
        return triples, rows

    def table(sorted_values, minus):
        out = {}
        for (i,j,k),val in sorted_values.items():
            for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
                out[a,b,c] = val
                out[c,b,a] = minus(val)
        return out

    def local():
        # Literal 6-/24-term sums on all sorted five-point types.
        triples,rows = patterns(5)
        test(len(rows)==62, "five-point enumeration")
        for row in rows:
            o = table({t:1-2*((row>>j)&1) for j,t in enumerate(triples)},lambda a:-a)
            def interior(Q):
                for q in Q:
                    i,j,k = (x for x in Q if x!=q)
                    if o[i,j,q]==o[j,k,q]==o[k,i,q]:
                        return q
                return None
            for v in range(5):
                B = [x for x in range(5) if x!=v]
                q = interior(B)
                gamma = sum(o[v,a,b]*o[a,b,c]*o[b,c,d] for a,b,c,d in perm(B))
                target = 0 if q is None else 4*sum(o[v,q,x] for x in B if x!=q)
                test(gamma==target and abs(gamma) in (0,4), "gamma")
                for u in B:
                    A = [x for x in B if x!=u]
                    alpha = sum(o[a,b,c]*o[b,c,u] for a,b,c in perm(A))
                    test(alpha==(2 if q is None else (6 if u==q else -2)), "alpha")
                    delta = sum(o[a,b,c]*o[b,c,u]*o[c,u,v] for a,b,c in perm(A))
                    maj = 1 if sum(o[u,v,x] for x in A)>0 else -1
                    test(delta==(2 if alpha>0 else -2)*maj, "middle edge")
        return len(rows)

    def gcd_proof():
        # Integer multilinear coefficients for independent binary triple signs.
        # Second case forces a nonrealizable oriented four-point circuit.
        triples = tuple(choose(range(8),3))
        label = table({t:1<<i for i,t in enumerate(triples)},lambda a:-a)
        bad = tuple(label[t] for t in choose(range(4),3))
        fixed = sum(bad)
        neg = bad[1] | bad[3]
        values = []
        forced = []
        # Last column is the unnormalized unordered middle-pair sum P_{01}.
        for pos,mask in enumerate((3,15,27,51,59,63,63)):
            size = mask.bit_length()+2
            inds = [j for j in range(size-2) if mask>>j & 1]
            signed = {}
            for p in perm(range(8),size):
                if pos==6 and set(p[3:5])!={0,1}:
                    continue
                term = s = 0
                for j in inds:
                    a = label[p[j:j+3]]
                    term |= abs(a)
                    s ^= (a<0)
                signed[term] = signed.get(term,0)+1-2*s
            for frozen,ans in ((False,values),(True,forced)):
                coeff = {}
                for mon,w in signed.items():
                    if not w:
                        continue
                    if frozen:
                        if (mon & neg).bit_count()%2:
                            w = -w
                        mon &= ~fixed
                    sub = mon
                    while True:
                        coeff[sub] = coeff.get(sub,0)+w
                        if not sub:
                            break
                        sub = (sub-1) & mon
                g = 0
                for sub,w in coeff.items():
                    g = gcd(g,w << sub.bit_count())
                ans.append(g*factorial(8-size))
        target = [192,64,64,128,32,64,32]
        test(values==forced==target, "universal sign gcd")
        return values

    def count_planes(stream, nrows):
        # Each bit position is an independent instance. Compress three equal-
        # weight bit vectors to parity and carry. Then propagate final carries.
        bins = [[] for _ in range(18)]
        for val in stream:
            for dst in bins:
                if len(dst)<2:
                    dst.append(val)
                    break
                x,y = dst
                z = x ^ y
                dst[:] = [z ^ val]
                val = (x & y) | (val & z)
            else:
                raise ArithmeticError("carry overflow")
        carry = 0
        out = []
        for dst in bins:
            x,y = (dst + [0,0])[:2]
            z = x ^ y
            out.append((z ^ carry).to_bytes((nrows+7)//8, 'little'))
            carry = (x & y) | (carry & z)
        test(not carry, "final carry")
        return [sum(((a[i//8]>>(i%8))&1)<<j for j,a in enumerate(out))
                for i in range(nrows)]

    def census(n):
        triples,rows = patterns(n-1)
        l = len(rows)
        test(l=={7:908,8:24698}[n], "anchored enumeration")
        allbits = (1<<l)-1
        cols = {(0,i,j):0 for i,j in choose(range(1,n),2)}
        for k,(a,b,c) in enumerate(triples):
            buf = bytearray((l+7)//8)
            for j,row in enumerate(rows):
                buf[j//8] |= ((row>>k)&1)<<(j%8)
            cols[a+1,b+1,c+1] = int.from_bytes(buf,'little')
        ch = table(cols, lambda m: allbits^m)
        def column(mask):
            size = mask.bit_length()+2
            inds = tuple(j for j in range(size-2) if mask>>j & 1)
            def negative():
                for p in perm(range(n),size):
                    m = 0
                    for i in inds:
                        m ^= ch[p[i:i+3]]
                    yield m
            return [factorial(n)-2*factorial(n-size)*e for e in count_planes(negative(),l)]
        masks = (3,15,27) if n==7 else (3,15,27,51,59,63)
        cols = list(map(column,masks))
        test(min(cols[0])>0,"W2 positivity")
        pts = sorted(set(zip(*cols)))
        ratios = [str(min(Fraction(v[j],v[0]) for v in pts)) for j in (1,2)]
        res = dict(anchored_types=l, scalar_tuples=len(pts), min_ratios=ratios)
        if n==7:
            test(ratios==['-6/11','-1/3'],"seven-point bounds")
            return res
        gap41 = []
        gap41b = []
        gap42 = []
        diff = []
        for v in pts:
            f = inverse(v)
            a,b,c,d,e,g = v
            test(64*(f[0]-f[48])==2*(a+b+c),"LLLLRR")
            test(33*64*(f[0]-f[48])>=8*a,"LLLLRR margin")
            test(e==16*(f[21]-f[42]) and not ((f[21]|f[42])&1),"zig split")
            test(64*(f[0]-f[56])==2*a+4*b+2*e+2*g,"LLLRRR")
            gap41.append(min(val for j,val in enumerate(f) if j not in (21,42))-min(f[21],f[42]))
            gap41b.append(min(val for j,val in enumerate(f) if j not in (21,42))-max(f[21],f[42]))
            gap42.append(f[0]-max(f[1:63]))
            diff.append(Fraction(64*(f[0]-f[48]),a))
        test(min(gap41)==min(gap41b)==40 and min(gap42)==32 and
             min(diff)==Fraction(92,63), "eight-point global minima")
        test(ratios==['-29/72','-1/33'] and min(cols[0])==19*192 and
             min(cols[2])==-128, "eight-point envelope")
        res.update(min_gap41=min(gap41),min_gap41_vs_larger_zig=min(gap41b),min_gap42=min(gap42),min_scaled_LLLLRR=str(min(diff)),
                   min_cr=min(cols[0])//192,min_w22=min(cols[2]),
                   min_W6_over_W2=str(min(Fraction(v[5],v[0]) for v in pts)),
                   max_abs_c5_over_W2=str(max(Fraction(abs(v[4]),v[0]) for v in pts)))
        test(res['min_W6_over_W2']=='-17/75' and res['max_abs_c5_over_W2']=='1/14',
             "eight-point ratios")
        return res,pts

    def inverse(v):
        a,b,c,d,e,g = v
        sp = {0:40320, 3:a,6:a,12:a,24:a,48:a, 15:b,30:b,60:b,
              27:c,54:c,51:d,59:e,55:-e,63:g}
        out = []
        for j in range(64):
            val = sum((-1 if (j & m).bit_count()%2 else 1)*w for m,w in sp.items())
            test(val>=0 and val%64==0,"inverse Walsh")
            out.append(val//64)
        return out
    def witnesses(pts):
        # Coordinates, target scalar values and gap data are the only source inputs.
        base = [(-2200,1000),(-400,200),(400,600),(1600,-1600),(400,1200),(-200,400)]
        examples = [
            ([(i,i*i) for i in range(8)],(13440,5376,4480,4480,0,2176),40,728),
            ([(9,2),(3,0),(4,6),(6,0),(0,1),(2,8),(3,8),(2,7)],
             (10944,3712,3072,3072,-64,1472),80,554),
            ([(10000*i,10000*i*i) for i in range(6)]+[(-23,-58),(9974,9891)],
             (10176,2368,2560,2560,64,640),104,472),
            ([(1000,-400),(-200,-600),(-400,-1200),(400,200),(0,-200),(200,800),
              (140,1100),(49,1915)],(3648,-576,64,256,0,512),130,94),
            (base+[(220,620),(-202,399)],(4608,-1856,1472,1152,0,448),134,42),
            ([(-200,0),(1200,-1200),(-600,-800),(1000,-1000),(200,1000),(-1200,-800),
              (400,1460),(-197,1)],(4224,-896,-128,384,0,1024),164,100),
            (base+[(1340,-1060),(1337,-1058)],(4800,-896,1792,0,0,-1088),88,60),
            (base+[(2100,-2180),(-403,202)],(4032,-832,896,512,-288,64),110,67),
            (base+[(220,620),(1602,-1603)],(4032,-1280,1024,256,0,-448),112,32),
            # Independent exact sharpness witness for the 92/63 bound.
            ([(0,0),(360,720),(360,3240),(441,6174),(490,8330),(245,4900),
              (980,20580),(17640,476280)],(4032,-1088,0,256,-192,1024),160,84)]
        for P,v,low,high in examples:
            o = {}
            for i,j,k in perm(range(8),3):
                a,b = P[i]
                c,d = P[j]
                e,f = P[k]
                det = (c-a)*(f-b)-(e-a)*(d-b)
                test(det!=0,"collinear witness")
                o[i,j,k] = 1 if det>0 else -1
            count = [0]*64
            pair = {k:0 for k in choose(range(8),2)}
            for p in perm(range(8)):
                m = sum(1<<j for j in range(6) if o[p[j:j+3]]<0)
                count[m] += 1
                pair[tuple(sorted(p[3:5]))] += 1-2*(m.bit_count()%2)
            test(v in pts and count==inverse(v),"witness Walsh reconstruction")
            if v[0]==13440:
                test(pair[0,1]==160,"unordered adjacent pair versus directed 80")
            if v[4]==64:
                test((count[42],count[21])==(54,58),"Figure 2 zigzags")
            test(min(count[j] for j in range(64) if j not in (21,42))-
                 min(count[21],count[42])==low and count[0]-max(count[1:63])==high,
                 "witness extreme gaps")
            test(all(z%32==0 for z in pair.values()) and sum(pair.values())==v[5],
                 "witness pair divisibility")
            alpha = {}
            gamma = {}
            convex = set()
            for B in choose(range(8),4):
                for u in B:
                    A = tuple(x for x in B if x!=u)
                    alpha[u,A] = sum(o[a,b,c]*o[b,c,u] for a,b,c in perm(A))
                if all(alpha[u,tuple(x for x in B if x!=u)]==2 for u in B):
                    convex.add(B)
                for u in range(8):
                    if u not in B:
                        gamma[u,B] = sum(o[u,a,b]*o[a,b,c]*o[b,c,d] for a,b,c,d in perm(B))
            disjoint = sum(tuple(i for i in range(8) if i not in B) in convex for B in convex)
            test(192*len(convex)==v[0] and 64*disjoint==v[3],"crossings")
            test(sum(z*gamma[u,tuple(i for i in range(8) if i!=u and i not in A)]
                     for (u,A),z in alpha.items())==v[4],"chiral split")
            for (u,w),total in pair.items():
                others = [z for z in range(8) if z not in (u,w)]
                triples = list(choose(others,3))
                test(sum((alpha[u,A]<0)+(alpha[w,A]<0) for A in triples)%2==0,
                     "negative alpha parity")
                def factor(x,A):
                    return 1 if alpha[x,A]*sum(o[u,w,i] for i in A)>0 else -1
                test(8*sum(factor(u,A)*factor(w,tuple(i for i in others if i not in A))
                           for A in triples)==total,"middle pair factorization")
            if v[4]==-288:
                test((count[21],count[42])==(302,320),"chiral signs")
        return dict(supplied=9, extra=1, permutations=403200,
                    sharp_LLLLRR_points=examples[-1][0])

    eight,pts = census(8)
    return dict(local_types=local(),all_and_nonrealizable_gcd_including_pair=gcd_proof(),
                seven=census(7),eight=eight,witnesses=witnesses(pts))


def check_c():
    """Direct enumeration, right-turn bits from least significant to most."""
    from fractions import Fraction as Q
    from itertools import permutations
    from math import comb, factorial

    def test(condition, problem):
        if not condition:
            raise ArithmeticError("convex Walsh check failed " + str(problem))

    def histogram(points, cyclic):
        n = len(points)
        ids = tuple(range(n))
        turns = {}
        for i, j, k in permutations(ids, 3):
            x, y = points[i]
            s, t = points[j]
            u, v = points[k]
            det = (s-x)*(v-y) - (t-y)*(u-x)
            test(det != 0, (i, j, k))
            turns[i, j, k] = int(det < 0)
        h = [0] * (1 << (n-2))
        # Cyclic order automorphisms act freely on paths for a convex polygon.
        for tail in permutations(ids[1:] if cyclic else ids):
            p = (0,) + tail if cyclic else tail
            code = 0
            for k in range(n-2):
                code |= turns[p[k], p[k+1], p[k+2]] << k
            h[code] += n if cyclic else 1
        test(sum(h) == factorial(n), ("histogram", n))
        return h

    def spectrum_and_gap(h, m):
        w = h[:]
        a = sum(1 << i for i in range(1, m, 2))  # LRLR...
        b = a ^ 1                                # RRLR...
        for i in range(m):
            step = 1 << i
            for j in range(0, len(w), 2*step):
                for k in range(j, j+step):
                    s, t = w[k], w[k+step]
                    w[k], w[k+step] = s+t, s-t
        gap = [0] * (m+1)
        for j, val in enumerate(w):
            gap[j.bit_count()] += val * ((-1)**((j & b).bit_count()) - (-1)**((j & a).bit_count()))
        test(sum(gap) == len(h)*(h[b]-h[a]), ("inversion", m))
        return w, gap, h[a], h[b]

    # Formal power series T'=1+T^2, T(0)=0, with no tabulated coefficients.
    tan = [Q(0), Q(1)]
    for j in range(1, 25):
        tan.append(sum(tan[i]*tan[j-i] for i in range(j+1))/(j+1))

    # Entringer triangle for the number of alternating permutations.
    ent = [1]
    fib = [0, 1]
    euler = [1]
    for _ in range(10):
        row = [0]
        for value in reversed(ent):
            row.append(row[-1]+value)
        ent = row
        euler.append(ent[-1])
        fib.append(fib[-1]+fib[-2])

    # [u^d](sum_{j>=1} tan[2j+1] u^j)^r, accounting for r positive run lengths.
    power = {(0, 0): Q(1)}
    for r in range(1, 13):
        for d in range(r, 13):
            power[r, d] = sum(tan[2*j+1]*power.get((r-1, d-j), 0)
                              for j in range(1, d+1))

    def term(n, d):
        # With first bit set, distribute excess zeros in r slots after runs.
        if n-2 < 2*d:
            return Q(0)
        return 2*(-1)**(d-1) * sum(comb(n-2-2*d, r-1)*power[r, d]
                                   for r in range(1, d+1))

    rows = []
    for n in range(5, 11):
        m = n-2
        h = histogram([(i, i*i) for i in range(n)], True)
        w, gap, zig, flip = spectrum_and_gap(h, m)
        test((zig, flip, h[0]) == (n, n*(n-2), n*euler[n-1]), ("path counts", n))
        support = sum(v != 0 for v in w)
        test(support == fib[n-1], ("support", n))
        for mask, value in enumerate(w):
            predicted = factorial(n)
            for run in bin(mask)[2:].split('0'):
                if run:
                    predicted *= tan[len(run)+1]
            test(predicted == value, ("run factor", n, mask))
        for d in range(1, m//2+1):
            test(factorial(n)*term(n, d) == gap[2*d], ("degree", n, d))
        if n % 2 == 0:
            # Full-character perturbation of the abstract histogram.
            shift = n*(n-3)
            z = sum(1 << k for k in range(1, m, 2))
            pert = [v + shift*(-1)**((z ^ k).bit_count()) for k, v in enumerate(h)]
            pw, _, pzig, pflip = spectrum_and_gap(pert, m)
            test(min(pert) == n and sum(pert) == factorial(n) and pw[:-1] == w[:-1]
                 and (pzig, pflip) == (flip, zig), ("proper-moment ambiguity", n))
        if n == 8:
            test((sum(gap[:5]), gap[6], sum(gap)) == (-1792, 4352, 2560), "C8")
        rows.append(dict(n=n, masks=len(w), nonzero=support, zig=zig, flip=flip,
                         all_L=h[0], scaled_by_two_to_m=gap))

    for n in range(6, 257):
        val = term(n, 1) + term(n, 2)
        test(val == Q(2*(39-5*n), 45) and (val < 0) == (n >= 8), ("degree four", n))
    # Signed outcome and failure of termwise absolute tail control at a large n.
    for d in range(1, 12):
        partial = sum(term(512, j) for j in range(1, d+1))
        test((-1)**(d-1)*partial > 0 and abs(term(512, d+1)) > abs(partial),
             ("cutoff", d))

    # Small-grid general-position witness to the failure of universal negativity.
    grid = [(0, 0), (0, 1), (1, 2), (1, 3), (2, 0), (2, 1), (3, 2), (3, 3)]
    _, g, za, zb = spectrum_and_gap(histogram(grid, False), 6)
    test((sum(g[:5]), za, zb) == (3840, 62, 162), "general-position control")
    return dict(convex=rows, proper_moment_controls=[6, 8, 10], masks=sum(r["masks"] for r in rows),
                degree_four_range=[6, 256], tail_control_n512_half_degrees=[1, 11],
                nonconvex8=dict(points=grid, zig=za, flip=zb, scaled_by_64=g))


def controls():
    """Reconstruct the earlier flooring failure and test a ten-point lift."""
    from itertools import permutations
    def orient(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    verify(orient((-150,-100),(-1,-2),(300,100))==-14300,"reversed distance")
    # Directly test a strict left turn with O outside the triangle.
    a,b,c = (-15,-10),(-10,-200),(50,10)
    verify(orient(a,b,c)>0 and orient((0,0),c,a)<0,"outside O")
    def encloses(tri):
        i,j,k = sorted(tri)
        return max(j-i,k-j,i+12-k)<6
    flows = Counter()
    for j,k in product(range(2),repeat=2):
        labels = {0,3-j,4+k,7,8+j,11-k}
        weight = Q((5-j)*(5-k),81)
        permitted = [v for v in combinations(sorted(labels),3)
                     if encloses(v) and encloses(labels-set(v))]
        for v in permitted:
            flows[v] += 54*weight/(3*len(permitted))
    verify(Counter(flows.values())=={Q(25,36):8,Q(10,9):8,Q(8,9):4}, "old flow")
    sets = [{(a,b),(b,c),(c,a)} for (a,b,c),w in flows.items() if int(w)]
    groups = []
    while sets:
        old = sets.pop()
        while any(old & t for t in sets):
            hit = next(i for i,t in enumerate(sets) if old & t)
            old.update(sets.pop(hit))
        groups.append(old)
    verify(len(groups)==3,"old SCC count")
    # Ten points with no collinearities. Check all three translations of
    # both masks on all 10! paths versus summed eight-element formulas.
    points = [(9,2),(3,0),(4,6),(6,0),(0,1),(2,8),(3,8),(2,7),(31,41),(-17,64)]
    signs = {}
    for i,j,k in permutations(range(10),3):
        d = orient(points[i],points[j],points[k])
        verify(d!=0,"ten point degeneracy")
        signs[i,j,k] = 1 if d>0 else -1
    @cache
    def al(v,A):
        return sum(signs[i,j,k]*signs[j,k,v] for i,j,k in permutations(A))
    @cache
    def ga(v,B):
        return sum(signs[v,i,j]*signs[i,j,k]*signs[j,k,h] for i,j,k,h in permutations(B))
    def side(u,v,A):
        return 1 if al(u,A)*sum(signs[u,v,i] for i in A)>0 else -1
    c5 = w6 = 0
    for T in combinations(range(10),8):
        for v in T:
            rest = [i for i in T if i!=v]
            for A in combinations(rest,3):
                c5 += al(v,A)*ga(v,tuple(i for i in rest if i not in A))
        for u,v in combinations(T,2):
            rest = [i for i in T if i not in (u,v)]
            for A in combinations(rest,3):
                B = tuple(i for i in rest if i not in A)
                # Right three-turn block is the reverse of the block rooted at v.
                # This minus restores the common u-to-v majority convention.
                w6 -= 8*side(u,v,A)*side(v,u,B)
    c5 *= factorial(10-8)
    w6 *= factorial(10-8)
    a=b=c=d=e=f=0
    for i,j,k,l,m,n,o,p,q,r in permutations(range(10)):
        x,y,z,t = signs[i,j,k],signs[j,k,l],signs[k,l,m],signs[l,m,n]
        u,v,w,h = signs[m,n,o],signs[n,o,p],signs[o,p,q],signs[p,q,r]
        left = x*y*z*t*u*v
        middle = left*x*w
        right = middle*y*h
        a += left
        b += middle
        c += right
        d += left*z
        e += middle*t
        f += right*u
    verify(a==b==c==w6!=0 and d==e==f==c5!=0,"ten-point window lift")
    verify(c5%64==0 and w6%128==0,"ten-point divisibility")
    return dict(earlier_individual_flooring_SCCs=len(groups),n10_c5=c5,n10_W6=w6,
                n10_permutations=factorial(10),windows=3)


if __name__=="__main__":
    result = dict(A3=check_a(), geometry=check_g(), B3=check_b(), C3=check_c(),
                  controls=controls())
    print(json.dumps(result,sort_keys=True,indent=2))


