#!/usr/bin/env python3
"""Differential rank analysis for Strike #3.
At a triple p = (A,B,C) in Q^81, compute the exact Jacobian of the 84 dataset
functions and of Q8, by exact interpolation along each coordinate direction. The row-span
calculation tests differential dependence at the specified point."""
import os
import random
import sys
from fractions import Fraction
from itertools import combinations_with_replacement
sys.path.append(os.path.dirname(os.path.abspath(__file__)))
from explore_strike3 import (mk, ONE, Q8, star, cross, T, integral_coordinates, A1, B1, C1)

def dataset_full(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    vectors, denom = zip(*(integral_coordinates(x) for x in V))
    pair_products = {(i, j): cross(vectors[i], vectors[j])
                     for i, j in combinations_with_replacement(range(7), 2)}
    return tuple(Fraction(T(pair_products[i, j], vectors[k]), denom[i] * denom[j] * denom[k])
                 for i, j, k in combinations_with_replacement(range(7), 3))

def coords(A, B, C):
    return list(A) + list(B) + list(C)

def uncoords(v):
    return v[:27], v[27:54], v[54:81]

def poly_interp_coeffs(xs, ys):
    """Given ys = f(xs) for a polynomial f of degree <= len(xs)-1, return coefficients
    low-to-high via exact Lagrange/Newton interpolation."""
    n = len(xs)
    # Newton divided differences
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    # convert Newton form to standard coefficients
    std = [Fraction(0)] * n
    poly = [Fraction(1)]
    for i in range(n):
        # add coef[i] * prod_{j<i} (x - xs[j])
        for k, c in enumerate(poly):
            std[k] += coef[i] * c
        if i + 1 < n:
            newpoly = [Fraction(0)] * (len(poly) + 1)
            for k, c in enumerate(poly):
                newpoly[k] -= c * xs[i]
                newpoly[k + 1] += c
            poly = newpoly
    return std

def jacobian(p, fn, deg, ndir=81):
    """Exact Jacobian of fn: Q^81 -> Q^m at p, by interpolation along each direction.
    fn has degree <= deg in the coordinates."""
    m = None
    cols = []
    ts = [Fraction(t) for t in range(deg + 1)]
    for e in range(ndir):
        evals = []
        for t in ts:
            q = list(p)
            q[e] += t
            A, B, C = uncoords(q)
            evals.append(fn(A, B, C))
        if m is None:
            m = len(evals[0])
        col = []
        for comp in range(m):
            ys = [ev[comp] for ev in evals]
            std = poly_interp_coeffs(ts, ys)
            col.append(std[1] if len(std) > 1 else Fraction(0))  # d/dt at t=0
        cols.append(col)
    # rows x cols matrix
    J = [[cols[e][r] for e in range(ndir)] for r in range(m)]
    return J

def rank_frac(rows):
    m = [list(r) for r in rows]
    piv = []
    r = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    return r

def rank_with_extra(J, extra_row):
    return rank_frac(J + [extra_row])

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "generic"
    if which == "generic":
        rng = random.Random(7)
        def rnd():
            return mk([Fraction(rng.randint(-1, 1)) for _ in range(3)],
                      [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                      [Fraction(rng.randint(-1, 1)) for _ in range(8)],
                      [Fraction(rng.randint(-1, 1)) for _ in range(8)])
        A, B, C = rnd(), rnd(), rnd()
    else:
        A, B, C = A1, B1, C1
    p = coords(A, B, C)
    print("point:", which, " Q8 =", Q8(A, B, C))
    print("computing J_dataset (84 x 81), directional degree 3 ...")
    J = jacobian(p, dataset_full, 3)
    r = rank_frac(J)
    print("rank(J_dataset) =", r, " (F4 orbit dim <= 52, moduli dim 29; 81 - 52 = 29 expected max)")
    print("computing dQ8 row (directional degree 3) ...")
    Jq = jacobian(p, lambda A, B, C: (Q8(A, B, C),), 3)
    dq = Jq[0]
    r2 = rank_with_extra(J, dq)
    print("rank(J_dataset + dQ8) =", r2)
    if r2 > r:
        print("==> dQ8 NOT in row span: Q8 is locally INDEPENDENT of the dataset!")
        # find a kernel direction of J with nonzero dQ8
        # kernel of J: solve J x = 0
        m = [list(row) for row in J]
        ncols = 81
        piv = []
        rr = 0
        for c in range(ncols):
            pp = next((i for i in range(rr, len(m)) if m[i][c] != 0), None)
            if pp is None:
                continue
            m[rr], m[pp] = m[pp], m[rr]
            pv = m[rr][c]
            m[rr] = [x / pv for x in m[rr]]
            for i in range(len(m)):
                if i != rr and m[i][c] != 0:
                    f = m[i][c]
                    m[i] = [x - f * y for x, y in zip(m[i], m[rr])]
            piv.append(c)
            rr += 1
        free = [c for c in range(ncols) if c not in piv]
        print("kernel dim =", len(free))
        found = 0
        for fc in free[:40]:
            x = [Fraction(0)] * ncols
            x[fc] = Fraction(1)
            for i, pc in enumerate(piv):
                x[pc] = -m[i][fc]
            d = sum(a * b for a, b in zip(dq, x))
            if d != 0:
                print("kernel direction with dQ8 != 0: free coord", fc, "dQ8 =", d)
                found += 1
                if found >= 3:
                    break
        if found == 0:
            print("no kernel direction with dQ8 != 0 among first 40 free coords")
    else:
        print("==> dQ8 IS in the row span of J_dataset at this point (locally determined)")
