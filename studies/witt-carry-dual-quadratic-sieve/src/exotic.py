#!/usr/bin/env python3
"""Fibre relations versus all relations on the singular locus.

For a dual tensor L with singular locus S(L), let K(L) be the space of linear
relations sum_a n_a t_a = 0 (mod p) among the rank-one tensors t_a, a in S(L),
and let R(L) <= K(L) be the span of the "fibre relations": relations supported
on points that share every factor except one (the free factors then range over
a linear fibre of S(L)).

On a fibre the carry coefficient c_a = L~(x~_a)/p is linear in the free factor,
so the carry pairing vanishes on R(L) for every L.  A separating witness must
therefore use an "exotic" relation in K(L) outside R(L).

This script counts dim K(L) and dim R(L) and reports the number of dual tensors
with an exotic relation, and, among those, how many have a nonzero carry
pairing (a separation).  Exact integers only; standard library only.

Usage: python3 -I -B exotic.py [JOB ...]
"""

import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dual_sieve as ds  # noqa: E402


def relation_spaces(ctx, L):
    p, shape, P = ctx.p, ctx.shape, ctx.P
    d = len(shape)
    sig = ds.singular_locus(L, shape, P, p)
    m = len(sig)
    index = {x: a for a, x in enumerate(sig)}
    terms = []
    cvec = []
    for x in sig:
        vecs = [P[j][x[j]] for j in range(d)]
        terms.append(ds.outer(vecs))
        cvec.append((ds.trilinear_value(L, vecs) // p) % p)
    rows = [[terms[a][r] % p for a in range(m)] for r in range(ctx.N)]
    _, piv = ds.rref(rows, m, p)
    dimK = m - len(piv)
    def slice_relations(free_modes):
        rels = []
        groups = {}
        for x in sig:
            key = tuple(x[j] for j in range(d) if j not in free_modes)
            groups.setdefault(key, []).append(x)
        for key, pts in groups.items():
            if len(pts) < 3:
                continue
            mat = [[terms[index[x]][r] % p for x in pts] for r in range(ctx.N)]
            for kv in ds.kernel_basis(mat, len(pts), p, len(pts)):
                v = [0] * m
                for c, coef in enumerate(kv):
                    if coef:
                        v[index[pts[c]]] = coef
                rels.append(v)
        return rels

    def span_dim(rels):
        if not rels:
            return 0
        _, pr = ds.rref(rels, m, p)
        return len(pr)

    rel1 = []
    for mode in range(d):
        rel1 += slice_relations((mode,))
    rel2 = []
    for a in range(d):
        for b in range(a + 1, d):
            rel2 += slice_relations((a, b))
    dimR = span_dim(rel1)
    dimR2 = span_dim(rel1 + rel2)
    # sanity: every slice relation is a relation, and c vanishes on it
    for v in rel1 + rel2:
        for r in range(ctx.N):
            ds.check(sum(v[a] * terms[a][r] for a in range(m)) % p == 0,
                     "slice relation is not a relation")
        ds.check(sum(v[a] * cvec[a] for a in range(m)) % p == 0,
                 "carry pairing nonzero on a slice relation")
    _, pc = ds.rref(rows + [cvec], m, p)
    hit = len(pc) != len(piv)
    return m, dimK, dimR, dimR2, hit


JOBS = {
    "o3_222_f2": ((2, 2, 2), 2, "all", 0, 0),
    "o3_223_f2": ((2, 2, 3), 2, "all", 0, 0),
    "o3_233_f2": ((2, 3, 3), 2, "slices", 0, 0),
    "o4_2222_f2": ((2, 2, 2, 2), 2, "all", 0, 0),
    "o3_222_f3": ((2, 2, 2), 3, "all", 0, 0),
    "o3_223_f3": ((2, 2, 3), 3, "slices", 0, 0),
    "o3_333_f2": ((3, 3, 3), 2, "structured", 1500, 7),
    "o3_444_f2": ((4, 4, 4), 2, "structured", 600, 8),
    "o4_2233_f2": ((2, 2, 3, 3), 2, "structured", 600, 9),
}


def main(argv):
    names = argv[1:] or list(JOBS)
    for nm in names:
        ds.check(nm in JOBS, "unknown job " + nm)
        shape, p, mode, count, seed = JOBS[nm]
        ctx = ds.Context(shape, p)
        if mode == "all":
            gen = ds.all_tensors(ctx.N, p)
        elif mode == "slices":
            gen = ds.slice_reduced(shape, p)
        else:
            gen = (L for _, L in ds.structured(shape, p, random.Random(seed), count))
        tot = exotic = exotic2 = hits = 0
        max_gap = max_gap2 = 0
        example = None
        for L in gen:
            if ctx.N > 30 and len(ds.singular_locus(L, shape, ctx.P, p)) > 400:
                continue
            m, dimK, dimR, dimR2, hit = relation_spaces(ctx, L)
            tot += 1
            if dimK > dimR:
                exotic += 1
                max_gap = max(max_gap, dimK - dimR)
            if dimK > dimR2:
                exotic2 += 1
                if dimK - dimR2 > max_gap2:
                    max_gap2 = dimK - dimR2
                    example = (L, m, dimK, dimR2)
            if hit:
                hits += 1
        line = ("%-24s duals=%-7d K>R1: %-6d (max gap %d)  K>R2: %-6d (max gap %d)  hits=%d" % (
            "x".join(map(str, shape)) + " p=%d %s" % (p, mode), tot, exotic, max_gap,
            exotic2, max_gap2, hits))
        print(line, flush=True)
        if example is not None:
            L, m, dimK, dimR = example
            print("    example L=%s |S|=%d dimK=%d dimR2=%d" % (
                "".join(map(str, L)), m, dimK, dimR), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except ds.SieveError as e:
        print("ERROR: %s" % e)
        sys.exit(1)
