"""Search for h-isotropic monomial 4x10 matrices on the pair-deleted protograph.

Columns 0..9, pairs p = (2p, 2p+1), pi swaps them.  Row i (i=0..3) is zero on
pair i; pair 4 is full.  CSS condition (pair-partition lift, h_j = h_{pi j}):
for i < l,  sum_{p not in {i,l}} t^{-h_p} (A[i][2p+1] A[l][2p] + A[i][2p] A[l][2p+1]) = 0.
Each row pair has 6 monomial terms which must cancel in pairs: choose a perfect
matching of the 6 exponent forms, impose equalities (homogeneous integer linear
system), take the integer nullspace -> an explicit linear-parameter family.
This is a discovery script (seeded, so deterministic); it prints the exact exponent
matrix A and twists h of the best instance found, for independent re-checking.
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from itertools import combinations

from qc_core import (check, expand, rank_basis, pair_partition_Z, orthogonal_poly,
                     cofactor_scan)

NCOL = 10
PAIRS = [(2 * p, 2 * p + 1) for p in range(5)]
PI = [c ^ 1 for c in range(NCOL)]
ENT = [(i, c) for i in range(4) for c in range(NCOL) if c // 2 != i]
IDX = {ic: k for k, ic in enumerate(ENT)}
NV = len(ENT) + 5  # 32 entries + 5 pair twists h_p


def hvar(p):
    return len(ENT) + p


def terms(i, l):
    out = []
    for p in range(5):
        if p in (i, l):
            continue
        a, b = PAIRS[p]
        out.append({IDX[(i, b)]: 1, IDX[(l, a)]: 1, hvar(p): -1})
        out.append({IDX[(i, a)]: 1, IDX[(l, b)]: 1, hvar(p): -1})
    return out


def matchings(items):
    if not items:
        yield []
        return
    a = items[0]
    for k in range(1, len(items)):
        rest = items[1:k] + items[k + 1:]
        for m in matchings(rest):
            yield [(a, items[k])] + m


ALLM = list(matchings(list(range(6))))  # 15


def nullspace(rows, n):
    M = [[Fr(r.get(j, 0)) for j in range(n)] for r in rows]
    piv = []
    rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        inv = 1 / M[rk][c]
        M[rk] = [x * inv for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        piv.append(c)
        rk += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * n
        v[f] = Fr(1)
        for r, c in enumerate(piv):
            v[c] = -M[r][f]
        den = 1
        for x in v:
            den = den * x.denominator // __import__("math").gcd(den, x.denominator)
        basis.append([int(x * den) for x in v])
    return basis


def build(vals, P):
    A = [[] for _ in range(4)]
    for (i, c), k in IDX.items():
        A[i].append((c, vals[k] % P))
    h = [vals[hvar(c // 2)] % P for c in range(NCOL)]
    return A, h


def evaluate(A, h, P):
    B = pair_partition_Z(A, PI, h, P)
    if not orthogonal_poly(A, B, P):
        return None
    X = expand(A, P, NCOL)
    Z = expand(B, P, NCOL)
    bx, bz = rank_basis(X), rank_basis(Z)
    k = NCOL * P - len(bx) - len(bz)
    rz = cofactor_scan(A, P, NCOL, X, bz)   # Z-logical candidates (ker H_X)
    rx = cofactor_scan(B, P, NCOL, Z, bx)   # X-logical candidates (ker H_Z)
    return k, len(bx), len(bz), rz, rx


def main(seed, P, trials):
    rng = random.Random(seed)
    best = None
    best_inst = None
    for _ in range(trials):
        eqs = []
        choice = []
        for i, l in combinations(range(4), 2):
            T = terms(i, l)
            m = rng.choice(ALLM)
            choice.append(ALLM.index(m))
            for a, b in m:
                e = dict(T[a])
                for key, v in T[b].items():
                    e[key] = e.get(key, 0) - v
                eqs.append({k2: v for k2, v in e.items() if v})
        basis = nullspace(eqs, NV)
        vals = [0] * NV
        for vec in basis:
            c = rng.randrange(P)
            vals = [x + c * y for x, y in zip(vals, vec)]
        A, h = build(vals, P)
        res = evaluate(A, h, P)
        if res is None:
            continue
        k, rx_, rz_, cz, cx = res
        dz = cz[1][0] if cz[1] else None
        dx = cx[1][0] if cx[1] else None
        score = min(x for x in (dz, dx) if x is not None) if (dz or dx) else 0
        if best is None or score > best[0]:
            best = (score, choice, len(basis), k, dz, dx)
            best_inst = (A, h)
            print("score", score, "choice", choice, "params", len(basis), "k", k, "ranks", rx_, rz_,
                  "cof Z", cz[:2], "cof X", cx[:2], flush=True)
    if best is not None:
        print("BEST score", best[0], "n", NCOL * P, "k", best[3], "cofactor ceilings dZ<=", best[4],
              "dX<=", best[5])
        print("BEST A", best_inst[0])
        print("BEST h", best_inst[1])
    return best


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
