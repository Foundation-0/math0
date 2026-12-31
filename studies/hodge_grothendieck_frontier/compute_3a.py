#!/usr/bin/env python3
"""Target 3A - exact-Q computation for the degree-2 HR / Gram_4 constraint.

(1) Enumerate 4x4 Seidel matrices up to switching (D S D) + permutation;
    compute det(I + S/a) = det Gram of 4 unit vectors at cosine 1/a, exactly.
(2) Verify the SWITCHING-INVARIANCE lemma: det Gram(x1..x4) is invariant
    under independent sign flips x_p -> -x_p  (Gram -> D Gram D, det unchanged),
    so the Gram_4 / degree-2 HR data sees the two-graph (switching class),
    unlike the sign-symmetrised 3-point programme.
(3) Spectral data of the pair-disjointness matrix on the primitive subspace.
All exact over Q (Fraction)."""
import os
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
sys.path.append(os.path.dirname(os.path.abspath(__file__)))
from tannakian_core import charpoly, eigenvalues_rational, mat_mul, transpose, zero_mat

def det(M):
    n = len(M)
    A = [row[:] for row in M]
    d = F(1)
    for i in range(n):
        p = None
        for r in range(i, n):
            if A[r][i] != 0:
                p = r; break
        if p is None:
            return F(0)
        if p != i:
            A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                fac = A[r][i] / A[i][i]
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return d

def seidel_from_signs(signs):
    """signs: dict (i,j)->±1 for i<j in 0..3. Build 4x4 Seidel (0 diag)."""
    S = [[F(0)] * 4 for _ in range(4)]
    for (i, j), v in signs.items():
        S[i][j] = F(v); S[j][i] = F(v)
    return S

def switch(S, d):
    """D S D with D=diag(d)."""
    n = len(S)
    return [[F(d[i]) * S[i][j] * F(d[j]) for j in range(n)] for i in range(n)]

def permute(S, p):
    n = len(S)
    return [[S[p[i]][p[j]] for j in range(n)] for i in range(n)]

def canon(S):
    """Canonical form under switching + permutation (for classification)."""
    n = len(S)
    best = None
    for d in product([1, -1], repeat=n):
        S2 = switch(S, d)
        for p in permutations(range(n)):
            S3 = permute(S2, p)
            t = tuple(tuple(row) for row in S3)
            if best is None or t < best:
                best = t
    return best

a = F(7)
# enumerate all 4x4 Seidel sign patterns (6 off-diag entries)
edges = list(combinations(range(4), 2))
classes = {}
for bits in product([1, -1], repeat=6):
    signs = {edges[k]: bits[k] for k in range(6)}
    S = seidel_from_signs(signs)
    c = canon(S)
    if c not in classes:
        # det(I + S/a)
        M = [[(F(1) if i == j else F(0)) + S[i][j] / a for j in range(4)] for i in range(4)]
        classes[c] = det(M)
print("=== 4-point Seidel switching classes at a=7 : det(I+S/a)=det Gram ===")
print("number of switching classes up to isomorphism (switching+permutation):", len(classes), "(8 labeled)")
for c, v in sorted(classes.items(), key=lambda kv: kv[1]):
    print("  det Gram =", v)

# ---- (2) switching invariance of det Gram ----
print("\n=== switching-invariance of det Gram (4 unit vectors) ===")
random.seed(1)
# random Gram matrix of 4 unit vectors in R^5 (rational): use rational points
def rand_unit_vec(dim):
    while True:
        v = [F(random.randint(-3, 3)) for _ in range(dim)]
        n2 = sum(x * x for x in v)
        if n2 > 0:
            return v, n2
ok = True
for trial in range(20):
    dim = 5
    vecs = []
    norms = []
    for _ in range(4):
        v, n2 = rand_unit_vec(dim)
        vecs.append(v); norms.append(n2)
    # Gram (not normalized; use raw inner products, det scales by prod norms)
    G = [[sum(vecs[i][k] * vecs[j][k] for k in range(dim)) for j in range(4)] for i in range(4)]
    d0 = det(G)
    # flip signs of each vector independently
    for flips in product([1, -1], repeat=4):
        G2 = [[F(flips[i]) * G[i][j] * F(flips[j]) for j in range(4)] for i in range(4)]
        if det(G2) != d0:
            ok = False
            print("  INVARIANCE FAIL at trial", trial, flips)
            break
    if not ok:
        break
if not ok:
    raise ValueError("switching changed the Gram determinant")
print("  det Gram invariant under all 16 sign-flip patterns:", ok)

# ---- (3) pair-disjointness matrix eigenvalues on primitive subspace ----
print("\n=== pair-disjointness matrix on primitive subspace {sum c=0} ===")
for n in [4, 5, 6, 7]:
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    D = [[F(1) if set(pairs[i]).isdisjoint(set(pairs[j])) else F(0)
          for j in range(m)] for i in range(m)]
    # primitive subspace: sum of coords = 0.  Project D onto it and get eigenvalues
    # via characteristic polynomial of D restricted.  Use: eigenvalues of D are
    # known (Johnson scheme); verify by computing charpoly of D and of D on primitive.
    # Build basis of primitive subspace and restrict.
    # primitive basis: e_{P} - e_{P0} for P != P0
    P0 = pairs[0]
    pidx = {p: i for i, p in enumerate(pairs)}
    basis = []
    for p in pairs[1:]:
        v = [F(0)] * m
        v[pidx[p]] = F(1); v[pidx[P0]] = F(-1)
        basis.append(v)
    # restrict D to primitive: M[a][b] = <basis[a], D basis[b]>
    def applyD(v):
        return [sum(D[i][j] * v[j] for j in range(m)) for i in range(m)]
    rb = [applyD(v) for v in basis]
    # coordinates of rb in basis: solve.  Since basis is e_p - e_P0, coord of w is w[p] for p!=P0 (if sum w =0)
    Mrestr = [[rb[b][pidx[p]] for b in range(len(basis))] for p in pairs[1:]]
    # eigenvalues via charpoly
    cp = charpoly(Mrestr)
    roots, rem = eigenvalues_rational(Mrestr)
    if len(rem) != 1 or Counter(roots) != {F(3-n): n-1, F(1): m-n}:
        raise ValueError("primitive disjointness spectrum differs")
    print(f"  n={n}: dim primitive={len(basis)}, rational eigenvalues={sorted(set(str(r) for r in roots))}, rem_deg={len(rem)-1}")

print("ALL CHECKS PASSED")
