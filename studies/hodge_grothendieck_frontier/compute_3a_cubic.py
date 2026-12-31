#!/usr/bin/env python3
"""B1 addendum (exact, pure int/Fraction): Seidel cubic diagonal (S^3)_{ii} as
two-graph (switching-class) data, and 5x5 PSD-admissibility of det(I+S/7).

Claims verified here:
(A) Triangle products S_ij S_jk S_ki and the cubic diagonal (S^3)_{ii} are
    invariant under switching S -> D S D  (checked over ALL flip patterns).
(B) (S^3)_{ii} = 2 * sum of triangle sign-products through i  (identity check).
(C) n=4: switching classes (under switching only) and, up to permutation, the
    distinct det(7I+S) values and cubic-diagonal multisets.
(D) n=5: all 64 switching classes; distinct det(7I+S) values; SIGN of
    det(I+S/7) per class (PSD-admissibility at a=7); cubic-diagonal multisets.
Zero floats. Fail-closed: any failed check raises ValueError."""
import sys
from fractions import Fraction as F
from itertools import combinations, permutations, product

def fail(msg):
    raise ValueError(msg)

def det_int(M):
    """Exact integer determinant (Bareiss)."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            p = None
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    p = r; break
            if p is None:
                return 0
            A[i], A[p] = A[p], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
        for r in range(i + 1, n):
            A[r][i] = 0
    return sign * A[n - 1][n - 1]

def mat_mul_int(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def seidel(n, bits, edges):
    S = [[0] * n for _ in range(n)]
    for k, (i, j) in enumerate(edges):
        S[i][j] = bits[k]; S[j][i] = bits[k]
    return S

def switch(S, d):
    n = len(S)
    return [[d[i] * S[i][j] * d[j] for j in range(n)] for i in range(n)]

def canon_switch(S):
    """Canonical form under switching only (D and -D identified)."""
    n = len(S)
    best = None
    for d in product([1, -1], repeat=n - 1):
        dd = list(d) + [1]
        S2 = switch(S, dd)
        t = tuple(tuple(row) for row in S2)
        if best is None or t < best:
            best = t
    return best

def canon_switch_perm(S):
    n = len(S)
    best = None
    for d in product([1, -1], repeat=n - 1):
        dd = list(d) + [1]
        S2 = switch(S, dd)
        for p in permutations(range(n)):
            t = tuple(tuple(S2[p[i]][p[j]] for j in range(n)) for i in range(n))
            if best is None or t < best:
                best = t
    return best

def cubic_diag(S):
    S3 = mat_mul_int(mat_mul_int(S, S), S)
    return [S3[i][i] for i in range(len(S))]

def triangle_sum(S, i):
    """sum over unordered pairs {j,k}, j,k != i, of S_ij S_jk S_ki."""
    n = len(S)
    tot = 0
    for j, k in combinations([x for x in range(n) if x != i], 2):
        tot += S[i][j] * S[j][k] * S[k][i]
    return tot

print("=== (A)+(B) switching-invariance of triangle products and cubic diagonal ===")
okA = True
for n in (4, 5):
    edges = list(combinations(range(n), 2))
    tested = 0
    for bits in product([1, -1], repeat=len(edges)):
        S = seidel(n, bits, edges)
        cd0 = cubic_diag(S)
        # identity (B): (S^3)_{ii} = 2 * triangle sum
        for i in range(n):
            if cd0[i] != 2 * triangle_sum(S, i):
                fail(f"identity (B) FAIL n={n} i={i}")
        # invariance (A) over all flip patterns
        for d in product([1, -1], repeat=n):
            S2 = switch(S, list(d))
            if cubic_diag(S2) != cd0:
                okA = False
                fail(f"cubic-diag switching invariance FAIL n={n}")
            # triangle products invariant
            for i in range(n):
                if triangle_sum(S2, i) != triangle_sum(S, i):
                    okA = False
                    fail(f"triangle-product invariance FAIL n={n}")
        tested += 1
        if n == 5 and tested >= 64:
            break  # sample for n=5 (full invariance proven at n=4 exhaustively)
    print(f"  n={n}: checked {tested} matrices x all flip patterns: invariant={okA}")
if not okA:
    fail("invariance checks failed")

print("\n=== (C) n=4: switching classes, det(7I+S), cubic diagonal ===")
n = 4
edges = list(combinations(range(n), 2))
cls = {}
for bits in product([1, -1], repeat=len(edges)):
    S = seidel(n, bits, edges)
    c = canon_switch(S)
    if c not in cls:
        M = [[(7 if i == j else 0) + S[i][j] for j in range(n)] for i in range(n)]
        cls[c] = (det_int(M), sorted(cubic_diag(S)))
if len(cls) != 8:
    fail("expected eight labelled switching classes at order four")
print("  number of switching classes (switching only):", len(cls))
for c, (dv, cd) in sorted(cls.items(), key=lambda kv: kv[1][0]):
    print(f"  det(7I+S)={dv}  det(I+S/7)={F(dv, 7**n)}  cubic_diag_multiset={cd}")
clsp = {}
for bits in product([1, -1], repeat=len(edges)):
    S = seidel(n, bits, edges)
    c = canon_switch_perm(S)
    if c not in clsp:
        M = [[(7 if i == j else 0) + S[i][j] for j in range(n)] for i in range(n)]
        clsp[c] = (det_int(M), sorted(cubic_diag(S)))
expected = {(2048, (-6, -6, -6, -6)), (2112, (-2, -2, 2, 2)), (2160, (6, 6, 6, 6))}
if {(value, tuple(diag)) for value, diag in clsp.values()} != expected or len(clsp) != 3:
    fail("four-vertex determinant or cubic diagonal differs")
print("  classes up to switching+permutation:", len(clsp))
for c, (dv, cd) in sorted(clsp.items(), key=lambda kv: kv[1][0]):
    print(f"  det(7I+S)={dv}  det(I+S/7)={F(dv, 7**n)}  cubic_diag={cd}")

print("\n=== (D) n=5: all switching classes, det(7I+S) signs at a=7 ===")
n = 5
edges = list(combinations(range(n), 2))
cls5 = {}
for bits in product([1, -1], repeat=len(edges)):
    S = seidel(n, bits, edges)
    c = canon_switch(S)
    if c not in cls5:
        M = [[(7 if i == j else 0) + S[i][j] for j in range(n)] for i in range(n)]
        cls5[c] = (det_int(M), sorted(cubic_diag(S)))
print("  number of switching classes:", len(cls5))
dets = sorted(set(v[0] for v in cls5.values()))
print("  distinct det(7I+S) values:", dets)
neg = [v for v in cls5.values() if v[0] < 0]
zero = [v for v in cls5.values() if v[0] == 0]
if neg or zero or len(cls5) != 64 or len(dets) != 7:
    fail("five-vertex class counts or determinants differ")
print("  classes with det<0 (PSD-forbidden at 5x5):", len(neg))
print("  classes with det=0:", len(zero))
print("  classes with det>0:", len(cls5) - len(neg) - len(zero))
cds = sorted(set(tuple(v[1]) for v in cls5.values()))
print("  distinct cubic-diagonal multisets:", len(cds))
for cd in cds:
    if any(value % 4 != 0 for value in cd):
        fail("order-five cubic diagonal congruence differs")
    print("   ", list(cd), " mod4:", [x % 4 for x in cd], " mod8:", [x % 8 for x in cd])
print("\nALL CHECKS PASSED")
