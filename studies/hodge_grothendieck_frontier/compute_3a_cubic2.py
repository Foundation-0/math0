#!/usr/bin/env python3
"""B1 addendum part 2 (exact, pure int): local PSD-visibility of the a=7 wall.

(E) For every switching class of n x n Seidel matrices (n=4,5,6), check ALL
    principal minors of M = 7I + S (equivalently of Gram = I + S/7, scaled by
    7>0): is any class locally PSD-FORBIDDEN at size <= n?
(F) Exact mod-4 congruence on the cubic diagonal:
    (S^3)_{ii} = 2*T_i, T_i = sum of C(n-1,2) triangle signs (each +-1)
    => T_i == C(n-1,2) (mod 2) => (S^3)_{ii} == (n-1)(n-2) (mod 4).
    Verified over all classes at n=4,5,6.
Zero floats. Fail-closed."""
from itertools import combinations, product

def fail(msg):
    raise ValueError(msg)

def det_int(M):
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

def switching_representatives(n):
    """Unique gauge with S[0,j] = +1 for j > 0."""
    edges = list(combinations(range(1, n), 2))
    for bits in product((1, -1), repeat=len(edges)):
        S = seidel(n, bits, edges)
        for j in range(1, n):
            S[0][j] = S[j][0] = 1
        yield S


def cubic_diag(S):
    S3 = mat_mul_int(mat_mul_int(S, S), S)
    return [S3[i][i] for i in range(len(S))]

def all_principal_minors_pos(M):
    """All nonempty principal minors of M strictly positive?"""
    n = len(M)
    for r in range(1, n + 1):
        for sub in combinations(range(n), r):
            subM = [[M[i][j] for j in sub] for i in sub]
            if det_int(subM) <= 0:
                return False, (sub, det_int(subM))
    return True, None

for n in (4, 5, 6):
    cls = list(switching_representatives(n))
    nforbid = 0
    mod4_ok = True
    target = ((n - 1) * (n - 2)) % 4
    dets = set()
    for S in cls:
        M = [[(7 if i == j else 0) + S[i][j] for j in range(n)] for i in range(n)]
        ok, wit = all_principal_minors_pos(M)
        if not ok:
            nforbid += 1
        dets.add(det_int(M))
        cd = cubic_diag(S)
        for x in cd:
            if x % 4 != target:
                mod4_ok = False
                fail(f"mod-4 congruence FAIL n={n}: {x} % 4 != {target}")
    print(f"n={n}: switching classes={len(cls)}, distinct det(7I+S)={len(dets)}, "
          f"classes with SOME principal minor <=0 (locally PSD-forbidden): {nforbid}, "
          f"cubic-diag == (n-1)(n-2)={target} (mod 4) for all entries: {mod4_ok}")
    if nforbid or len(cls) != 2 ** ((n - 1) * (n - 2) // 2):
        fail("unexpected local positivity or switching-class count at n=%d" % n)
    if n <= 5:
        print(f"   det values: {sorted(dets)}")
print("\nALL CHECKS PASSED")
