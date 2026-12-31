#!/usr/bin/env python3
"""Verify companion report C's exact cubic-diagonal formula (REPORT §5):
    (S^3)_{ii} = (n-1)(n-2) - 4 t_i,
where t_i = number of NEGATIVE triples through vertex i (triples {i,j,k}
with S_ij S_jk S_ki = -1).  Exhaustive over all Seidel matrices at n=4,5
and all switching classes at n=6.  Pure int, fail-closed."""
from itertools import combinations, product

def fail(msg):
    raise ValueError(msg)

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


def neg_triples_through(S, i):
    n = len(S)
    t = 0
    for j, k in combinations([x for x in range(n) if x != i], 2):
        if S[i][j] * S[j][k] * S[k][i] == -1:
            t += 1
    return t

for n in (4, 5, 6):
    edges = list(combinations(range(n), 2))
    if n <= 5:
        iterator = (seidel(n, bits, edges) for bits in product([1, -1], repeat=len(edges)))
        total = 2 ** len(edges)
    else:
        iterator = switching_representatives(n)
        total = 2 ** ((n - 1) * (n - 2) // 2)
    checked = 0
    for S in iterator:
        S3 = mat_mul_int(mat_mul_int(S, S), S)
        for i in range(n):
            t_i = neg_triples_through(S, i)
            lhs = S3[i][i]
            rhs = (n - 1) * (n - 2) - 4 * t_i
            if lhs != rhs:
                fail(f"FORMULA FAIL n={n} i={i}: (S^3)_ii={lhs} != {rhs}")
            # mod-4 congruence corollary
            if lhs % 4 != ((n - 1) * (n - 2)) % 4:
                fail(f"MOD4 FAIL n={n} i={i}")
            # mod-8 structure used by companion report C §6 (n odd => Q diagonal congruent mod 8):
            # (S^3)_ii = (n-1)(n-2) - 4 t_i  =>  (S^3)_ii mod 8 determined by t_i mod 2
        checked += 1
    if checked != total:
        fail("incomplete Seidel grid")
    print(f"n={n}: formula (S^3)_ii = (n-1)(n-2) - 4 t_i verified on {checked}/{total} matrices/classes")
print("ALL CHECKS PASSED")
