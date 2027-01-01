"""Exact quasi-cyclic CSS utilities over R_P = F2[t]/(t^P - 1).

Standard library only; integers and bitsets; no floats in any decision; no bare
asserts (every test raises RuntimeError through `check`).

Convention: polynomial entry A[i][j] = t^s expands to the binary block
row (i, r) -> column j*P + (r + s) mod P.  With this convention

    H_X v = 0   <=>   conj(A) v = 0  over R_P,   conj: t -> t^{-1},

so Cramer (cofactor) vectors of conj(A_X) lie in ker H_X (Z-type logical
candidates, bounding d_Z), and those of conj(A_Z) bound d_X.
"""
from itertools import combinations


def check(ok, msg="check failed"):
    if not ok:
        raise RuntimeError(msg)


def expand(A, P, N):
    """A: list of rows, each a list of (column, exponent). Returns binary rows as bit ints."""
    rows = []
    for row in A:
        for r in range(P):
            v = 0
            for j, s in row:
                v ^= 1 << (j * P + (r + s) % P)
            rows.append(v)
    return rows


def rank_basis(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return piv


def reduce(v, piv):
    while v:
        h = v.bit_length() - 1
        if h in piv:
            v ^= piv[h]
        else:
            return v
    return 0


def pair_partition_Z(A, pi, h, P):
    """Z-matrix: B[i][pi(j)] = t^{h_j} * A[i][j](t^{-1})."""
    return [[(pi[j], (h[j] - s) % P) for j, s in row] for row in A]


def orthogonal(X, Z):
    """All-pairs even overlap, via a rank-free test: every X row against Z basis rows suffices
    only if we test all rows; we test all rows (exact)."""
    for x in X:
        for z in Z:
            if (x & z).bit_count() & 1:
                return False
    return True


def orthogonal_poly(A, B, P):
    """A conj(B)^T = 0 over R_P (exact polynomial test, cheaper than the binary one)."""
    for ra in A:
        da = dict(ra)
        for rb in B:
            acc = {}
            for j, s in rb:
                if j in da:
                    e = (da[j] - s) % P
                    acc[e] = acc.get(e, 0) ^ 1
            if any(acc.values()):
                return False
    return True


def det_tables(A, P, N, conj=True):
    """For an m x N monomial matrix, return dict K -> frozenset of exponents of det(M[:,K])
    over F2[Z_P] for every m-subset K of columns, where M = conj(A) if conj else A.
    Memoised Laplace expansion along rows (exact, characteristic 2)."""
    m = len(A)
    ent = []
    for row in A:
        d = {}
        for j, s in row:
            d[j] = (-s) % P if conj else s % P
        ent.append(d)
    memo = {}

    def D(i, K):
        if i == m:
            return frozenset([0])
        key = (i, K)
        if key in memo:
            return memo[key]
        acc = set()
        for c in K:
            if c in ent[i]:
                sub = D(i + 1, tuple(x for x in K if x != c))
                for e in sub:
                    acc ^= {(e + ent[i][c]) % P}
        res = frozenset(acc)
        memo[key] = res
        return res

    return {K: D(0, K) for K in combinations(range(N), m)}


def perm_tables(S, N):
    """Support permanents: S = list of sets of columns (row supports)."""
    m = len(S)
    memo = {}

    def Pm(i, K):
        if i == m:
            return 1
        key = (i, K)
        if key in memo:
            return memo[key]
        t = 0
        for c in K:
            if c in S[i]:
                t += Pm(i + 1, tuple(x for x in K if x != c))
        memo[key] = t
        return t

    return {K: Pm(0, K) for K in combinations(range(N), m)}


def support_ceiling(S, N):
    """(Gamma_min, Gamma_max, #J with zero sum) over (m+1)-subsets J of columns."""
    m = len(S)
    T = perm_tables(S, N)
    vals = []
    for J in combinations(range(N), m + 1):
        vals.append(sum(T[tuple(x for x in J if x != j)] for j in J))
    pos = [v for v in vals if v]
    return min(pos), max(pos), sum(1 for v in vals if v == 0)


def cofactor_scan(A, P, N, same_rows, other_basis):
    """Cramer vectors u_J of conj(A); each is syndrome-checked against `same_rows`
    (binary rows of H expanded from A) and tested for nontriviality against
    `other_basis` (pivot dict of the other check type).
    Returns (min nonzero weight, min nontrivial weight, #J tested, #nontrivial)."""
    m = len(A)
    T = det_tables(A, P, N, conj=True)
    items = []
    for J in combinations(range(N), m + 1):
        vec = 0
        w = 0
        for j in J:
            K = tuple(x for x in J if x != j)
            for e in T[K]:
                vec ^= 1 << (j * P + e)
            w += len(T[K])
        if w:
            items.append((w, J, vec))
    items.sort()
    min_nonzero = items[0][0] if items else None
    min_nontriv = None
    ntriv = 0
    for w, J, vec in items:
        for r in same_rows:
            check(not ((r & vec).bit_count() & 1), "cofactor is not a cycle: convention bug")
        if reduce(vec, other_basis):
            ntriv += 1
            if min_nontriv is None:
                min_nontriv = (w, J)
    return min_nonzero, min_nontriv, len(items), ntriv
