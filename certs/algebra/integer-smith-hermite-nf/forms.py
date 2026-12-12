"""Exact integer normal forms and certificates for linear equations.

Matrices are nonempty rectangular lists of lists of Python integers. All
operations act on a copy. The returned witnesses use JSON-compatible values.
"""

from fractions import Fraction


def _vector(v, n):
    return type(v) is list and len(v) == n and all(type(x) is int for x in v)


def _copy(A):
    if (type(A) is not list or not A or type(A[0]) is not list or not A[0]
            or not all(_vector(row, len(A[0])) for row in A)):
        raise ValueError("expected a nonempty rectangular integer matrix")
    return [row[:] for row in A]


def _transpose(A):
    return [list(col) for col in zip(*A)]


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _combine(x, y, q):
    return [a + q * b for a, b in zip(x, y)]


class _Rows:
    """Accumulate a left multiplier P and its inverse transpose D.

    A row operation E acts by E on P and by E^(-T) on D, so D^T P = I.
    Applying the same machinery to a transposed matrix gives column operations.
    """

    def __init__(self, n):
        self.P = _identity(n)
        self.D = _identity(n)

    def swap(self, A, i, j):
        for M in (A, self.P, self.D):
            M[i], M[j] = M[j], M[i]

    def add(self, A, i, j, q):
        if q:
            A[i] = _combine(A[i], A[j], q)
            self.P[i] = _combine(self.P[i], self.P[j], q)
            self.D[j] = _combine(self.D[j], self.D[i], -q)

    def clear(self, A, start, col):
        """Reduce A[start:, col] to its positive gcd followed by zeros."""
        while True:
            entries = ((abs(A[i][col]), i) for i in range(start, len(A)) if A[i][col])
            pivot = min(entries, default=None)
            if pivot is None:
                return False
            p, i = pivot
            self.swap(A, start, i)
            if A[start][col] < 0:
                for M in (A, self.P, self.D):
                    M[start] = [-x for x in M[start]]
            # Centered remainders at most p/2 force strict descent on retry.
            for j in range(start + 1, len(A)):
                self.add(A, j, start, -((A[j][col] + p // 2) // p))
            if all(A[j][col] == 0 for j in range(start + 1, len(A))):
                return True


def smith(A):
    """Return U, Ui, V, Vi, S and the positive factors d of S = U A V.

    Ui and Vi invert U and V over the integers. Each finished pivot divides
    the entire remaining block, hence every subsequent pivot.
    """
    S = _copy(A)
    m, n = len(S), len(S[0])
    left, right = _Rows(m), _Rows(n)
    d = []
    for k in range(min(m, n)):
        entries = ((abs(S[i][j]), j) for i in range(k, m) for j in range(k, n)
                   if S[i][j])
        first = min(entries, default=None)
        if first is None:
            break
        T = _transpose(S)
        right.swap(T, k, first[1])
        S = _transpose(T)
        while True:
            left.clear(S, k, k)
            T = _transpose(S)
            right.clear(T, k, k)
            S = _transpose(T)
            if any(S[i][k] for i in range(k + 1, m)):
                # The column pivot changed during row clearing and decreased.
                continue
            p = S[k][k]
            bad = next((i for i in range(k + 1, m)
                        if any(x % p for x in S[i][k + 1:])), None)
            if bad is None:
                d.append(p)
                break
            # Introduce a nonmultiple of p in its row, forcing a smaller gcd.
            left.add(S, k, bad, 1)
    return dict(U=left.P, Ui=_transpose(left.D), V=_transpose(right.P),
                Vi=right.D, S=S, d=d)


def row_hermite(A):
    """Return W, Wi, H with W A = H in upper row Hermite form and Wi = W^-1."""
    H = _copy(A)
    rows = _Rows(len(H))
    k = 0
    for j in range(len(H[0])):
        if not rows.clear(H, k, j):
            continue
        p = H[k][j]
        for i in range(k):
            rows.add(H, i, k, -(H[i][j] // p))
        k += 1
        if k == len(H):
            break
    return dict(W=rows.P, Wi=_transpose(rows.D), H=H)


def column_hermite(A):
    """Return W, Wi, H with A W = H in lower column Hermite form and Wi = W^-1."""
    result = row_hermite(_transpose(_copy(A)))
    return {name: _transpose(M) for name, M in result.items()}


def _matvec(A, v):
    return [sum(a * b for a, b in zip(row, v)) for row in A]


def solve(A, b):
    """Produce an integer solution, a torsion obstruction or a left null row.

    In the torsion case q lists the reduced fraction pairs of a rational
    solution. The row num / den pairs integrally with A but not with b.
    Inconsistent systems have a row left annihilating A but not b.
    """
    if type(A) is not list or not _vector(b, len(A)):
        raise ValueError("expected an integer right hand side of matching length")
    cert = smith(A)
    d, U, V = cert["d"], cert["U"], cert["V"]
    c = _matvec(U, b)
    for i in range(len(d), len(c)):
        if c[i]:
            return dict(kind="inconsistent", left=U[i])
    # Set free coordinates to zero, then undo the change of variables.
    z = [Fraction(c[i], p) for i, p in enumerate(d)]
    z.extend([Fraction(0)] * (len(V) - len(d)))
    x = _matvec(V, z)
    for i, p in enumerate(d):
        if c[i] % p:
            q = [[t.numerator, t.denominator] for t in x]
            return dict(kind="torsion", q=q, num=U[i], den=p)
    return dict(kind="integer", x=[t.numerator for t in x])
