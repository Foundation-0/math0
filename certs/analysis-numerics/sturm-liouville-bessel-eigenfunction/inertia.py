"""Independent dense rational congruence oracle for a shifted weighted pencil."""

from fractions import Fraction


def signature(p, q, w, ends, x, size=None):
    """Count negative, zero and positive squares by block LDL^T elimination.

    The two exterior values are ends[0] and ends[1] times their neighbors.
    Apply these conditions *before* taking the leading block of the given size.
    No leading determinant, sign variation or Sturm evaluation enters here.
    """
    n = len(q)
    if size is None:
        size = n
    if not 0 <= size <= n or len(w) != n or len(p) != n + 1 or len(ends) != 2:
        raise ValueError("inconsistent pencil dimensions")

    # Assemble each edge energy p_i (u_{i+1}-u_i)^2 separately. Edges
    # crossing the cut contribute only to the retained diagonal entry.
    a = [[Fraction(0)] * size for _ in range(size)]
    for i in range(size):
        a[i][i] = Fraction(q[i]) - Fraction(x) * w[i]
    for j in range(1, n):
        if j <= size:
            a[j - 1][j - 1] += p[j]
        if j < size:
            a[j][j] += p[j]
            a[j][j - 1] = a[j - 1][j] = -Fraction(p[j])
    if size:
        a[0][0] += p[0] * (1 - ends[0])
        if size == n:
            a[-1][-1] += p[n] * (1 - ends[1])

    negative = null = i = 0
    while i < size:
        pivot = a[i][i]
        if pivot:
            negative += int(pivot < 0)
            for j in range(i + 1, size):
                if a[j][i]:
                    scale = a[j][i] / pivot
                    for k in range(i + 1, j + 1):
                        a[j][k] -= scale * a[k][i]
            i += 1
        elif i + 1 == size or a[i + 1][i] == 0:
            # The Schur complement stays tridiagonal. This row is null.
            null += 1
            i += 1
        else:
            # Inverse of [[0,b],[b,c]] is [[-c/b^2,1/b],[1/b,0]].
            # Its determinant is negative, hence one square of each sign.
            b, c = a[i + 1][i], a[i + 1][i + 1]
            negative += 1
            for j in range(i + 2, size):
                s = a[j][i] / b
                t = (a[j][i + 1] - c * s) / b
                for k in range(i + 2, j + 1):
                    a[j][k] -= t * a[k][i] + s * a[k][i + 1]
            i += 2
    return negative, null, size - negative - null
