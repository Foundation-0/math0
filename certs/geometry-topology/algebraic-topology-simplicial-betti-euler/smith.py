"""Integral Smith reduction with both changes of basis retained."""


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def smith(boundary, ncols):
    """Return U, V and the non-zero diagonal of U boundary V.

    ncols keeps the dimension of C_0 visible even for the empty bottom map.
    Row operations act on U from the left. Column operations act on V
    from the right. Once fixed, a pivot divides the whole trailing block.
    """
    a = [row[:] for row in boundary]
    m, n = len(a), ncols
    u, v = identity(m), identity(n)

    def swap_rows(i, j):
        for mat in a, u:
            mat[i], mat[j] = mat[j], mat[i]

    def swap_cols(i, j):
        for mat in a, v:
            for row in mat:
                row[i], row[j] = row[j], row[i]

    def add_row(i, j, scale):
        for mat in a, u:
            mat[i] = [x + scale*y for x, y in zip(mat[i], mat[j])]

    def add_col(i, j, scale):
        for mat in a, v:
            for row in mat:
                row[i] += scale*row[j]

    diag = []
    for k in range(min(m, n)):
        entry = next(((i, j) for i in range(k, m)
                      for j in range(k, n) if a[i][j]), None)
        if entry is None:
            break
        swap_rows(k, entry[0])
        swap_cols(k, entry[1])
        while True:
            # A nonzero Euclidean remainder becomes the smaller pivot.
            for i in range(k + 1, m):
                if a[i][k]:
                    add_row(i, k, -(a[i][k] // a[k][k]))
                    if a[i][k]:
                        swap_rows(k, i)
                        break
            else:
                for j in range(k + 1, n):
                    if a[k][j]:
                        add_col(j, k, -(a[k][j] // a[k][k]))
                        if a[k][j]:
                            swap_cols(k, j)
                            break
                else:
                    bad = next((i for i in range(k + 1, m)
                                if any(t % a[k][k] for t in a[i][k+1:])), None)
                    if bad is None:
                        break
                    # Expose a nonmultiple in the pivot row to reduce again.
                    add_row(k, bad, 1)
        if a[k][k] < 0:
            for mat in a, u:
                mat[k] = [-t for t in mat[k]]
        diag.append(a[k][k])
    return {"diagonal": diag, "left": u, "right": v}
