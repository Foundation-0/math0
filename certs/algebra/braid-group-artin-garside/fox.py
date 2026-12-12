"""Recover the unreduced Burau matrix from the free-group images.

Write d(u) for total exponent and D(u) for the column of Fox derivatives
after sending every generator to t. The Fox product rule gives
D(uv) = D(u) + t^d(u) D(v). Applying it to uu^-1 gives
D(u^-1) = -t^(-d(u)) D(u). Thus adjacent inverse letters cancel.
Each Artin image has degree one, so substitution preserves the powers
of t and composes these Jacobians by matrix multiplication. On the two
affected generators the columns are (1-t,t) and (1,0), respectively.
"""


def _product(left, right):
    # Store all nonzero coefficients of a column by (row, exponent).
    degree, column = left
    shift, other = right
    result = column.copy()
    for (i, exponent), value in other.items():
        key = i, degree + exponent
        result[key] = result.get(key, 0) + value
        if result[key] == 0:
            del result[key]
    return degree + shift, result


def _inverse(value):
    degree, column = value
    return -degree, {(i, k - degree): -c for (i, k), c in column.items()}


def _columns(n, row):
    table = {}
    for k in range(1, n + 1):
        table[k] = 1, {(k - 1, 0): 1}
        table[-k] = _inverse(table[k])

    def read(k):
        if type(k) is not int or k not in table:
            raise ValueError("invalid Fox derivative reference")
        return table[k]

    if "images" in row:
        words = row["images"]
        if type(words) is not list or len(words) != n or "nodes" in row or "roots" in row:
            raise ValueError("invalid Fox image list")
        for word in words:
            if type(word) is not list:
                raise ValueError("invalid Fox word")
            column = 0, {}
            for letter in word:
                column = _product(column, read(letter))
            yield column
    else:
        nodes, roots = row.get("nodes"), row.get("roots")
        if type(nodes) is not list or type(roots) is not list or len(roots) != n:
            raise ValueError("invalid Fox image grammar")
        for k, pair in enumerate(nodes, n + 1):
            if type(pair) is not list or len(pair) != 2:
                raise ValueError("invalid Fox concatenation")
            table[k] = _product(read(pair[0]), read(pair[1]))
            table[-k] = _inverse(table[k])
        for root in roots:
            yield read(root)


def _same(expected, actual):
    """Compare nested integer lists without equating 1, 1.0 and true."""
    if type(expected) is int:
        return type(actual) is int and expected == actual
    return (type(actual) is list and len(expected) == len(actual)
            and all(_same(x, y) for x, y in zip(expected, actual)))


def verify(n, row):
    """Check the stored Laurent matrix using only the stored Artin images."""
    if type(n) is not int or n < 2 or type(row) is not dict:
        raise ValueError("invalid Fox input")
    matrix = [[[] for _ in range(n)] for _ in range(n)]
    for j, (degree, column) in enumerate(_columns(n, row)):
        if degree != 1:
            raise ValueError("Artin image has wrong total exponent")
        for (i, exponent), c in sorted(column.items()):
            matrix[i][j].append([exponent, c])
    if not _same(matrix, row.get("unreduced")):
        raise ValueError("Fox Jacobian differs from unreduced Burau matrix")
