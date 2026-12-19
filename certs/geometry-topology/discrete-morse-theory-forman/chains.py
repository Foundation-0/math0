"""Sparse integer chain contractions. Each matrix maps columns to sparse vectors."""

from morse import require


def add(target, vector, factor=1):
    if factor:
        for i, x in vector.items():
            new = target.get(i, 0) + factor * x
            if new:
                target[i] = new
            else:
                target.pop(i, None)


def product(left, right):
    result = {i: {} for i in right}
    for i, column in right.items():
        for j, x in column.items():
            add(result[i], left[j], x)
    return result


def identity(ids):
    return {i: {i: 1} for i in ids}


def contract(k, pairs):
    """Compose elementary unit contractions, retaining the chain homotopy."""
    boundary = {i: col.copy() for i, col in k.d.items()}
    projection, inclusion = identity(k.ids), identity(k.ids)
    homotopy = {i: {} for i in k.ids}
    for a, b in pairs:
        unit = boundary[b].get(a, 0)
        require(abs(unit) == 1, "matched pivot is not a unit")
        # h' = h + i s p, with s(a) = unit * b.
        for j, col in projection.items():
            scale = unit * col.get(a, 0)
            add(homotopy[j], inclusion[b], scale)
            add(col, boundary[b], -scale)
            col.pop(b, None)
        # Lift surviving columns using (1 - s d), then project their boundaries.
        del boundary[a]
        pivot = boundary.pop(b)
        for j, col in boundary.items():
            scale = unit * col.get(a, 0)
            add(inclusion[j], inclusion[b], -scale)
            add(col, pivot, -scale)
            col.pop(b, None)
        del inclusion[a], inclusion[b]
    return boundary, projection, inclusion, homotopy


def triples(matrix):
    return [[row, col, value] for col in sorted(matrix)
            for row, value in sorted(matrix[col].items())]


def read_matrix(k, entries, source, target, shift):
    matrix = {i: {} for i in source}
    allowed = set(target)
    for i, j, value in entries:
        require(all(type(x) is int for x in (i, j, value)) and value
                and j in matrix and i in allowed and i not in matrix[j]
                and k.degree[i] == k.degree[j] + shift, "invalid matrix entry")
        matrix[j][i] = value
    return matrix


def check_square(boundary):
    require(not any(product(boundary, boundary).values()), "boundary square")


def verify_maps(k, record, critical):
    """Verify the identities on every basis vector, without repeating elimination."""
    d = read_matrix(k, record["boundary"], k.ids, k.ids, -1)
    require(d == k.d, "oriented incidence")
    check_square(d)
    delta = read_matrix(k, record["reduced"], critical, critical, -1)
    p = read_matrix(k, record["projection"], k.ids, critical, 0)
    i = read_matrix(k, record["inclusion"], critical, k.ids, 0)
    h = read_matrix(k, record["homotopy"], k.ids, k.ids, 1)
    check_contraction(k, delta, p, i, h)
    return delta


def check_contraction(k, delta, p, i, h):
    d = k.d
    check_square(delta)
    require(product(d, i) == product(i, delta), "inclusion chain map")
    require(product(p, d) == product(delta, p), "projection chain map")
    require(product(p, i) == identity(delta), "left inverse")
    total = product(i, p)
    for term in (product(d, h), product(h, d)):
        for j, col in term.items():
            add(total[j], col)
    require(total == identity(k.ids), "homotopy identity")
