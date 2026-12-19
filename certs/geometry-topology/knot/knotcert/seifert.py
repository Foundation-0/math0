"""Integral Seifert pairing of an oriented knot diagram, with exact invariants."""

from math import comb, factorial, gcd


def _exact(numerator, denominator):
    q, r = divmod(numerator, denominator)
    if r:
        raise ValueError("nonintegral Seifert calculation")
    return q


def _disks(pd):
    """Cyclic lists of (band, side), with +1 on the circle's left."""
    successor = {}
    for i, (s, a, b, c, d) in enumerate(pd):
        if s == 1:
            successor[b] = c, i, 1
            successor[a] = d, i, -1
        elif s == -1:
            successor[a] = b, i, 1
            successor[d] = c, i, -1
        else:
            raise ValueError("bad crossing sign")
    if (len(successor) != 2 * len(pd) or
            set(successor) != {v for v, _, _ in successor.values()}):
        raise ValueError("bad smoothing permutation")
    disks = []
    for start in sorted(successor):
        if start in successor:
            disk = []
            a = start
            while a in successor:
                a, band, side = successor.pop(a)
                disk.append((band, side))
            disks.append(disk)
    return disks


def _cycles(disks, n):
    """Direct each band from a left attachment to a right attachment."""
    endpoints = [[None, None] for _ in range(n)]
    tree = [[] for _ in disks]
    for v, disk in enumerate(disks):
        for e, side in disk:
            endpoints[e][int(side < 0)] = v

    basis = []
    for e, (tail, head) in enumerate(endpoints):
        if head == tail:
            raise ValueError("self-incident Seifert band")
        # If adding tail -> head closes a circuit, return via the tree.
        todo = [head]
        parent = {head: None}
        while todo and tail not in parent:
            v = todo.pop()
            for u, edge, sign in tree[v]:
                if u not in parent:
                    parent[u] = v, edge, sign
                    todo.append(u)
        if tail not in parent:
            tree[tail].append((head, e, 1))
            tree[head].append((tail, e, -1))
            continue
        flow = [0] * n
        flow[e] = 1
        u = tail
        while u != head:
            u, edge, sign = parent[u]
            flow[edge] = sign
        basis.append(flow)
    if len(basis) != n - len(disks) + 1 or len(basis) % 2:
        raise ValueError("expected connected knot surface")
    return basis


def _pair(disks, signs, x, y):
    twice_intersection = 0
    plumbing = 0
    for disk in disks:
        sx = sy = px = py = 0
        for e, side in disk:
            # An outgoing flow at this disk has positive incidence.
            a, b = side * x[e], side * y[e]
            twice_intersection += px * b - py * a
            px += a
            py += b
            if (a and sx == -side) or (b and sy == -side):
                raise ValueError("circuit crosses its separating circle")
            if a:
                sx = side
            if b:
                sy = side
        if px or py:
            raise ValueError("unbalanced band flow")
        if sx * sy < 0:
            if plumbing:
                raise ValueError("ambiguous separating disk")
            plumbing = sx
    intersection = _exact(twice_intersection, 2)
    if plumbing:
        return (-intersection, 0) if plumbing == 1 else (0, intersection)
    form = -sum(s * a * b for s, a, b in zip(signs, x, y))
    return _exact(form - intersection, 2), _exact(form + intersection, 2)


def _matrix(pd):
    if not pd:
        return []
    disks = _disks(pd)
    cycles = _cycles(disks, len(pd))
    signs = [row[0] for row in pd]
    matrix = [[0] * len(cycles) for _ in cycles]
    for i, x in enumerate(cycles):
        for j in range(i + 1):
            matrix[i][j], matrix[j][i] = _pair(disks, signs, x, cycles[j])
    return matrix


def _det(a):
    """Bareiss elimination on a disposable integer matrix."""
    sign = previous = 1
    for i in range(len(a) - 1):
        if not a[i][i]:
            j = next((k for k in range(i + 1, len(a)) if a[k][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for row in a[i + 1:]:
            for j in range(i + 1, len(a)):
                row[j] = _exact(pivot * row[j] - row[i] * a[i][j], previous)
        previous = pivot
    return sign * a[-1][-1] if a else 1


def _alexander(matrix):
    """Newton interpolation of det(t V - V^T), degree at most rank."""
    n = len(matrix)
    samples = [_det([[t * x - matrix[j][i] for j, x in enumerate(row)]
                     for i, row in enumerate(matrix)]) for t in range(n + 1)]
    if n and samples[1] != 1:
        raise ValueError("intersection pairing is not unimodular")
    coeffs = [0] * (n + 1)
    falling = [1]
    for i in range(n + 1):
        scale = _exact(samples[0], factorial(i))
        for j, c in enumerate(falling):
            coeffs[j] += scale * c
        samples = [b - a for a, b in zip(samples, samples[1:])]
        falling = [a - i * b for a, b in zip([0] + falling, falling + [0])]
    if coeffs != coeffs[::-1] or sum(coeffs) != 1:
        raise ValueError("bad Alexander normalization")
    return {j - n // 2: v for j, v in enumerate(coeffs) if v}


def _conway(alexander):
    # z^(2k) = (t^(1/2) - t^(-1/2))^(2k) is monic in its top power t^k.
    residual = dict(alexander)
    result = {}
    for k in range(max(residual), -1, -1):
        scale = residual.get(k, 0)
        if scale:
            result[2 * k] = scale
            for i in range(2 * k + 1):
                j = k - i
                residual[j] = residual.get(j, 0) - scale * (-1)**i * comb(2 * k, i)
    if any(residual.values()):
        raise ValueError("Conway substitution failed")
    return result


def _inertia(a):
    """Signature by positive rescaling of integral Schur complements."""
    signature = 0
    while a:
        if not a[0][0]:
            # Replace the first basis vector by e0 + m * ej.
            j = next((k for k, value in enumerate(a[0]) if value), None)
            if j is None:
                raise ValueError("singular symmetrized knot form")
            m = 1 if 2 * a[0][j] + a[j][j] else -1
            for i in range(len(a)):
                a[0][i] += m * a[j][i]
            for row in a:
                row[0] += m * row[j]
        pivot = a[0][0]
        sign = 1 if pivot > 0 else -1
        signature += sign
        a = [[sign * (pivot * x - row[0] * y) for x, y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
        common = gcd(*(x for row in a for x in row))
        if common > 1:
            a = [[x // common for x in row] for row in a]
    return signature


def seifert(pd):
    """Return V, normalized Alexander, Conway, signature for a checked knot PD."""
    matrix = _matrix(pd)
    alexander = _alexander(matrix)
    form = [[x + matrix[j][i] for j, x in enumerate(row)]
            for i, row in enumerate(matrix)]
    minus_one = sum(c if k % 2 == 0 else -c for k, c in alexander.items())
    if _det([row[:] for row in form]) != minus_one * (-1)**(len(matrix) // 2):
        raise ValueError("Alexander special value mismatch")
    return matrix, alexander, _conway(alexander), _inertia(form)
