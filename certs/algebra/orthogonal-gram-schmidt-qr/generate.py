"""Emit the exact rational certificates, one JSON object per line."""

import json
from fractions import Fraction as F
from math import isqrt, lcm, prod


def transpose(a):
    return [list(col) for col in zip(*a)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def multiply(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def identity(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def classical(a):
    """All projection coefficients in column j use the original a_j."""
    r = identity(len(a[0]))
    basis = []
    for j, x in enumerate(transpose(a)):
        for i, q in enumerate(basis):
            r[i][j] = dot(q, x) / dot(q, q)
        u = [value - sum(r[i][j] * q[k] for i, q in enumerate(basis))
             for k, value in enumerate(x)]
        if not any(u):
            raise ValueError("dependent columns")
        basis.append(u)
    return transpose(basis), r


def modified(a):
    """Update the entire unprocessed block after each new basis vector."""
    work = transpose(a)
    r = identity(len(work))
    for i, q in enumerate(work):
        d = dot(q, q)
        if not d:
            raise ValueError("dependent columns")
        for j in range(i + 1, len(work)):
            r[i][j] = dot(q, work[j]) / d
            work[j] = [u - r[i][j] * v for u, v in zip(work[j], q)]
    return transpose(work), r


def clear_denominators(a, q, r, d):
    blocks = {"a_int": a, "q_int": q, "r_int": r, "d_int": [d]}
    scale = lcm(*(x.denominator for rows in blocks.values() for row in rows for x in row))
    out = {"scale": scale}
    for name, rows in blocks.items():
        out[name] = [[x.numerator * (scale // x.denominator) for x in row] for row in rows]
    out["d_int"] = out["d_int"][0]
    return out


def least_squares(a, basis, r, d, b, trial):
    # Solve R x* = D^(-1) Q^T b by unit triangular substitution.
    xstar = [dot(q, b) / norm2 for q, norm2 in zip(basis, d)]
    for i in reversed(range(len(xstar))):
        xstar[i] -= dot(r[i][i + 1:], xstar[i + 1:])
    x = xstar if trial is None else trial
    residual = [y - dot(row, xstar) for y, row in zip(b, a)]
    return {"b": b, "xstar": xstar, "x": x, "residual": residual,
            "error2": sum((dot(row, x) - y) ** 2 for row, y in zip(a, b))}


def gram_schmidt(a, case):
    q, r = classical(a)
    qm, rm = modified(a)
    if (q, r) != (qm, rm):
        raise ArithmeticError("Gram-Schmidt factors disagree")
    basis = transpose(q)
    d = [dot(u, u) for u in basis]
    b = vector(case, len(a)) if case % 11 != 10 else [F(0)] * len(a)
    trial = vector(case + 5, len(d)) if case % 7 != 6 else None
    return {"kind": "gs", "a": a, "cgs": {"q": q, "r": r},
            "mgs": {"q": qm, "r": rm}, "d": d, "det": prod(d),
            "bound": prod(dot(u, u) for u in transpose(a)),
            **clear_denominators(a, q, r, d),
            **least_squares(a, basis, r, d, b, trial)}


def rational_length(x):
    square = dot(x, x)
    root = F(isqrt(square.numerator), isqrt(square.denominator))
    if root * root != square:
        raise ValueError("irrational length")
    return root


def reflector(v):
    factor = F(2) / dot(v, v)
    return [[entry - factor * x * y for entry, y in zip(row, v)]
            for row, x in zip(identity(len(v)), v)]


def householder(a):
    q, r = identity(len(a)), a
    steps = []
    for k in range(len(a[0])):
        v = [F(0)] * k + [row[k] for row in r[k:]]
        length = rational_length(v)
        if not length:
            raise ValueError("dependent columns")
        v[k] += length if v[k] >= 0 else -length
        steps.append(v)
        h = reflector(v)
        q, r = multiply(q, h), multiply(h, r)
    return {"kind": "householder", "a": a, "q": q, "r": r, "steps": steps}


def rotate(a, i, j, c, s):
    x, y = a[i], a[j]
    a[i] = [c * u + s * v for u, v in zip(x, y)]
    a[j] = [c * v - s * u for u, v in zip(x, y)]


def givens(a):
    qt, r = identity(len(a)), [row[:] for row in a]
    steps = []
    for i in range(len(a[0])):
        for j in range(len(a) - 1, i, -1):
            x, y = r[i][i], r[j][i]
            if not y:
                raise ValueError("expected a nonzero target")
            length = rational_length([x, y])
            c, s = x / length, y / length
            steps.append([i, j, c, s])
            rotate(r, i, j, c, s)
            rotate(qt, i, j, c, s)
    return {"kind": "givens", "a": a, "q": transpose(qt), "r": r, "steps": steps}


TRIPLES = ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29))


def triangular(case, m, n):
    # Appending an entry of magnitude length * u/v changes the partial
    # column length to length * w/v whenever u^2 + v^2 = w^2.
    r = [[F(0)] * n for _ in range(m)]
    for j in range(n):
        length = F(case + j + 1, j + 2)
        r[j][j] = (-1) ** (case + j) * length
        for i in reversed(range(j)):
            u, v, w = TRIPLES[(case + i + 2 * j) % len(TRIPLES)]
            r[i][j] = (-1) ** (case + i) * length * F(u, v)
            length *= F(w, v)
    return r


def pythagorean(case, m, n):
    # Undo a sequence of eliminations. Each pair encountered in forward
    # order then has a rational length, even if its signs have changed.
    a = triangular(case, m, n)
    for i in reversed(range(n)):
        for j in range(i + 1, m):
            u, v, w = TRIPLES[(case + 2 * i + j) % len(TRIPLES)]
            rotate(a, i, j, F(u, w), (-1) ** (case + i + j) * F(v, w))
    return a


def vector(case, n):
    return [F((-1) ** (case + i) * (2 + (case + 3 * i) % 7), 1 + (3 * case + i) % 5)
            for i in range(n)]


def shape(case):
    n = 2 + (case + 1) % 4
    return n + (1 + case // 4) % min(3, 7 - n), n


def examples():
    for k in range(64):
        m, n = shape(k) if k != 63 else (1, 1)
        if k < 20:  # shifted Hilbert
            a = [[F(1, k + i + j + 1) for j in range(n)] for i in range(m)]
        elif k < 40:  # Vandermonde with distinct rational nodes
            a = [[F(2 * i - m, k - 19) ** j for j in range(n)] for i in range(m)]
        elif k < 52:
            a = triangular(k, m, n)
        else:  # orthogonal columns, scaled independently
            h = reflector(vector(k, m))
            a = [[x * f for x, f in zip(row, vector(k + 1, n))] for row in h]
        yield gram_schmidt(a, k)

    for k, eps in enumerate((F(1, 8192), F(1, 2**27), F(-1, 8192), F(-1, 2**27),
                             F(3, 5), F(-7, 3), F(1), F(1, 2**50))):
        a = [[F(1)] * 3] + [[eps * x for x in row] for row in identity(3)]
        yield {**gram_schmidt(a, k), "kind": "lauchli", "eps": eps}

    for k in range(32):
        m = 2 + k % 5 if k != 31 else 1
        v = vector(k, m) if k % 6 != 5 else identity(m)[k % m]
        x = vector(k + 2, m)
        if k % 8 == 1:
            x = v
        elif k % 8 == 2:
            x = [v[1], -v[0]] + [F(0)] * (m - 2)
        elif k % 8 == 3:
            x = [F(0)] * m
        h = reflector(v)
        yield {"kind": "reflection", "v": v, "x": x, "h": h,
               "y": [dot(row, x) for row in h]}

    for k in range(24):
        a = pythagorean(k, *shape(k))
        yield householder(a)
        yield givens(a)


if __name__ == "__main__":
    for certificate in examples():
        print(json.dumps(certificate, default=str, sort_keys=True, separators=(",", ":")))
