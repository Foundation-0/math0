"""Sparse rational polynomials, Gram maps and their truncated duals."""

from fractions import Fraction as Q

from .algebra import ldl, matrix, natural, rational


def exponent(n, e):
    if type(e) is not tuple or len(e) != n:
        raise ValueError("wrong exponent arity")
    return tuple(natural(j) for j in e)


def polynomial(n, p):
    natural(n, 1)
    if type(p) is not dict:
        raise TypeError("expected an exponent dictionary")
    out = {}
    for e, value in p.items():
        c = rational(value)
        if not c:
            raise ValueError("omit zero terms")
        out[exponent(n, e)] = c
    return out


def monomials(n, d):
    """The complete basis through degree d, including the constant."""
    natural(n, 1)
    natural(d)
    if n == 1:
        return tuple((i,) for i in range(d + 1))
    return tuple((i, *tail) for i in range(d + 1) for tail in monomials(n - 1, d - i))


def add_exp(a, b):
    return tuple(i + j for i, j in zip(a, b, strict=True))


def accumulate(p, e, c):
    v = p.get(e, Q(0)) + c
    if v:
        p[e] = v
    else:
        p.pop(e, None)


def multiply(p, q):
    result = {}
    for e, a in p.items():
        for f, b in q.items():
            accumulate(result, add_exp(e, f), a * b)
    return result


def gram_map(n, basis, rows):
    natural(n, 1)
    b = tuple(exponent(n, e) for e in basis)
    a = matrix(rows)
    if len(b) != len(a) or len(set(b)) != len(b):
        raise ValueError("malformed Gram basis")
    out = {}
    for i, e in enumerate(b):
        for j, f in enumerate(b):
            accumulate(out, add_exp(e, f), a[i][j])
    return out


def gram(n, p, basis, rows):
    a = matrix(rows)
    p = polynomial(n, p)
    return a == tuple(zip(*a)) and ldl(a).psd and gram_map(n, basis, a) == p


def moment_matrix(n, d, moments):
    y = polynomial(n, moments)
    b = monomials(n, d)
    if any(sum(e) > 2*d for e in y):
        raise ValueError("moment outside truncation")
    return tuple(tuple(y.get(add_exp(e, f), Q(0)) for e in b) for f in b)


def pairing(p, y):
    return sum((a * y.get(e, 0) for e, a in p.items()), Q(0))


def separator(n, d, p, moments):
    p = polynomial(n, p)
    a = moment_matrix(n, d, moments)
    if any(sum(e) > 2*d for e in p):
        raise ValueError("polynomial outside truncation")
    return pairing(p, moments) < 0 and ldl(a).psd


def preordering(n, p, constraints, terms):
    """Check p = sum w*q^2*product(g_j for j in subset), on g_j >= 0."""
    p = polynomial(n, p)
    gs = tuple(polynomial(n, g) for g in constraints)
    total, count = {}, 0
    for w, mask, q in terms:
        w = rational(w)
        if w <= 0 or natural(mask) >= 1 << len(gs):
            raise ValueError("invalid weight or subset")
        q = polynomial(n, q)
        term = multiply(q, q)
        for j, g in enumerate(gs):
            if mask & (1 << j):
                term = multiply(term, g)
        for e, c in term.items():
            accumulate(total, e, w * c)
        count += 1
    if not count:
        raise ValueError("missing square terms")
    return total == p


def norm(n):
    natural(n, 1)
    return {(0,) * n: 1, **{tuple(2 * (i == j) for i in range(n)): 1 for j in range(n)}}


def lift(n, p, r, squares):
    target = polynomial(n, p)
    for _ in range(natural(r)):
        target = multiply(target, norm(n))
    return preordering(n, target, (), ((w, 0, q) for w, q in squares))


def square_gram(n, squares):
    """Change from a weighted square expansion to a dense rational Gram proof."""
    rows = [(rational(w), polynomial(n, q)) for w, q in squares]
    basis = sorted({e for _, q in rows for e in q})
    if not basis or any(w <= 0 for w, _ in rows):
        raise ValueError("need positive weights and a nonempty basis")
    a = [[sum(w * q.get(e, 0) * q.get(f, 0) for w, q in rows)
          for f in basis] for e in basis]
    return basis, a
