"""Proof generation by Buchberger's algorithm and search-free proof checking."""

from fractions import Fraction
from itertools import combinations

from core import (Poly, check, const, fmt, modulus, nat, nvars, parse, ring, var)


CASES = {
    "twisted_lex": (3, "lex"),
    "twisted_grevlex": (3, "grevlex"),
    "cyclic3": (3, "lex"),
    "katsura3": (4, "grevlex"),
    "circle_ellipse": (2, "lex"),
    "steiner": (6, "lex"),
}


def _generators(name):
    v = [var(i) for i in range(nvars())]
    if name in ("twisted_lex", "twisted_grevlex"):
        x, y, z = v
        return [y - x**2, z - x**3]
    if name == "cyclic3":
        x, y, z = v
        return [x + y + z, x*y + y*z + z*x, x*y*z - 1]
    if name == "katsura3":
        # Extend the four unknowns evenly to [-3,3] and by zero elsewhere.
        def u(i):
            return v[abs(i)] if abs(i) <= 3 else const(0)
        mass = sum((u(i) for i in range(-3, 4)), const(0))
        return [mass - 1] + [
            sum((u(i)*u(j-i) for i in range(-3, 4)), const(0)) - u(j)
            for j in range(3)
        ]
    if name == "circle_ellipse":
        x, y = v
        return [x**2 + y**2 - 5, (x - 1)**2 + 4*y**2 - 9]
    if name == "steiner":
        u, v, w, x, y, z = v
        return [x - u*v, y - v*w, z - w*u, u**2 + v**2 + w**2 - 1]
    raise ValueError("unknown Groebner system")


def _lex(e):
    return e


def _grevlex(e):
    return sum(e), tuple(-a for a in reversed(e))


def _divides(d, e):
    return all(a <= b for a, b in zip(d, e))


def _quotient(e, d, c=1):
    return Poly({tuple(a - b for a, b in zip(e, d)): Fraction(c)})


def _pair(g, h, key):
    """Return the LCM and multipliers for the S-polynomial of two monic inputs."""
    a, b = max(g, key=key), max(h, key=key)
    lcm = tuple(map(max, a, b))
    return lcm, _quotient(lcm, a), _quotient(lcm, b)


def _divide(f, basis, key):
    """Generator only. Keep all the quotients from multivariate division."""
    divisors = [max(g, key=key) for g in basis]
    q = [const(0) for _ in basis]
    rem = const(0)
    while f:
        e = max(f, key=key)
        for i, d in enumerate(divisors):
            if _divides(d, e):
                term = _quotient(e, d, Fraction(f[e]) / basis[i][d])
                q[i] = q[i] + term
                f = f - term * basis[i]
                break
        else:
            term = Poly({e: f[e]})
            rem = rem + term
            f = f - term
    return rem, q


def _basis(original, key):
    """Track each intermediate polynomial as a row in the original generators."""
    basis, rows, pending = [], [], set()

    def extend(f, coefficients):
        r, q = _divide(f, basis, key)
        if not r:
            return
        for a, row in zip(q, rows):
            if a:
                coefficients = [b - a*c for b, c in zip(coefficients, row)]
        scale = Fraction(1) / r[max(r, key=key)]
        j = len(basis)
        basis.append(r * scale)
        rows.append([b * scale for b in coefficients])
        for i in range(j):
            a, b = max(basis[i], key=key), max(r, key=key)
            if any(x and y for x, y in zip(a, b)):
                pending.add((sum(map(max, a, b)), i, j))

    for i, f in enumerate(original):
        extend(f, [const(int(k == i)) for k in range(len(original))])
    while pending:
        item = min(pending)
        pending.remove(item)
        _, i, j = item
        _, a, b = _pair(basis[i], basis[j], key)
        extend(a*basis[i] - b*basis[j],
               [a*g - b*h for g, h in zip(rows[i], rows[j])])

    # Keep one divisor per minimal generator of the leading ideal.
    lead = [max(g, key=key) for g in basis]
    keep = [i for i, e in enumerate(lead) if not any(
        _divides(d, e) and (d != e or j < i) for j, d in enumerate(lead))]
    reduced, forward = [], []
    for i in sorted(keep, key=lambda j: key(lead[j]), reverse=True):
        others = [j for j in keep if j != i]
        r, q = _divide(basis[i], [basis[j] for j in others], key)
        row = rows[i]
        for a, j in zip(q, others):
            if a:
                row = [b - a*c for b, c in zip(row, rows[j])]
        reduced.append(r)
        forward.append(row)
    return reduced, forward


def _representation(f, basis, key):
    rem, q = _divide(f, basis, key)
    check(not rem, "nonzero remainder during generation")
    return " ".join(map(fmt, q))


def generate():
    for name, (n, order) in CASES.items():
        ring(n)
        key = _lex if order == "lex" else _grevlex
        original = _generators(name)
        basis, forward = _basis(original, key)
        lines = [f"order {order}", f"sizes {len(original)} {len(basis)}"]
        lines += ["f " + fmt(f) for f in original]
        lines += ["g " + fmt(g) for g in basis]
        lines += ["forward " + " ".join(map(fmt, row)) for row in forward]
        lines += ["backward " + _representation(f, basis, key) for f in original]
        for i, j in combinations(range(len(basis)), 2):
            _, a, b = _pair(basis[i], basis[j], key)
            s = a*basis[i] - b*basis[j]
            lines.append(f"pair {i} {j} " + _representation(s, basis, key))
        yield "gb", name, n, 0, lines


def _identity(target, factors, tokens, key, bound=None, strict=False):
    total = const(0)
    for f, token in zip(factors, tokens):
        term = f * parse(token)
        if term and bound is not None:
            top = key(max(term, key=key))
            if strict:
                check(top < key(bound), "S-pair product reaches LCM")
            else:
                check(top <= key(bound), "reverse product exceeds target")
        total = total + term
    check(total == target, "invalid Groebner identity")


def verify(name, reader):
    custom = name.startswith("custom_") and len(name) > 7
    check((custom or name in CASES) and modulus() == 0, "unknown rational Groebner case")
    if not custom:
        check(nvars() == CASES[name][0], "wrong Groebner ring")
    order, = reader.next("order", 1)
    check(order in ("lex", "grevlex"), "unknown term order")
    key = _lex if order == "lex" else _grevlex
    m, t = [nat(s, 64) for s in reader.next("sizes", 2)]
    check(m > 0 and t > 0, "empty generator or basis list")
    original = [parse(reader.next("f", 1)[0]) for _ in range(m)]
    check(all(original), "zero original generator")
    if not custom:
        check(original == _generators(name), "wrong Groebner system")
    basis = [parse(reader.next("g", 1)[0]) for _ in range(t)]
    check(all(basis), "zero basis element")
    lead = [max(g, key=key) for g in basis]
    for i, g in enumerate(basis):
        check(g[lead[i]] == 1, "basis not monic")
        for j, d in enumerate(lead):
            if j != i:
                check(not any(_divides(d, e) for e in g), "basis not reduced")
        _identity(g, original, reader.next("forward", m), key)
    for f in original:
        _identity(f, basis, reader.next("backward", t), key, max(f, key=key))
    for i, j in combinations(range(t), 2):
        u, v, *tokens = reader.next("pair", 2 + t)
        check((nat(u, t-1), nat(v, t-1)) == (i, j), "wrong S-pair")
        lcm, a, b = _pair(basis[i], basis[j], key)
        s = a*basis[i] - b*basis[j]
        _identity(s, basis, tokens, key, lcm, strict=True)
    if not custom:
        check(order == CASES[name][1], "unexpected benchmark order")
