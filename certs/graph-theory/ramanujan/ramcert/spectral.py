"""Integer Faddeev–LeVerrier, Sturm and closed Jury tests.

Polynomials are descending coefficient tuples. Bass polynomials in u are
the sole exception, stored in increasing order (constant term first).
"""
from math import comb, gcd as content

from .graphs import check_simple, edges


def charpoly(g, mask=0):
    """Return det(xI - A_s) by the trace form of Faddeev–LeVerrier."""
    check_simple(g)
    if type(mask) is not int or mask < 0 or mask >> (sum(row.bit_count() for row in g) // 2):
        raise ValueError("invalid signing")
    n = len(g)
    positive = [[] for _ in g]
    negative = [[] for _ in g]
    for k, (i, j) in enumerate(edges(g)):
        rows = negative if mask & (1 << k) else positive
        rows[i].append(j)
        rows[j].append(i)

    # Pack one matrix row into a single integer. Even with negative entries
    # each digit has absolute value <= d^n < B/2. Adding B/2 in every
    # position before extraction accounts for borrows from lower digits.
    d = max(row.bit_count() for row in g)
    width = pow(d, n).bit_length() + 1
    base = 1 << width
    shifts = range(0, n * width, width)
    power = [1 << shift for shift in shifts]
    bias = (base // 2) * sum(power) if mask else 0
    coeff = [1]
    traces = [0]
    for k in range(1, n + 1):
        power = [sum(map(power.__getitem__, pos)) - sum(map(power.__getitem__, neg))
                 for pos, neg in zip(positive, negative)]
        trace = sum(((row + bias) >> shift) & (base - 1)
                    for row, shift in zip(power, shifts))
        traces.append(trace - n * (base // 2) * bool(mask))
        value = -sum(a * b for a, b in zip(coeff, reversed(traces)))
        c, remainder = divmod(value, k)
        if remainder:
            raise ArithmeticError("Faddeev–LeVerrier divisibility failed")
        coeff.append(c)
    return tuple(coeff)


def product(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return tuple(out)


def divexact(p, q):
    """Integer long division, rejecting nonzero remainder."""
    if not q or not q[0] or len(q) > len(p):
        raise ValueError("invalid divisor")
    row = list(p)
    result = []
    for i in range(len(p) - len(q) + 1):
        a, rem = divmod(row[i], q[0])
        if rem:
            raise ValueError("nonintegral quotient")
        result.append(a)
        for j, b in enumerate(q):
            row[i+j] -= a * b
    if any(row):
        raise ValueError("not divisible")
    return tuple(result)


def _primitive(p):
    g = content(*p)
    if not g:
        return ()
    start = next(i for i, x in enumerate(p) if x)
    return tuple(x // g for x in p[start:])


def _remainder(p, q):
    """Remainder up to a positive rational factor."""
    while p and len(p) >= len(q):
        a, b = abs(q[0]), p[0] if q[0] > 0 else -p[0]
        p = _primitive([a * x - (b * q[i] if i < len(q) else 0)
                        for i, x in enumerate(p)])
    return p


def gcd(p, q):
    """Primitive gcd with positive leading coefficient."""
    while q:
        p, q = q, _remainder(p, q)
    p = _primitive(p)
    return tuple(-x for x in p) if p and p[0] < 0 else p


def _diff(p):
    return tuple(x * (len(p) - i - 1) for i, x in enumerate(p[:-1]))


def squarefree(p):
    """Yield (multiplicity, monic squarefree block), by Yun's algorithm."""
    h = gcd(p, _diff(p))
    w = divexact(p, h)
    k = 1
    while len(w) > 1:
        y = gcd(w, h)
        if len(y) < len(w):
            yield k, divexact(w, y)
        w, h = y, divexact(h, y)
        k += 1


def sturm(p):
    if not p or p[0] != 1 or any(type(c) is not int for c in p):
        raise ValueError("expected a monic integer polynomial")
    seq = [p]
    q = _primitive(_diff(p))
    while q:
        seq.append(q)
        p, q = q, tuple(-c for c in _remainder(p, q))
    return tuple(seq)


def _changes(signs):
    last = count = 0
    for x in signs:
        if x:
            count += (last * x < 0)
            last = x
    return count


def _infty(chain, side):
    return _changes(p[0] * side**(len(p)-1) for p in chain)


def real(p):
    """Sturm count on the whole line, comparing against deg(p/gcd(p,p'))."""
    seq = sturm(p)
    return _infty(seq, -1) - _infty(seq, 1) == len(p) - len(seq[-1])


def _endpoint(p, k, side):
    # Horner evaluation in Z[sqrt(k)] with an exact sign test, also if k
    # is square. The pair need not be a unique representation of its value.
    a = b = 0
    for x in p:
        a, b = side*k*b + x, side*a
    if a*b >= 0:
        return a + b
    return (a*a - k*b*b) * (1 if a > 0 else -1)


def bounds(p, d):
    """Distinct roots below, at left, at right, above the closed tree band."""
    if type(d) is not int or d < 2:
        raise ValueError("the tree band requires degree at least two")
    k = 4 * (d-1)
    seq = sturm(p)
    if len(seq[-1]) > 1:
        # Pass to p/radical-gcd so the first derivative never vanishes
        # at a root. Values at intervening zero terms can be skipped.
        h = seq[-1]
        if h[0] < 0:
            h = tuple(-x for x in h)
        seq = sturm(divexact(p, h))
    left, right = ([_endpoint(f, k, s) for f in seq] for s in (-1, 1))
    l, r = int(not left[0]), int(not right[0])
    # At a simple zero V(x) equals V(x+), so remove the left endpoint.
    return (_infty(seq, -1) - _changes(left) - l, l, r,
            _changes(right) - _infty(seq, 1))


def squared(p):
    """Monic polynomial whose roots are the squares, with multiplicity."""
    return product(p, tuple((-1)**i * c for i, c in enumerate(p)))[::2]


def translate(p, a):
    """Coefficients of p(x+a)."""
    out = list(p)
    for i in range(1, len(p)):
        for j in range(i, 0, -1):
            out[j] += a*out[j-1]
    return tuple(out)


def jury(p, d):
    """Closed reciprocal quadratic Jury test, for a real-rooted input."""
    if type(d) is not int or d < 2 or not real(p):
        raise ValueError("expected real spectrum and positive branching")
    return min(translate(squared(p), 4*(d-1))) >= 0


def bass(p, d):
    """Return u^n p(1/u+(d-1)u), in increasing powers of u."""
    n = len(p)-1
    out = [0] * (2*n+1)
    for i, c in enumerate(p):
        for j in range(n-i+1):
            out[i + 2*j] += c * comb(n-i, j) * (d-1)**j
    return tuple(out)


def inverse_zeta(p, d):
    """Full inverse Ihara polynomial including the cycle factor."""
    n = len(p)-1
    if d < 2:
        return (1,)  # Forest
    excess = n*d//2 - n
    cycle = [0] * (2*excess+1)
    for j in range(excess+1):
        cycle[2*j] = (-1)**j * comb(excess, j)
    return product(bass(p, d), cycle)


def count_leq(p, numerator, denominator):
    """Count distinct roots at or below a rational cut by Sturm variations."""
    if (type(numerator) is not int or type(denominator) is not int
            or denominator <= 0):
        raise ValueError("expected rational cut with positive denominator")
    chain = sturm(p)
    if len(chain[-1]) > 1:
        chain = sturm(divexact(p, gcd(p, _diff(p))))

    def evaluate(f):
        value = f[0]
        scale = 1
        for c in f[1:]:
            scale *= denominator
            value = value*numerator + c*scale
        return value

    return _infty(chain, -1) - _changes(map(evaluate, chain))
