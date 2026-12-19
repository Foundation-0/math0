"""Small matrix groups, exact Molien coefficients and binary invariants."""

from collections import Counter
from itertools import chain, combinations, permutations
from math import prod

ZERO = (0, 0)
ONE = (1, 0)


def _sum(values):
    a = b = 0
    for x, y in values:
        a += x
        b += y
    return a, b


def _scale(z, n):
    return n * z[0], n * z[1]


def _divide(z, n):
    if z[0] % n or z[1] % n:
        raise ValueError("nonintegral quadratic coefficient")
    return z[0] // n, z[1] // n


def _mul(z, w, gaussian=False):
    """Pairs use tau^2 = tau + 1, or i^2 = -1 for the SU(2) action."""
    a, b = z
    c, d = w
    if gaussian:
        return a * c - b * d, a * d + b * c
    return a * c + b * d, a * d + b * c + b * d


def _matrix(*rows):
    return tuple(tuple((x, 0) if isinstance(x, int) else x for x in row)
                 for row in rows)


def _closure(dimension, generators, order, binary):
    # A binary tetrahedral matrix is stored as twice its actual value.
    unit = 2 if binary else 1
    identity = _matrix(*([unit * (i == j) for j in range(dimension)]
                         for i in range(dimension)))
    seen = {identity}
    pending = [identity]
    while pending:
        a = pending.pop()
        for b in generators:
            ab = tuple(tuple(_divide(_sum(_mul(x, y, binary)
                                          for x, y in zip(row, col)), unit)
                             for col in zip(*b)) for row in a)
            if ab not in seen:
                seen.add(ab)
                if len(seen) > order:
                    raise ValueError("matrix closure too large")
                pending.append(ab)
    return seen


def _sign(p):
    return (-1) ** sum(x > y for j, y in enumerate(p) for x in p[:j])


def _determinant(a, binary):
    """Leibniz expansion of det(I - t A), with the matrix scale removed."""
    n = len(a)
    coeffs = [ZERO] * (n + 1)
    for p in permutations(range(n)):
        term = [(_sign(p), 0)]
        for i, j in enumerate(p):
            linear = [_scale(_mul(c, a[i][j], binary), -1) for c in term]
            const = term if i == j else [ZERO] * len(term)
            term = [_sum(pair) for pair in zip(const + [ZERO], [ZERO] + linear)]
        coeffs = [_sum(pair) for pair in zip(coeffs, term)]
    if binary:
        coeffs = [_divide(c, 2 ** k) for k, c in enumerate(coeffs)]
        if any(b for _, b in coeffs) or coeffs[-1] != ONE:
            raise ValueError("binary character or determinant")
    if coeffs[0] != ONE or coeffs[-1] == ZERO:
        raise ValueError("invalid determinant")
    return tuple(coeffs)


def _simplex(p):
    # Coordinates on the sum-zero hyperplane in the basis e_i - e_last.
    n = len(p) - 1
    return _matrix(*([(p[j] == i) - (p[-1] == i) for j in range(n)]
                     for i in range(n)))


def _models():
    swap = _matrix((0, 1), (1, 0))
    flip = _matrix((-1, 0), (0, 1))
    # Order, reflections, primary degrees, secondary degrees and generators.
    yield 6, 3, (2, 3), (0,), (swap, _simplex((0, 2, 1)))
    yield 24, 6, (2, 3, 4), (0,), (
        _simplex((1, 0, 2, 3)), _simplex((1, 2, 3, 0)))
    yield 8, 4, (2, 4), (0,), (swap, flip)
    yield 48, 9, (2, 4, 6), (0,), (
        _matrix((0, 1, 0), (1, 0, 0), (0, 0, 1)),
        _matrix((1, 0, 0), (0, 0, 1), (0, 1, 0)),
        _matrix((-1, 0, 0), (0, 1, 0), (0, 0, 1)))
    # The rotation has trace tau - 1 and is inverted by the swap.
    yield 10, 5, (2, 5), (0,), (swap, _matrix((0, -1), (1, (-1, 1))))
    yield 12, 0, (2, 3, 4), (0, 6), (
        _simplex((1, 2, 0, 3)), _simplex((0, 2, 3, 1)))
    yield 4, 0, (2, 4), (0, 4), (_matrix((0, -1), (1, 0)),)
    yield 24, 0, (6, 8), (0, 12), (
        _matrix(((0, 2), 0), (0, (0, -2))),
        _matrix((0, 2), (-2, 0)),
        _matrix(((1, 1), (1, 1)), ((-1, 1), (1, -1))))


def _series(histogram, order, primary, secondary):
    # The difference has denominator dividing the product of all distinct
    # determinants times the proposed primary denominator. Its numerator
    # degree bounds how many Taylor coefficients prove the rational identity.
    dim = len(primary)
    bound = dim * len(histogram) + max(sum(primary) - dim, max(secondary))
    stop = max(16, bound) + 1
    target = [secondary.count(k) for k in range(stop)]
    for degree in primary:
        for k in range(degree, stop):
            target[k] += target[k - degree]
    mass = [ZERO] * stop
    for den, count in histogram.items():
        recip = [ONE]
        for k in range(1, stop):
            convolution = _sum(_mul(den[j], recip[k - j])
                               for j in range(1, min(dim, k) + 1))
            recip.append(_scale(convolution, -1))
        mass = [_sum((x, _scale(y, count))) for x, y in zip(mass, recip)]
    for k, total in enumerate(mass):
        if _divide(total, order) != (target[k], 0) or target[k] < 0:
            raise ValueError("Molien rational identity")
    return target[:17]


def _discriminant():
    # Dehomogenize at x1 = 1. Encode x2^j x3^k by 13*j+k, injective
    # through degree 12, to expand the relation coefficient by coefficient.
    def expand(*terms):
        result = Counter()
        for scalar, factors in terms:
            term = {0: scalar}
            for poly in factors:
                new = Counter()
                for j, a in term.items():
                    for k, b in poly.items():
                        new[j + k] += a * b
                term = new
            result.update(term)
        return result

    roots = ({0: 1}, {13: 1}, {1: 1}, {0: -1, 13: -1, 1: -1})
    a, b, c = (expand(*((1, terms) for terms in combinations(roots, d)))
               for d in (2, 3, 4))
    delta = expand((1, [expand((1, [x]), (-1, [y]))
                        for x, y in combinations(roots, 2)]))
    residual = expand((256, [c]*3), (-128, [a, a, c, c]), (144, [a, b, b, c]),
                      (-27, [b]*4), (16, [a]*4 + [c]), (-4, [a]*3 + [b, b]),
                      (-1, [delta, delta]))
    if any(residual.values()):
        raise ValueError("quartic discriminant relation")


def _alternating(emit, group):
    # The four coordinate linear forms on x1+x2+x3+x4=0 are permuted.
    # Thus each elementary symmetric polynomial is fixed. Track all six
    # Vandermonde factors separately, including their orientations.
    coordinates = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1))
    differences = {(tuple(a - b for a, b in zip(u, v)))
                   for u, v in combinations(coordinates, 2)}
    for p in permutations(range(4)):
        matrix = _simplex(p)
        rows = tuple(tuple(x for x, _ in row) for row in matrix)
        transformed = rows + (tuple(-sum(col) for col in zip(*rows)),)
        if set(transformed) != set(coordinates):
            raise ValueError("simplex coordinate action")
        factors = set()
        sign = 1
        for u, v in combinations(transformed, 2):
            factor = tuple(a - b for a, b in zip(u, v))
            if factor not in differences:
                sign = -sign
                factor = tuple(-x for x in factor)
            factors.add(factor)
        if (factors != differences or sign != _sign(p)
                or (matrix in group) != (sign == 1)):
            raise ValueError("Vandermonde action")

    point = (1, 2, 3, -6)
    primary = []
    jacobian = []
    for d in (2, 3, 4):
        primary.append(sum(prod(term) for term in combinations(point, d)))
        partial = [sum(prod(t) for t in combinations(point[:i]+point[i+1:], d-1))
                   for i in range(4)]
        jacobian.append([v - partial[3] for v in partial[:3]])
    jac = sum(_sign(p) * prod(jacobian[i][j] for i, j in enumerate(p))
              for p in permutations(range(3)))
    delta = prod(x - y for x, y in combinations(point, 2))
    if not jac or jac != -delta:
        raise ValueError("simplex primary Jacobian")
    _discriminant()
    emit("MALT", 5, *point, *primary, delta, jac)


def _form_value(coefficients, x, y):
    value, power = ZERO, ONE
    for c in coefficients:
        value = _sum((_mul(value, x, True), _scale(power, c)))
        power = _mul(power, y, True)
    return value


def _binary_forms(emit, group):
    f = (0, 1, 0, 0, 0, -1, 0)
    h = (1, 0, 0, 0, 14, 0, 0, 0, 1)
    t = (1, 0, 0, 0, -33, 0, 0, 0, -33, 0, 0, 0, 1)
    for form in (f, h, t):
        degree = len(form) - 1
        # Homogeneous forms are determined by d+1 samples on the line y=1.
        for k in range(degree + 1):
            expected = _scale(_form_value(form, (k, 0), ONE), 2 ** degree)
            for a in group:
                x, y = (_sum((_scale(row[0], k), row[1])) for row in a)
                if _form_value(form, x, y) != expected:
                    raise ValueError("non-invariant binary form")
        emit("MFORM", 7, degree, *form)
    # Nonzero Jacobian at (1,0). F^2 is the only degree-12 monomial in
    # F,H. Its leading coefficient vanishes while that of T does not.
    if 6 * f[0] * h[1] == 8 * h[0] * f[1] or f[0] or not t[0]:
        raise ValueError("dependent binary invariants")
    for k in range(25):
        a, b, c = (_form_value(form, (k, 0), ONE)[0] for form in (f, h, t))
        if c ** 2 - b ** 3 + 108 * a ** 4 != 0:
            raise ValueError("binary tetrahedral degree-24 relation")


def molien(emit):
    """Verify the matrix actions, reflection subgroups and invariant series."""
    for gid, (order, count, primary, secondary, generators) in enumerate(_models()):
        dim = len(primary)
        binary = gid == 7
        group = _closure(dim, generators, order, binary)
        if len(group) != order:
            raise ValueError("matrix group order")
        histogram = Counter()
        reflections = []
        for a in group:
            poly = _determinant(a, binary)
            histogram[poly] += 1
            # A finite-order complex matrix is semisimple. A reflection has
            # fixed space of codimension one, so test multiplicity at t=1.
            fixed = 0
            q = poly
            while _sum(q) == ZERO:
                fixed += 1
                q = [_scale(z, i) for i, z in enumerate(q) if i]
            if fixed == dim - 1:
                reflections.append(a)
        generated = _closure(dim, reflections, order, binary)
        if len(reflections) != count or len(generated) != (order if count else 1):
            raise ValueError("reflection subgroup")
        emit("MGROUP", gid, order, dim, count, len(generated),
             *primary, len(secondary), *secondary)
        for den, mult in sorted(histogram.items()):
            emit("MDET", gid, mult, *chain.from_iterable(den))
        emit("MSERIES", gid, *_series(histogram, order, primary, secondary))
        if gid == 5:
            _alternating(emit, group)
        if binary:
            _binary_forms(emit, group)
