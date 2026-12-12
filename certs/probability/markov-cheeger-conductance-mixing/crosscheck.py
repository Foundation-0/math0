"""Independent replay of the cuts and spectra in certs/graphs.json."""

from fractions import Fraction
import json


def check(ok, claim):
    if not ok:
        raise ValueError(claim)


def unique_fields(pairs):
    result = dict(pairs)
    check(len(result) == len(pairs), 'duplicate field')
    return result


def rational(token):
    value = Fraction(token)
    check(str(value) == token, 'non-canonical rational')
    return value


def graphs():
    """Construct each adjacency relation directly on unordered pairs i < j."""
    def rows(n, adjacent):
        return [[j for j in range(n) if j != i and adjacent(min(i, j), max(i, j))]
                for i in range(n)]

    for n in (*range(2, 11), 16):
        yield f'K{n}', rows(n, lambda i, j: True)
    for n in (*range(3, 13), 16):
        yield f'C{n}', rows(n, lambda i, j: j - i in (1, n - 1))
    for m in (*range(2, 7), 8):
        yield f'B{m}', rows(2*m, lambda i, j: i >= m or j < m or (i, j) == (m-1, m))
    for d in range(1, 5):
        yield f'Q{d}', rows(2**d, lambda i, j: (i ^ j).bit_count() == 1)

    def petersen(i, j):
        if j < 5:
            return j - i in (1, 4)
        if i >= 5:
            return j - i in (2, 3)
        return j - i == 5

    yield 'Petersen', rows(10, petersen)


def minimum(rows):
    """Adding vertex v turns each edge from v into the old set inwards."""
    d = list(map(len, rows))
    total = sum(d)
    neighbours = [sum(1 << j for j in row) for row in rows]
    size = 1 << len(rows)
    volume = [0] * size
    boundary = [0] * size
    best, crossings, mass = 0, 2, 1
    eligible = ties = 0
    for mask in range(1, size - 1):
        prev = mask & (mask - 1)
        v = (mask ^ prev).bit_length() - 1
        volume[mask] = vol = volume[prev] + d[v]
        internal = (neighbours[v] & prev).bit_count()
        boundary[mask] = cut = boundary[prev] + d[v] - 2 * internal
        if 2 * vol <= total:
            eligible += 1
            diff = cut * mass - crossings * vol
            if diff < 0:
                best, crossings, mass, ties = mask, cut, vol, 1
            elif diff == 0:
                ties += 1
    return dict(mask=best, eligible=eligible, ties=ties,
                phi=str(Fraction(crossings, mass)),
                rayleigh=str(Fraction(total * crossings, mass * (total - mass))))


def determinant(rows, x):
    """Bareiss elimination on xD - A. No transition probabilities are needed."""
    n = len(rows)
    a = [[x * len(row) if i == j else -int(j in row) for j in range(n)]
         for i, row in enumerate(rows)]
    divisor = sign = 1
    for k in range(n - 1):
        r = next((i for i in range(k, n) if a[i][k]), None)
        if r is None:
            return 0
        if r != k:
            a[k], a[r] = a[r], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, divisor)
                check(rem == 0, 'non-exact elimination')
        divisor = a[k][k]
    return sign * a[-1][-1]


def right_and_equal(poly, x):
    """Count eigenvalues above x and at x, with multiplicity.

    At x = a/b, shift p to b^n p((a+y)/b) by Horner's rule. Its roots
    are real by symmetry of D^(-1/2) A D^(-1/2). Descartes' rule is exact
    here since the variations for y and -y sum to at most the degree
    after stripping trailing zeros, and bound both root counts above.
    """
    shifted = [poly[0]]
    for k, c in enumerate(poly[1:], 1):
        shifted.append(c * x.denominator**k)
        for j in range(k, 0, -1):
            shifted[j] += x.numerator * shifted[j-1]
    signs = [c > 0 for c in shifted if c]
    changes = sum(i != j for i, j in zip(signs, signs[1:]))
    zeros = next(k for k, c in enumerate(reversed(shifted)) if c)
    return changes, zeros


def repeated_factor(poly):
    """The gcd with the derivative counts each root one fewer time."""
    a = list(map(Fraction, poly))
    b = [(len(a) - 1 - i) * c for i, c in enumerate(a[:-1])]
    while b:
        while len(a) >= len(b):
            q = a[0] / b[0]
            for i, c in enumerate(b):
                a[i] -= q * c
            while a and a[0] == 0:
                a.pop(0)
        a, b = b, a
    return a


def verify_spectrum(rows, cut, spec):
    n = len(rows)
    scale = 1
    for row in rows:
        scale *= len(row)
    coeffs = [scale * rational(c) for c in spec['characteristic']]
    check(len(coeffs) == n + 1 and all(c.denominator == 1 for c in coeffs),
          'degree or coefficient denominator')
    poly = list(map(int, coeffs))
    for x in range(-1, n):
        y = 0
        for c in poly:
            y = y * x + c
        check(y == determinant(rows, x), 'polynomial disagrees with determinant')

    repeated = repeated_factor(poly)
    # Multiplication by this common denominator makes P integral, so
    # every rational eigenvalue lies on the corresponding grid.
    grid = 1
    for d in set(map(len, rows)):
        grid *= d
    remaining = n
    roots = []
    for root in spec['roots']:
        lo, hi = rational(root['lo']), rational(root['hi'])
        mult = root['multiplicity']
        check(type(mult) is int and mult > 0, 'multiplicity')
        check(-1 <= lo <= hi <= 1 and (hi - lo) * 2**48 <= 1, 'root enclosure')
        check(not roots or roots[-1][1] < lo, 'root ordering')
        above, on_left = right_and_equal(poly, lo)
        after, on_right = right_and_equal(poly, hi)
        check(above + on_left == remaining and after == remaining - mult, 'root count')
        if lo != hi:
            check(on_left == on_right == 0, 'endpoint ownership')
            extra = right_and_equal(repeated, lo)[0] - right_and_equal(repeated, hi)[0]
            check(mult - extra == 1, 'multiple distinct roots in one bracket')
            check((hi - lo) * grid < 1, 'ambiguous rational root grid')
            candidate = Fraction((lo * grid) // 1 + 1, grid)
            if candidate < hi:
                check(right_and_equal(poly, candidate)[1] == 0, 'unresolved rational root')
        roots.append((lo, hi))
        remaining -= mult
    check(remaining == 0 and roots[-1] == (1, 1) and mult == 1, 'stationary mode')

    a, b = roots[-2]
    left, right = 1 - b, 1 - a
    phi, rayleigh = rational(cut['phi']), rational(cut['rayleigh'])
    check(phi**2 / 2 <= left <= right <= rayleigh <= 2 * phi, 'Cheeger bounds')
    for prefix, factor in (('', 1), ('lazy_', 2)):
        check(spec[prefix + 'gap'] == [str(left / factor), str(right / factor)], 'gap')
        times = [str(factor / right), str(factor / left)]
        check(spec[prefix + 'relaxation'] == times, 'relaxation time')


def replay(records):
    expected = list(graphs())
    check(len(records) == len(expected), 'graph count')
    eligible = points = 0
    for (name, rows), record in zip(expected, records):
        check(record['name'] == name, 'graph name')
        check(json.dumps(record['neighbours']) == json.dumps(rows), 'graph edges')
        cut = minimum(rows)
        for field, value in cut.items():
            observed = record['minimum'][field]
            check(type(observed) is type(value) and observed == value, name + ' ' + field)
        verify_spectrum(rows, cut, record['spectrum'])
        eligible += cut['eligible']
        points += len(rows) + 1
    print(f'Independent checks: {len(records)} graphs, {eligible} admissible cuts, '
          f'{points} determinant evaluations')


if __name__ == '__main__':
    with open('certs/graphs.json', encoding='utf-8') as stream:
        replay(json.load(stream, object_pairs_hook=unique_fields))
