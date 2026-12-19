"""Sharp cut-offs for the first moment argument and integer binary32 witnesses."""

from copy import deepcopy
from fractions import Fraction
from math import comb, factorial, prod


def maximum(k):
    """Bracket the first failure, then bisect with lo passing and hi failing."""
    limit = 1 << comb(k, 2)
    lo, hi = k, 2 * k
    while 2 * comb(hi, k) < limit:
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if 2 * comb(mid, k) < limit:
            lo = mid
        else:
            hi = mid
    return lo


def round32(x):
    """Nearest binary32 for a positive integer, ties to even, using integers."""
    step = 1 << max(0, x.bit_length() - 24)
    q, r = divmod(x, step)
    if 2 * r > step or (2 * r == step and q % 2):
        q += 1
    y = q * step
    return y if y < 1 << 128 else '+inf'


def row(k, n):
    return {'k': k, 'n_max': n, 'lhs': 2 * comb(n, k),
            'next_lhs': 2 * comb(n + 1, k), 'limit': 1 << comb(k, 2)}


def generate():
    rows = [row(k, maximum(k)) for k in range(3, 18)]
    cases = {}
    for r in rows:
        k, n = r['k'], r['n_max']
        if k not in (10, 15, 17):
            continue
        case = {'choose': round32(comb(n, k)), 'lhs': round32(r['lhs']),
                'limit': round32(r['limit'])}
        if k == 10:
            case['one_below'] = round32(r['limit'] - 1)
        if k == 15:
            # Form the falling factorial before the division by k!.
            partial, trace = 1, []
            for factor in range(n, n - k, -1):
                partial = round32(partial * factor)
                trace.append(partial)
                if partial == '+inf':
                    break
            case['products'] = trace
            case['divisor'] = round32(factorial(k))
        cases[str(k)] = case
    return {'bounds': rows, 'binary32': cases}


def nearest(x):
    """Check by rounding a rational in units of the local spacing."""
    if x >= (1 << 128) - (1 << 103):  # midpoint above the largest finite value
        return '+inf'
    spacing = 1
    while spacing * (1 << 24) <= x:
        spacing *= 2
    return round(Fraction(x, spacing)) * spacing


def verify(data):
    if set(data) != {'bounds', 'binary32'} or len(data['bounds']) != 15:
        raise ValueError('incomplete threshold table')
    cases = data['binary32']
    if set(cases) != {'10', '15', '17'}:
        raise ValueError('binary32 examples')
    for k, r in enumerate(data['bounds'], 3):
        n = r['n_max']
        if n < k:
            raise ValueError('domain of the binomial')
        # Reconstruct without the producer's combination function or search.
        denominator = prod(range(1, k + 1))
        choose = Fraction(prod(range(n - k + 1, n + 1)), denominator)
        successor = choose * (n + 1) / (n + 1 - k)
        limit = 2 ** (k * (k - 1) // 2)
        if r != {'k': k, 'n_max': n, 'lhs': 2 * choose,
                 'next_lhs': 2 * successor, 'limit': limit}:
            raise ValueError('incorrect boundary evidence')
        # Each k-set is monochromatic in exactly two local colourings.
        if not 2 * choose / limit < 1 <= 2 * successor / limit:
            raise ValueError('first moment does not cross one')
        if str(k) not in cases:
            continue
        c = choose.numerator
        evidence = {'choose': nearest(c), 'lhs': nearest(2 * c), 'limit': nearest(limit)}
        if k == 10:
            evidence['one_below'] = nearest(limit - 1)
            if evidence['lhs'] == 2 * c or evidence['limit'] != limit or nearest(limit - 1) != limit:
                raise ValueError('missing precision loss')
        if k == 15:
            products = cases['15']['products']
            previous = 1
            if not 1 <= len(products) <= k:
                raise ValueError('bad product trace length')
            for i, rounded in enumerate(products):
                if previous == '+inf' or rounded != nearest(previous * (n - i)):
                    raise ValueError('wrong intermediate product')
                previous = rounded
            evidence.update(products=products, divisor=nearest(denominator))
            if previous != '+inf' or evidence['divisor'] == '+inf' or evidence['limit'] != limit:
                raise ValueError('missing intermediate overflow')
        if k == 17 and set(evidence.values()) != {'+inf'}:
            raise ValueError('missing simultaneous overflow')
        if cases[str(k)] != evidence:
            raise ValueError('incorrect binary32 rounding')


def mutations(data):
    for i, r in enumerate(data['bounds']):
        altered = deepcopy(data)
        # A consistent row on the wrong side also tests strictness at k = 3.
        altered['bounds'][i] = row(r['k'], r['n_max'] + 1)
        yield f"overshoot k={r['k']}", altered
    for k, key in [('10', 'choose'), ('10', 'one_below'), ('15', 'divisor'),
                   ('17', 'choose'), ('17', 'limit')]:
        altered = deepcopy(data)
        altered['binary32'][k][key] = 0
        yield f'rounding k={k} {key}', altered
    altered = deepcopy(data)
    altered['binary32']['15']['products'].pop()
    yield 'missing overflow step', altered
