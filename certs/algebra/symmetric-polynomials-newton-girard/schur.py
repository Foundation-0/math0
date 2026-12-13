"""Coefficient certificates for Schur polynomials and the two Cauchy kernels."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def _partitions(d, limit):
    if d == 0:
        yield ()
    for first in range(min(d, limit), 0, -1):
        for rest in _partitions(d - first, first):
            yield (first,) + rest


def _transpose(shape):
    return tuple(sum(r > j for r in shape) for j in range(max(shape, default=0)))


# Bialternant. Each permutation has a distinct monomial since powers decrease.
def _alternating(n, shape):
    padded = shape + (0,) * (n - len(shape))
    powers = tuple(part + n - j - 1 for j, part in enumerate(padded))
    result = {}
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for j in range(n) for i in range(j))
        result[tuple(powers[j] for j in p)] = (-1) ** inversions
    return result


@cache
def _vandermonde(n):
    poly = {(0,) * n: 1}
    for i in range(n):
        for j in range(i + 1, n):
            expanded = defaultdict(int)
            for powers, coeff in poly.items():
                left = list(powers)
                right = list(powers)
                left[i] += 1
                right[j] += 1
                expanded[tuple(left)] += coeff
                expanded[tuple(right)] -= coeff
            poly = {p: c for p, c in expanded.items() if c}
    if poly != _alternating(n, ()):
        raise ValueError("Vandermonde product disagrees with determinant")
    return poly


def _divide(numerator, denominator):
    """Lexicographic division by a monic polynomial, requiring zero remainder."""
    lead = max(denominator)
    if denominator[lead] != 1:
        raise ValueError("nonmonic divisor")
    rest = numerator.copy()
    quotient = {}
    while rest:
        top = max(rest)
        power = tuple(a - b for a, b in zip(top, lead))
        if min(power, default=0) < 0:
            raise ValueError("nonzero alternant remainder")
        coeff = rest[top]
        quotient[power] = coeff
        for term, value in denominator.items():
            key = tuple(a + b for a, b in zip(power, term))
            residue = rest.get(key, 0) - coeff * value
            if residue:
                rest[key] = residue
            else:
                del rest[key]
    return quotient


def alternant(n, shape):
    """For tall shapes take the quotient before setting extra variables to zero."""
    size = max(n, len(shape))
    quotient = _divide(_alternating(size, shape), _vandermonde(size))
    return {p[:n]: c for p, c in quotient.items() if not any(p[n:])}


def jacobi_trudi(n, rows, *, elementary=False):
    """Compute det(h_[rows[i]-i+j]), or the e determinant for its transpose."""
    degree = sum(rows)
    # Truncate partial products above the final homogeneous degree. Then a
    # radix larger than degree lets plain addition multiply monomials exactly.
    base = max(2, degree + 1)
    variables = [base ** i for i in range(n)]
    select = combinations if elementary else combinations_with_replacement
    factors = [[sum(t) for t in select(variables, k)] for k in range(degree + 1)]

    # A minor uses the first i rows and the columns selected by its bit mask.
    minors = {0: {0: 1}}
    for i, width in enumerate(rows):
        updated = {}
        for mask, minor in minors.items():
            used = sum(rows[:i]) - i * (i - 1) // 2
            used += sum(j for j in range(len(rows)) if mask & (1 << j))
            for j in range(len(rows)):
                order = width - i + j
                if mask & (1 << j) or order < 0 or used + order > degree:
                    continue
                sign = (-1) ** (mask >> (j + 1)).bit_count()
                target = updated.setdefault(mask | (1 << j), defaultdict(int))
                for key, value in minor.items():
                    if value:
                        for shift in factors[order]:
                            target[key + shift] += sign * value
        minors = updated

    result = minors.get((1 << len(rows)) - 1, {})
    return {tuple((key // v) % base for v in variables): c
            for key, c in result.items() if c}


def tableaux(n, shape):
    """Enumerate semistandard fillings in reading order and count their weights."""
    cells = []
    for r, width in enumerate(shape):
        for c in range(width):
            # Leave room for strictly larger letters farther down this column.
            stop = n - sum(w > c for w in shape[r + 1:])
            cells.append((r, c, stop))
    entries = [[0] * w for w in shape]
    weight = [0] * n
    counts = Counter()

    def fill(index):
        if index == len(cells):
            counts[tuple(weight)] += 1
            return
        r, c, stop = cells[index]
        first = entries[r][c - 1] if c else 0
        if r:
            first = max(first, entries[r - 1][c] + 1)
        for letter in range(first, stop):
            entries[r][c] = letter
            weight[letter] += 1
            fill(index + 1)
            weight[letter] -= 1

    fill(0)
    return dict(counts)


def hook_content(n, shape):
    result = Fraction(1)
    for i, width in enumerate(shape):
        for j in range(width):
            hook = width - j + sum(row > j for row in shape[i + 1:])
            result *= Fraction(n + j - i, hook)
    if result.denominator != 1:
        raise ValueError("nonintegral hook-content dimension")
    return result.numerator


@cache
def _orbit_size(n, weight):
    return comb(n, len(weight)) * factorial(len(weight)) // prod(
        factorial(k) for k in Counter(weight).values()
    )


def _kostka(n, shape, poly, dimension):
    """Require every coefficient orbit to be complete, positive and constant."""
    coefficients = {}
    sizes = Counter()
    for powers, count in poly.items():
        if (len(powers) != n or min(powers, default=0) < 0
                or sum(powers) != sum(shape) or count <= 0):
            raise ValueError("malformed tableau weight")
        weight = tuple(sorted((v for v in powers if v), reverse=True))
        if coefficients.setdefault(weight, count) != count:
            raise ValueError("asymmetric coefficient")
        sizes[weight] += 1
    for weight, size in sizes.items():
        if size != _orbit_size(n, weight):
            raise ValueError("incomplete coefficient orbit")
        if any(sum(weight[:j]) > sum(shape[:j]) for j in range(1, len(weight) + 1)):
            raise ValueError("Kostka dominance violation")
    if coefficients.get(shape, 0) != int(len(shape) <= n):
        raise ValueError("Kostka diagonal mismatch")
    if sum(poly.values()) != dimension:
        raise ValueError("hook-content mismatch")
    return coefficients


def _compare_schur(n, shape, ratio, complete, elementary, ssyt, dimension):
    if not ratio == complete == elementary == ssyt:
        raise ValueError(f"Schur coefficient mismatch for n={n}, shape={shape}")
    return _kostka(n, shape, ssyt, dimension)


def _schur_rows():
    rows = []
    for degree, expected in enumerate((1, 1, 2, 3, 5, 7, 11, 15)):
        shapes = tuple(_partitions(degree, degree))
        if len(set(shapes)) != expected:
            raise ValueError("partition coverage mismatch")
        for n in range(6):
            for shape in shapes:
                dimension = hook_content(n, shape)
                ssyt = tableaux(n, shape)
                coefficients = _compare_schur(
                    n, shape, alternant(n, shape), jacobi_trudi(n, shape),
                    jacobi_trudi(n, _transpose(shape), elementary=True), ssyt, dimension,
                )
                rows.append(dict(n=n, shape=shape, hook_content=dimension, terms=len(ssyt),
                                 kostka=[(w, coefficients.get(w, 0))
                                         for w in shapes if len(w) <= n]))
    return rows


# A product coefficient counts matrices with prescribed margins. Enumerate
# each first row with labelled columns before grouping the residual margins.
@cache
def _matrices(a, b, dual):
    if not a:
        return int(not b)
    total = 0
    for row in product(*(range(2 if dual else bound + 1) for bound in b)):
        if sum(row) == a[0]:
            remaining = [v - w for v, w in zip(b, row) if v != w]
            total += _matrices(a[1:], tuple(sorted(remaining, reverse=True)), dual)
    return total


@cache
def _tableau_coefficients(n, shape):
    return _kostka(n, shape, tableaux(n, shape), hook_content(n, shape))


def _expansion(n, m, degree, dual):
    result = defaultdict(int)
    for shape in _partitions(degree, m if dual else degree):
        if len(shape) > (n if dual else min(n, m)):
            continue
        left = _tableau_coefficients(n, shape)
        right = _tableau_coefficients(m, _transpose(shape) if dual else shape)
        for a, ca in left.items():
            for b, cb in right.items():
                result[a, b] += ca * cb
    return dict(result)


def _cauchy_row(n, m, degree, dual, expansion):
    x = [a for a in _partitions(degree, m if dual else degree) if len(a) <= n]
    y = [b for b in _partitions(degree, n if dual else degree) if len(b) <= m]
    coefficients = {}
    mass = 0
    terms = 0
    for a in x:
        for b in y:
            value = _matrices(a, b, dual)
            if value:
                coefficients[a, b] = value
                copies = _orbit_size(n, a) * _orbit_size(m, b)
                mass += copies * value
                terms += copies
    if coefficients != expansion:
        raise ValueError(f"Cauchy coefficient mismatch for {n=}, {m=}, {degree=}, {dual=}")
    if mass != comb(n * m if dual else n * m + degree - 1, degree):
        raise ValueError("Cauchy specialization mismatch")
    return dict(n=n, m=m, degree=degree, dual=dual, x=x, y=y, mass=mass, terms=terms,
                coefficients=[[coefficients.get((a, b), 0) for b in y] for a in x])


def certificates():
    schur = _schur_rows()
    cauchy = []
    for n, m in product(range(1, 6), repeat=2):
        for dual in (False, True):
            for degree in range((n * m if dual else 6) + 1):
                expansion = _expansion(n, m, degree, dual)
                cauchy.append(_cauchy_row(n, m, degree, dual, expansion))
    return {"schur": schur, "cauchy": cauchy}


def mutations():
    def reject(message, check, *args):
        try:
            check(*args)
        except ValueError as error:
            if message in str(error):
                return 1
            raise
        raise ValueError(f"surviving mutation in {check.__name__}")

    params = (3, (2, 1))
    valid = [alternant(*params), jacobi_trudi(*params),
             jacobi_trudi(*params, elementary=True), tableaux(*params)]
    dimension = hook_content(*params)
    _compare_schur(*params, *valid, dimension)
    # Keep the all-ones value unchanged while moving one coefficient.
    changed = valid[-1].copy()
    changed[1, 1, 1] -= 1
    changed[2, 1, 0] += 1
    killed = 0
    for i in range(4):
        mutant = valid.copy()
        mutant[i] = changed
        killed += reject("Schur coefficient", _compare_schur, *params, *mutant, dimension)
    killed += reject("hook-content", _compare_schur, *params, *valid, dimension + 1)
    killed += reject("asymmetric", _kostka, *params, changed, dimension)
    killed += reject("diagonal", _kostka, 1, (2,), {(2,): 2}, 2)
    killed += reject("dominance", _kostka, 2, (1, 1), {(2, 0): 1, (0, 2): 1}, 2)
    killed += reject("remainder", _divide, {(0, 0): 1}, _vandermonde(2))
    for dual in (False, True):
        case = (2, 3, 3, dual)
        expansion = _expansion(*case)
        _cauchy_row(*case, expansion)
        expansion[(2, 1), (2, 1)] += 1
        killed += reject("Cauchy coefficient", _cauchy_row, *case, expansion)
    return killed
