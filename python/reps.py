"""Exact representation certificates in fundamental-weight coordinates."""

from collections import Counter
from fractions import Fraction
from math import prod
from operator import add, mul


# Each tuple of one-based indices denotes a sum of fundamental weights.
# The positions here are the one-based DIM indices in a system's records.
_MODULES = {
    "A4": ((5, (1,)), (24, (1, 4))),
    "B3": ((7, (1,)), (21, (2,))),
    "C3": ((6, (1,)), (21, (1, 1))),
    "D4": ((8, (1,)), (28, (2,))),
    "G2": ((7, (1,)), (14, (2,)), (27, (1, 1)), (64, (1, 2)), (77, (2, 2))),
    "F4": ((26, (4,)), (52, (1,)), (273, (3,)), (324, (4, 4)), (1274, (2,))),
    "E6": ((27, (1,)), (27, (6,)), (78, (2,)), (351, (3,)), (650, (1, 6))),
    "E7": ((56, (7,)), (133, (1,)), (912, (2,)), (1463, (7, 7)), (1539, (6,))),
    "E8": ((248, (8,)), (3875, (1,)), (27000, (8, 8)), (30380, (7,)), (147250, (2,))),
}

# Expected multiplicity-free decompositions. Index zero denotes the unit.
_PRODUCTS = {
    "G2": (0, 1, 2, 3),
    "F4": (0, 1, 2, 3, 4),
    "E6": (0, 3, 5),
    "E7": (0, 2, 4, 5),
    "E8": (0, 1, 2, 3, 4),
}


def _dot(x, y):
    return sum(map(mul, x, y))


def _labels(s, root):
    return tuple(_dot(row, root) for row in s.a)


def _positive_data(s):
    for root in s.roots:
        if min(root) >= 0:
            labels = _labels(s, root)
            dual = tuple(map(mul, s.d, root))
            yield labels, dual, _dot(labels, dual)


def _dimension(highest, positive):
    # In the quotient for alpha, the common coroot normalization cancels.
    numerator = prod(sum(v) + _dot(highest, v) for _, v, _ in positive)
    denominator = prod(sum(v) for _, v, _ in positive)
    dimension, remainder = divmod(numerator, denominator)
    if remainder or dimension <= 0:
        raise ValueError("nonintegral or nonpositive Weyl dimension")
    return dimension


def _casimir(s, weight):
    """Use the weight Gram matrix D A^-1 / max(d), so long roots have norm 2."""
    shifted = tuple(x + 2 for x in weight)
    value = sum(d * x * _dot(row, shifted) for d, x, row in zip(s.d, weight, s.adj))
    return Fraction(value, s.det * max(s.d))


def _lower(weight, simple, k):
    return tuple(x - k * y for x, y in zip(weight, simple))


def _support(columns, d, highest):
    """Close under simple strings and track (height drop, squared norm drop).

    Each step is forced by the simple sl2 string. Conversely any non-highest
    weight admits a simple raising step. The top of that string has already
    appeared by height induction and generates the weight in this search.
    """
    data = {highest: (0, 0)}
    todo = [highest]
    for mu in todo:
        height, deficit = data[mu]
        for pairing, simple, scale in zip(mu, columns, d):
            for k in range(1, pairing + 1):
                target = _lower(mu, simple, k)
                info = height + k, deficit + 2 * scale * k * (pairing - k)
                if target not in data:
                    data[target] = info
                    todo.append(target)
                elif data[target] != info:
                    raise ValueError("inconsistent root-string path")
    return data


def _freudenthal(s, highest, dimension, positive):
    columns = tuple(zip(*s.a))
    support = _support(columns, s.d, highest)
    top = _casimir(s, highest)
    table = {highest: 1}
    for mu in sorted(support, key=support.get):
        if mu == highest:
            continue
        # The recurrence uses the integral form D A throughout. Multiplying
        # the normalized Casimir difference by max(d) restores this scale.
        delta = (top - _casimir(s, mu)) * max(s.d)
        if delta <= 0:
            raise ValueError("nonpositive Freudenthal denominator")
        deficit = support[mu][1]
        total = 0
        for labels, dual, norm in positive:
            pairing = _dot(mu, dual)
            upper = mu
            k = 1
            # A weight cannot exceed the norm of the highest weight. The
            # quadratic sublevel set contains zero and has no later gaps.
            while k * (2 * pairing + k * norm) <= deficit:
                upper = tuple(map(add, upper, labels))
                total += (pairing + k * norm) * table.get(upper, 0)
                k += 1
        m, rem = divmod(2 * total * delta.denominator, delta.numerator)
        if rem or m <= 0:
            raise ValueError("invalid Freudenthal multiplicity")
        table[mu] = m
    if sum(table.values()) != dimension:
        raise ValueError("character dimension mismatch")
    for mu, m in table.items():
        for x, simple in zip(mu, columns):
            if x and table.get(_lower(mu, simple, x)) != m:
                raise ValueError("multiplicity changed under a simple reflection")
    return table


def _check_e8(table, highest, columns, roots):
    orbit = {highest}
    todo = [highest]
    for mu in todo:
        for x, simple in zip(mu, columns):
            image = _lower(mu, simple, x)
            if image not in orbit:
                orbit.add(image)
                todo.append(image)
    if len(orbit) != 2160 or orbit & roots:
        raise ValueError("wrong E8 fundamental orbit")
    expected = dict.fromkeys(orbit, 1)
    expected.update(dict.fromkeys(roots, 7))
    expected[(0,) * 8] = 35
    if table != expected:
        raise ValueError("E8 3875 orbit multiplicities")


def _product(s, left, right, labels, dims, cas, table, row):
    """Fold each shifted numerator of the Weyl character formula."""
    columns = tuple(zip(*s.a))
    result = Counter()
    for mu, m in table.items():
        shifted = tuple(x + y + 1 for x, y in zip(mu, labels[right]))
        signed = m
        for _ in range(len(s.roots) // 2 + 1):
            if 0 in shifted:
                break  # Singular weights have zero alternating sum.
            lowest = min(shifted)
            if lowest > 0:
                dominant = tuple(x - 1 for x in shifted)
                result[dominant] += signed
                break
            shifted = _lower(shifted, columns[shifted.index(lowest)], lowest)
            signed = -signed
        else:
            raise ValueError("shifted Weyl action did not terminate")
    nonzero = {weight: m for weight, m in result.items() if m}
    indices = _PRODUCTS[s.name]
    if nonzero != {labels[i]: 1 for i in indices}:
        raise ValueError("tensor highest-weight coefficients")
    size = dims[left] * dims[right]
    terms = [(i, nonzero[labels[i]]) for i in indices]
    if sum(m * dims[i] for i, m in terms) != size:
        raise ValueError("tensor dimension")
    trace = sum(m * dims[i] * cas[i] for i, m in terms)
    if trace != size * (cas[left] + cas[right]):
        raise ValueError("tensor Casimir trace")
    row("TENSOR", left, right, len(terms), *(x for term in terms for x in term))


def representations(s, row):
    """Reconstruct all representation records from the verified root system."""
    positive = tuple(_positive_data(s))
    zero = (0,) * s.n
    labels, dims, cas = [zero], [1], [Fraction(0)]
    for expected, indices in _MODULES[s.name]:
        highest = tuple(indices.count(i + 1) for i in range(s.n))
        dimension = _dimension(highest, positive)
        if dimension != expected:
            raise ValueError("wrong flagship dimension")
        labels.append(highest)
        dims.append(dimension)
        cas.append(_casimir(s, highest))
        row("DIM", dimension, *highest, cas[-1].numerator, cas[-1].denominator)

    if s.name == "E8":
        # Every nonzero dominant label dominates a fundamental label
        # componentwise. Each positive-root dimension factor is monotone.
        fundamentals = (tuple(int(i == j) for j in range(s.n)) for i in range(s.n))
        if min(_dimension(w, positive) for w in fundamentals) != 248:
            raise ValueError("E8 minimum dimension")

    tables = {"G2": (1, 2, 3, 4), "E6": (1, 3)}.get(s.name, (1, 2))
    roots = {_labels(s, alpha) for alpha in s.roots}
    adjoint = _labels(s, s.theta)
    if adjoint not in (labels[i] for i in tables):
        raise ValueError("missing adjoint")
    for i in tables:
        table = _freudenthal(s, labels[i], dims[i], positive)
        if labels[i] == adjoint:
            if table != {**dict.fromkeys(roots, 1), zero: s.n} or cas[i] != 2 * s.dual:
                raise ValueError("adjoint character or Casimir")
        if s.name == "E8" and i == 2:
            _check_e8(table, labels[i], tuple(zip(*s.a)), roots)
        if i == 1:
            left_character = table
        row("TABLE", i, len(table))
        for weight in sorted(table):
            row("WEIGHT", *weight, table[weight])

    if s.name in _PRODUCTS:
        right = 2 if s.name == "E6" else 1
        _product(s, 1, right, labels, dims, cas, left_character, row)
        if s.name == "E8":
            _dominant_e8(s, labels, left_character, row)


def _dominant_e8(s, labels, table, row):
    """Compare direct convolution with summand characters on the closed chamber."""
    convolution = Counter()
    for a, m in table.items():
        for b, n in table.items():
            mu = tuple(map(add, a, b))
            if min(mu) >= 0:
                convolution[mu] += m * n
    chamber = labels[:5]
    if set(convolution) != set(chamber):
        raise ValueError("unexpected dominant weight in adjoint square")
    # Every summand has support inside the tensor support. For dominant mu,
    # dominant(mu + k alpha) has strictly larger norm and is processed first.
    columns = tuple(zip(*s.a))
    coords = {w: tuple(_dot(r, w) for r in s.adj) for w in chamber}
    norms = {w: _dot(w, coords[w]) for w in chamber}
    order = sorted(chamber, key=norms.get, reverse=True)
    positive = tuple(_positive_data(s))
    decomposed = []
    for highest in chamber:
        character = {highest: 1}
        for mu in order:
            if mu == highest or any(x > y for x, y in zip(coords[mu], coords[highest])):
                continue
            total = 0
            for root, dual, norm in positive:
                pairing = _dot(mu, dual)
                k = 1
                while norms[mu] + k * (2 * pairing + k * norm) <= norms[highest]:
                    v = tuple(x + k * y for x, y in zip(mu, root))
                    while min(v) < 0:
                        low = min(v)
                        v = _lower(v, columns[v.index(low)], low)
                    total += (pairing + k * norm) * character.get(v, 0)
                    k += 1
            gap = _casimir(s, highest) - _casimir(s, mu)
            if gap <= 0:
                raise ValueError("dominant Casimir difference")
            m = 2 * total / gap
            if m.denominator != 1 or m <= 0:
                raise ValueError("dominant Freudenthal multiplicity")
            character[mu] = m.numerator
        decomposed.append(character)
    for i, mu in enumerate(chamber):
        values = [character.get(mu, 0) for character in decomposed]
        if sum(values) != convolution[mu]:
            raise ValueError("dominant character sum")
        row("DOMINANT", i, convolution[mu], *values)
