"""Object maps on weakly decreasing tuples of positive integers."""

from collections import Counter
from functools import cache


class MapError(ValueError):
    """A proposed certificate violates a map or coefficient identity."""


def _check(valid, message):
    if not valid:
        raise MapError(message)


def conjugate(shape):
    """Read Ferrers columns from left to right."""
    return tuple(sum(row >= col for row in shape)
                 for col in range(1, max(shape, default=0) + 1))


def franklin(shape):
    """Move the last row to the right slope, or the slope to a new row."""
    if not shape:
        return shape
    slope = 1
    while slope < len(shape) and shape[slope] == shape[slope - 1] - 1:
        slope += 1
    last = shape[-1]
    if slope == len(shape) and last in (slope, slope + 1):
        return shape
    if last <= slope:
        return tuple(x + 1 for x in shape[:last]) + shape[last:-1]
    return tuple(x - 1 for x in shape[:slope]) + shape[slope:] + (slope,)


def glaisher(odd):
    """Encode each odd part's multiplicity by its set bits."""
    parts = []
    for part, count in Counter(odd).items():
        while count:
            block = count & -count
            parts.append(part * block)
            count -= block
    return tuple(sorted(parts, reverse=True))


def split_even(distinct):
    parts = []
    for part in distinct:
        copies = part & -part
        parts.extend([part // copies] * copies)
    return tuple(sorted(parts, reverse=True))


def principal_hooks(shape):
    return tuple(2 * (row - i) + 1
                 for i, row in enumerate(shape, 1) if row >= i)


def from_hooks(hooks):
    """Recover rows meeting the diagonal, then reflect their overhang."""
    top = tuple(i + h // 2 for i, h in enumerate(hooks, 1))
    return top + conjugate(top)[len(top):]


def _branches(n, ceiling, identity, gap_side):
    """Children in decreasing order of the next part."""
    for first in range(min(n, ceiling), 0, -1):
        if gap_side:
            if first >= identity:
                yield first, first - 2
        elif first % 5 in (identity, 5 - identity):
            yield first, first


@cache
def _ways(n, ceiling, identity, gap_side):
    if n == 0:
        return 1
    return sum(_ways(n - part, bound, identity, gap_side)
               for part, bound in _branches(n, ceiling, identity, gap_side))


def _ordinal(shape, identity, gap_side):
    """Count the leaves in all preceding subtrees along the path."""
    n = ceiling = sum(shape)
    index = 0
    for row in shape:
        for part, bound in _branches(n, ceiling, identity, gap_side):
            if row == part:
                n, ceiling = n - part, bound
                break
            index += _ways(n - part, bound, identity, gap_side)
        else:
            raise MapError("invalid Rogers-Ramanujan input")
    return index


def _at_index(n, index, identity, gap_side):
    ceiling = n
    shape = []
    _check(0 <= index < _ways(n, ceiling, identity, gap_side),
           "Rogers-Ramanujan index out of range")
    while n:
        for part, bound in _branches(n, ceiling, identity, gap_side):
            size = _ways(n - part, bound, identity, gap_side)
            if index < size:
                shape.append(part)
                n, ceiling = n - part, bound
                break
            index -= size
        else:
            raise MapError("missing Rogers-Ramanujan branch")
    return tuple(shape)


def rogers_ramanujan(shape, identity, inverse=False):
    """Match equal ordinals in the two finite trees of a given weight."""
    _check(identity in (1, 2), "unknown Rogers-Ramanujan identity")
    index = _ordinal(shape, identity, not inverse)
    return _at_index(sum(shape), index, identity, inverse)


def _pairs(source, target, forward, backward):
    """Check both directions against independently enumerated sets."""
    pairs = []
    for shape in sorted(source, reverse=True):
        image = forward(shape)
        _check(image in target, "image outside target")
        _check(backward(image) == shape, "left inverse failed")
        pairs.append((shape, image))
    _check({b for _, b in pairs} == target, "missing image")
    for image in sorted(target, reverse=True):
        shape = backward(image)
        _check(shape in source and forward(shape) == image, "right inverse failed")
    return pairs


def _franklin_row(n, distinct, move=franklin):
    even = sum(len(shape) % 2 == 0 for shape in distinct)
    odd = len(distinct) - even
    fixed, pairs = [], []
    for shape in sorted(distinct, reverse=True):
        image = move(shape)
        _check(image in distinct and move(image) == shape, "Franklin involution")
        if shape == image:
            fixed.append(shape)
        else:
            _check(abs(len(shape) - len(image)) == 1, "Franklin parity")
            if len(shape) % 2 == 0:
                pairs.append((shape, image))

    expected = [()] if n == 0 else []
    for k in range(1, n + 1):
        for sign in (-1, 1):
            if k * (3 * k + sign) == 2 * n:
                start = 2 * k - 1 if sign == -1 else 2 * k
                expected.append(tuple(range(start, start - k, -1)))
    _check(fixed == expected, "wrong Franklin fixed points")
    _check(even - odd == sum((-1) ** len(s) for s in expected), "signed count")
    return dict(n=n, even=even, odd=odd, signed=even - odd, fixed=fixed, pairs=pairs)


def _ferrers_row(n, shapes, transpose=conjugate):
    pairs = []
    for shape in sorted(shapes, reverse=True):
        image = transpose(shape)
        _check(image in shapes and sum(image) == n, "Ferrers weight")
        _check(transpose(image) == shape, "Ferrers involution")
        _check(len(image) == max(shape, default=0)
               and len(shape) == max(image, default=0), "Ferrers dimensions")
        # A drop between consecutive columns counts rows ending there.
        multiplicity = Counter(shape)
        _check(all(a - b == multiplicity[j]
                   for j, (a, b) in enumerate(zip(image, image[1:] + (0,)), 1)),
               "wrong column heights")
        if shape >= image:
            pairs.append((shape, image))
    return dict(n=n, count=len(shapes), pairs=pairs)


def _rr_row(n, shapes, identity):
    gap = {s for s in shapes if (not s or s[-1] >= identity)
           and all(a - b >= 2 for a, b in zip(s, s[1:]))}
    residues = {s for s in shapes if all(x % 5 in (identity, 5 - identity) for x in s)}
    _check(_ways(n, n, identity, True) == len(gap)
           and _ways(n, n, identity, False) == len(residues), "tree sizes")
    pairs = _pairs(gap, residues,
                   lambda s: rogers_ramanujan(s, identity),
                   lambda s: rogers_ramanujan(s, identity, inverse=True))
    _check([b for _, b in pairs] == sorted(residues, reverse=True), "tree order")
    return dict(n=n, identity=identity, count=len(pairs), pairs=pairs)


def _product(limit, allowed, distinct=False):
    """Multiply one truncated geometric factor or binomial per part."""
    coefficients = [1] + [0] * limit
    for part in range(1, limit + 1):
        if allowed(part):
            degrees = (range(limit, part - 1, -1) if distinct
                       else range(part, limit + 1))
            for n in degrees:
                coefficients[n] += coefficients[n - part]
    return coefficients


def _gap_series(limit, identity):
    """Strip the minimal k-row staircase of weight k(k + identity - 1)."""
    coefficients = [1] + [0] * limit
    bounded = [1] + [0] * limit
    k = 1
    while (offset := k * (k + identity - 1)) <= limit:
        # The remainder has at most k rows, hence columns of height at most k.
        for n in range(k, limit + 1):
            bounded[n] += bounded[n - k]
        for n in range(offset, limit + 1):
            coefficients[n] += bounded[n - offset]
        k += 1
    return coefficients


def _product_rows(glaisher_rows, rr_rows):
    odd = _product(150, lambda x: x % 2 == 1)
    distinct = _product(150, lambda x: True, distinct=True)
    _check(odd == distinct, "odd and distinct coefficients")
    for row in glaisher_rows:
        _check(odd[row["n"]] == row["count"], "Glaisher enumeration")
    rows = [dict(n=n, odd=a, distinct=b) for n, (a, b) in enumerate(zip(odd, distinct))]
    for identity in (1, 2):
        gap = _gap_series(120, identity)
        residues = _product(120, lambda x: x % 5 in (identity, 5 - identity))
        _check(gap == residues, "Rogers-Ramanujan coefficients")
        for row in rr_rows:
            if row["identity"] == identity:
                _check(gap[row["n"]] == row["count"], "Rogers-Ramanujan enumeration")
        for n, value in enumerate(gap):
            rows[n][f"rr{identity}_gap"] = value
            rows[n][f"rr{identity}_residues"] = residues[n]
    return rows


def check_maps(partitions, counts):
    data = {key: [] for key in ("franklin", "ferrers", "glaisher", "hooks",
                                "rogers_ramanujan")}
    for n in range(36):
        shapes = set()
        for shape in partitions(n):
            _check(shape not in shapes and sum(shape) == n
                   and (not shape or shape[-1] > 0)
                   and tuple(sorted(shape, reverse=True)) == shape,
                   "invalid or duplicate partition")
            shapes.add(shape)
        _check(len(shapes) == counts[n], "incomplete enumeration")
        distinct = {s for s in shapes if len(s) == len(set(s))}
        data["franklin"].append(_franklin_row(n, distinct))
        if n > 30:
            continue
        odd = {s for s in shapes if all(x % 2 for x in s)}
        symmetric = {s for s in shapes if s == conjugate(s)}
        hooks = _pairs(symmetric, odd & distinct, principal_hooks, from_hooks)
        data["hooks"].append(dict(n=n, count=len(hooks), pairs=hooks))
        if n <= 28:
            data["ferrers"].append(_ferrers_row(n, shapes))
            pairs = _pairs(odd, distinct, glaisher, split_even)
            data["glaisher"].append(dict(n=n, count=len(pairs), pairs=pairs))
        if n <= 25:
            for identity in (1, 2):
                data["rogers_ramanujan"].append(_rr_row(n, shapes, identity))
    data["products"] = _product_rows(data["glaisher"], data["rogers_ramanujan"])
    return data


def mutation_tests():
    """Inject wrong fixed points, invalid images, inverse and count faults."""
    tests = [
        lambda: _franklin_row(3, {(3,), (2, 1)}, lambda s: s),
        lambda: _franklin_row(5, {(5,), (4, 1), (3, 2)}, lambda s: (5,)),
        lambda: _ferrers_row(2, {(2,), (1, 1)}, lambda s: s),
        lambda: _ferrers_row(3, {(3,), (1, 1, 1)}, lambda s: (2,)),
        lambda: _ferrers_row(9, {(4, 3, 1, 1), (4, 2, 2, 1)}, lambda s: s),
        lambda: _pairs({(1, 1)}, {(2,)}, lambda s: s, split_even),
        lambda: _pairs({(1, 1)}, {(2,)}, glaisher, lambda s: s),
        lambda: _pairs({(2, 1)}, {(3,)}, lambda s: (1,), from_hooks),
        lambda: _pairs({(2, 1)}, {(3,)}, principal_hooks, lambda s: (3,)),
        lambda: rogers_ramanujan((2, 1), 1),
        lambda: rogers_ramanujan((1,), 2, inverse=True),
        lambda: _at_index(3, 1, 1, True),
        lambda: _product_rows([dict(n=28, count=0)], []),
        lambda: _product_rows([], [dict(n=25, identity=1, count=0)]),
        lambda: _product_rows([], [dict(n=25, identity=2, count=0)]),
    ]
    for test in tests:
        try:
            test()
        except MapError:
            continue
        raise MapError("undetected map mutation")
    return len(tests)
