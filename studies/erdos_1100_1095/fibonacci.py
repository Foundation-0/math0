"""Finite part of the five-layer-coordinate construction in fibonacci.md."""

PRIMARY = (2, 2, 1, 4, 4)
SECONDARY = (18, 5, 10, 16, 12)
SCALE = 64


def _require(condition, label):
    if not condition:
        raise ValueError(label)


def _sums(entries):
    values = [0]
    for entry in entries:
        values.extend([entry + x for x in values])
    return values


def _multiplicities():
    a, b = _sums(PRIMARY), _sums(SECONDARY)
    _require(min(a) == 0 and set(a) == set(range(14)), "missing sector")
    _require(max(b) < SCALE, "overlapping columns")
    for i, value in enumerate(b):
        for j in range(i):
            _require(value != b[j] or abs(a[i] - a[j]) > 3, "layer tie")

    total = [0] * 4
    for j in range(16):
        row = sorted((b[i], i, j - x) for i, x in enumerate(a) if 0 <= j - x <= 2)
        counts = [0] * 4
        for index, (_, mask, h) in enumerate(row):
            wrap = index + 1 == len(row)
            _, other, g = row[(index + 1) % len(row)]
            if mask & other:
                continue
            if h == g:
                _require(not wrap or (j == 0 and g == 0), "equal offsets")
                continue
            if min(h, g) > 0:
                continue
            _require(not wrap or h == 0, "wrap orientation")
            counts[2 * int(wrap) + max(h, g) - 1] += 1
        total = [x + y for x, y in zip(total, counts)]
    _require(total == [12, 4, 4, 2], "multiplicities")
    return total


def _direct(m):
    sign = (-1) ** m
    r = ((1 << m) - sign) // 3
    extras = [SCALE * r * x + sign * y for x, y in zip(PRIMARY, SECONDARY)]
    sums = _sums([SCALE << i for i in range(m)] + extras)
    _require(len(set(sums)) == len(sums), "subset tie")
    masks = sorted(range(len(sums)), key=sums.__getitem__)
    return sum((x & y) == 0 for x, y in zip(masks, masks[1:]))


def build():
    """Include both parity anchors and the direct small cases."""
    multiplicities = _multiplicities()
    fib = [0, 1]
    for _ in range(11):
        fib.append(fib[-2] + fib[-1])
    counts, corrections = [], []
    for m in range(2, 12):
        counts.append(_direct(m))
        shifts = (fib[m + 1], fib[m - 1], fib[m], fib[m])
        residual = counts[-1] - m - sum(x * y for x, y in zip(multiplicities, shifts))
        _require(residual == -4 - 3 * (-1) ** m, "parity correction")
        if m in (5, 6):
            corrections.append(residual)
    return dict(primary=list(PRIMARY), secondary=list(SECONDARY), scale=SCALE,
                multiplicities=multiplicities, corrections=corrections, counts=counts)


def verify(data):
    """Reject substitutions including bools that compare equal to integers."""
    expected = build()
    _require(type(data) is dict and data.keys() == expected.keys(), "fields")
    for key, value in expected.items():
        actual = data[key]
        _require(type(actual) is type(value) and actual == value, key)
        if type(value) is list:
            _require(all(type(x) is int for x in actual), key)
