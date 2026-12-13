"""Finite code trees, Huffman traces and the four functions inequality."""

from fractions import Fraction
from math import prod

from bounds import log_bounds

KINDS = {"kraft", "huffman", "fourfun"}


def _int(x, low, high):
    if x.denominator != 1 or not low <= x <= high:
        raise ValueError("integer field out of range")
    return int(x)


def _prefix(base, lengths, words):
    # Each word occupies a half-open interval of leaves at maximum depth.
    depth = max(lengths)
    intervals = []
    for length, word in zip(lengths, words, strict=True):
        w = _int(word, 0, base**length - 1)
        width = base ** (depth - length)
        intervals.append((w * width, (w + 1) * width))
    intervals.sort()
    for (_, end), (start, _) in zip(intervals, intervals[1:]):
        if end > start:
            raise ValueError("overlapping codewords")


def _kraft(values):
    if len(values) < 5:
        raise ValueError("missing Kraft header")
    base = _int(values[0], 2, 16)
    count = _int(values[1], 1, 64)
    used, capacity = values[2:4]
    feasible = _int(values[4], 0, 1)
    if len(values) != 5 + (1 + feasible) * count:
        raise ValueError("wrong number of lengths or words")
    lengths = [_int(x, 1, 60) for x in values[5:5 + count]]
    depth = max(lengths)
    if (base - 1).bit_length() * depth > 120:
        raise ValueError("code space too large")
    if capacity != base**depth or used != sum(base ** (depth - x) for x in lengths):
        raise ValueError("incorrect Kraft numerator or denominator")
    if feasible != (used <= capacity):
        raise ValueError("incorrect Kraft classification")
    if feasible:
        _prefix(base, lengths, values[5 + count:])


def _redundancy(p, cost, scale, low, high):
    if not 0 <= low <= high < 1:
        raise ValueError("invalid redundancy interval")
    if scale:
        # Clear every logarithm by exponentiation with a common multiplier.
        counts = [_int(scale * x, 1, scale) for x in p]
        exponent = _int(scale * (cost - low), 0, scale * (len(p) - 1))
        reciprocal = prod((1 / x) ** k for x, k in zip(p, counts))
        if low != high or reciprocal != 2**exponent:
            raise ValueError("entropy product identity failed")
    else:
        left = right = cost
        for x in p:
            a, b = log_bounds(x)
            left += x * a
            right += x * b
        if left != low or right != high or low <= 0:
            raise ValueError("incorrect positive redundancy bounds")


def _huffman(values):
    if len(values) < 5:
        raise ValueError("missing Huffman header")
    count = _int(values[0], 2, 16)
    scale = _int(values[1], 0, 64)
    cost, low, high = values[2:5]
    if len(values) != 5 + 3 * count + 2 * (count - 1):
        raise ValueError("wrong Huffman trace length")
    p = list(map(Fraction, values[5:5 + count]))
    if any(x <= 0 for x in p) or sum(p) != 1:
        raise ValueError("invalid source distribution")
    lengths = [_int(x, 1, count - 1) for x in values[5 + count:5 + 2 * count]]
    words = values[5 + 2 * count:5 + 3 * count]
    _prefix(2, lengths, words)
    trace = values[5 + 3 * count:]
    # Every nonroot node appears exactly once. In reverse trace order
    # all weights must be nonincreasing with siblings consecutive.
    weights = list(p)
    pairs = []
    used = set()
    last = 0
    for j in range(count - 1):
        left, right = (_int(x, 0, count + j - 1) for x in trace[2*j:2*j + 2])
        for child in (left, right):
            if child in used or weights[child] < last:
                raise ValueError("sibling ordering failed")
            used.add(child)
            last = weights[child]
        weights.append(weights[left] + weights[right])
        pairs.append((left, right))

    # Reconstruct words top-down from the claimed sibling pairs.
    labels = {2 * count - 2: (0, 0)}
    for j in reversed(range(count - 1)):
        depth, bits = labels.pop(count + j)
        for bit, child in enumerate(pairs[j]):
            labels[child] = (depth + 1, 2 * bits + bit)
    if any(labels[i] != (lengths[i], words[i]) for i in range(count)):
        raise ValueError("tree disagrees with codebook")
    if cost != sum(x * k for x, k in zip(p, lengths)) or cost != sum(weights[count:]):
        raise ValueError("incorrect path cost")
    _redundancy(p, cost, scale, low, high)
    if (low == high == 0) != all(x * 2**k == 1 for x, k in zip(p, lengths)):
        raise ValueError("dyadic equality failed")


def _fourfun(values):
    if len(values) < 3:
        raise ValueError("missing four functions header")
    size = 1 << _int(values[0], 1, 5)
    lhs, rhs = values[1:3]
    if len(values) != 3 + 4 * size or min(values[3:]) < 0:
        raise ValueError("invalid function table")
    a, b, g, d = (values[i:i + size] for i in range(3, len(values), size))
    for s in range(size):
        for t in range(size):
            if a[s] * b[t] > g[s | t] * d[s & t]:
                raise ValueError("four functions hypothesis failed")
    if sum(a) * sum(b) != lhs or sum(g) * sum(d) != rhs or lhs > rhs:
        raise ValueError("four functions conclusion failed")


def verify(kind, name, values):
    if kind == "kraft":
        _kraft(values)
    elif kind == "huffman":
        _huffman(values)
    elif kind == "fourfun":
        _fourfun(values)
    else:
        raise ValueError("unknown coding record")


def _make_kraft(name, base, lengths):
    depth = max(lengths)
    used = sum(base ** (depth - k) for k in lengths)
    capacity = base**depth
    words = []
    if used <= capacity:
        # Assign canonical words in nondecreasing order of length.
        cursor = 0
        for k in lengths:
            width = base ** (depth - k)
            words.append(cursor // width)
            cursor += width
    return ("kraft", name, base, len(lengths), used, capacity, int(bool(words)),
            *lengths, *words)


def _make_huffman(name, p, scale=0, exact_gap=None):
    n = len(p)
    queue = [(weight, i, [i]) for i, weight in enumerate(p)]
    lengths, words, trace = [0] * n, [0] * n, []
    cost = Fraction(0)
    while len(queue) > 1:
        queue.sort()
        a, b = queue[:2]
        trace.extend([a[1], b[1]])
        for bit, group in enumerate((a, b)):
            for i in group[2]:
                words[i] += bit << lengths[i]
                lengths[i] += 1
        cost += a[0] + b[0]
        queue[:2] = [(a[0] + b[0], n + len(trace) // 2 - 1, a[2] + b[2])]
    if scale:
        lo = hi = exact_gap
    else:
        lo, hi = (cost + sum(x * log_bounds(x)[i] for x in p) for i in range(2))
    return "huffman", name, n, scale, cost, lo, hi, *p, *lengths, *words, *trace


def _make_fourfun(name, m, a, b, g, d):
    return "fourfun", name, m, sum(a) * sum(b), sum(g) * sum(d), *a, *b, *g, *d


def records():
    yield _make_kraft("binary_tree", 2, [1, 2, 3, 3])
    yield _make_kraft("ternary_tree", 3, [1, 2, 2, 3, 4])
    yield _make_kraft("ternary_excess", 3, [1, 1, 1, 3])
    yield _make_kraft("binary_tight", 2, [*range(1, 55), 54])
    yield _make_kraft("binary64", 2, [*range(1, 55), 54, 54])
    f = Fraction
    yield _make_huffman("dyadic", [f(1, 2), f(1, 4), f(1, 8), f(1, 8)], 8, 0)
    yield _make_huffman("rational_gap", [f(3, 8), f(1, 3), f(1, 4), f(1, 24)], 24, f(1, 6))
    yield _make_huffman("thirds", [f(1, 3)] * 3)
    yield _make_huffman("six_symbols", [f(x, 16) for x in [6, 4, 2, 2, 1, 1]])

    modular = [f(1), f(3, 2), f(2, 3), f(1)]
    yield _make_fourfun("modular", 2, modular, modular, modular, modular)
    mu = [2 ** (s.bit_count() * (s.bit_count() - 1) // 2) for s in range(8)]
    events = [[w if s & mask == mask else 0 for s, w in enumerate(mu)]
              for mask in (1, 2, 3)]
    yield _make_fourfun("increasing_events", 3, *events, mu)
