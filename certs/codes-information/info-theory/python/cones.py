"""Elemental, copy-lemma and representable-rank certificates. See docs/cones.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod

KINDS = {"shannon", "farkas", "zy", "ingleton", "subspace", "nonlinear"}
A, B, C, D, E = (1, 2, 4, 8, 16)


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _nat(x, lo, hi):
    _check(lo <= x <= hi and x == int(x), "invalid cone index")
    return int(x)


def _bits(n):
    return [1 << i for i in range(n)]


def _elementals(n):
    full = (1 << n) - 1
    for i in _bits(n):
        yield i, i, full ^ i
    for i, j in combinations(_bits(n), 2):
        for k in range(1 << n):
            if not k & (i | j):
                yield i, j, k


def _mi(h, i, j, k=0):
    return h[i | k] + h[j | k] - h[k] - h[i | j | k]


def _zy(h):
    return (_mi(h, A, B) + _mi(h, A, C | D) + 3 * _mi(h, C, D, A)
            + _mi(h, C, D, B) - 2 * _mi(h, C, D))


def _ingleton(h):
    return _mi(h, A, B, C) + _mi(h, A, B, D) + _mi(h, C, D) - _mi(h, A, B)


def _slacks(n, h):
    return [_mi(h, *e) for e in _elementals(n)]


def _basis(n):
    for j in range(1, 1 << n):
        h = [0] * (1 << n)
        h[j] = 1
        yield h


def _shannon(v):
    _check(len(v) >= 2, "short shannon record")
    n, mode = _nat(v[0], 2, 4), _nat(v[1], 0, 3)
    h = [0] + v[2:1 + (1 << n)]
    _check(len(h) == 1 << n, "short polymatroid")
    slacks = _slacks(n, h)
    expected = slacks[:]
    negatives = [(j, s) for j, s in enumerate(slacks) if s < 0]
    if mode == 1:
        _check(negatives == [(n, F(-1, 10**7))], "wrong submodularity control")
    elif mode == 2:
        _check(negatives == [(0, -1)], "wrong monotonicity control")
    else:
        _check(not negatives, "outside Shannon cone")
        if mode == 3:
            _check(n == 4 and all(h[m] == (4 if m == 3 else min(4, 1 + m.bit_count()))
                                  for m in range(1, 16)), "wrong Vamos vector")
            _check(_zy(h) == -1, "expected strict Zhang-Yeung gap")
            expected.append(_zy(h))
    _check(v[1 + (1 << n):] == expected, "incorrect elemental or ZY slack")


def _cover(n, form, k, sets):
    full = (1 << n) - 1
    _check(all(sum(bool(i & s) for s in sets) == k for i in _bits(n)),
           "irregular cover")
    if form == 0:
        _check(sets == [full], "chain requires the full set")
    if form == 1:
        _check(sets == [1, full ^ 1], "wrong bipartition")
    if form in (2, 4):
        _check(sets == [full ^ i for i in _bits(n)], "wrong projections")


def _expression(n, form, k, sets, h):
    if form == 0:
        # H(all) minus the sum of successive conditional entropies.
        return h[-1] - sum(h[2*i - 1] - h[i - 1] for i in _bits(n))
    value = sum(h[s] for s in sets) - k * h[-1]
    return F(value, k) if form == 2 else value


def _farkas(v):
    _check(len(v) >= 4, "short farkas record")
    n, form, k, r = (_nat(x, *bounds) for x, bounds in
                     zip(v, [(2, 4), (0, 4), (1, 64), (1, 64)]))
    count = (1 << n) - 1
    sets = [_nat(x, 1, count) for x in v[4:4+r]]
    target = v[4+r:4+r+count]
    weights = v[4+r+count:]
    _check(len(sets) == r and len(target) == count
           and len(weights) == len(list(_elementals(n))), "wrong farkas size")
    _cover(n, form, k, sets)
    _check(all(w >= 0 for w in weights), "negative conic weight")
    for c, h in zip(target, _basis(n)):
        _check(c == _expression(n, form, k, sets, h), "wrong cover target")
        _check(c == sum(w*s for w, s in zip(weights, _slacks(n, h))),
               "cover decomposition residual")
    iid = [s.bit_count() for s in range(1 << n)]
    _check(_expression(n, form, k, sets, iid) == 0, "iid equality")


def _lift(kind, v):
    target, weights, multipliers = v[:15], v[15:100], v[100:]
    _check(len(weights) == 85 and len(multipliers) == (5 if kind == "zy" else 3),
           "wrong five-variable certificate size")
    _check(all(w >= 0 for w in weights), "negative lifted weight")
    for coefficient, h in zip(target + [0]*16, _basis(5)):
        if kind == "zy":
            equalities = [h[E | s] - h[A | s] for s in (0, C, D, C | D)]
            equalities.append(_mi(h, E, A | B, C | D))
            wanted = _zy(h)
        else:
            equalities = [h[E] - _mi(h, A, B), h[A | E] - h[A], h[B | E] - h[B]]
            wanted = _ingleton(h)
        _check(coefficient == wanted, "incorrect information form")
        value = sum(w*s for w, s in zip(weights, _slacks(5, h)))
        value += sum(w*s for w, s in zip(multipliers, equalities))
        _check(value == coefficient, "lifted decomposition residual")


def _binary_image(r, groups):
    words = [tuple(tuple((x & row).bit_count() & 1 for row in group)
                   for group in groups) for x in range(1 << r)]
    distance = min(sum(map(sum, word)) for word in words[1:])
    h = [0]
    for mask in range(1, 1 << len(groups)):
        marginal = Counter(tuple(y for i, y in enumerate(word) if mask & (1 << i))
                           for word in words)
        rank = len(marginal).bit_length() - 1
        _check(len(marginal) == 1 << rank and len(set(marginal.values())) == 1,
               "nonuniform projection")
        h.append(rank)
    return distance, h


def _subspace(v):
    _check(len(v) >= 2, "short subspace record")
    n, r = _nat(v[0], 2, 4), _nat(v[1], 1, 6)
    sizes = [_nat(x, 1, 4) for x in v[2:2+n]]
    pos = 2 + n
    _check(len(v) == pos + sum(sizes) + (1 << n) + (2 if n == 4 else 0),
           "wrong subspace size")
    groups = []
    for size in sizes:
        groups.append([_nat(x, 1, (1 << r)-1) for x in v[pos:pos+size]])
        pos += size
    distance, h = _binary_image(r, groups)
    _check(distance > 0 and h[-1] == r and min(_slacks(n, h)) >= 0,
           "degenerate generator or negative Shannon slack")
    extra = [_ingleton(h), _zy(h)] if n == 4 else []
    _check(v[pos:] == [distance] + h[1:] + extra and all(x >= 0 for x in extra),
           "wrong binary image certificate")


def _nonlinear(v):
    _check(len(v) == 10, "wrong nonlinear size")
    atoms = [_nat(x, 0, 15) for x in v[:4]]
    _check(atoms == sorted((c & d) | ((c | d) << 1) | (c << 2) | (d << 3)
                           for c in range(2) for d in range(2)), "wrong AND/OR graph")
    # b[s] is exactly 2^(4 H(s)). Evaluate linear forms as products.
    b = []
    for s in range(16):
        counts = Counter(x & s for x in atoms)
        b.append(F(4**4, prod(t**t for t in counts.values())))
    def exp_mi(i, j, k=0):
        return b[i | k] * b[j | k] / (b[k] * b[i | j | k])
    u, a, d, w = exp_mi(A, B), exp_mi(A, B, C), exp_mi(A, B, D), exp_mi(C, D)
    ing = a*d*w/u
    zy = u * exp_mi(A, C | D) * exp_mi(C, D, A)**3 * exp_mi(C, D, B) / w**2
    _check(ing < 1 <= zy and v[4:] == [u, a, d, w, ing, zy],
           "wrong nonlinear information ratios")


def verify(kind, name, values):
    v = list(values)
    if kind in ("zy", "ingleton"):
        _lift(kind, v)
    elif kind == "shannon":
        _shannon(v)
    elif kind == "farkas":
        _farkas(v)
    elif kind == "subspace":
        _subspace(v)
    elif kind == "nonlinear":
        _nonlinear(v)
    else:
        raise ValueError("unknown cone certificate")


def _weights(n, terms):
    def key(i, j, k):
        return min(i, j), max(i, j), k
    mult = Counter(key(*term) for term in terms)
    return [mult[e] for e in _elementals(n)]


def _cover_record(name, n, form, sets):
    k = sum(s & 1 for s in sets)
    _cover(n, form, k, sets)
    terms = []
    for s in sets:
        for i in _bits(n):
            if not s & i:
                continue
            cond = (i-1) & s
            for j in _bits(n):
                if j < i and not cond & j:
                    terms.append((i, j, cond))
                    cond |= j
    w = [F(x, k if form == 2 else 1) for x in _weights(n, terms)]
    coeff = [_expression(n, form, k, sets, h) for h in _basis(n)]
    return ("farkas", name, n, form, k, len(sets), *sets, *coeff, *w)


def records():
    for n in (2, 3, 4):
        full = (1 << n) - 1
        deletions = [full ^ i for i in _bits(n)]
        for form, (name, sets) in enumerate((
            ("chain", [full]), ("subadd", [1, full ^ 1]), ("han", deletions),
            ("shearer", _bits(n) + [full]), ("lw", deletions)
        )):
            yield _cover_record(f"{name}{n}", n, form, sets)
    yield _cover_record("shearer_pairs", 4, 3, [3, 5, 6, 9, 10, 12])
    yield _cover_record("shearer_mixed", 4, 3, [1, 3, 6, 12, 8])

    for name, n, mode, h in (
        ("fractional", 3, 0, [0] + [F(i.bit_count()+1, 3) for i in range(1, 8)]),
        ("tiny_submod", 2, 1, [0, 1, 1, 2 + F(1, 10**7)]),
        ("bad_monotone", 2, 2, [0, 1, 2, 1]),
        ("vamos", 4, 3, [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]),
    ):
        yield ("shannon", name, n, mode, *h[1:], *_slacks(n, h),
               *([_zy(h)] if mode == 3 else []))

    # E is drawn conditionally from A | CD independently of AB.
    terms = [(A, B, E), (A, E, C), (A, E, D), (A, E, B | C | D),
             (B, E, C), (B, E, D), (B, E, A | C | D), (C, D, A | E),
             (C, D, B | E), (C, E, A | B | D), (D, E, A | B)]
    yield ("zy", "copy_a_over_cd", *map(_zy, _basis(4)),
           *_weights(5, terms), 1, -2, -2, 3, -3)

    # E spans the intersection. H(E|ABCD) occurs three times.
    terms = [(E, E, 15)] * 3 + [(C, D, E), (A, E, C | D), (B, E, A | C | D)]
    for x in (C, D):
        terms.extend([(A, B, E | x), (E, (C | D) ^ x, A | B | x),
                      (E, x, A), (E, x, B)])
    yield ("ingleton", "common_information", *map(_ingleton, _basis(4)),
           *_weights(5, terms), 1, -2, -2)

    for name, r, groups in (
        ("iid2", 2, [[1], [2]]), ("iid3", 3, [[1], [2], [4]]),
        ("iid4", 4, [[1], [2], [4], [8]]), ("mds322", 2, [[1], [2], [3]]),
        ("hamming743", 4, [[1, 2], [4, 8], [7, 11], [13]]),
        ("intersection", 3, [[1, 2], [2, 4], [2], [4]]),
    ):
        distance, h = _binary_image(r, groups)
        yield ("subspace", name, len(groups), r, *map(len, groups),
               *(x for group in groups for x in group), distance, *h[1:],
               *([_ingleton(h), _zy(h)] if len(groups) == 4 else []))
    yield ("nonlinear", "and_or", 0, 6, 10, 15, F(1024, 729), 1, 1, 1,
           F(729, 1024), 108)
