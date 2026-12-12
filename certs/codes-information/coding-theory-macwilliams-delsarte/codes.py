"""Prime-field linear codes. Construction and verification enumerate both spaces."""

from copy import deepcopy
from fractions import Fraction
from itertools import product
from math import gcd


def _kernel(rows, q):
    """One null vector per free coordinate, in the original column order."""
    work = [row.copy() for row in rows]
    n = len(work[0])
    pivots = []
    for j in range(n):
        i = len(pivots)
        pivot = next((r for r in range(i, len(work)) if work[r][j]), None)
        if pivot is None:
            continue
        work[i], work[pivot] = work[pivot], work[i]
        inv = pow(work[i][j], -1, q)
        work[i] = [v * inv % q for v in work[i]]
        for r, row in enumerate(work):
            if r != i and row[j]:
                work[r] = [(a - row[j] * b) % q for a, b in zip(row, work[i])]
        pivots.append(j)
    if len(pivots) != len(work):
        raise ValueError("dependent generator rows")
    basis = []
    for free in range(n):
        if free not in pivots:
            vector = [0] * n
            vector[free] = 1
            for row, pivot in zip(work, pivots):
                vector[pivot] = -row[free] % q
            basis.append(vector)
    return basis


def _extend(rows, q):
    return [row + [-sum(row) % q] for row in rows]


def _golay(poly, q):
    # Coefficients in increasing degree. Shift without wrap to length 2k-1.
    k = len(poly)
    return _extend([[0] * i + poly + [0] * (k - i - 1) for i in range(k)], q)


def _generators():
    simplex = [[v >> i & 1 for v in range(1, 8)] for i in range(3)]
    hamming = _kernel(simplex, 2)
    yield "Binary Hamming", 2, hamming
    yield "Extended binary Hamming", 2, _extend(hamming, 2)
    yield "Binary simplex", 2, simplex
    linear = [[v >> i & 1 for v in range(16)] for i in range(4)]
    yield "RM(1,4)", 2, [[1] * 16] + linear
    yield "Ternary Hamming", 3, _kernel([[1, 0, 1, 1], [0, 1, 1, 2]], 3)
    ternary = _golay([2, 0, 1, 2, 1, 1], 3)
    yield "Extended ternary Golay", 3, ternary
    # All rows have the same nonzero last entry. Differences span its kernel.
    short = [[(x - y) % 3 for x, y in zip(r[:-1], ternary[0][:-1])]
             for r in ternary[1:]]
    yield "Shortened ternary Golay", 3, short
    yield "Extended binary Golay", 2, _golay([1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1], 2)
    for n, k in ((4, 2), (5, 2), (5, 3)):
        yield f"RS({n},{k})", 5, [[pow(t, j, 5) for t in range(n)] for j in range(k)]


def _histogram(basis, q):
    columns = list(zip(*basis))
    counts = [0] * (len(columns) + 1)
    for message in product(range(q), repeat=len(basis)):
        word = [sum(a * b for a, b in zip(message, col)) % q for col in columns]
        counts[len(word) - word.count(0)] += 1
    return counts


def _residual(table, source, target):
    result = []
    for row, expected in zip(table, target, strict=True):
        value = sum(a * b for a, b in zip(row, source, strict=True))
        difference = Fraction(value, sum(source)) - expected
        if difference:
            raise ValueError("nonzero MacWilliams residual")
        result.append(difference.numerator)
    return result


def build(matrix):
    records = []
    for name, q, G in _generators():
        n, k = len(G[0]), len(G)
        H = _kernel(G, q)
        A, B = _histogram(G, q), _histogram(H, q)
        support = [i for i in range(1, n + 1) if A[i]]
        d = min(support)
        table = matrix(n, q)
        records.append(dict(
            name=name, q=q, n=n, k=k, d=d, G=G, H=H, A=A, B=B,
            dual_d=next(i for i in range(1, n + 1) if B[i]),
            self_dual=2 * k == n and all(
                sum(x * y for x, y in zip(u, v)) % q == 0 for u in G for v in G),
            divisor=gcd(*support), singleton_gap=n - k + 1 - d,
            forward_residual=_residual(table, A, B), reverse_residual=_residual(table, B, A),
        ))
    return records


# Independent reference spectra. Only positive weights are listed.
_HAM = {3: 7, 4: 7, 7: 1}
_EXT = {4: 14, 8: 1}
_TG = {6: 264, 9: 440, 12: 24}
_BG = {8: 759, 12: 2576, 16: 759, 24: 1}
_R52 = {4: 20, 5: 4}
_R53 = {3: 40, 4: 40, 5: 44}
# Name, q, n, k, equal spaces, primal spectrum, dual spectrum.
_SPECS = (
    ("Binary Hamming", 2, 7, 4, False, _HAM, {4: 7}),
    ("Extended binary Hamming", 2, 8, 4, True, _EXT, _EXT),
    ("Binary simplex", 2, 7, 3, False, {4: 7}, _HAM),
    ("RM(1,4)", 2, 16, 5, False, {8: 30, 16: 1},
     {4: 140, 6: 448, 8: 870, 10: 448, 12: 140, 16: 1}),
    ("Ternary Hamming", 3, 4, 2, True, {3: 8}, {3: 8}),
    ("Extended ternary Golay", 3, 12, 6, True, _TG, _TG),
    ("Shortened ternary Golay", 3, 11, 5, False, {6: 132, 9: 110},
     {5: 132, 6: 132, 8: 330, 9: 110, 11: 24}),
    ("Extended binary Golay", 2, 24, 12, True, _BG, _BG),
    ("RS(4,2)", 5, 4, 2, False, {3: 16, 4: 8}, {3: 16, 4: 8}),
    ("RS(5,2)", 5, 5, 2, False, _R52, _R53),
    ("RS(5,3)", 5, 5, 3, False, _R53, _R52),
)


def _check(condition, label):
    if not condition:
        raise ValueError(label)


def _integers(values, size, upper):
    return (type(values) is list and len(values) == size and
            all(type(v) is int and 0 <= v < upper for v in values))


def _span(basis, q, n, dim, counts, reference):
    """Expand cosets by repeated addition, with no message products or elimination."""
    _check(type(basis) is list and len(basis) == dim, "basis dimension")
    words = {(0,) * n}
    for row in basis:
        _check(_integers(row, n, q), "field coordinates")
        coset = words.copy()
        for _ in range(1, q):
            coset = {tuple((word[i] + row[i]) % q for i in range(n)) for word in coset}
            words.update(coset)
    # Full cardinality certifies full rank independently of pivot choices.
    _check(len(words) == q ** dim, "rank deficiency")
    observed = [0] * (n + 1)
    for word in words:
        observed[sum(v != 0 for v in word)] += 1
    _check(_integers(counts, n + 1, q ** dim + 1) and observed == counts, "histogram")
    _check(counts == [1] + [reference.get(w, 0) for w in range(1, n + 1)], "spectrum")
    return words


def _verify_record(record, spec, matrix):
    name, q, n, k, equal, primal, dual = spec
    metadata = dict(name=name, q=q, n=n, k=k, d=min(primal), dual_d=min(dual),
                    self_dual=equal, divisor=gcd(*primal), singleton_gap=n - k + 1 - min(primal))
    _check(type(record) is dict and set(record) == set(metadata) | {
        "G", "H", "A", "B", "forward_residual", "reverse_residual"}, "code fields")
    for key, value in metadata.items():
        _check(type(record[key]) is type(value) and record[key] == value, f"{name} {key}")
    G, H, A, B = (record[key] for key in ("G", "H", "A", "B"))
    words = _span(G, q, n, k, A, primal)
    checks = _span(H, q, n, n - k, B, dual)
    for g in G:
        for h in H:
            _check(sum(g[i] * h[i] for i in range(n)) % q == 0, "nonzero syndrome")
    _check((words == checks) == equal, "space equality")
    if equal:
        modulus = 4 if q == 2 else 3
        _check(A == B and all(w % modulus == 0 for w in primal), "self-dual divisibility")
    if q == 5:
        _check(record["singleton_gap"] == 0 and min(dual) == k + 1, "RS Singleton gap")
        _check(all(tuple(t ** j % q for t in range(n)) in words for j in range(k)),
               "RS evaluation space")
    table = matrix(n, q)
    for source, target, dim, key in ((A, B, k, "forward_residual"),
                                     (B, A, n - k, "reverse_residual")):
        _check(_integers(record[key], n + 1, 1), "residual vector")
        for j in range(n + 1):
            total = sum(Fraction(source[i], q ** dim) * table[j][i] for i in range(n + 1))
            _check(total - target[j] == record[key][j], "MacWilliams identity")
    return words, checks


def verify(rows, matrix):
    _check(type(rows) is list and len(rows) == len(_SPECS), "code coverage")
    for row, spec in zip(rows, _SPECS):
        words, checks = _verify_record(row, spec, matrix)
        if row["name"] == "Extended ternary Golay":
            shortened = {w[:-1] for w in words if w[-1] == 0}
            punctured = {w[:-1] for w in words}
        elif row["name"] == "Shortened ternary Golay":
            _check(words == shortened and checks == punctured, "shortening and puncturing")


def mutations(rows, matrix):
    """Reject altered inputs, including changes that preserve a weight spectrum."""
    cases = [
        (0, "G", lambda g: g[:-1] + [g[0]]),
        (0, "H", lambda h: [[2] * 7] + h[1:]),
        (0, "H", lambda h: [[r[1], r[0]] + r[2:] for r in h]),
        (0, "A", lambda a: [1, 0, 0, 6, 8] + a[5:]),
        (0, "B", lambda b: b[:-1]),
        (0, "q", lambda _: 3),
        (0, "d", lambda _: 4),
        (0, "dual_d", lambda _: 3),
        (0, "forward_residual", lambda r: r[:-1] + [-1]),
        (0, "reverse_residual", lambda r: [False] + r[1:]),
        (1, "divisor", lambda _: 2),
        (8, "self_dual", lambda _: True),
        (9, "singleton_gap", lambda _: 1),
    ]
    for index, key, change in cases:
        row = deepcopy(rows[index])
        row[key] = change(row[key])
        try:
            _verify_record(row, _SPECS[index], matrix)
        except ValueError:
            continue
        raise ValueError(f"missed mutation in {key}")

    # The Hamming code has weight 3 but its dual does not. A unit change
    # at (j,3) is visible only when transforming the Hamming spectrum.
    def faulty_table(n, q):
        result = [list(row) for row in matrix(n, q)]
        result[-1][3] += 1
        return result

    for index in (0, 2):  # Forward on Hamming, reverse on simplex.
        try:
            _verify_record(rows[index], _SPECS[index], faulty_table)
        except ValueError as error:
            if str(error) == "MacWilliams identity":
                continue
            raise
        raise ValueError("missed MacWilliams mutation")

    # Permute both bases together. All individual checks pass, but shortening fails.
    altered = deepcopy(rows)
    for key in ("G", "H"):
        for vector in altered[6][key]:
            vector[0], vector[1] = vector[1], vector[0]
    _verify_record(altered[6], _SPECS[6], matrix)
    try:
        verify(altered, matrix)
    except ValueError as error:
        if str(error) == "shortening and puncturing":
            return len(cases) + 3
        raise
    raise ValueError("missed shortening mutation")
