"""Finite free chain complexes over Z, with integral Smith and mod-2 witnesses.

Matrices are lists of rows. For ranks [n0, ..., nd], supply [d1, ..., dd],
where dk has shape n(k-1) by nk. A zero-row matrix needs an explicit column
count when used outside a chain complex. All certificates are JSON values.
"""


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _keys(record, names):
    _require(type(record) is dict and record.keys() == set(names), "unexpected fields")


def _sequence(items, length):
    _require(type(items) is list and len(items) == length, "wrong sequence length")


def _vector(items, length):
    _sequence(items, length)
    _require(all(type(x) is int for x in items), "integer entries required")


def _matrix(a, height, width):
    _sequence(a, height)
    for row in a:
        _vector(row, width)


def _width(a, ncols):
    _require(type(a) is list, "matrix required")
    if ncols is None:
        _require(not a or type(a[0]) is list, "row required")
        ncols = len(a[0]) if a else 0
    _require(type(ncols) is int and ncols >= 0, "invalid column count")
    _matrix(a, len(a), ncols)
    return ncols


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _transpose(a):
    return [list(col) for col in zip(*a)]


def _multiply(a, b, width):
    out = [[0] * width for _ in a]
    for row, target in zip(a, out):
        for x, source in zip(row, b):
            if x:
                for j, y in enumerate(source):
                    target[j] += x * y
    return out


def _apply(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


class _Basis:
    """Accumulate row operations and their action on the dual basis."""

    def __init__(self, n):
        self.transform = _identity(n)
        self.dual = _identity(n)  # inverse transpose

    def swap(self, a, i, j):
        for matrix in (a, self.transform, self.dual):
            matrix[i], matrix[j] = matrix[j], matrix[i]

    def negate(self, a, i):
        for matrix in (a, self.transform, self.dual):
            matrix[i] = [-x for x in matrix[i]]

    def add(self, a, i, j, q):
        for matrix in (a, self.transform):
            matrix[i] = [x + q * y for x, y in zip(matrix[i], matrix[j])]
        self.dual[j] = [x - q * y for x, y in zip(self.dual[j], self.dual[i])]

    def clear(self, a, k):
        for i in range(k + 1, len(a)):
            while a[i][k]:
                self.add(a, i, k, -(a[i][k] // a[k][k]))
                if a[i][k]:
                    self.swap(a, i, k)  # smaller nonzero remainder


def smith(matrix, *, ncols=None):
    """Return U A V = diag(d) and inverse witnesses. Omit trailing zeros."""
    n = _width(matrix, ncols)
    m = len(matrix)
    a = [row[:] for row in matrix]
    left, right = _Basis(m), _Basis(n)
    diag = []
    for k in range(min(m, n)):
        pivot = min(((abs(a[i][j]), i, j) for i in range(k, m)
                     for j in range(k, n) if a[i][j]), default=None)
        if pivot is None:
            break
        _, i, j = pivot
        left.swap(a, k, i)
        at = _transpose(a)
        right.swap(at, k, j)
        a = _transpose(at)
        while True:
            left.clear(a, k)
            at = _transpose(a)
            right.clear(at, k)
            a = _transpose(at)
            if any(row[k] for row in a[k + 1:]):
                continue
            # An isolated pivot must divide the entire remaining block.
            # Feed a violation into the pivot row to force another gcd step.
            offender = next((i for i in range(k + 1, m)
                             if any(x % a[k][k] for x in a[i][k + 1:])), None)
            if offender is None:
                break
            left.add(a, k, offender, 1)
        if a[k][k] < 0:
            left.negate(a, k)
        diag.append(a[k][k])
    return {"U": left.transform, "Uinv": _transpose(left.dual),
            "V": _transpose(right.transform), "Vinv": right.dual, "diag": diag}


def verify_smith(matrix, cert, *, ncols=None):
    """Check all identities directly, without replaying the Euclidean algorithm."""
    n = _width(matrix, ncols)
    m = len(matrix)
    _keys(cert, ("U", "V", "Uinv", "Vinv", "diag"))
    for key, size in (("U", m), ("V", n)):
        u, inverse = cert[key], cert[key + "inv"]
        _matrix(u, size, size)
        _matrix(inverse, size, size)
        _require(_multiply(u, inverse, size) == _identity(size),
                 f"{key} lacks an integral inverse")
    diag = cert["diag"]
    _require(type(diag) is list and len(diag) <= min(m, n), "invalid Smith rank")
    _require(all(type(x) is int and x > 0 for x in diag), "invalid Smith factors")
    _require(all(y % x == 0 for x, y in zip(diag, diag[1:])), "Smith divisibility")
    target = [[0] * n for _ in range(m)]
    for i, x in enumerate(diag):
        target[i][i] = x
    reduced = _multiply(_multiply(cert["U"], matrix, n), cert["V"], n)
    _require(reduced == target, "U A V differs from the Smith diagonal")


def _check_chain(ranks, boundaries):
    _require(type(ranks) is list and ranks, "empty grading")
    _vector(ranks, len(ranks))
    _require(all(n >= 0 for n in ranks), "negative chain rank")
    _sequence(boundaries, len(ranks) - 1)
    for k, a in enumerate(boundaries):
        _matrix(a, ranks[k], ranks[k + 1])
        if k:
            square = _multiply(boundaries[k - 1], a, ranks[k + 1])
            _require(not any(map(any, square)), f"d{k} d{k + 1} is nonzero")


def _binary_rank(a):
    """Rank by elimination on packed rows, independent of Smith factors."""
    pivots = {}
    for row in a:
        bits = sum((x & 1) << j for j, x in enumerate(row))
        while bits:
            pivot = bits.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = bits
                break
            bits ^= pivots[pivot]
    return len(pivots)


def _euler(dimensions):
    return sum(dimensions[::2]) - sum(dimensions[1::2])


def certify(ranks, boundaries):
    """Certify integral homology and the tensor and Tor terms for F2."""
    _check_chain(ranks, boundaries)
    forms = [smith(a, ncols=n) for a, n in zip(boundaries, ranks[1:])]
    r = [0] + [len(f["diag"]) for f in forms] + [0]
    betti = [n - r[k] - r[k + 1] for k, n in enumerate(ranks)]
    torsion = [[x for x in f["diag"] if x > 1] for f in forms] + [[]]
    lifts = [[] for _ in ranks]
    for k, f in enumerate(forms):
        for i, x in enumerate(f["diag"]):
            if x % 2 == 0:
                z = [(x // 2) * row[i] for row in f["Uinv"]]
                c = [row[i] for row in f["V"]]
                lifts[k].append([z, c])
    tor = list(map(len, lifts))
    tensor = [b + t for b, t in zip(betti, tor)]
    mod2 = [a + b for a, b in zip(tensor, [0] + tor)]
    return {"smith": forms, "betti": betti, "torsion": torsion, "euler": _euler(ranks),
            "uct": {"tensor": tensor, "tor": tor, "mod2": mod2, "lifts": lifts}}


def _verify_lifts(k, ranks, boundaries, forms, lifts):
    # A lift c reduces to a mod-2 cycle. Its connecting class [z] has
    # coordinate d_i/2 in Z/d_i and zero in every other summand.
    factors = forms[k]["diag"] if k < len(forms) else []
    even = [i for i, x in enumerate(factors) if x % 2 == 0]
    _sequence(lifts, len(even))
    for i, pair in zip(even, lifts):
        _sequence(pair, 2)
        z, c = pair
        _vector(z, ranks[k])
        _vector(c, ranks[k + 1])
        _require(_apply(boundaries[k], c) == [2 * x for x in z], "invalid Tor lift")
        if k:
            _require(not any(_apply(boundaries[k - 1], z)), "Tor class is not a cycle")
        coordinates = [0] * ranks[k]
        coordinates[i] = factors[i] // 2
        _require(_apply(forms[k]["U"], z) == coordinates, "wrong order-two class")
        source = [0] * ranks[k + 1]
        source[i] = 1
        _require(_apply(forms[k]["Vinv"], c) == source, "wrong Smith lift")
    return len(even)


def verify(ranks, boundaries, cert):
    """Reject invalid homology claims or witnesses with ValueError.

    C_k / im d_(k+1) maps onto im d_k with kernel H_k. The target is
    free, so H_k inherits all torsion and loses rank(d_k) free summands.
    """
    _check_chain(ranks, boundaries)
    _keys(cert, ("smith", "betti", "torsion", "euler", "uct"))
    forms = cert["smith"]
    _sequence(forms, len(boundaries))
    for k, form in enumerate(forms):
        verify_smith(boundaries[k], form, ncols=ranks[k + 1])
    size = len(ranks)
    _vector(cert["betti"], size)
    _sequence(cert["torsion"], size)
    uct = cert["uct"]
    _keys(uct, ("tensor", "tor", "mod2", "lifts"))
    for key in ("tensor", "tor", "mod2"):
        _vector(uct[key], size)
    _sequence(uct["lifts"], size)
    outgoing = outgoing2 = previous_tor = 0
    for k, n in enumerate(ranks):
        factors = forms[k]["diag"] if k < len(forms) else []
        incoming2 = _binary_rank(boundaries[k]) if k < len(forms) else 0
        b = n - outgoing - len(factors)
        _require(b == cert["betti"][k] and b >= 0, "wrong Betti number")
        torsion = [x for x in factors if x != 1]
        _vector(cert["torsion"][k], len(torsion))
        _require(cert["torsion"][k] == torsion, "wrong torsion factors")
        t = _verify_lifts(k, ranks, boundaries, forms, uct["lifts"][k])
        _require(uct["tor"][k] == t and uct["tensor"][k] == b + t, "wrong UCT terms")
        _require(uct["mod2"][k] == b + t + previous_tor == n - outgoing2 - incoming2,
                 "mod-2 rank disagrees with the universal coefficient theorem")
        outgoing, outgoing2, previous_tor = len(factors), incoming2, t
    _require(type(cert["euler"]) is int and
             cert["euler"] == _euler(ranks) == _euler(cert["betti"]), "Euler identity")


def cellular(loops, words):
    """One vertex, oriented loops and a list of 2-cell attaching words.

    Signed letters ±1 through ±loops name an edge and its direction.
    """
    _require(type(loops) is int and loops >= 0, "invalid loop count")
    _require(type(words) in (list, tuple), "attaching words required")
    d2 = [[0] * len(words) for _ in range(loops)]
    for j, word in enumerate(words):
        _require(type(word) in (list, tuple), "invalid attaching word")
        for letter in word:
            _require(type(letter) is int and 1 <= abs(letter) <= loops, "invalid edge")
            d2[abs(letter) - 1][j] += 1 if letter > 0 else -1
    return [1, loops, len(words)], [[[0] * loops], d2]


def examples():
    """Oriented simplicial chains and explicit cellular attaching degrees."""
    from src.geometry import simplicial, sphere, torus, wedge

    result = {}
    for name, facets in (("sphere", sphere()), ("torus", torus()), ("wedge", wedge())):
        cells, boundaries = simplicial(facets)
        result[name] = (list(map(len, cells)), boundaries)
    result["rp2"] = cellular(1, [[1, 1]])
    result["klein"] = cellular(2, [[1, 2, -1, 2]])
    result["dunce"] = cellular(1, [[1, 1, -1]])
    result["nonorientable3"] = cellular(3, [[1, 1, 2, 2, 3, 3]])
    result["disconnected"] = ([2, 2, 1], [[[0, 0], [0, 0]], [[2], [0]]])  # RP² ⊔ S¹
    result["mixed"] = cellular(2, [[1] * 4, [2] * 6])
    for m in (3, 5, 6):
        ranks, ds = cellular(1, [[1] * m])
        result[f"moore{m}"] = (ranks, ds)
        result[f"lens{m}"] = (ranks + [1], ds + [[[0]]])  # L(m,1)
    return result
