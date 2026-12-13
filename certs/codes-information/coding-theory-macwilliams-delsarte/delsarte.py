"""Rational distance-distribution LPs and independent integer certificates."""
from fractions import Fraction
from math import gcd, lcm


# Each triple is (q, n, d). Include every interior binary Singleton case
# for 4 <= n <= 8 along with the specified codes and exclusions.
TARGETS = tuple(sorted({
    (2, 10, 5), (2, 16, 6), (2, 16, 8), (2, 24, 8),
    (3, 4, 3), (3, 11, 6), (3, 11, 7), (3, 12, 6),
    (5, 4, 3), (5, 5, 3), (5, 5, 4),
} | {(2, n, n - k + 1) for n in range(4, 9) for k in range(2, n - 1)}))


def _solve(K, d):
    """Maximize 1 + sum A_i with -K[1:,d:] A <= K[1:,0] by Bland's rule."""
    n = len(K) - 1
    m = n + 1 - d
    # The first m columns are A_d,...,A_n. All n slacks start basic.
    table = [
        [Fraction(-v) for v in K[j][d:]]
        + [Fraction(int(j == t)) for t in range(1, n + 1)]
        + [Fraction(K[j][0])]
        for j in range(1, n + 1)
    ]
    table.append([Fraction(-1)] * m + [Fraction(0)] * n + [Fraction(1)])
    basis = list(range(m, m + n))
    while True:
        entering = next((a for a, v in enumerate(table[-1][:-1]) if v < 0), None)
        if entering is None:
            break
        _, _, leaving = min(
            (row[-1] / row[entering], basis[i], i)
            for i, row in enumerate(table[:-1]) if row[entering] > 0
        )
        basis[leaving] = entering
        pivot = table[leaving][entering]
        normalized = [x / pivot for x in table[leaving]]
        for i, row in enumerate(table):
            mult = row[entering]
            if i != leaving and mult:
                table[i] = [a - mult * b for a, b in zip(row, normalized)]
        table[leaving] = normalized

    distances = [Fraction(1)] + [Fraction(0)] * n
    for i, basic in enumerate(basis):
        if basic < m:
            distances[basic + d] = table[i][-1]
    # At optimum the objective entries for slack columns are the dual prices.
    return distances, [Fraction(1)] + table[-1][m:-1], table[-1][-1]


def build(matrix):
    rows = []
    for q, n, d in TARGETS:
        primal, f, value = _solve(matrix(n, q), d)
        singleton = q ** (n - d + 1)
        rows.append(dict(
            q=q, n=n, d=d, f=list(map(str, f)), primal=list(map(str, primal)),
            bound=str(value), floor=int(value), first_excluded=int(value) + 1,
            linear_k_max=max(k for k in range(n + 1) if q**k <= value),
            singleton=singleton, singleton_gap=str(singleton - value),
        ))
    return rows


def _rational(s):
    """Parse a reduced integer or fraction without using the solver's arithmetic."""
    if type(s) is not str:
        raise ValueError("expected rational string")
    a, sep, b = s.partition("/")
    num, den = int(a), int(b) if sep else 1
    if (a != str(num) or (sep and (den < 2 or b != str(den)))
            or gcd(num, den) != 1):
        raise ValueError("noncanonical rational")
    return num, den


def _clear(vector, size):
    if type(vector) is not list or len(vector) != size:
        raise ValueError("wrong vector size")
    pairs = [_rational(v) for v in vector]
    scale = lcm(*(den for _, den in pairs))
    return [num * (scale // den) for num, den in pairs], scale


_INTS = {"q", "n", "d", "floor", "first_excluded", "linear_k_max", "singleton"}
_KEYS = _INTS | {"bound", "primal", "f", "singleton_gap"}


def _verify_one(row, target, matrix):
    if type(row) is not dict or row.keys() != _KEYS:
        raise ValueError("unexpected LP fields")
    if any(type(row[k]) is not int for k in _INTS):
        raise ValueError("expected integer LP field")
    q, n, d = target
    if (row["q"], row["n"], row["d"]) != target:
        raise ValueError("wrong LP target")
    K = matrix(n, q)
    if len(K) != n + 1 or any(len(poly) != n + 1 for poly in K):
        raise ValueError("incomplete polynomial table")
    f, scale = _clear(row["f"], n + 1)
    if f[0] != scale or min(f) < 0:
        raise ValueError("dual normalization or negativity")
    values = [sum(c * v for c, v in zip(f, col)) for col in zip(*K)]
    if max(values[d:]) > 0:
        raise ValueError("dual sign violation")
    num, den = _rational(row["bound"])
    if values[0] * den != scale * num:
        raise ValueError("wrong dual objective")

    # A feasible primal at the dual objective proves optimality of the LP.
    # It need not be the distance distribution of an actual code.
    a, base = _clear(row["primal"], n + 1)
    if a[0] != base or any(a[1:d]) or min(a) < 0:
        raise ValueError("invalid distance distribution")
    if any(sum(v * x for v, x in zip(poly, a)) < 0 for poly in K):
        raise ValueError("negative primal moment")
    if sum(a) * den != base * num:
        raise ValueError("nonzero duality gap")

    # Integer rounding and the first impossible size for arbitrary codes.
    m = row["first_excluded"]
    if row["floor"] != num // den or not (m - 1) * den <= num < m * den:
        raise ValueError("wrong integer obstruction")
    k = row["linear_k_max"]
    if not 0 <= k <= n or not q**k < m <= q**(k + 1):
        raise ValueError("wrong linear obstruction")
    singleton = q ** (n - d + 1)
    gap, unit = _rational(row["singleton_gap"])
    if row["singleton"] != singleton or gap * den != (singleton * den - num) * unit:
        raise ValueError("wrong Singleton comparison")
    if (q == 2 and gap <= 0) or (q == 5 and gap != 0):
        raise ValueError("unexpected Singleton tightness")


def verify(rows, matrix):
    if type(rows) is not list or len(rows) != len(TARGETS):
        raise ValueError("incomplete LP set")
    for row, target in zip(rows, TARGETS):
        _verify_one(row, target, matrix)


def mutations(rows, matrix):
    """Check each corruption against the feasibility tests, bypassing hashes."""
    count = 0
    for row, target in zip(rows, TARGETS):
        q, n, d = target
        f, a = row["f"], row["primal"]
        unit = ["1"] + ["0"] * n
        impossible = unit.copy()
        impossible[d] = str(q**n + 1)
        cases = [
            ("d", d + 1),
            ("f", ["0"] + f[1:]),
            ("f", f[:-1] + ["-1"]),
            ("f", unit),
            ("f", f[:-1]),
            ("f", ["2/2"] + f[1:]),
            ("primal", ["0"] + a[1:]),
            ("primal", a[:1] + ["1"] + a[2:]),
            ("primal", a[:-1] + ["-1"]),
            ("primal", impossible),
            ("primal", unit),
            ("bound", "0"),
            ("floor", True),
            ("first_excluded", row["floor"]),
            ("linear_k_max", row["linear_k_max"] + 1),
            ("singleton", row["singleton"] + 1),
            ("singleton_gap", "-1"),
        ]
        for key, bad in cases:
            try:
                _verify_one({**row, key: bad}, target, matrix)
            except ValueError:
                count += 1
            else:
                raise ValueError(f"undetected LP corruption of {key} for {target}")
    return count
