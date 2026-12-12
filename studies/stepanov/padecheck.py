"""Independent arithmetic checks of binomial Padé and approximation certificates."""

from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import ceil, factorial, isqrt, perm, prod


def convergents(radicand, k):
    """Enumerate convergents to a positive irrational root by trial mediants."""
    if radicand <= 0 or k < 2:
        raise ValueError("expected a positive radicand and degree at least two")
    a, b = radicand.as_integer_ratio()
    r, s, p, q = 0, 1, 1, 0
    increasing = True
    while True:
        def before(t):
            # The Möbius map alternates between increasing and decreasing.
            diff = b * (r + t * p) ** k - a * (s + t * q) ** k
            if diff == 0:
                raise ValueError("the root is rational")
            return (diff < 0) == increasing

        lo, hi = 0, 1
        while before(hi):
            lo, hi = hi, 2 * hi
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if before(mid):
                lo = mid
            else:
                hi = mid
        r, s, p, q = p, q, r + lo * p, s + lo * q
        yield p, q
        increasing = not increasing


def check_convergents(radicand, k, constant, mu, count=64):
    """Use strict algebraic brackets, independent of the all-denominator proof."""
    if constant <= 0 or mu < 2 or count < 1:
        raise ValueError("invalid approximation test")
    stream = convergents(radicand, k)
    terms = [next(stream) for _ in range(count + 2)]
    for (p, q), (u, v) in zip(terms, terms[2:]):
        # The next convergent on the same side lies strictly between p/q
        # and the root. Try exponent 2 first to avoid giant integer powers.
        gap = Fraction(abs(p * v - u * q), q * v)
        scaled = gap * q * q / constant
        if scaled < 1:
            n, d = (mu - 2).as_integer_ratio()
            if scaled ** d * q ** n < 1:
                raise ValueError(f"convergent {p}/{q} fails the gap test")
    return list(terms[count - 1])


@cache
def diagonal(k, n):
    """Solve Q f = P mod z^(2n+1) with Q(0) = 1, directly over Q."""
    series = [Fraction(1)]
    for i in range(2 * n):
        series.append(series[-1] * (1 - k * i) / (k * (i + 1)))
    matrix = [[series[m - j] for j in range(1, n + 1)] + [-series[m]]
              for m in range(n + 1, 2 * n + 1)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if matrix[r][col]), None)
        if pivot is None:
            raise ValueError("singular Taylor constraints")
        matrix[pivot], matrix[col] = matrix[col], matrix[pivot]
        row = [x / matrix[col][col] for x in matrix[col]]
        for r in range(n):
            if r != col:
                matrix[r] = [x - matrix[r][col] * y for x, y in zip(matrix[r], row)]
        matrix[col] = row
    q = (Fraction(1), *(r[-1] for r in matrix))
    p = tuple(sum(q[j] * series[i - j] for j in range(i + 1)) for i in range(n + 1))
    return p, q


def _check_forms(row, z):
    k, n = row["k"], row["n"]
    if type(n) is not int or n < 1:
        raise ValueError("invalid Padé order")
    p, q = diagonal(k, n)
    if row["P"] != list(map(str, p)) or row["Q"] != list(map(str, q)):
        raise ValueError("Padé coefficients disagree with Taylor constraints")
    wronskian = sum((i - j) * a * b * z ** (i + j - 1)
                    for i, a in enumerate(p) for j, b in enumerate(q) if i != j)
    r, s = diagonal(k, n + 1)
    det = sum((p[i] * s[j] - q[i] * r[j]) * z ** (i + j)
              for i in range(n + 1) for j in range(n + 2))
    if not wronskian or not det or row["W"] != str(wronskian) or row["det"] != str(det):
        raise ValueError("non-vanishing check failed")


def enough_growth(a, b, D, H2, mu):
    """Enclose Q^(2r) / E^(2m) where m/r = mu - 1. Here Q > 1."""
    if not a > b > 0 or not mu > 2:
        raise ValueError("expected a > b > 0 and exponent > 2")
    m, r = (mu - 1).as_integer_ratio()
    scale = 10**12
    while True:
        x = (a + b) * scale
        t = isqrt(4 * a * b * scale**2)
        u = t if t * t == 4 * a * b * scale**2 else t + 1
        # (√a ± √b)^2 = a+b ± 2√(ab), with t/scale <= 2√(ab) <= u/scale.
        A = D.numerator ** (2 * (r + m))
        B = (D.denominator**2 * H2 * scale**2) ** (r + m)
        if A * (x + u) ** (2 * r) * (x - t) ** (2 * m) <= B:
            return True
        if A * (x + t) ** (2 * r) * (x - u) ** (2 * m) > B:
            return False
        # Equality is possible only for rational √(ab), as the two
        # conjugates differ when m > r. That case has u = t above.
        scale *= scale


def _pade_constant(k, seed, z, mu):
    """Recheck Voutier, arXiv:2111.01044v3, Theorems 2.1 and 2.2, Table 1."""
    if not 2 < mu < k:
        raise ValueError("expected a strict improvement on Liouville")
    b, a = sorted((1 + z).as_integer_ratio())
    d = a - b
    if k == 3:
        log_d, D, B = Fraction(916, 1000), Fraction(5, 2), 2 * 10**14
        H2 = 27 if d % 9 == 0 else 9 if d % 3 == 0 else 1
    else:
        log_d, D, B = Fraction(1579, 1000), Fraction(243, 50), 3 * 10**26
        H2 = min(d & -d, 8) ** 2
    # Dominate exp(log_d) using a geometric majorant from term 12.
    term = total = Fraction(1)
    for j in range(1, 12):
        term *= log_d / j
        total += term
    if total + term * log_d / (12 - log_d) > D:
        raise ValueError("insufficient denominator bound")

    if not enough_growth(a, b, D, H2, mu):
        raise ValueError("exponent is too small for this seed")
    h = ceil(mu - 1)
    c = 3 * a * B * (20 * B) ** h * max(k, (isqrt(H2 - 1) + 1) ** h)
    u, v = seed.as_integer_ratio()
    return Fraction(1, c * a * v * (2 * u) ** h)


def _perfect_power(x, k):
    root = x
    while root ** k > x:
        root = ((k - 1) * root + x // root ** (k - 1)) // k
    return root ** k == x


def verify(row):
    """Verify a certificate and return its 64th convergent, counting from 1."""
    k = row["k"]
    keys = ("radicand", "seed", "z", "mu", "C")
    if type(k) is not int or not all(isinstance(row[key], str) for key in keys):
        raise ValueError("expected integral degree and rational strings")
    x, seed, z, mu, C = (Fraction(row[key]) for key in keys)
    if 1000 % mu.denominator:
        raise ValueError("exponent outside the thousandths grid")
    if k not in (3, 4) or x <= 0 or seed <= 0 or seed ** k * (1 + z) != x:
        raise ValueError("invalid binomial reduction")
    if all(_perfect_power(t, k) for t in x.as_integer_ratio()):
        raise ValueError("the root is rational")
    _check_forms(row, z)
    if row["method"] == "pade":
        expected = _pade_constant(k, seed, z, mu)
    elif row["method"] == "liouville" and mu == k:
        expected = Fraction(1, k * x.denominator * (1 + ceil(x)) ** (k - 1))
    else:
        raise ValueError("unsupported measure")
    if C != expected:
        raise ValueError("incorrect effective constant")
    return check_convergents(x, k, C, mu)


def verify_dyson(row):
    """Check the exact relation and lower-bound ranks by splitting T³−2 mod 31."""
    coefficients = row["coefficients"]
    if len(coefficients) != 21 or not any(coefficients) or not all(
            type(c) is int for c in coefficients):
        raise ValueError("expected a nonzero integral relation")
    points = [(x, x) for x in range(31) if x**3 % 31 == 2]
    points.append((5 * pow(4, -1, 31) % 31, 63 * pow(50, -1, 31) % 31))
    pivots = {}
    for weight in range(5):
        for v in range(weight // 3 + 1):
            u = weight - 3 * v
            terms = [(perm(i, u) * perm(j, v), max(0, i - u), max(0, j - v))
                     for i, j in product(range(7), range(3))]
            if weight < 4:
                diagonal = [0] * 9
                rational = Fraction(0)
                for c, (w, i, j) in zip(coefficients, terms):
                    diagonal[i + j] += c * w
                    rational += c * w * Fraction(5, 4) ** i * Fraction(63, 50) ** j
                while len(diagonal) > 3:
                    top = diagonal.pop()
                    diagonal[-3] += 2 * top
                if rational or any(diagonal):
                    raise ValueError("index relation fails over Q")
            for x, y in points:
                jet = [w * x ** i * y ** j % 31 for w, i, j in terms]
                for j in range(21):
                    if not jet[j]:
                        continue
                    if j not in pivots:
                        pivots[j] = [z * pow(jet[j], -1, 31) % 31 for z in jet]
                        break
                    jet = [(z - jet[j] * t) % 31 for z, t in zip(jet, pivots[j])]
        if weight in (3, 4) and len(pivots) != {3: 20, 4: 21}[weight]:
            raise ValueError("insufficient modular rank")
    volume = len(points) * Fraction(5, 6) ** 2 / 2
    ceiling = 1 + Fraction(2, 6)
    if (row["nullities"] != [1, 0] or row["indices"] != ["2/3", "5/6"]
            or row["volume"] != str(volume) or row["ceiling"] != str(ceiling)):
        raise ValueError("incorrect index or volume")


def verify_simultaneous(row):
    """Test the quotient series via kth powers and logarithmic derivatives."""
    forms = [list(map(Fraction, poly)) for poly in row["forms"]]
    if len(forms) != 5 or any(len(p) != 5 for p in forms):
        raise ValueError("expected five quartics")
    q = forms[0]
    if not q[0] or any(not sum(c * N ** (4 - i) for i, c in enumerate(q))
                       for N in (8, 16, 20, 64, 128)):
        raise ValueError("denominator vanishes")
    for p, k, sign in zip(forms[1:], (3, 0, 4, 0), (-1, -1, 1, 1)):
        series = []
        for i, c in enumerate(p + [0]):
            lower = sum(q[j] * series[i - j] for j in range(1, min(4, i) + 1))
            series.append((c - lower) / q[0])
        if k:
            power = [Fraction(1)] + [0] * 5
            for _ in range(k):
                power = [sum(power[j] * series[i - j] for j in range(i + 1))
                         for i in range(6)]
            if series[0] != 1 or power != [1, sign, 0, 0, 0, 0]:
                raise ValueError("incorrect binomial jet")
        elif series[0] or series[1] != sign or any(
            i * series[i] + sign * (i - 1) * series[i - 1] for i in range(2, 6)
        ):
            raise ValueError("incorrect logarithmic jet")
    W = 0
    for order in permutations(range(5)):
        inversions = sum(x > y for i, x in enumerate(order) for y in order[i + 1:])
        W += (-1) ** inversions * prod(factorial(j) * forms[i][j] for i, j in enumerate(order))
    if not W or str(W) != row["W"]:
        raise ValueError("invalid simultaneous Wronskian")
