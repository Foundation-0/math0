"""Binomial Padé approximants and effective measures with exact comparisons."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, gcd, isqrt


def diagonal(k, n):
    """Return P,Q of type [n/n] for (1+z)^(1/k), constant coefficients 1."""
    if k < 2 or n < 0:
        raise ValueError("invalid root or order")

    def series(sign):
        coefficients = [Fraction(1)]
        for i in range(n):
            coefficients.append(coefficients[-1] * (n - i) * (k * (n - i) + sign)
                                / (k * (2 * n - i) * (i + 1)))
        return coefficients

    return series(1), series(-1)


def evaluate(poly, z):
    value = derivative = Fraction(0)
    for c in reversed(poly):
        derivative, value = value + z * derivative, c + z * value
    return value, derivative


def _root_floor(x, k):
    lo, hi = 0, 1 << ((x.bit_length() + k - 1) // k)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** k <= x:
            lo = m
        else:
            hi = m
    return lo


def _surd_power(a, b, n):
    """Return x,y with x+y sqrt(ab) = (a+b+2 sqrt(ab))^n."""
    x, y, r, s = 1, 0, a + b, 2
    while n:
        if n % 2:
            x, y = x * r + a * b * y * s, x * s + y * r
        n //= 2
        if n:
            r, s = r * r + a * b * s * s, 2 * r * s
    return x, y


# Voutier, arXiv:2111.01044v3, Theorems 2.1 and 2.2, Table 1.
# D bounds exp(log D_1) from above. The checker verifies these roundings.
_DATA = {3: (Fraction(5, 2), 2 * 10**14, 27),
         4: (Fraction(243, 50), 3 * 10**26, 64)}


@dataclass(frozen=True)
class Growth:
    """Parameters for a positive power (a/b)^(1/k), a>b coprime."""

    k: int
    a: int
    b: int

    @classmethod
    def at(cls, k, base):
        a, b = base.as_integer_ratio()
        if k not in _DATA or a <= 0 or a == b:
            raise ValueError("expected a positive nonunit cubic or quartic base")
        return cls(k, max(a, b), min(a, b))

    @property
    def bonus_squared(self):
        return gcd((self.a - self.b)**2, _DATA[self.k][2])

    def compare(self, n, m):
        """Sign of E^n - Q^m for integers n >= m >= 0."""
        if not n >= m >= 0:
            raise ValueError("invalid exponent comparison")
        a, b = self.a, self.b
        # S^(2(n-m)) >= (D²/H²)^(n+m) (a-b)^(4n).
        x, y = _surd_power(a, b, 2 * (n - m))
        u, v = _DATA[self.k][0].as_integer_ratio()
        scale = (v * v * self.bonus_squared) ** (n + m)
        diff = u ** (2 * (n + m)) * (a - b) ** (4 * n) - x * scale
        if diff < 0:
            return 1
        delta = a * b * (y * scale)**2 - diff**2
        return (delta > 0) - (delta < 0)

    def exponent(self):
        """Smallest certified thousandth below k, or the Liouville fallback."""
        if self.compare(self.k - 1, 1) <= 0:
            return Fraction(self.k)
        lo, hi = 1000, (self.k - 1) * 1000
        while hi - lo > 1:
            j = (lo + hi) // 2
            if self.compare(j, 1000) >= 0:
                hi = j
            else:
                lo = j
        return 1 + Fraction(hi, 1000)

    def constant(self, seed, mu):
        u, v = seed.as_integer_ratio()
        h = ceil(mu - 1)
        B = _DATA[self.k][1]
        H = isqrt(self.bonus_squared - 1) + 1
        c = 3 * self.a * B * (20 * B)**h * max(self.k, H**h)
        return Fraction(1, self.a * v * (2 * u)**h * c)


def certificate(k, radicand, seed=1, n=4):
    """Certify the positive real root using a positive rational scale."""
    if any(type(t) not in (int, Fraction) for t in (radicand, seed)):
        raise TypeError("expected integer or Fraction")
    if k not in _DATA or radicand <= 0 or seed <= 0 or n < 1:
        raise ValueError("invalid binomial problem")
    radicand, seed = Fraction(radicand), Fraction(seed)
    if all(_root_floor(t, k)**k == t for t in radicand.as_integer_ratio()):
        raise ValueError("rational roots have no positive uniform constant")

    base = radicand / seed**k
    rates = Growth.at(k, base)
    mu = rates.exponent()
    if mu == k:
        constant = Fraction(1, k * radicand.denominator * (1 + ceil(radicand))**(k - 1))
    else:
        constant = rates.constant(seed, mu)

    z = base - 1
    P, Q = diagonal(k, n)
    P1, Q1 = diagonal(k, n + 1)
    p, dp = evaluate(P, z)
    q, dq = evaluate(Q, z)
    W = dp * q - p * dq
    det = p * evaluate(Q1, z)[0] - q * evaluate(P1, z)[0]
    # (1+z)W - PQ/k has just its top term. It also determines
    # the first nonzero coefficient of P_n Q_{n+1} - Q_n P_{n+1}.
    top = -P[-1] * Q[-1] / k
    if (k * base * W - p * q != k * top * z**(2 * n)
            or (2 * n + 1) * det != top * z**(2 * n + 1)):
        raise ArithmeticError("Padé differential identity failed")
    if not (W and det and q):
        raise ArithmeticError("degenerate Padé pair")
    return dict(k=k, radicand=str(radicand), seed=str(seed), z=str(z), n=n,
                P=list(map(str, P)), Q=list(map(str, Q)), W=str(W), det=str(det),
                mu=str(mu), C=str(constant), method="pade" if mu < k else "liouville")


def search(k, radicand, limit=16):
    """Test both neighbours of v*alpha for 1 <= v <= limit, plus 1."""
    if limit < 1:
        raise ValueError("empty seed search")
    best = certificate(k, radicand)
    seeds = {Fraction(1)}
    for v in range(1, limit + 1):
        u = _root_floor(radicand * v**k // 1, k)
        for num in (u, u + 1):
            seed = Fraction(num, v)
            if seed > 0 and seed not in seeds:
                seeds.add(seed)
                rates = Growth.at(k, Fraction(radicand) / seed**k)
                if rates.exponent() < Fraction(best["mu"]):
                    best = certificate(k, radicand, seed)
    return best


def crossover(k, sign, target, *, grid=True):
    """First N>=2 strictly below target, with optional thousandth rounding."""
    if (sign not in (-1, 1) or type(target) not in (int, Fraction)
            or not Fraction(2001, 1000) < target <= k):
        raise ValueError("invalid crossover")
    cutoff = ceil(1000 * (target - 1)) - 1

    def passes(N):
        rates = Growth.at(k, Fraction(N + sign, N))
        if grid:
            return rates.compare(cutoff, 1000) >= 0
        return rates.compare(*(target - 1).as_integer_ratio()) > 0

    lo, hi = 1, 2
    while not passes(hi):
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        m = (lo + hi) // 2
        if passes(m):
            hi = m
        else:
            lo = m
    return hi


def sweep():
    """Keep the unit seed and any strict improvement among nearby rationals."""
    problems = [(3, 2), (3, 17)] + [
        (k, Fraction(N + sign, N))
        for k, sign in ((3, -1), (4, 1)) for N in (8, 16, 20, 64, 128)
    ]
    rows = []
    for k, radicand in problems:
        rows.append(certificate(k, radicand))
        best = search(k, radicand, 64)
        if best["seed"] != "1":
            rows.append(best)
    return rows
