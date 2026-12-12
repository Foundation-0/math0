"""Exact level-one Fourier expansions and arithmetic checks.

All degree limits are inclusive. Coefficient tuples begin at zero, except
for the Laurent expansion of j, which begins at minus one.
"""

from collections.abc import Iterator
from fractions import Fraction
from math import comb, gcd, isqrt


def _natural(n: int) -> None:
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")


def _equal(actual: object, expected: object, context: str) -> None:
    if actual != expected:
        raise ValueError(f"{context} failed ({actual} != {expected})")


def bernoulli(n: int) -> Fraction:
    """Compute B_n from the binomial recurrence with B_1 = -1/2."""
    _natural(n)
    values = [Fraction(1)]
    for m in range(1, n + 1):
        subtotal = sum(comb(m + 1, k) * value for k, value in enumerate(values))
        values.append(-subtotal / (m + 1))
    return values[n]


def eisenstein(weight: int, limit: int) -> tuple[Fraction, ...]:
    """Return normalized E_k for even k >= 4, including its constant 1."""
    _natural(limit)
    if type(weight) is not int or weight < 4 or weight % 2:
        raise ValueError("expected an even weight of at least four")
    scale = -2 * weight / bernoulli(weight)
    sums = [0] * (limit + 1)
    for divisor in range(1, limit + 1):
        term = divisor ** (weight - 1)
        for n in range(divisor, limit + 1, divisor):
            sums[n] += term
    return (Fraction(1),) + tuple(scale * value for value in sums[1:])


def _integral(weight: int, limit: int, scale: int = 1) -> tuple[int, ...]:
    terms = tuple(scale * value for value in eisenstein(weight, limit))
    if any(term.denominator != 1 for term in terms):
        raise ValueError(f"nonintegral coefficient in {scale} E_{weight}")
    return tuple(term.numerator for term in terms)


def delta_product(limit: int) -> tuple[int, ...]:
    """Expand q times the product of (1-q^m)^24 by binomial factors."""
    if type(limit) is not int or limit < 0:
        raise ValueError("invalid product degree")
    if limit == 0:
        return (0,)
    coefficients = [0, 1] + [0] * (limit - 1)
    factor = [(-1) ** k * comb(24, k) for k in range(25)]
    for m in range(1, limit):
        # Descending sources keep the input to this factor unchanged.
        for degree in range(limit - m, 0, -1):
            value = coefficients[degree]
            for k in range(1, min(24, (limit - degree) // m) + 1):
                coefficients[degree + k * m] += value * factor[k]
    return tuple(coefficients)


def delta_jacobi(limit: int) -> tuple[int, ...]:
    """Raise Jacobi's sparse triangular-number sum to the eighth power."""
    if type(limit) is not int or limit < 0:
        raise ValueError("invalid Jacobi degree")
    terms = []
    k = 0
    while k * (k + 1) // 2 < limit:
        terms.append((k * (k + 1) // 2, (2 * k + 1) if k % 2 == 0 else -(2 * k + 1)))
        k += 1
    power = [1] + [0] * limit
    for _ in range(8):
        result = [0] * limit
        for shift, multiplier in terms:
            for i in range(limit - shift):
                result[i + shift] += multiplier * power[i]
        power = result
    return (0, *power)


def _multiply(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    """Cauchy product through the shorter input's precision."""
    return tuple(
        sum(left[i] * right[n - i] for i in range(n + 1))
        for n in range(min(len(left), len(right)))
    )


def _quotient(cube: tuple[int, ...], tau: tuple[int, ...], limit: int) -> tuple[int, ...]:
    # q*j = E4^3 / (Delta/q). Read through tau(limit + 2).
    _equal(tau[:2], (0, 1), "simple normalized zero of Delta")
    shifted = []
    for n in range(limit + 2):
        tail = sum(shifted[i] * tau[n + 1 - i] for i in range(n))
        shifted.append(cube[n] - tail)
    result = tuple(shifted)
    _equal(_multiply(result, tau[1:]), cube[:limit + 2], "j times Delta")
    return result


def j_invariant(limit: int) -> tuple[int, ...]:
    """Return j from q^(-1) through q^limit by exact unit-series division."""
    if type(limit) is not int or limit < -1:
        raise ValueError("expected an integer degree of at least minus one")
    e4 = _integral(4, limit + 1)
    return _quotient(_multiply(_multiply(e4, e4), e4), delta_product(limit + 2), limit)


def partitions(limit: int) -> tuple[int, ...]:
    """Compute p(0) through p(limit) by Euler's pentagonal recurrence."""
    _natural(limit)
    values = [1]
    for n in range(1, limit + 1):
        count = 0
        k = 1
        while (lower := k * (3 * k - 1) // 2) <= n:
            sign = 1 if k % 2 else -1
            count += sign * values[n - lower]
            if lower + k <= n:
                count += sign * values[n - lower - k]
            k += 1
        values.append(count)
    return tuple(values)


def _partition_checks(values: tuple[int, ...]) -> tuple[int, ...]:
    # Independently count partitions with parts bounded by 'part'.
    counts = [1] + [0] * (len(values) - 1)
    for part in range(1, len(values)):
        for n in range(part, len(values)):
            counts[n] += counts[n - part]
    _equal(values, tuple(counts), "partition counts")
    for modulus, offset in ((5, 4), (7, 5), (11, 6)):
        for n in range(offset, len(values), modulus):
            _equal(values[n] % modulus, 0, f"p({n}) modulo {modulus}")
    witnesses = []
    for residue in range(13):
        for n in range(residue, len(values), 13):
            if values[n] % 13:
                witnesses.append(n)
                break
        else:
            raise ValueError(f"no counterexample in residue {residue} modulo 13")
    return tuple(witnesses)


def _hecke_checks(tau: tuple[int, ...]) -> None:
    _equal(len(tau), 281, "Hecke input length")
    for p in (2, 3, 5, 7):
        for n in range(1, 41):
            correction = p**11 * tau[n // p] if n % p == 0 else 0
            _equal(tau[p * n] + correction, tau[p] * tau[n], f"T_{p} at q^{n}")
    for m in range(1, 281):
        for n in range(1, 280 // m + 1):
            if gcd(m, n) == 1:
                _equal(tau[m * n], tau[m] * tau[n], f"coprime pair ({m}, {n})")
    for p in range(2, 38):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        if tau[p] ** 2 > 4 * p**11:
            raise ValueError(f"Deligne bound failed at {p}")
        # Every prime above 37 also has square above 280.
        power = p
        while p * power <= 280:
            predicted = tau[p] * tau[power] - p**11 * tau[power // p]
            _equal(tau[p * power], predicted, f"prime power {p * power}")
            power *= p


def series_fields() -> Iterator[tuple[str, int, int]]:
    """Check all finite identities before yielding any certificate fields."""
    tau = delta_product(280)
    _equal(tau, delta_jacobi(280), "independent Delta expansions")
    _hecke_checks(tau)

    _equal(bernoulli(12), Fraction(-691, 2730), "B_12")
    e4 = _integral(4, 60)
    e6 = _integral(6, 60)
    e8 = _integral(8, 60)
    e10 = _integral(10, 60)
    scaled = _integral(12, 60, 691)
    square = _multiply(e4, e4)
    _equal(square, e8, "E4 squared")
    _equal(_multiply(e4, e6), e10, "E4 times E6")
    cube = _multiply(square, e4)
    sixth = _multiply(e6, e6)
    for n in range(61):
        _equal(cube[n] - sixth[n], 1728 * tau[n], f"discriminant at q^{n}")
        _equal(441 * cube[n] + 250 * sixth[n], scaled[n], f"691 E12 at q^{n}")
        if n:
            sigma = sum(d**11 for d in range(1, n + 1) if n % d == 0)
            _equal(scaled[n], 65520 * sigma, f"normalized E12 at q^{n}")
            _equal((tau[n] - sigma) % 691, 0, f"tau({n}) modulo 691")

    j = _quotient(cube, tau, 40)
    _equal(j[:5], (1, 744, 196884, 21493760, 864299970), "initial j coefficients")
    _equal(j[2], 196883 + 1, "first dimension sum")
    _equal(j[3], 21296876 + 196883 + 1, "second dimension sum")
    counts = partitions(150)
    witnesses = _partition_checks(counts)

    for label, start, values in (
        ("E4", 0, e4),
        ("E6", 0, e6),
        ("E8", 0, e8[:41]),
        ("E10", 0, e10[:41]),
        ("691E12", 0, scaled),
        ("TAU", 1, tau[1:]),
        ("J", -1, j),
        ("P", 0, counts),
        ("W13", 0, witnesses),
    ):
        for index, value in enumerate(values, start):
            yield label, index, value
