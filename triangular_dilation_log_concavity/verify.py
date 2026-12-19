"""Exact tests of triangular dilation by direct polynomial multiplication."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm


def require(condition, context):
    if not condition:
        raise ValueError(context)


def weights_for_thresholds(pairs):
    # If t_i = w_i / (w_i - w_{i-1}), the requested local threshold
    # gives t_{i+1} = t_i + 1 - q_i/p_i, with w_{-1}=0 and t_0=1.
    # Construct the positive rational weights first and clear denominators once.
    half = [Fraction(1)]
    inverse_relative_gap = Fraction(1)
    for q, p in pairs:
        require(0 <= q < p, ("parameters", q, p))
        inverse_relative_gap += 1 - Fraction(q, p)
        half.append(half[-1] * inverse_relative_gap / (inverse_relative_gap - 1))

    scale = lcm(*(x.denominator for x in half)) * lcm(*(p for q, p in pairs))
    increasing = [int(x * scale) for x in half]
    require(all(x * scale == y for x, y in zip(half, increasing)), "integer scaling")
    require(0 < increasing[0] and all(
        a < b for a, b in zip(increasing, increasing[1:])
    ), ("strict increase", pairs))
    return increasing + increasing[-2::-1]


@cache
def triangle(m):
    # Count ordered pairs of monomials in (1 + x + ... + x^(m-1))^2.
    coefficients = [0] * (2 * m - 1)
    for a, b in product(range(m), repeat=2):
        coefficients[a + b] += 1
    return tuple(coefficients)


def dilate(weights, m):
    coefficients = [0] * ((len(weights) + 1) * m - 1)
    for i, weight in enumerate(weights):
        for j, count in enumerate(triangle(m)):
            coefficients[i * m + j] += weight * count
    return coefficients


def determinants(coefficients):
    padded = [0, *coefficients, 0]
    return [
        middle * middle - left * right
        for left, middle, right in zip(padded, padded[1:], padded[2:])
    ]


def check_case(pairs, weights, m):
    n = len(pairs)
    coefficients = dilate(weights, m)
    require(all(c > 0 for c in coefficients), ("positive coefficients", pairs, m))
    require(coefficients == coefficients[::-1], ("palindrome", pairs, m))
    delta = determinants(coefficients)
    require(all(d >= 0 for d in delta) == all(m * q <= p for q, p in pairs),
            ("global inequality", pairs, m))
    for k, (coefficient, determinant) in enumerate(zip(coefficients, delta)):
        # Compare the actual product to the linear interpolation at j=k-(m-1).
        i, r = divmod(k - (m - 1), m)
        left = weights[i] if 0 <= i < len(weights) else 0
        right = weights[i + 1] if 0 <= i + 1 < len(weights) else 0
        require(coefficient == (m - r) * left + r * right,
                ("interpolation", pairs, m, k))
        if r:
            require(determinant == (right - left) ** 2,
                    ("interior determinant", pairs, m, k))

    # The determinant at each of the n left knots must have its prescribed
    # sign and zero, independently of which knot first obstructs log-concavity.
    for i, (q, p) in enumerate(pairs):
        previous = weights[i - 1] if i else 0
        rise = weights[i] - previous
        next_rise = weights[i + 1] - weights[i]
        factor, remainder = divmod(rise * next_rise, p)
        require(remainder == 0 and factor > 0, ("positive integral factor", pairs, i))
        k = (i + 1) * m - 1
        expected = factor * (p - m * q)
        require(delta[k] == expected and delta[-k - 1] == expected,
                ("knot determinant", pairs, m, i))
    require(delta[(n + 1) * m - 1] > 0, ("central determinant", pairs, m))
    return all(d >= 0 for d in delta)


def parameter_vectors():
    single = [(q, p) for p in range(1, 13) for q in range(p)]
    small = [(q, p) for p in range(1, 8) for q in range(p)]
    varied = [(0, 1), (0, 5), (1, 2), (2, 3), (1, 5), (3, 8), (5, 12)]
    yield from product(single, repeat=1)
    yield from product(small, repeat=2)
    yield from product(varied, repeat=3)
    for n in range(4, 13):
        for start, stride in product(range(len(varied)), repeat=2):
            yield tuple(varied[(start + stride * i) % len(varied)] for i in range(n))
    # Include distant boundaries, non-reduced ratios, and large exact integers.
    big = 10 ** 40
    yield ((1, 73),)
    yield ((3, 179), (0, 11), (5, 300))
    yield ((big, 7 * big), (2 * big, 19 * big + 1), (0, big))
    yield ((big - 1, big), (big, big + 1))
    yield ((0, big),) * 16
    yield ((1, 2), (0, 1), (9, 90), (17, 24)) * 4


def negative_controls():
    # Explicit palindromes with known failures. These exercise the determinant
    # test independently of the generated families, including a nonintegral
    # boundary and an increasing input that already fails at m=1.
    examples = [
        ((1, 3, 1), 3, 0, -1),
        ((1, 4, 1), 2, 0, -1),
        ((2, 5, 2), 4, 0, -2),
        ((1, 2, 5, 2, 1), 1, 1, -1),
    ]
    for weights, m, i, expected in examples:
        delta = determinants(dilate(weights, m))
        require(delta[(i + 1) * m - 1] == expected and min(delta) < 0,
                ("negative control", weights, m, i))
    return len(examples)


def main():
    families = cases = sharp = unbounded = rejected = 0
    for pairs in parameter_vectors():
        weights = weights_for_thresholds(pairs)
        floors = [p // q for q, p in pairs if q]
        dilations = set(range(1, 13)) | {17, 25}
        for bound in floors:
            dilations.update((max(1, bound - 1), bound, bound + 1))
        if not floors:
            dilations.add(61)
        findings = {}
        for m in sorted(dilations):
            findings[m] = check_case(pairs, weights, m)
            cases += 1
            rejected += not findings[m]
        if floors:
            bound = min(floors)
            require(findings[bound] and not findings[bound + 1],
                    ("sharp boundary", pairs, bound))
            sharp += 1
        else:
            require(all(findings.values()), ("unbounded threshold", pairs))
            unbounded += 1
        families += 1
    controls = negative_controls()
    print(f"{families} threshold vectors, {cases} exact coefficient cases, "
          f"{sharp} sharp boundaries, {unbounded} unbounded vectors, "
          f"{rejected} rejected dilations, {controls} negative controls: passed")


if __name__ == "__main__":
    main()
