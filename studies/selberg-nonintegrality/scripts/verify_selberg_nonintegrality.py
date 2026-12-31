#!/usr/bin/env python3
"""Independent exact checks for Henriksson's degree-25 local polynomial.

P_t(X) = 1 - tX + tX^24 - X^25 is the local factor of Henriksson's
Selberg-class counterexample family. The rational values probed below are
independent boundary experiments on this polynomial, not parameters
asserted by any global construction.
"""
from fractions import Fraction as F


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


# Ascending coefficient order. The empty list is the zero polynomial.
def trim(poly):
    result = list(poly)
    while result and result[-1] == 0:
        result.pop()
    return result


def add(left, right):
    result = [F(0)] * max(len(left), len(right))
    for poly in (left, right):
        for i, coefficient in enumerate(poly):
            result[i] += coefficient
    return trim(result)


def scale(poly, scalar):
    return trim([scalar * coefficient for coefficient in poly])


def multiply(left, right):
    if not left or not right:
        return []
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trim(result)


def evaluate(poly, x):
    result = F(0)
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def divide(dividend, divisor):
    remainder = trim(dividend)
    require(bool(divisor), "division by zero polynomial")
    quotient = [F(0)] * max(0, len(remainder) - len(divisor) + 1)
    while len(remainder) >= len(divisor):
        shift = len(remainder) - len(divisor)
        coefficient = remainder[-1] / divisor[-1]
        quotient[shift] = coefficient
        remainder = add(remainder, [F(0)] * shift + scale(divisor, -coefficient))
    return trim(quotient), remainder


def sturm(poly):
    derivative = trim([i * a for i, a in enumerate(poly) if i])
    sequence = [poly, derivative]
    while sequence[-1]:
        _, remainder = divide(sequence[-2], sequence[-1])
        if not remainder:
            break
        # Positive scaling preserves Sturm signs and controls coefficient growth.
        sequence.append(scale(remainder, -1 / abs(remainder[-1])))
    require(len(sequence[-1]) == 1, "Sturm input must be square-free")
    return sequence


def variations(sequence, point):
    signs = []
    for poly in sequence:
        value = evaluate(poly, point)
        if value:
            signs.append(1 if value > 0 else -1)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def p(t):
    result = [F(0)] * 26
    result[0], result[1], result[24], result[25] = F(1), -t, t, F(-1)
    return result


def q(t):
    return [F(1)] + [1 - t] * 23 + [F(1)]


def check_identity(t):
    factor = p(t)
    quotient = q(t)
    require(factor == multiply([F(1), F(-1)], quotient), f"factorization: {t}")
    require(factor == scale(factor[::-1], -1), f"anti-reciprocity: {t}")
    require(evaluate(quotient, F(0)) == 1, f"Q(0): {t}")
    require(evaluate(quotient, F(1)) == 25 - 23*t, f"Q(1): {t}")
    require(evaluate(quotient, F(-1)) == 1+t, f"Q(-1): {t}")


def reciprocal_reduction(t):
    # For y=x+x^-1, S_k(y)=x^k+x^-k and S_{k+1}=y*S_k-S_{k-1}.
    s = [[F(2)], [F(0), F(1)]]
    for _ in range(2, 13):
        s.append(add([F(0)] + s[-1], scale(s[-2], -1)))
    middle = [F(1)]
    for poly in s[1:12]:
        middle = add(middle, poly)
    reduced = add(s[12], scale(middle, 1-t))

    # Check the identity x^12 R(x+x^-1)=Q(x) in the ordinary polynomial ring.
    reconstructed = []
    power = [F(1)]
    for degree, coefficient in enumerate(reduced):
        reconstructed = add(reconstructed, [F(0)] * (12-degree) + scale(power, coefficient))
        power = multiply(power, [F(1), F(0), F(1)])
    require(reconstructed == q(t), f"reciprocal reduction: {t}")
    return reduced


def check_sturm(t, expected_inside, expected_boundary):
    reduced = reciprocal_reduction(t)
    boundary = 0
    for endpoint in (F(-2), F(2)):
        while evaluate(reduced, endpoint) == 0:
            reduced, remainder = divide(reduced, [-endpoint, F(1)])
            require(not remainder, f"endpoint deflation: {t}")
            boundary += 1
    sequence = sturm(reduced)
    left, right = (variations(sequence, x) for x in (F(-2), F(2)))
    inside = left - right
    require((inside, boundary) == (expected_inside, expected_boundary),
            f"Sturm count: {t}, got {inside} interior and {boundary} boundary")
    # Each interior y gives a conjugate pair on |x|=1; y=±2 gives a double
    # root at x=±1. P has one additional x=1 from its exact factorization.
    print(f"t={t}: Q(1)={evaluate(q(t), F(1))}, Sturm V(-2),V(2)=({left},{right}), "
          f"interior={inside}, boundary={boundary}, "
          f"P unit-circle roots (with multiplicity)={1+2*(inside+boundary)}")


def main():
    # Both sides of all five identities are affine in t, so the checks at
    # 0 and 1 certify the polynomial identities for every t.
    for t in (F(0), F(1)):
        check_identity(t)

    one_minus_x24 = [F(1)] + [F(0)] * 23 + [F(-1)]
    one_plus_x24 = [F(1)] + [F(0)] * 23 + [F(1)]
    require(p(F(-1)) == multiply([F(1), F(1)], one_minus_x24), "P(-1) factorization")
    require(p(F(0)) == [F(1)] + [F(0)] * 24 + [F(-1)], "P(0) factorization")
    require(p(F(1)) == multiply([F(1), F(-1)], one_plus_x24), "P(1) factorization")
    # Each P divides 1-x^k (including the repeated x=1 at t=-1? x=-1 is
    # repeated instead, since 24 is even). Check the root-of-unity assertion
    # by divisibility into (1-x^k)^2, which also accommodates multiplicities.
    for t, k in ((F(-1), 24), (F(0), 25), (F(1), 48)):
        unity = [F(1)] + [F(0)] * (k-1) + [F(-1)]
        _, remainder = divide(multiply(unity, unity), p(t))
        require(not remainder, f"root-of-unity certificate: {t}")

    samples = tuple(range(-20, -1)) + tuple(range(2, 21))
    for n in samples:
        t = F(n)
        check_identity(t)
        endpoint = F(-1 if n < 0 else 1)
        require(evaluate(q(t), F(0)) > 0 > evaluate(q(t), endpoint),
                f"strict IVT sign change: {n}")
    print(f"Exact affine identities, cyclotomic cases and {len(samples)} integer sign changes PASS")

    # Source seed and zero parameters; 1/10 is an independent strict-tail
    # sample. Then compare the requested rational probes to the true endpoint.
    for t, interior, boundary in (
        (F(-1), 11, 1), (F(0), 12, 0), (F(1), 12, 0),
        (F(1, 10), 12, 0), (F(13, 12), 12, 0),
        (F(25, 23), 11, 1), (F(12, 11), 11, 0),
    ):
        check_identity(t)
        check_sturm(t, interior, boundary)
    require(F(1) < F(13, 12) < F(25, 23) < F(12, 11) < F(2), "boundary ordering")
    require(evaluate(q(F(12, 11)), F(1)) == F(-1, 11), "12/11 sign")
    require(evaluate(q(F(13, 12)), F(1)) == F(1, 12), "13/12 sign")
    print("PASS: exact rational Sturm and non-integrality boundary checks")


if __name__ == "__main__":
    main()
