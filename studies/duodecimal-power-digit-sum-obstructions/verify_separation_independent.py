"""Interior separation for sums five and six in base twelve.

Inputs are the outward upper endpoints for sums of the two gap ratios
in the four-term calculation. The short-gap endpoint includes 144/(q-1).
The long-gap endpoint uses log y >= 128 log 12 in the upper gap only.
At 5000 the unrestricted bound applies. The extra primes below 5000
are checked by lifting roots one ordinary base-twelve digit at a time.
"""
from fractions import Fraction
from math import isqrt


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def enclose_log(x):
    # Sum 2 atanh(z) through z^31. The remaining odd denominators
    # are at least 33, so a geometric tail gives the upper endpoint.
    z = (x - 1) / (x + 1)
    require(isinstance(z, Fraction) and 0 < z < 1, "logarithm argument")
    partial = sum(2 * z**i / i for i in range(1, 33, 2))
    return partial, partial + 2 * z**33 / (33 * (1 - z*z))


def verify_logarithms():
    require(enclose_log(Fraction(13))[0] > Fraction(5, 2), "lower height")
    require(enclose_log(Fraction(6))[1] < 2, "size of log 6")
    require(enclose_log(Fraction(3, 2))[1] < Fraction(41, 100), "change of D")
    require(enclose_log(Fraction(5, 3))[1] < Fraction(52, 100), "change of Z")
    require(enclose_log(Fraction(12))[1] + Fraction(2, 4326)
            < 5 * enclose_log(Fraction(2))[0], "dependent exponent")
    require(enclose_log(Fraction(12))[0] > Fraction(12, 5), "radix")
    # log(5*4326) < 15 log 2, used in the dependent case.
    require(5 * 4326 < 2**15 and 15 * enclose_log(Fraction(2))[1]
            < Fraction(4326, 1000) * enclose_log(Fraction(12))[0], "dependent gap")
    require(Fraction(1, 4326) + Fraction(1, 1000)
            < Fraction(1, 500), "dependent total")
    print("Height, logarithm changes and dependent case checked.")


def lift(q, c):
    target = 1 + 12**c
    power = target - 1
    root = 1
    # root = 1 mod 12, so the derivative is q mod 12.
    digits = {q * d % 12: d for d in range(12)}
    require(len(digits) == 12, ("nonunit derivative", q))
    for _ in range(c, 144):
        residual = (target - pow(root, q, 12 * power)) % (12 * power)
        digit, rem = divmod(residual, power)
        require(rem == 0, ("invalid prefix", q, c, power))
        root += digits[digit] * power
        power *= 12
    require(12**128 <= root < power == 12**144, ("height", q, c))
    require(pow(root, q, power) == target, ("incorrect lift", q, c))


def verify_roots():
    extra = [n for n in range(4949, 5000)
             if all(n % f for f in range(2, isqrt(n) + 1))]
    require(extra == [4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999],
            "additional prime list")
    for q in extra + [7369]:
        for c in range(1, 128):
            lift(q, c)
    print("Additional prime exponents", *extra)
    print("Digit lifts", len(extra) * 127, "additional and 127 at 7369")


def verify_comparisons():
    # Each row records a bound for the sum A + max(B,1/500) or
    # A + 144/(q-1), in units of 10^-12, followed by a gap target
    # in thousandths. The lower gap on the dependent branch, and
    # the short-gap summand, can be left unchanged or scaled up.
    rows = (
        (4327, "short", 949141870933, 50),
        (4327, "long", 998725325558, 1),
        (5000, "unrestricted", 991165983703, 8),
        (7369, "short", 612058131566, 387),
        (7369, "long", 635776703004, 364),
    )
    for q, case, endpoint, target in rows:
        # The decrease in any denominator qX-D is log(3/2).
        # The common lower bound for the new denominator is 5q/2-2.
        # Only the upper-gap numerator grows, by log(5/3).
        denominator = Fraction(5*q, 2) - 2
        factor = 1 + Fraction(41, 100) / denominator
        offset = Fraction(52, 100) / denominator
        outer = Fraction(endpoint, 10**12) * factor + offset
        gap = 1 - outer
        require(gap > Fraction(target, 1000), (q, case, gap))
        print(q, case, "interior gap exceeds", gap * 10**12 // 1, "/ 10^12")


if __name__ == "__main__":
    verify_logarithms()
    verify_roots()
    verify_comparisons()
