"""Finite residue, correlation and cyclotomic witnesses."""

import cmath
import json
from math import isqrt, tau


def isotropic(p, cross):
    """Count nonzero zeros of x² + cross·xy + y² over the prime field."""
    return sum((x*x + cross*x*y + y*y) % p == 0
               for x in range(p) for y in range(p) if x or y)


def length_test(length):
    p = next(d for d in (3, 7, 11) if length % d == 0)
    # At the least order at 1, the leading coefficients must be isotropic.
    count = isotropic(p, 0)
    if count:
        raise ValueError("The leading coefficient test does not exclude this length")
    sums = []
    for a in range(isqrt(length) + 1):
        b = isqrt(2*length - a*a)
        if a*a + b*b == 2*length:
            sums.append([a, b])
    return [length, p, sums, count]


def fft(row):
    """Unpadded radix-two transform for the diagnostic only."""
    if len(row) == 1:
        return row
    even, odd = fft(row[::2]), fft(row[1::2])
    products = [v * cmath.exp(-1j*tau*j/len(row)) for j, v in enumerate(odd)]
    return [e + sign*t for sign in (1, -1) for e, t in zip(even, products)]


def alias():
    a = [1, -1, -1, -1, -1, -1, -1, 1]
    b = [1, -1, -1, 1, 1, -1, 1, -1]
    lags = [sum(x*y for row in (a, b) for x, y in zip(row, row[k:]))
            for k in range(1, len(a))]
    energy = sum(c*c for c in lags)
    if energy == 0 or any(x + y for x, y in zip(lags, reversed(lags))):
        raise ValueError("Expected a periodic pair with an aperiodic defect")
    error = max(abs(abs(x)**2 + abs(y)**2 - 2*len(a))
                for x, y in zip(fft(a), fft(b)))
    return dict(a=a, b=b, lags=lags, energy=energy, fft_pass=error < 1e-12)


def gram():
    # The phase exponents of the second row are 0 and q/2 + 1.
    q = 1 << 56
    exponent = q//2 + 1
    degree = q//2
    reduced = {}
    for k in (0, exponent):
        quotient, power = divmod(k, degree)
        reduced[power] = reduced.get(power, 0) + (-1)**quotient
    if reduced != {0: 1, 1: -1}:
        raise ValueError("Expected 1 − X after reduction")
    # Norm of 1 − ζ is Φ_q(1), where Φ_q(X) = X^(q/2) + 1.
    norm = 1**degree + 1
    residual = abs(1 + cmath.exp(1j*tau*(exponent / q)))
    return dict(q=q, exponent=exponent, remainder=[reduced[0], reduced[1]],
                norm=norm, binary64_pass=residual <= 2**-50)


def eisenstein():
    n, q = 15, 3
    norm = n**n
    unit, v5 = norm, 0
    while unit % 5 == 0:
        unit //= 5
        v5 += 1
    count = isotropic(5, -1)
    if count or v5 % 2 == 0:
        raise ValueError("The determinant norm test is inconclusive")
    return dict(n=n, q=q, norm=norm, v5=v5, isotropic=count)


if __name__ == "__main__":
    rows = [length_test(n) for n in (6, 14, 18, 22, 24, 28, 30)]
    certificate = dict(lengths=rows, alias=alias(), gram=gram(), eisenstein=eisenstein())
    print(json.dumps(certificate, separators=(",", ":")))
