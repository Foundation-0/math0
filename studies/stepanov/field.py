"""Odd finite fields. Store a + b u as a + p b with u² a nonsquare."""

from math import comb, isqrt


class Field:
    def __init__(self, p, quadratic=False):
        if type(p) is not int or p < 3 or any(p % n == 0 for n in range(2, isqrt(p) + 1)):
            raise ValueError("expected an odd prime")
        self.p = p
        self.q = p * p if quadratic else p
        self.d = None
        if quadratic:
            self.d = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) == p - 1)

    def _check(self, x):
        if type(x) is not int or not 0 <= x < self.q:
            raise ValueError("noncanonical field element")

    def add(self, x, y):
        self._check(x)
        self._check(y)
        p = self.p
        return (x + y) % p + p * ((x // p + y // p) % p)

    def neg(self, x):
        self._check(x)
        p = self.p
        return (-x) % p + p * (-(x // p) % p)

    def mul(self, x, y):
        self._check(x)
        self._check(y)
        p = self.p
        if self.d is None:
            return x * y % p
        b, a = divmod(x, p)
        d, c = divmod(y, p)
        return (a * c + self.d * b * d) % p + p * ((a * d + b * c) % p)

    def power(self, x, n):
        self._check(x)
        if type(n) is not int:
            raise ValueError("expected integer exponent")
        if n < 0:
            return self.power(self.inv(x), -n)
        result = 1
        while n:
            if n & 1:
                result = self.mul(result, x)
            x = self.mul(x, x)
            n >>= 1
        return result

    def inv(self, x):
        self._check(x)
        if x == 0:
            raise ZeroDivisionError("zero has no multiplicative inverse")
        return self.power(x, self.q - 2)

    def hasse(self, coeffs, m):
        """Return [T^m] f(X+T), coefficients in increasing degree order."""
        if type(m) is not int or m < 0:
            raise ValueError("expected nonnegative Hasse order")
        return [self.mul(coeffs[i], comb(i, m) % self.p)
                for i in range(m, len(coeffs))] or [0]
