"""Exact untabled arithmetic for catalytic translation and interpolation.

An element is a canonical nonnegative integer in coefficient order, low first.
Only point and unpack change between digit indices and ring representatives.
"""

import json
from math import isqrt


def _binary_product(a, b, polynomial, limit):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & limit:
            a ^= polynomial
    return value


def _binary_gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a


def _polynomial(k):
    """First monic odd irreducible of degree k over the binary field."""
    limit = 1 << k
    for f in range(limit + 1, limit << 1, 2):
        z = 2
        for _ in range(k // 2):
            z = _binary_product(z, z, f, limit)
            if _binary_gcd(f, z ^ 2) != 1:
                break
        else:
            return f
    raise ArithmeticError("no irreducible polynomial")


class Ring:
    """Prime field or polynomial extension over integers modulo 2**w."""

    def __init__(self, base, degree):
        if type(base) is not int or type(degree) is not int or base < 2 or degree < 1:
            raise ValueError("base >= 2 and positive degree required")
        self.base = base
        self.degree = degree
        self.binary = (base & (base - 1)) == 0
        if self.binary:
            self.polynomial = _polynomial(degree)
            self.residue_size = 1 << degree
        else:
            if degree != 1 or any(base % d == 0 for d in range(2, isqrt(base) + 1)):
                raise ValueError("expected a power of two or an odd prime of degree one")
            self.polynomial = None
            self.residue_size = base
        self.size = base ** degree
        self.bits = (self.size - 1).bit_length()
        self.width = (base - 1).bit_length()
        self.units = self.size - self.size // self.residue_size
        if degree > 1 and base != 2:
            self.tail = self.point(self.polynomial ^ self.residue_size)

    def point(self, i):
        """Lift the i-th residue to its fixed representative."""
        if not 0 <= i < self.residue_size:
            raise ValueError("residue out of range")
        if self.base == 2 or self.degree == 1:
            return i
        x = 0
        for j in range(self.degree):
            x |= ((i >> j) & 1) << (self.width * j)
        return x

    def unpack(self, x):
        if not 0 <= x < self.size:
            raise ValueError("element out of range")
        if self.base == 2:
            return x
        if self.degree == 1 and x < self.residue_size:
            return x
        i = 0
        for j in range(self.degree):
            digit = x & (self.base - 1)
            if digit > 1:
                raise ValueError("outside representative set")
            i |= digit << j
            x >>= self.width
        return i

    def _combine(self, a, b, factor):
        # Independent coefficient reductions avoid cross-coefficient carries.
        mask, width = self.base - 1, self.width
        x = 0
        for j in range(self.degree):
            x |= ((a + factor * b) & mask) << (width * j)
            a >>= width
            b >>= width
        return x

    def add(self, a, b):
        if self.base == 2:
            return a ^ b
        if self.degree == 1:
            return (a + b) % self.base
        return self._combine(a, b, 1)

    def sub(self, a, b):
        if self.base == 2:
            return a ^ b
        if self.degree == 1:
            return (a - b) % self.base
        return self._combine(a, b, -1)

    def mul(self, a, b):
        if self.degree == 1:
            return (a * b) % self.base
        if b < 0:
            raise ValueError("negative operand")
        if self.base == 2:
            return _binary_product(a, b, self.polynomial, self.size)
        x = 0
        while b:
            x = self._combine(x, a, b & (self.base - 1))
            b >>= self.width
            high, low = divmod(a << self.width, self.size)
            a = self._combine(low, self.tail, -high)
        return x

    def inv(self, a):
        """Raise to the unit group order minus one, checking the result."""
        if not 0 <= a < self.size:
            raise ValueError("element out of range")
        if self.degree == 1:
            if not a or (self.binary and not a & 1):
                raise ZeroDivisionError("nonunit")
            return pow(a, -1, self.base)
        power, result, x = self.units - 1, 1, a
        while power:
            if power & 1:
                result = self.mul(result, x)
            x = self.mul(x, x)
            power >>= 1
        if self.mul(a, result) != 1:
            raise ZeroDivisionError("nonunit")
        return result


def _reference_product(ring, a, b):
    """Small-test oracle by full convolution followed by long division."""
    q, k = ring.base, ring.degree
    if k == 1:
        return (a * b) % q
    coeffs = [0] * (2 * k - 1)
    for i in range(k):
        for j in range(k):
            coeffs[i + j] += ((a // q**i) % q) * ((b // q**j) % q)
    for i in range(2 * k - 2, k - 1, -1):
        for j in range(k):
            coeffs[i - k + j] -= coeffs[i] * ((ring.polynomial >> j) & 1)
    return sum((coeffs[i] % q) * q**i for i in range(k))


def selftest():
    products = inverses = differences = 0
    for base, k in ((2, 1), (2, 3), (2, 6), (4, 1), (4, 3), (8, 2), (16, 1),
                    (3, 1), (5, 1), (17, 1), (31, 1)):
        r = Ring(base, k)
        for a in range(r.size):
            unit = False
            for b in range(r.size):
                ref = _reference_product(r, a, b)
                if r.mul(a, b) != ref or r.sub(r.add(a, b), b) != a:
                    raise ArithmeticError((base, k, a, b))
                unit |= ref == 1
                products += 1
            try:
                inverse = r.inv(a)
            except ZeroDivisionError:
                if unit:
                    raise ArithmeticError(("unit rejected", base, k, a)) from None
            else:
                if not unit or _reference_product(r, a, inverse) != 1:
                    raise ArithmeticError(("inverse", base, k, a))
                inverses += 1
        for i in range(r.residue_size):
            if r.unpack(r.point(i)) != i:
                raise ArithmeticError(("digit", i))
            for j in range(i):
                diff = r.sub(r.point(i), r.point(j))
                if r.mul(diff, r.inv(diff)) != 1:
                    raise ArithmeticError(("nonunit difference", i, j))
                differences += 1
    return dict(products=products, inverses=inverses, differences=differences)


if __name__ == "__main__":
    print(json.dumps(selftest(), sort_keys=True))
