"""Order towers with binary inner layers by their exact double-logarithm cells."""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil, inf, isinf, pow as binary_pow
from sys import float_info


def sign(x, y):
    return (x > y) - (x < y)


@dataclass(frozen=True)
class Tower:
    """Outer base, total height, inner exponent and its first layer's factor.

    Starting at t, perform h-1 binary exponentiations, multiplying only the
    first result by m. Raise the outer base to the result. At height two
    m must be one. Thus log2(log2(value)) lies in [cell, cell+1).
    """

    base: int
    height: int
    top_expr: int
    factor: int = 1

    def __post_init__(self):
        if not all(type(x) is int for x in self.fields()):
            raise ValueError("integer parameters required")
        if self.base not in (2, 3) or not 2 <= self.height <= 6 or self.top_expr < 0:
            raise ValueError("unsupported tower")
        if self.factor not in (1, 3) or (self.factor != 1 and self.height == 2):
            raise ValueError("unsupported factor")

    def fields(self):
        return self.base, self.height, self.top_expr, self.factor

    def cell(self):
        return self.height - 2, self.top_expr, self.factor


def _against_integer(layers, t, m, value):
    """Compare the exact cell with a scalar. Each step shrinks the scalar."""
    if layers == 0:
        return sign(t, value)
    scale = m if layers == 1 else 1
    if value < scale:
        return 1
    k = (value // scale).bit_length() - 1
    sub = _against_integer(layers - 1, t, m, k)
    return sub or sign(scale << k, value)


def _cells(left, right):
    i, t, m = left
    j, u, r = right
    if i == 0:
        return -_against_integer(j, u, r, t)
    if j == 0:
        return _against_integer(i, t, m, u)
    if i == j == 1:
        # 2^(t+1) < 3*2^t < 2^(t+2). The second key breaks a tied floor.
        return sign((t + (m == 3), m), (u + (r == 3), r))
    if i == 1:
        order = -_against_integer(j - 1, u, r, t + (m == 3))
        return order or int(m == 3)
    if j == 1:
        return -_cells(right, left)
    return _cells((i - 1, t, m), (j - 1, u, r))


def cmp_tower(left, right):
    # If cells differ the larger outer exponent is at least twice the
    # smaller one. Hence even 3^E < 2^(2E). Equal cells fix E exactly.
    return _cells(left.cell(), right.cell()) or sign(left.base, right.base)


def cutoff(delta):
    if type(delta) is not Fraction or delta <= 0:
        raise ValueError("positive rational increment required")
    eta = delta / (1 + 2 * delta)
    return Tower(3, 4, 50 * ceil(64000 / eta), 3)


def hierarchy(n, source):
    if type(n) is not int or n < 1 or source not in (0, 1):
        raise ValueError("invalid reciprocal index")
    return (Tower(2, 3, 12 * (n - source) + 90),
            cutoff(Fraction(1, n)) if source else Tower(3, 4, 3200000 * n, 3),
            Tower(2, 6, 10**15 * (n + source)))


def traps():
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("binary64 required for the negative control")

    def power(x, y):
        try:
            return binary_pow(x, y)
        except OverflowError:
            # Python raises on finite overflowing arguments. Emulate the
            # IEEE result here and exercise real libm return values in C.
            return inf

    a = power(2, power(2, power(2, 102)))
    b = power(3, power(2, power(power(2, power(power(2, 64000), 50)), 3)))
    c = 10**15
    for _ in range(6):
        c = power(2, c)
    if not (a == b == c and isinf(a) and a > 0 and not a < b):
        raise ValueError("floating trap missing")
    # 2^e vanishes mod 2^64 for e >= 64. The exponent of 3 in the
    # middle tower is a multiple of phi(2^64) = 2^63.
    modulus = 1 << 64
    residues = [pow(2, 64, modulus), pow(3, 1 << 63, modulus), pow(2, 64, modulus)]
    if residues != [0, 1, 0]:
        raise ValueError("residue trap missing")
    return {"binary64": ["+Inf"] * 3, "residues": residues, "wrap_63": 1 << 63}


def verify():
    # Independent enumeration on the small subdomain where direct evaluation
    # is safe. Include ties with different heights and reversed height order.
    small = []
    for h, limit in ((2, 10), (3, 3), (4, 1), (5, 0)):
        for t in range(limit + 1):
            for m in ((1,) if h == 2 else (1, 3)):
                for b in (2, 3):
                    e = m << t
                    for _ in range(h - 2):
                        if e > 12:
                            break
                        e = 1 << e
                    else:
                        small.append((Tower(b, h, t, m), b**e))
    for a, x in small:
        for b, y in small:
            if cmp_tower(a, b) != sign(x, y):
                raise ValueError((a, b))
    for n in (1, 2, 6, 2**64, 10**100):
        for source in (0, 1):
            a, b, c = hierarchy(n, source)
            if not (cmp_tower(a, b) < 0 and cmp_tower(b, c) < 0 and
                    _against_integer(*a.cell(), 1 << (102 - 12 * source)) >= 0):
                raise ValueError("hierarchy")
    # Ceiling boundaries on both sides of an integral value.
    if [cutoff(Fraction(64000 * 17, x)).top_expr for x in (16, 17, 18)] != [
            50 * 128001, 50 * 128001, 50 * 128002]:
        raise ValueError("cutoff ceiling")
    return {"direct_pairs": len(small)**2, "traps": traps(),
            "at_one": {label: [x.fields() for x in hierarchy(1, s)]
                       for s, label in enumerate(("normalised", "source"))}}
