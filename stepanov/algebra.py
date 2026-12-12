"""Small finite fields, Hasse coefficients and exact echelon elimination."""

from functools import lru_cache
from math import comb, isqrt, prod


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


class Field:
    """Base-p digits represent coefficients of 1, z, ... with z^r = modulus(z)."""

    def __init__(self, p, modulus=(0,)):
        check(2 <= p <= 257 and all(p % i for i in range(2, isqrt(p) + 1)), "characteristic")
        r = len(modulus)
        check(1 <= r <= 8 and p**r <= 257, "field size")
        check(all(0 <= c < p for c in modulus) and (r != 1 or modulus[0] == 0), "modulus")
        self.p, self.q, self.modulus = p, p**r, tuple(modulus)
        self.elements = range(self.q)
        digits = [[a // p**i % p for i in range(r)] for a in self.elements]

        def pack(v):
            return sum((c % p) * p**i for i, c in enumerate(v))

        def multiply(a, b):
            v = [0] * (2*r - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    v[i+j] += x*y
            for k in range(2*r-2, r-1, -1):
                for j, c in enumerate(modulus):
                    v[k-r+j] += (v[k] % p) * c
            return pack(v[:r])

        if r == 1:
            self.add = [[(a+b) % p for b in self.elements] for a in self.elements]
            self.mul = [[a*b % p for b in self.elements] for a in self.elements]
        else:
            self.add = [[pack([x+y for x, y in zip(a, b)]) for b in digits] for a in digits]
            self.mul = [[multiply(a, b) for b in digits] for a in digits]
        self.neg = [row.index(0) for row in self.add]
        # In a finite commutative quotient, inverses of all nonzero residues
        # certify irreducibility, including for non-squarefree moduli.
        check(all(1 in row for row in self.mul[1:]), "reducible modulus")
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

    def power(self, a, n):
        if n < 0:
            check(a != 0, "division by zero")
            a, n = self.inv[a], -n
        value = 1
        while n:
            if n & 1:
                value = self.mul[value][a]
            a, n = self.mul[a][a], n >> 1
        return value

    def trace(self, a):
        out = 0
        for _ in self.modulus:
            out, a = self.add[out][a], self.power(a, self.p)
        return out


@lru_cache(maxsize=16)
def field(p, modulus):
    return Field(p, modulus)


def hasse_weight(exponent, index, p):
    """Coefficient of T^index in (1+T)^exponent, in the prime subfield."""
    return prod(comb(a, k) for a, k in zip(exponent, index, strict=True)) % p


def axpy(F, target, scalar, source):
    """Sparse target += scalar * source over F."""
    scale, add = F.mul[scalar], F.add
    for i, a in source.items():
        value = add[target.get(i, 0)][scale[a]]
        if value:
            target[i] = value
        else:
            target.pop(i, None)


def dependency(columns, F):
    """First column dependence, tracking its expression in the original basis."""
    pivots = {}
    for i, column in enumerate(columns):
        expression = {i: 1}
        while column:
            k = max(column)
            if k not in pivots:
                scale = F.mul[F.inv[column[k]]]
                pivots[k] = ({j: scale[a] for j, a in column.items()},
                             {j: scale[a] for j, a in expression.items()})
                break
            factor = F.neg[column[k]]
            basis, lift = pivots[k]
            axpy(F, column, factor, basis)
            axpy(F, expression, factor, lift)
        else:
            return expression
    return None


def nullvector(rows, width, field):
    """Dense input adapter for interpolation on finite point sets."""
    columns = [{} for _ in range(width)]
    for i, row in enumerate(rows):
        check(len(row) == width, "matrix shape")
        for j, a in enumerate(row):
            if a:
                columns[j][i] = a
    kernel = dependency(columns, field)
    if kernel is not None:
        return [kernel.get(j, 0) for j in range(width)]
    return None


class Poly:
    """Sparse F[X,X^-1,Y]. Ordinary bivariate polynomials have i >= 0."""

    def __init__(self, F, data):
        self.F = F
        self.data = {ij: a for ij, a in data.items() if a}

    def __add__(self, other):
        check(self.F is other.F, "field mismatch")
        terms = self.data.copy()
        axpy(self.F, terms, 1, other.data)
        return Poly(self.F, terms)

    def __sub__(self, other):
        return self + other.shift(0, 0, self.F.neg[1])

    def shift(self, i=0, j=0, scale=1):
        table = self.F.mul[scale]
        return Poly(self.F, {(a+i, b+j): table[c] for (a, b), c in self.data.items()})

    def __mul__(self, other):
        check(self.F is other.F, "field mismatch")
        out = {}
        for (i, j), c in self.data.items():
            axpy(self.F, out, c, {(a+i, b+j): v for (a, b), v in other.data.items()})
        return Poly(self.F, out)

    def __pow__(self, k):
        check(k >= 0, "negative polynomial power")
        value, base = Poly(self.F, {(0, 0): 1}), self
        while k:
            if k & 1:
                value = value * base
            k >>= 1
            if k:
                base = base * base
        return value

    def frobenius(self, power):
        """power must be a power of p."""
        return Poly(self.F, {(i*power, j*power): self.F.power(c, power)
                             for (i, j), c in self.data.items()})

    def hasse(self, k, l=0):
        """D_X^(k) D_Y^(l), including the Laurent binomial convention."""
        F = self.F
        out = {}
        for (i, j), a in self.data.items():
            if i < 0:
                b = (-1)**k * hasse_weight((k-i-1, j), (k, l), F.p)
            else:
                b = hasse_weight((i, j), (k, l), F.p)
            out[i-k, j-l] = F.mul[a][b % F.p]
        return Poly(F, out)

    def evaluate(self, x, y=0):
        F, value = self.F, 0
        for (i, j), c in self.data.items():
            term = F.mul[F.power(x, i)][F.power(y, j)]
            value = F.add[value][F.mul[c][term]]
        return value

    def remainder(self, divisor):
        """Remainder in F[X] by long division."""
        F = self.F
        out = self.data.copy()
        d = max(divisor.data)[0]
        inv = F.inv[divisor.data[d, 0]]
        while out and (n := max(out)[0]) >= d:
            c = F.neg[F.mul[out[n, 0]][inv]]
            axpy(F, out, c, divisor.shift(n-d).data)
        return Poly(F, out)
