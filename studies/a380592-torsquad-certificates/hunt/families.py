"""Specialize Sutherland's X1 charts, plus rational families with extra torsion."""

from fractions import Fraction as F
from math import isqrt


class K:
    def __init__(self, a=0, b=0):
        self.a, self.b = (a.a, a.b) if isinstance(a, K) else (F(a), F(b))

    def __add__(self, z):
        z = K(z)
        return K(self.a + z.a, self.b + z.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return z + (-self)

    def __mul__(self, z):
        z = K(z)
        return K(self.a * z.a + self.d * self.b * z.b, self.a * z.b + self.b * z.a)

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = K(z)
        d = z.a * z.a - self.d * z.b * z.b
        return self * K(z.a / d, -z.b / d)

    def __rtruediv__(self, z):
        return K(z) / self

    def __pow__(self, i):
        if i < 0:
            return (1 / self) ** (-i)
        if i == 0:
            return K(1)
        if i == 1:
            return self
        t = self ** (i // 2)
        return t * t if i % 2 == 0 else t * t * self

    def __eq__(self, z):
        z = K(z)
        return self.a == z.a and self.b == z.b

    def dump(self):
        def val(i):
            return int(i) if i.denominator == 1 else str(i)

        return [val(self.a), val(self.b)] if self.b else val(self.a)


def radical(t):
    """sqrt of a nonsquare small rational. Reset the active field."""
    t = F(t)
    n = abs(t.numerator * t.denominator)
    if not n or (t > 0 and isqrt(n) ** 2 == n):
        raise ZeroDivisionError("degenerate field")
    g = 1
    p = 2
    while p * p <= n:
        while n % (p * p) == 0:
            n //= p * p
            g *= p
        p += 1
    K.d = n if t > 0 else -n
    return K(0, F(g, t.denominator))


def tate(r, s):
    a = K(1 + s - r * s)
    b = K(r * s * (1 - r))
    return [a, b, b, K(0), K(0)]


def cyclic(m, x):
    x = F(x)
    b, c = {
        11: (x * x + 1, x),
        13: (x**3 + x**2 + 1, -(x**2) - x),
        14: (x * x + x, x),
        15: (x * x + x + 1, x * x),
        16: (x**3 + x * x - x + 1, x * x),
        18: (x**3 - 2 * x * x + 3 * x + 1, 2 * x),
    }[m]
    if m == 15 and x < 0:
        y = x
        x = (-y + radical(y * y - 4 * y * (y + 1) ** 2)) / (2 * (y + 1))
    else:
        y = (radical(b * b - 4 * c) - b) / 2
    if m == 11:
        r, s = x * y + 1, 1 - x
    if m == 13:
        r, s = 1 - x * y, 1 - x * y / (y + 1)
    if m == 14:
        r, s = 1 - (x + y) / ((y + 1) * (x + y + 1)), (1 - x) / (y + 1)
    if m == 15:
        r, s = 1 + (x * y + y * y) / (x * x * (x + y + 1)), 1 + y / (x * (x + 1))
    if m == 16:
        r, s = (x * x - x * y + y * y + y) / (x * x + x - y - 1), (x - y) / (x + 1)
    if m == 18:
        r, s = (
            (x * x - x * y - 3 * x + 1) / ((x - 1) ** 2 * (x * y + 1)),
            (x * x - 2 * x - y) / (x * x - x * y - 3 * x - y * y - 2 * y),
        )
    return tate(r, s), [(0, 0)], [m]


def row(m, x):
    x = F(x)
    a, tor, orders = cyclic(m, x) if m >= 11 and m <= 18 else extra(m, x)
    return dict(
        id=f"hunt-{m}-{x}",
        d=K.d,
        a=[t.dump() for t in a],
        orders=orders,
        torsion=[[K(t).dump() for t in p] for p in tor],
        points=[],
        rank=0,
        source=f"hunt/families.py m={m} parameter={x}",
    )


def add(E, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a, b, c, d, e = E
    x, y = map(K, P)
    z, t = map(K, Q)
    if x == z:
        if t + y + a * x + c == 0:
            return None
        l = (3 * x * x + 2 * b * x + d - a * y) / (2 * y + a * x + c)
    else:
        l = (t - y) / (z - x)
    u = l * l + a * l - b - x - z
    return u, l * (x - u) - y - a * u - c


def centered(E, m):
    a, b, c, d, e = E
    P = None
    for i in range(m // 2):
        P = add(E, P, (0, 0))
    if P is None:
        raise ZeroDivisionError("collapsed generator")
    h = P[0]
    A = 3 * h + b + a * a / 4
    B = 3 * h * h + 2 * h * b + a * (a * h + c) / 2 + d
    return h, A, B


def norm(z):
    return z.a * z.a - z.d * z.b * z.b


def sqrat(q):
    if q < 0:
        return None
    x = isqrt(q.numerator)
    y = isqrt(q.denominator)
    if x * x == q.numerator and y * y == q.denominator:
        return F(x, y)


def sq(z):
    z = K(z)
    if not z.b:
        r = sqrat(z.a)
        t = sqrat(z.a / z.d)
        if r is not None:
            return K(r)
        if t is not None:
            return K(0, t)
        return None
    n = sqrat(norm(z))
    if n is not None:
        for s in [n, -n]:
            r = sqrat((z.a + s) / 2)
            if r:
                return K(r, z.b / (2 * r))
    return None


def lift(E, x):
    a, b, c, d, e = E
    L = a * x + c
    r = sq(x * (x * (x + b) + d) + e + L * L / 4)
    if r is None:
        raise ZeroDivisionError("not a square")
    return (x, r - L / 2)


def extra(m, x):
    x = F(x)
    if m == 44:
        K.d = -1
        a, b, c = 2 * x, 1 + x * x, 1 - x * x
        E = list(map(K, [0, a * a + b * b, 0, a * a * b * b, 0]))
        return E, [lift(E, a * b), lift(E, K(-a * a, a * c))], [4, 4]
    if m == 36:
        K.d = -3
        t = -(3 * x - 2) * (3 * x * x + 4) / (9 * (x - 2) ** 3)
        E = tate(1 + t, 1)
        u = (
            -12
            * (x - 2) ** 2
            * (3 * x * x - 6 * x + 4)
            * (3 * x * x + 4)
            / (81 * (x - 2) ** 6)
        )
        return E, [lift(E, u), (0, 0)], [3, 6]
    if m == 210:
        r, s = -x * x / (x * x - 3 * x + 1), x
    elif m == 212:
        r, s = (2 * x * x - 2 * x + 1) / x, (3 * x * x - 3 * x + 1) / (x * x)
    else:
        raise ValueError(m)
    K.d = -1
    E = tate(r, s)
    h, A, B = centered(E, m % 100)
    u = h + (-A + radical((A * A - 4 * B).a)) / 2
    return E, [lift(E, u), (0, 0)], [2, m % 100]
