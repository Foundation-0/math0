"""Exact enclosures for the two logarithm estimates and finite covers."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt

GRID = 10**42


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def down(x):
    return F((x * GRID) // 1, GRID)


class I:
    """Closed interval rounded outwards at every operation."""
    def __init__(self, lo, hi=None):
        if isinstance(lo, I):
            self.lo, self.hi = lo.lo, lo.hi
        else:
            self.lo = down(F(lo))
            self.hi = -down(-F(lo if hi is None else hi))
        check(self.lo <= self.hi, "empty interval")

    def __add__(self, y):
        y = I(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-I(y))

    def __rsub__(self, y):
        return I(y) + (-self)

    def __mul__(self, y):
        y = I(y)
        corners = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = I(y)
        check(y.lo > 0, "nonpositive denominator")
        return self * I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, y):
        return I(y) / self

    def __pow__(self, n):
        check(self.lo >= 0 and n >= 0, "positive powers only")
        return I(self.lo**n, self.hi**n)

    def __repr__(self):
        def decimal(n):
            a, b = divmod(n, 10**12)
            return f"{a}.{b:012d}"
        return "[" + decimal(self.lo * 10**12 // 1) + ", " + decimal(-(-self.hi * 10**12 // 1)) + "]"


def root(x):
    def floor_scaled(t):
        return isqrt(t.numerator * GRID**2 // t.denominator)
    return I(F(floor_scaled(x.lo), GRID), F(1 + floor_scaled(x.hi), GRID))


@lru_cache(None)
def reduced_log(x):
    check(1 <= x <= 2, "log range")
    z = (x-1)/(x+1)
    w = sum(2*z**j/j for j in range(1, 105, 2))
    return I(w, w + 2*z**105/(105*(1-z*z)))


@lru_cache(None)
def point_log(x):
    check(x > 0, "log domain")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    x /= F(2)**k
    if x < 1:
        k -= 1
        x *= 2
    return reduced_log(x) + k * reduced_log(F(2))


def log(x):
    x = I(x)
    return I(point_log(x.lo).lo, point_log(x.hi).hi)


def maximum(x, y):
    x, y = I(x), I(y)
    return I(max(x.lo, y.lo), max(x.hi, y.hi))


L, Y, D, Z, W = map(log, (12, 13, 4, 3, 145))
ROWS = (252, 234, 221, 211, 203, 197, 192, 188, 184, 181, 179)


def laurent_table(q):
    H = log(2*q/L) + F(38, 100)
    return {m: (Z + F(c, 10)*L*Y*maximum(H, m)**2)/(q*Y-D)
            for m, c in zip(range(10, 31, 2), ROWS)}


def bugeaud(q, constant, second=False):
    y, c = (W, 2) if second else (Y, 1)
    m = maximum(4*L, (log(q+1) + F(64, 100))/c)
    return constant * m**2 * y / (c*L**3*(q-D/y)) + (F(1, q) if second else 0)


def direct(q, Y=Y):
    # Laurent, Theorem 2, rho = 5, evaluated at the minimum log y.
    mu = F(14, 25)
    sigma = (1 + 2*mu - mu**2)/2
    lam = sigma*log(5)
    h = log(2*q*lam/(6*L)) + F(181, 100)
    t = h + log(5)
    H = t/lam
    r = root(1 + 1/(4*H**2))
    omega, theta = 2*(1+r), r+1/(2*H)
    P = 36*L*Y
    check(h.lo > max(lam.hi, log(2).hi/2) and P.lo > (lam**2).hi, "parameters")
    radical = (omega**2/9 + 8*lam*omega*root(root(omega*theta))/(3*root(P*H))
               + 4*(1/(6*L)+1/(6*Y))*lam*omega/(3*H))
    C = mu/(lam**3*sigma)*(omega/6 + root(radical)/2)**2
    Cp = root(C*sigma*omega*theta/(lam**3*mu))
    E = C*t**2*P + root(omega*theta)*t + log(Cp*t**2*P) + Z
    check(t.lo > 10 and log(Cp*t**2*P).lo > 1, "growth conditions")
    return E/(q*Y-D)


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def seam():
    for offset, q in ((1, 11285), (0, 11286)):
        def threshold(n):
            return log((n+offset)*L/Y) + F(64, 100)
        check(threshold(q).hi < (4*L).lo < (4*L).hi < threshold(q+1).lo, "switch")
        print("Bugeaud offset", offset, "crossing", q, q+1)
    check((log(2*18715/L)+F(38,100)).hi < 10 < (log(2*18716/L)+F(38,100)).lo, "H")
    check((log(226726090)+F(64,100)).hi < (8*L).lo and
          (log(226726091)+F(64,100)).lo > (8*L).hi, "large q crossing")
    check((F(536,10)*16*(Y/L-W/(2*L))).lo > 1, "c >= 2 absorbed")
    check((log(5*4326)/(4326*L)).hi < F(1, 1000), "dependent terms")
    check((5*log(2)-L-D/4326).lo > 0, "index bound")
    for q, expected in ((7369, 10), (50000, 10), (10**5, 12), (10**6, 14),
                        (10**8, 18), (10**12, 28)):
        rows = laurent_table(q)
        check(rows[expected].hi < min(x.lo for m, x in rows.items() if m != expected),
              ("Laurent optimum", q, rows))
        print("q", q, "best m", expected, "theta", rows[expected])
    for q in (7150, 7369):
        a = laurent_table(q)[10]
        for constant in (F(668, 10), F(536, 10)):
            values = [a+bugeaud(q, constant, b) for b in (False, True)]
            print("table q", q, "constant", constant, "sums", *values)
            if constant == F(536,10) or q == 7369:
                check(max(v.hi for v in values) < 1, "table sum")
            if q == 7369 and constant == F(668,10):
                check(F("0.999614744615") < values[0].lo and
                      values[0].hi < F("0.999614744617"), "original sum")
    for q in (4948, 4949, 5000, 7369):
        arch, pad = direct(q), bugeaud(q, F(536, 10))
        total = arch+pad
        print("direct q", q, "arch", arch, "adic", pad, "sum", total)
        if q == 4948:
            check(total.lo > 1, "lower comparison")
        else:
            check(total.hi < 1 and pad.lo > F(1, 100), "direct bound")
        if q == 7369:
            check(total.hi < F("0.712652"), "improvement")
    # Uniform comparison for 5+12^a and for the two interior gaps.
    check(Y.lo > 2 and log(6).hi < 2 and (log(5)-Z).hi < 1, "size bounds")
    check((5*log(2)-L-log(6)/4948).lo > 0, "dependent size with six terms")
    three = direct(4949) + Y/(4949*Y-D)
    check(three.hi < F("0.822"), "three terms")
    print("three terms q 4949 upper comparison", three)
    for q, upper in ((4949, "0.822"), (5000, "0.815")):
        scale = F(q, q-1)
        check((direct(q)*scale+F(1,2*q-2)).hi < F(upper), "five or six terms")
    check((bugeaud(5000,F(536,10))*F(5000,4999)).hi < F("0.178"), "interior")
    old = [q for q in range(7, 7369) if prime(q)]
    new = [q for q in old if q < 4949]
    check(len(old) == 934 and old[-1] == 7351 and prime(7369), "prime interval")
    print("remaining primes", len(new), "last", new[-1],
          "first removed", old[len(new)], "saved", len(old)-len(new))


def root_bound():
    """Bound the root using the isolated two lowest terms modulo 12^144."""
    modulus = 12**144
    phi = modulus // 3
    frontier = [q for q in range(4327, 4949) if prime(q)]
    check(len(frontier) == 71 and frontier[0] == 4327, "frontier")
    for q in frontier + [7369]:
        inv = pow(q, -1, phi)
        for c in range(1, 128):
            root = pow(1 + 12**c, inv, modulus)
            check(12**128 <= root and pow(root, q, modulus) == 1+12**c, (q, c))
    print("modular roots", (len(frontier)+1)*127, "minimum lower bound 12^128")
    for q in (4327, 7369):
        short = direct(q) + F(144, q-1)
        long = direct(q, 128*L) + bugeaud(q, F(536, 10))
        print("root bound q", q, "short", short, "long", long)
        check(max(short.hi, long.hi) < (1 if q == 4327 else F("0.636")), "root bound")
    left = [p for p in range(7,4327) if prime(p)]
    check(len(left) == 587 and left[-1] == 4297, "remaining exponent count")
    print("remaining prime rows", len(left), "last", left[-1], "saved", 934-len(left))


def covers():
    for k, M, primes, orders, counts in (
        (3, 18, [19, 37, 157, 1801, 80749], [6, 9, 3, 18, 9], [48, 102, 69, 36, 12]),
        (4, 8, [5, 13, 29, 89, 233], [4, 2, 4, 8, 8], [12]*5)):
        tests = []
        actual = []
        for p in primes:
            check(prime(p) and (p-1) % k == 0, p)
            actual.append(next(j for j in range(1,M+1) if pow(12,j,p)==1))
            tests.append(({pow(x,k,p) for x in range(p)}, [pow(12,i,p) for i in range(M)]))
        check(actual == orders and all(M % o == 0 for o in actual), actual)
        unique = [0]*len(primes)
        for a,b,c in product(range(M), repeat=3):
            bad = [i for i,(res, powers) in enumerate(tests)
                   if (1+powers[a]+powers[b]+powers[c]) % primes[i] not in res]
            check(bad, (k,a,b,c))
            if len(bad) == 1:
                unique[bad[0]] += 1
        check(unique == counts, unique)
        print("k", k, "orders", actual, "cells", M**3, "zero survivors, drop-one", unique)


if __name__ == "__main__":
    seam()
    root_bound()
    covers()
