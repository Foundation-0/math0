"""Independent fixed-point checks of the radix-twelve gap inequalities.

A pair of integers encloses a real number in units of 10^-38. Logarithms
use a positive Mercator series. A Newton lift gives the small-index test.
No data files or other programs are required.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import isqrt

S = 10**38


def ensure(ok, context):
    if not ok:
        raise ValueError(context)


def ceildiv(a, b):
    return -((-a) // b)


class Bound:
    def __init__(self, a, b):
        ensure(type(a) is int and type(b) is int and a <= b, (a, b))
        self.a, self.b = a, b

    def __add__(self, rhs):
        r = number(rhs)
        return Bound(self.a + r.a, self.b + r.b)

    __radd__ = __add__

    def __sub__(self, rhs):
        r = number(rhs)
        return Bound(self.a - r.b, self.b - r.a)

    def __rsub__(self, lhs):
        return number(lhs) - self

    def __mul__(self, rhs):
        r = number(rhs)
        ensure(min(self.a, r.a) >= 0, "negative product input")
        return Bound(self.a*r.a // S, ceildiv(self.b*r.b, S))

    __rmul__ = __mul__

    def __truediv__(self, rhs):
        r = number(rhs)
        ensure(self.a >= 0 and r.a > 0, "quotient domain")
        return Bound(self.a*S // r.b, ceildiv(self.b*S, r.a))

    def __rtruediv__(self, lhs):
        return number(lhs) / self

    def __lt__(self, rhs):
        return self.b < number(rhs).a

    def __str__(self):
        u = S // 10**12
        def fmt(k):
            return f"{k // 10**12}.{k % 10**12:012d}"
        return f"[{fmt(self.a // u)}, {fmt(ceildiv(self.b, u))}]"


def number(x):
    if isinstance(x, Bound):
        return x
    r = Fraction(x) * S
    return Bound(r.numerator // r.denominator, ceildiv(r.numerator, r.denominator))


def sqrt_interval(y):
    return Bound(isqrt(y.a*S), isqrt(y.b*S) + 1)


def greater(x, y):
    x, y = number(x), number(y)
    return Bound(max(x.a, y.a), max(x.b, y.b))


def mercator(u, v):
    # -log(1-u/v) through degree 150, tail <= 2^-150 < 1/S.
    ensure(0 <= 2*u <= v and S < 2**150, "log series domain")
    low, high = 0, 0
    for j in range(150, 0, -1):
        low = u*(low + S//j) // v
        high = ceildiv(u*(high + ceildiv(S, j)), v)
    return Bound(low, high + 1)


LOG2 = mercator(1, 2)


def ln(x):
    def endpoint(k):
        ensure(k >= S, "log argument below 1")
        n = (k // S).bit_length() - 1
        return n*LOG2 + mercator(k - (S << n), k)
    z = number(x)
    return Bound(endpoint(z.a).a, endpoint(z.b).b)


L, Y, D, Z, W = map(ln, [12, 13, 4, 3, 145])
MU = number("0.56")
SIGMA = 1 - (1 - MU)*(1 - MU)/2
LAM = SIGMA*ln(5)
ADIC = number("53.6")


def upper(q, x=Y):
    # Laurent, Theorem 2, degree 1. The radicand here incorporates
    # the outer factor 1/2 under the square root.
    a, b = 6*L, 6*x
    h = ln(q*LAM/(3*L)) + number("1.81")
    H = h/LAM + 1/SIGMA
    t = H*LAM
    ensure(LAM < h and LOG2/2 < h and LAM*LAM < a*b, "Laurent parameters")
    half = 1/(2*H)
    r = sqrt_interval(1 + half*half)
    o, e = 2 + 2*r, r + half
    v = sqrt_interval(o*e)
    rad = (o*o/36 + 2*LAM*o*sqrt_interval(v)/(3*sqrt_interval(a*b*H))
           + (a+b)*LAM*o/(3*a*b*H))
    z = o/6 + sqrt_interval(rad)
    cube = LAM*LAM*LAM
    c = MU*z*z/(cube*SIGMA)
    cp = sqrt_interval(c*SIGMA*o*e/(cube*MU))
    p = a*b*t*t
    j = ln(cp*p)
    ensure(number(10) < t and number(1) < j, "monotonicity")
    return (p*c + v*t + j + Z)/(q*x-D)


def lower(q, constant=ADIC, index=1):
    # For the two historical branches, the active term is 4*index*L.
    height = Y if index == 1 else W
    base = index*L
    m = greater(ln(q+1) + number("0.64"), 4*base)
    main = constant*m*m*height*height/(base*base*base*(q*height-D))
    return main if index == 1 else main + number(1)/q


def bracket(x, floor12):
    step = S // 10**12
    ensure(floor12*step <= x.a <= x.b <= (floor12+1)*step, (floor12, str(x)))


def crossings_and_table():
    def cross(f, cutoff, n):
        ensure(f(n) < cutoff and cutoff < f(n+1), ("crossing", n))

    for shift in (0, 1):
        cross(lambda q: ln((q+shift)*L/Y) + number("0.64"), 4*L, 11286-shift)
    cross(lambda q: ln(q) + number("0.64"), 8*L, 226726090)
    cross(lambda q: ln(2*q/L) + number("0.38"), number(10), 18715)
    rows = "25.2 23.4 22.1 21.1 20.3 19.7 19.2 18.8 18.4 18.1 17.9".split()
    for q, m in [(7150, 10), (7369, 10), (50000, 10), (100000, 12),
                 (1000000, 14), (10**8, 18), (10**12, 28)]:
        costs = {}
        for i, coeff in enumerate(rows):
            k = 10 + 2*i
            f = greater(k, ln(2*q/L) + number("0.38"))
            costs[k] = (number(coeff)*f*f*L*Y + Z)/(q*Y-D)
        ensure(all(costs[m] < costs[k] for k in costs if k != m), (q, m))
        if q in (7150, 7369):
            for factor in ("66.8", "53.6"):
                s, t = (costs[m] + lower(q, number(factor), i) for i in (1, 2))
                if q == 7369:
                    bracket(s, 999614744615 if factor == "66.8" else 970028766738)
                if factor == "53.6" or q == 7369:
                    ensure(greater(s, t) < 1, "table comparison")
                print("Corollary 2", q, factor, s, t)
    print("All switches and eleven Laurent rows checked.")


def endpoints():
    ensure(number(1) < 8*ADIC*(2*Y-W)/L, "floor loss")
    ensure(L + ln(6)/4326 < 5*LOG2, "index size")
    ensure(ln(5*4326)/(4326*L) < number("0.001"), "dependent case")
    ensure(number(2) < Y and ln(6) < 2 and ln(5)-Z < 1, "larger sums")
    for q, al, bl, total in (
            (4948, 821075181429, 178925087812, 1000000269242),
            (4949, 820939840511, 178888930077, 999828770588),
            (5000, 814101917970, 177064065731, 991165983702),
            (7369, 592514157624, 120137001075, 712651158700)):
        a, b = upper(q), lower(q)
        bracket(a, al)
        bracket(b, bl)
        bracket(a+b, total)
        print("Four terms", q, a, b, a+b)
    three = upper(4949) + 1/(4949-D/Y)
    bracket(three, 821141923603)
    print("Three terms", 4949, three)
    for q, cap in [(4949, "0.822"), (5000, "0.815")]:
        ensure((q*upper(q)+number("0.5"))/(q-1) < number(cap), "large upper gap")
    ensure(5000*lower(5000)/4999 < number("0.178"), "large lower gap")
    for q, al, bl, total, sl in (
            (4327, 794118157762, 204607167795, 998725325557, 949141870932),
            (7369, 515639701927, 120137001075, 635776703003, 612058131565)):
        a, b = upper(q, 128*L), lower(q)
        short = upper(q) + number(144)/(q-1)
        bracket(a, al)
        bracket(b, bl)
        bracket(a+b, total)
        bracket(short, sl)
        ensure(number("0.002") < b and greater(a+b, short) < 1, "extended bound")
        print("Four terms, b >= 144", q, a, b, a+b)
        print("Four terms, b < 144", q, short)


def prime_sieve():
    primes = set(range(2, 80750))
    for d in range(2, 285):
        if d in primes:
            primes.difference_update(range(d*d, 80750, d))
    return primes


def small_covers(primes):
    for k, period, orders, dropped in [
            (3, 18, {19: 6, 37: 9, 157: 3, 1801: 18, 80749: 9}, [48, 102, 69, 36, 12]),
            (4, 8, {5: 4, 13: 2, 29: 4, 89: 8, 233: 8}, [12]*5)]:
        tables = {}
        for p, expected in orders.items():
            ensure(p in primes and (p-1) % k == 0, p)
            powers = [1]
            for _ in range(1, period+1):
                powers.append(12*powers[-1] % p)
            ensure(powers.index(1, 1) == expected and powers[-1] == 1, p)
            tables[p] = powers
        counts = dict.fromkeys(orders, 0)
        for i, j, h in combinations_with_replacement(range(period), 3):
            misses = []
            for p, seq in tables.items():
                value = seq[i] + seq[j] + seq[h] + 1
                if pow(value, (p-1)//k, p) > 1:
                    misses.append(p)
            ensure(misses, (k, i, j, h))
            if len(misses) == 1:
                counts[misses[0]] += {1: 1, 2: 3, 3: 6}[len({i, j, h})]
        ensure(list(counts.values()) == dropped, counts)
        print("Power", k, "orders", *orders.values(), "deletion counts", *dropped)


def height_checks(primes):
    candidates = sorted(p for p in primes if 7 <= p < 7369)
    ensure(len(candidates) == 934 and candidates[-1] == 7351 and 7369 in primes, "prime list")
    bridge = [q for q in candidates if 4327 <= q < 4949]
    ensure(candidates.index(4951) == 658 and bridge[-1] == 4943, "prime split")
    ensure(len(bridge) == 71 and bridge[0] == 4327, "newly covered primes")
    modulus = 12**144
    limit = 12**128
    for q in bridge + [7369]:
        # The root starts at 1 modulo 12^c. The derivative is a unit.
        # A Newton correction doubles the number of known radix digits.
        for c in range(1, 128):
            target = 1 + 12**c
            z, m = 1, target-1
            while m < modulus:
                m = min(m*m, modulus)
                v = pow(z, q-1, m)
                z = (z + (target - z*v)*pow(q*v, -1, m)) % m
            ensure(limit <= z < modulus and pow(z, q, modulus) == target, (q, c))
    print("Additional primes", len(bridge), bridge[0], bridge[-1],
          "remaining", 658-len(bridge), "Newton checks including 7369", 127*(len(bridge)+1))


if __name__ == "__main__":
    crossings_and_table()
    endpoints()
    prime_set = prime_sieve()
    small_covers(prime_set)
    height_checks(prime_set)
