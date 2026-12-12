"""Horner and Clenshaw with separately rounded operations and exact replay."""

from fractions import Fraction as Q
from struct import pack, unpack

from .explicit import coefficients
from .identities import clenshaw
from .poly import reject, require, value
from .recurrence import family


def quantize(x, precision):
    """Nearest p-bit normal dyadic, ties to even. Guard the finite exponent range."""
    if not x:
        return Q(0)
    num, den = abs(x.numerator), x.denominator
    exponent = num.bit_length() - den.bit_length()
    if Q(num, den) < Q(2)**exponent:
        exponent -= 1
    quantum = Q(2)**(exponent + 1 - precision)
    result = round(x / quantum) * quantum
    emax = {24: 127, 53: 1023}[precision]
    require(Q(2)**(1-emax) <= abs(result) < Q(2)**(emax+1), "outside normal range")
    return result


def rounded_series(poly, x, rnd):
    # The input and coefficients are rounded first. No fused operations.
    x = rnd(x)
    horner = 0
    for c in reversed(poly):
        horner = rnd(rnd(horner*x) + rnd(c))
    # For T_n only b_n has a nonzero source term.
    b1, b2 = 1, 0
    for _ in range(len(poly)-2):
        b1, b2 = rnd(rnd(2*x*b1) - b2), b1
    return horner, rnd(rnd(x*b1) - b2)


def conversion_errors(poly, p):
    """At x=1 isolate coefficient conversion from rounding in each partial sum."""
    errors = []
    total = 0
    for k in reversed(range(len(poly))):
        c = quantize(poly[k], p)
        if c != poly[k]:
            errors.append(dict(power=k, integer=poly[k], rounded=c))
        total += c
        require(quantize(total, p) == total, "inexact endpoint partial sum")
    return errors


def endpoint(n, p, h, b):
    threshold, failure = {24: (38, 131073), 53: (81, 4294967297)}[p]
    require(b == 1, "Clenshaw endpoint")
    require(h == (failure if n == threshold else 1), "Horner endpoint")


def compare(poly, x, precision):
    fmt = {24: "f", 53: "d"}[precision]

    def via_float(z):
        return unpack(fmt, pack(fmt, z))[0]

    result = rounded_series(poly, x, lambda z: quantize(z, precision))
    machine = rounded_series(poly, x, via_float)
    require(result == machine, "dyadic and machine results disagree")
    return result


def records():
    rows = family("T", 81)
    for p, stop in ((24, 38), (53, 81)):
        for n in range(1, stop+1):
            poly = coefficients("T", n)
            require(rows[n] == poly and all(c.denominator == 1 for c in poly),
                    "nonintegral or incorrect power basis")
            poly = tuple(map(int, poly))
            largest = max(map(abs, poly))
            if 24 <= n <= 36:
                require(2**24 < largest < 2**53, "coefficient bounds")
            series = (0,)*n + (1,)
            require(value(poly, 1) == clenshaw(series, 1) == 1,
                    "integer endpoint")
            h, b = compare(poly, 1, p)
            endpoint(n, p, h, b)
            changes = conversion_errors(poly, p)
            require(len(changes) == int(n == stop), "coefficient precision")
            require(h-1 == sum(r["rounded"]-r["integer"] for r in changes),
                    "unexplained endpoint error")
            yield dict(n=n, precision=p, x=1, peak=largest, exact=1,
                       horner=h, clenshaw=b, conversions=changes)
            if 24 <= n <= 36 or (p == 53 and n == 51):
                x = 1 - Q(1, 2**p)
                exact = value(poly, x)
                require(exact == clenshaw(series, x) and abs(exact) <= 1,
                        "rational predecessor")
                h, b = compare(poly, x, p)
                require(abs(b-exact) < abs(h-exact), "Clenshaw predecessor")
                if (p, n) in ((24, 36), (53, 51)):
                    require(abs(h-exact) > 100, "missing catastrophic drift")
                yield dict(n=n, precision=p, x=x, peak=largest, exact=exact,
                           horner=h, clenshaw=b)


def mutations():
    count = 0
    for p, stop in ((24, 38), (53, 81)):
        for n, h, b in ((24, 101, 1), (36, 1, -1), (stop, 1, 1)):
            count += reject(endpoint, n, p, h, b)
        count += reject(conversion_errors, (1, 2**p), p)
        # Halfway cases with even and odd lower neighbours.
        for sign in (-1, 1):
            for i, expected in ((1, 0), (3, 4)):
                require(quantize(sign*(2**p+i), p) == sign*(2**p+expected),
                        "tie rounding")
    return count
