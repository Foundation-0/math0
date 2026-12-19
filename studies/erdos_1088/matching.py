"""Nonvanishing certificate for the scale equations in matching.md."""

from itertools import product
from math import factorial

P = 65537


def trim(coeffs):
    a = [c % P for c in coeffs]
    while a and not a[-1]:
        a.pop()
    return a


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def coprime(a, b):
    while b:
        a = a.copy()
        while len(a) >= len(b):
            q = a[-1] * pow(b[-1], -1, P)
            for i in range(1, len(b) + 1):
                a[-i] -= q * b[-i]
            a = trim(a)
        a, b = b, a
    return len(a) == 1


def interpolate(values):
    # Newton interpolation on consecutive integers starting at zero.
    out, term = [0] * len(values), [1]
    for k in range(len(values)):
        scale = values[0] * pow(factorial(k), -1, P)
        for i, x in enumerate(term):
            out[i] += scale * x
        term = multiply(term, [-k, 1])
        values = [y - x for x, y in zip(values, values[1:])]
    return trim(out)


def resultant(f, g):
    # Coefficients are in increasing powers of r. The first leading
    # coefficient never vanishes, the second polynomial can be padded.
    if len(f) == 2:
        c, b = f
        return sum(x * (-c)**i * b**(len(g)-1-i) for i, x in enumerate(g))
    c, b, a = f
    if len(g) == 2:
        h, e = g
        return a*h*h - b*e*h + c*e*e
    h, e, d = g
    return (a*h-c*d)**2 - (a*e-b*d)*(b*h-c*e)


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def evaluations(t, b):
    ell, c = 2+2*b, 5-20*b
    slope = [10*b, 8*b-2]
    p = [(t*t+u*t+c, 0, 0) for u in slope]
    q = [(c, u, 1) for u in slope]
    cross = [(t*t, -2*t, 1), (t*t, 2*b*t, 1)]
    common, left, right = [], [], []
    for i, j in product(range(2), repeat=2):
        f = (t+slope[i], 1) if i == j else sub(p[i], q[j])
        for entry in p + [q[1-j]]:
            for edge in cross:
                common.append(resultant(f, sub(entry, edge)))
        for row, side, last in (
            (left, (ell*t*t, 0, 0), ((1+2*b)*t, 1)),
            (right, (0, 0, ell), (t, 1+2*b)),
        ):
            for entry in p + q + [cross[0]]:
                row.append(resultant(f, sub(entry, side)))
            row.append(resultant(f, last))
    for i, j, delta in product(range(2), repeat=3):
        common.append(resultant(sub(p[i], cross[delta]), sub(q[j], cross[1-delta])))
    for i in range(2):
        fixed = 2*i-1
        common.extend([t-fixed, p[i][0]-(t-fixed)**2])
    return common, left, right


def certificate(b=7):
    rows = [evaluations(t, b) for t in range(5)]
    products = []
    for group, count in enumerate((36, 24, 24)):
        acc = [1]
        data = [row[group] for row in rows]
        if any(len(row) != count for row in data):
            raise AssertionError("missing pair case")
        for col in zip(*data, strict=True):
            acc = multiply(acc, interpolate(col))
        products.append(acc)
    u, v, w = products
    if tuple(map(len, products)) != (109, 67, 67):
        raise AssertionError("projection degree dropped")
    if v[:6] != [0]*6 or w[:6] != [0]*6:
        raise AssertionError("origin factors missing")
    if not coprime(u, [k*u[k] for k in range(1, len(u))]):
        raise AssertionError("multiple projected partner")
    if not coprime(v[6:], w[6:]):
        raise AssertionError("exceptional scales coincide")
    return products


if __name__ == "__main__":
    print(certificate())
