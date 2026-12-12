"""Produce exact witnesses for geometric and numerical limits."""

import struct
from fractions import Fraction as F
from math import comb


def powers(values):
    """Power coefficients from differences at the left endpoint."""
    n = len(values) - 1
    result = []
    while values:
        result.append(comb(n, len(result)) * values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def circle_obstruction(net):
    x, y = [powers(axis) for axis in zip(*net)]
    residual = [F(0)] * (2 * len(net) - 1)
    residual[0] = F(-1)
    for axis in x, y:
        for i, a in enumerate(axis):
            for j, b in enumerate(axis):
                residual[i + j] += a * b
    d = max(i for i, xy in enumerate(zip(x, y)) if any(xy))
    return dict(kind="polynomial", controls=[[str(v) for v in pt] for pt in net],
                degree=d, lead=[str(x[d]), str(y[d])],
                residual=list(map(str, residual)), top=str(residual[2 * d]))


def envelope(net, steps):
    polygons = []
    for _ in range(steps + 1):
        n = len(net) - 1
        largest = max(sum((x - 2*y + z)**2 for x, y, z in zip(a, b, c))
                      for a, b, c in zip(net, net[1:], net[2:]))
        polygons.append(dict(controls=[[str(v) for v in pt] for pt in net],
                             second2=str(largest), radius2=str(F(n*n, 64) * largest)))
        net = [net[0]] + [
            [F(i * a + (n+1-i) * b, n+1) for a, b in zip(net[i-1], net[i])]
            for i in range(1, n+1)
        ] + [net[-1]]
    return dict(kind="envelope", polygons=polygons)


def cubic(shape, a=F(1, 2)):
    # (z², z³ - h z) or (z, z³), with z = 2(t-a).
    h = F(1, 4) if shape == "loop" else F(0)
    z = -2*a
    x = [z, 2, 0, 0] if shape == "inflection" else [z*z, 4*z, 4, 0]
    y = [z**3 - h*z, 6*z*z - 2*h, 12*z, 8]

    def control(axis, i):
        return sum(axis[j] * F(comb(i, j), comb(3, j)) for j in range(i + 1))

    net = [[str(control(axis, i)) for axis in (x, y)] for i in range(4)]
    events = [F(1, 4), F(3, 4)] if shape == "loop" else [a]
    jets = []
    for t in events:
        z = 2*(t-a)
        dx = [z, 2, 0, 0] if shape == "inflection" else [z*z, 4*z, 8, 0]
        dy = [z**3 - h*z, 6*z*z - 2*h, 24*z, 48]
        jets.append([[str(i), str(j)] for i, j in zip(dx, dy)])
    # Count crossings of y=0 on controls and at t = 0, 1/3, 2/3, 1.
    def changes(values):
        signs = [v > 0 for v in values if v]
        return sum(i != j for i, j in zip(signs, signs[1:]))

    grid = [2*(F(i, 3)-a) for i in range(4)]
    variations = [changes(F(pt[1]) for pt in net), changes(z**3-h*z for z in grid)]
    return dict(kind=shape, controls=net, events=list(map(str, events)),
                jets=jets, variations=variations)


def binary32(n, k, alternating):
    """Use a binary32 store after each primitive operation, without contraction."""
    def f(x):
        return struct.unpack(">f", struct.pack(">f", x))[0]

    def bits(x):
        return struct.pack(">f", x).hex()

    t = 1 - F(1, 2**k)
    p = [(-1)**i if alternating else int(i == 0) for i in range(n+1)]
    exact = sum(c * t**j for j, c in enumerate(powers(p)))
    coefficients = []
    for j in range(n+1):
        value = 0
        for i in range(j + 1):
            matrix = (-1)**(j-i) * comb(n, j) * comb(j, i)
            value = f(value + f(f(matrix) * p[i]))
        coefficients.append(value)
    u = f(t)
    horner = 0
    for c in reversed(coefficients):
        horner = f(f(horner * u) + c)
    q = p
    while len(q) > 1:
        q = [f(f((1-u)*a) + f(u*b)) for a, b in zip(q, q[1:])]
    return dict(kind="binary32", controls=p, t=str(t), exact=str(exact),
                power_bits=list(map(bits, coefficients)), horner=bits(horner),
                casteljau=bits(q[0]), power_error=str(abs(exact - F(horner))),
                casteljau_error=str(abs(exact - F(q[0]))))


def records():
    yield envelope([(-1, 0), (0, 1), (1, 0)], 6)
    yield envelope([(0, 0), (1, 2), (2, 4)], 2)
    yield envelope([(2, 1, 3), (1, 0, 2), (4, -1, 5), (-2, 1, 1)], 4)
    yield circle_obstruction([(1, 0), (1, 1), (0, 1)])
    yield circle_obstruction([(F(i, 7), 1) for i in range(8)])
    yield circle_obstruction([(1, F((-1)**i, i+1)) for i in range(13)])
    yield circle_obstruction([(i % 4, (-1)**i) for i in range(22)])
    yield cubic("cusp")
    yield cubic("loop")
    for t in (F(1, 3), F(1, 2), F(2, 3)):
        yield cubic("inflection", t)
    yield binary32(24, 5, False)
    yield binary32(30, 4, False)
    yield binary32(24, 23, True)
    yield binary32(32, 24, True)
