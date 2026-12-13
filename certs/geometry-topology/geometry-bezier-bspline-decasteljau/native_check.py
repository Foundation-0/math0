"""Independent unbounded arithmetic for every integer emitted by the C engine."""

from fractions import Fraction as Q
from math import comb
import subprocess


def bernstein(net, t):
    n = len(net) - 1
    return sum(comb(n, i) * v * t**i * (1-t)**(n-i) for i, v in enumerate(net))


def pieces(p):
    # One simple knot at 1/3. Extract two Bézier segments explicitly,
    # independently of both the native Cox basis and its de Boor oracle.
    a = Q(2*p[1]+p[2], 3)
    b = Q(2*p[2]+p[3], 3)
    c = (2*a+b)/3
    return [
        (p[:2], p[1:3]),
        ([p[0], p[1], a], [a, p[2], p[3]]),
        ([p[0], p[1], a, c], [c, b, p[3], p[4]]),
    ]


def expected():
    state = 17
    for q in range(1, 97):
        net = []
        for _ in range(5):
            state = (1664525 * state + 1013904223) % (1 << 32)
            net.append(state % 27 - 13)
        segments = pieces(net)
        for j in range(q+1):
            t = Q(j, q)
            row = [4*q**4 * bernstein(net[:4], t)] * 3
            x, y, w = [q*q*bernstein(axis, t) for axis in ((1, 1, 0), (0, 1, 2), (1, 1, 2))]
            row.extend((x, y, w, x*x+y*y, w*w))
            right = 3*t >= 1
            local = (3*t-1)/2 if right else 3*t
            splines = [12*(12*q)**p * bernstein(pair[right], local)
                       for p, pair in enumerate(segments, 1)]
            row.extend(splines)
            row.extend(splines[p-1] for p in (1, 1, 2, 2, 2, 3, 3, 3))
            if any(x.denominator != 1 or not -(1 << 63) <= x < 1 << 63 for x in row):
                raise ValueError(f"nonintegral or out-of-range reference at {j}/{q}")
            yield [int(x) for x in row]


def check(program):
    result = subprocess.run([program, "--dump"], check=True, stdout=subprocess.PIPE)
    words = 0
    for i, (line, reference) in enumerate(zip(result.stdout.splitlines(), expected(), strict=True)):
        if list(map(int, line.split())) != reference:
            raise ValueError(f"native mismatch on row {i}")
        words += len(reference)
    if words != 90288:
        raise ValueError("incomplete native comparison")
    print(f"independent rational cross-check passed for {words} native values")
