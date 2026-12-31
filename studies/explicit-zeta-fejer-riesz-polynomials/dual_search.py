"""Find covering families of rational linear lower bounds for Landau's functional."""

import json
import subprocess
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

S = 1 << 50


def solve(d, first, weights=None, tol=1000):
    if weights is None:
        weights = [S] * (d - 1)
    data = " ".join(map(str, [d, first, tol] + weights)) + "\n"
    raw = subprocess.check_output(["./exchange"], input=data.encode()).splitlines()
    a = [S, first] + list(map(int, raw[1].split()))
    m = [list(map(int, r.split())) for r in raw[2:-1]]
    return a, m


def kernel(d):
    q = [((j + 1) * (d + 1 - j)) ** 2 for j in range(d + 1)]
    return [sum(u * v for u, v in zip(q, q[j:])) for j in range(d + 1)]


def moments(d, m):
    b = [0] * (d + 1)
    for x, w in m:
        p, h = S * S, x * S
        for k in range(d + 1):
            b[k] += p * w
            p, h = h, ((2 * x * h) >> 50) - p
    return b


@lru_cache(None)
def line(degree, r):
    if degree:
        d = degree
        z = [1] * (d + 1)
    else:
        delta = abs(r - F("1.73752"))
        d = (
            40
            if delta > F(".014")
            else 80
            if delta > F(".004")
            else 160
            if delta > F(".001")
            else 240
            if delta > F(".00055")
            else 540
        )
        z = kernel(d)
    first = r * S * z[1] // z[0]
    costs = [min(100 * S, S * z[0] // v) for v in z[2:]]
    a, m = solve(d, first, costs, 20000 if degree else 80000)
    b = moments(d, m)
    cap = 2 + max(u * w // (z[0] * S * S) for u, w in zip(b[2:], z[2:]))
    mass = sum(w for x, w in m)
    tilt = sum(w * x for x, w in m)
    slope = 1 - F(tilt * z[1], S * cap * z[0])
    return slope, -F(mass, cap), dict(d=d, cap=cap, atoms=m)


def positive(t, v, r):
    a, b, _ = t
    h = a * r + b - v * (1 + r)
    return h >= 0 or h * h <= 4 * v * v * r


def cover(degree, v):
    unit = 10**11
    goal = F("1.73752" if degree != 20 else "1.73677")
    lines = [(F(1), F(0), None)]

    def reach(t, l):
        h = unit * 2 + 1
        while h > l + 1:
            k = (l + h) // 2
            if positive(t, v, F(k, unit)):
                l = k
            else:
                h = k
        return l

    l = unit
    res = []
    while l < 2 * unit:
        r = F(l, unit)
        for t in lines:
            if positive(t, v, r) and reach(t, l) > l:
                break
        else:
            if r < goal:
                sample = (goal + r) / 2
            else:
                sample = min(2 * r - goal, F("1.89"))
            for j in range(18):
                t = line(degree, sample)
                lines.append(t)
                if positive(t, v, r) and reach(t, l) > l:
                    break
                sample = (sample + r) / 2
            else:
                raise ValueError(("lower bound too high", degree, l))
        hi = reach(t, l)
        print(degree, l, hi, t[2]["d"] if t[2] else 0, flush=True)
        res.append([hi, t[2]])
        l = hi
    return dict(degree=degree, bound=str(v), segments=res)


goals = {
    0: "34.48812",
    20: "34.492475",
    40: "34.48845",
    60: "34.48822",
    80: "34.48819",
    100: "34.48818",
    156: "34.488145",
}
if __name__ == "__main__":
    for k in map(int, sys.argv[1:]) if sys.argv[1:] else goals:
        Path("results/dual_" + str(k) + ".json").write_text(
            json.dumps(cover(k, F(goals[k]))) + "\n"
        )
