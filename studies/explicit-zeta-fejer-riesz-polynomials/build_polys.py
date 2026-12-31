"""Produce integer squared moduli, exact coefficient lists and bound certificates."""

import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from dual_search import S, solve
from factor import correlations, recover


def objectives(a):
    b = sum(a[1:])
    t, r = a[:2]
    v = 10**70
    diff = isqrt(r * v * v) - isqrt(t * v * v)

    def score(num):
        return num * v * v * 10**9 // diff**2

    def stech(num):
        return num * (5 * v - isqrt(5 * v * v)) * v * 10**8 // diff**2

    return dict(
        first=score(r),
        landau=score(b),
        height=stech(b),
        disc=stech(t + b),
        orders=[
            score(sum(z * (1 if k % h == 0 else 2) for k, z in enumerate(a[1:], 1))) // 2
            for h in (2, 3, 4, 6)
        ],
    )


def make(terms):
    a = [0] * len(terms[0][1])
    for g, q in terms:
        for i, v in enumerate(correlations(q)):
            a[i] += g * v * (2 if i else 1)
    if a[0] >= a[1] or min(a) < 0:
        raise ValueError("inadmissible")
    return dict(sos=terms, coeff=a, floors=objectives(a))


def search(d, r, order=0):
    w = [S if not order or k % order else S // 2 for k in range(2, d + 1)]
    a, _ = solve(d, int(S * F(r)), w)
    return make(recover(a))


def write(name, data):
    Path("results/" + name + ".json").write_text(json.dumps(data, indent=1) + "\n")


def main():
    ds = [20, 40, 60, 80, 100, 156]
    rows = {}
    for d, r in zip(ds, ["1.736756", "1.737458", "1.73750", "1.737530", "1.737528", "1.737544"]):
        rows[d] = search(d, r)
        print(d, rows[d]["floors"], flush=True)
    write("landau", rows)
    targets = {"kv": search(60, "1.7471"), "disc": search(60, "1.7541")}
    for h, r in zip((2, 3, 4, 6), ("1.7465", "1.7471", "1.7468", "1.7376")):
        targets[str(h)] = search(40, r, h)
    targets["pair"] = make([[1, [1, 2, 1]]])
    targets["shifts"] = make([[1, [1, 1, 1]]])
    targets["rational16"] = make(
        [[1, [4, -8, 2, 20, -9, -34, 27, 91, -27, -201, 32, 895, 1949, 2389, 1896, 949, 239]]]
    )
    targets["quartic"] = make([[1, [200, 450, 562, 450, 200]]])
    targets["kim126"] = make(
        [[1, json.loads(Path("results/kim126.json").read_text())], [558390045, [1] * 127]]
    )
    for key, entry in targets.items():
        print(key, entry["floors"], flush=True)
    write("directions", targets)


def fejer(d):
    # Approximate the first path eigenvector and shifted quadrature.
    B = 10**48
    arg = 3141592653589793238462643383279502884197169399375 // (d + 2)
    u = c = B
    for k in range(2, 64, 2):
        u = -u * arg * arg // (k * (k - 1) * B * B)
        c += u
    q = [B, 2 * c]
    for j in range(2, d + 1):
        q.append(2 * c * q[-1] // B - q[-2])
    p = make([[1, q]])
    m = []
    grid = [B, c]
    for i in range(2, d + 3):
        grid.append(max(-B, min(B, 2 * c * grid[-1] // B - grid[-2])))
    for i, x in enumerate(grid):
        mult = 1 if i in (0, d + 2) else 2
        if i % 2 == 1:
            w = mult * (B - x * B // c)
        else:
            # A small second measure makes higher moments strictly negative.
            w = mult * (B + ((B + 2 * x) if i else -(d - 1) * B) // (2 * d)) // 10**25
        if w > 0:
            m.append([x, w])
    p["measure"] = m
    return p


def first():
    write("first", {d: fejer(d) for d in [20, 40, 60, 80, 100, 156]})


if __name__ == "__main__":
    main()
    first()
