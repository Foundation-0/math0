"""Build exact rational claims for the analytic comparisons."""

import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from build_polys import make, write

H = 10**55


def trig(t, odd):
    y = u = t if odd else H
    for i in range(2 + odd, 64, 2):
        u = -u * t * t // (i * (i - 1) * H**2)
        y += u
    return y


def kv(a):
    l, r = H, 3 * H // 2
    while r - l > 1:
        x = (l + r) // 2
        c = trig(x, 0)
        s = trig(x, 1)
        if s**3 * a[0] > a[1] * H * (s * H - x * c):
            l = x
        else:
            r = x
    t = 10**15 * l // H
    b = F(sum(a[1:]), a[0])
    cubed = F(3 * 89, 4 * 20) ** 2 * b * b * (b + 1) * F(H, c) ** 6
    l, r = 0, 100 * 10**9
    while r - l > 1:
        mid = (l + r) // 2
        if F(mid, 10**9) ** 3 < cubed:
            l = mid
        else:
            r = mid
    return dict(angle=t, constant=l)


def read(n):
    return json.loads(Path("results/" + n + ".json").read_text())


def main():
    tab = read("tables")
    ref = {k: make([[1, [int(F(z) * 10**20) for z in q]]]) for k, q in tab.items()}
    dr = read("directions")
    best = read("landau")["156"]
    refs = {**ref, "quartic": dr["quartic"], "new": dr["kv"]}
    bounds = {k: kv(v["coeff"]) for k, v in refs.items()}
    # Upper enclosures per term in a uniform Dedekind bound.
    ded = {}
    for key, v in [("disc", dr["disc"]), ("both", dr["kv"]), ("height", best)]:
        a = v["coeff"]
        diff = isqrt(a[1] * H**2) - isqrt(a[0] * H**2)
        c3 = sum(x * (40 + k) for k, x in enumerate(a)) * H**2 // (18 * diff**2) + 1
        c4 = 2 * sum(a) * H**2 // diff**2 + 1
        ded[key] = [v["floors"]["disc"] + 1, v["floors"]["height"] + 1, c3, c4]
    gl = {
        str(n): [
            (n * n * (best["floors"]["landau"] + 1) + 1) // 2,
            n * n * dr["shifts"]["floors"]["landau"] // 2,
        ]
        for n in (2, 3, 4, 5, 6, 8)
    }

    def ceiling(a, t):
        v = isqrt(a[1] * H * H) - isqrt(a[0] * H * H)
        return t * H * H // (2 * v * v) + 1

    dc = {}
    for h in (2, 3, 4, 6):
        a = dr[str(h)]["coeff"]
        w = sum(z * max(1, j) for j, z in enumerate(a))
        dc[str(h)] = [
            ceiling(a, t)
            for t in [
                10**9 * (sum(a[1:]) - sum(a[h::h])),
                10**9 * sum(a[1:]),
                2 * sum(a[2:]),
                4 * sum(a) + w,
            ]
        ]
    a = best["coeff"]
    w = sum(z * max(1, j) for j, z in enumerate(a))
    for n, v in gl.items():
        v.extend([ceiling(a, 10**9 * sum(a)), ceiling(a, 4 * sum(a) + int(n) ** 2 * w)])
    write(
        "comparisons",
        dict(
            mty=ref,
            kv=bounds,
            dedekind=ded,
            rankin=gl,
            dirichlet=dc,
            repulsion=["1/4", "1/100", "37/60"],
        ),
    )


if __name__ == "__main__":
    main()
