"""Exact simplex search for integral distance bounds. Write the certificate stream."""

import json
from fractions import Fraction as F
from math import comb as C, perm as P, factorial, lcm, gcd
from pathlib import Path


def solve(rows):
    m = len(rows)
    n = len(rows[0]) - 1
    a = [
        [F(-v) for v in row[1:]] + [F(i == j) for j in range(m)] + [F(row[0])]
        for i, row in enumerate(rows)
    ]
    a.append([F(-1)] * n + [F(0)] * m + [F(1)])
    B = list(range(n, n + m))
    while True:
        c = min(range(len(a[-1]) - 1), key=a[-1].__getitem__)
        c = None if a[-1][c] >= 0 else c
        if c is None:
            return a[-1][-1], [(i + 1, x) for i, x in enumerate(a[-1][n:-1]) if x]
        r = min(
            (row[-1] / row[c], B[i], i) for i, row in enumerate(a[:-1]) if row[c] > 0
        )[2]
        B[r] = c
        v = a[r][c]
        a[r] = [u / v for u in a[r]]
        for i, row in enumerate(a):
            if i != r and row[c]:
                f = row[c]
                a[i] = [u - f * v for u, v in zip(row, a[r])]


def J(n, w, k, x):
    return sum(
        (-1) ** j * C(k, j) * P(x, k - j) * P(n - 2 * w + x, k - j) * P(w - x, j) ** 2
        for j in range(k + 1)
    )


def K(n, q, k, t):
    return sum(
        (-1) ** j * C(t, j) * C(n - t, k - j) * (q - 1) ** (k - j) for j in range(k + 1)
    )


def cwlp(n, d, w):
    return [
        [J(n, w, k, x) for x in [w, *range(w - d // 2 + 1)]] for k in range(1, w + 1)
    ]


def qlp(n, d, q):
    return [[K(n, q, k, x) for x in [0, *range(d, n + 1)]] for k in range(1, n + 1)]


def trial(q, n, d, w, m):
    # The variables are the mean counts at positive distances, or at
    # off-diagonal intersections. The omitted diagonal has mass one.
    rr = cwlp(n, d, w) if w else qlp(n, d, q)
    odd = q == 2 and not w and m % 2 == 1
    if odd:
        rr = [[m * m * z - C(n, k) for z in row] for k, row in enumerate(rr, 1)]
    xs = [w, *range(w - d // 2 + 1)] if w else [n, *range(n - d, -1, -1)]
    cuts = []
    for r in range(1, (w or n) + 1):
        cells = C(n, r) if w else C(n, r) * q**r
        uses = C(w or n, r)
        t = m * uses // cells
        if not t:
            break
        rhs = (2 * t + 1) * m * uses - cells * t * (t + 1)
        cuts.append([m * m * C(x, r) - rhs for x in xs])
    val, u = solve(rr + cuts)
    if val >= m:
        return None
    # Convert the dual into the ordered-coordinate convention.
    weights = {}
    for k, y in u:
        if k > len(rr):
            r = k - len(rr)
            weights[-r] = y * m * m / factorial(r)
        else:
            weights[k] = y * (m * m if odd else 1) / (1 if w else factorial(k))
    if sum(k < 0 for k in weights) != 1:
        raise ArithmeticError((q, n, d, w, m, u))
    den = lcm(*(v.denominator for v in weights.values()))
    ints = {k: int(y * den) for k, y in weights.items()}
    div = gcd(*ints.values())
    ints = {k: y // div for k, y in ints.items()}
    r = -min(ints)
    coeff = ints.pop(-r)
    t = m * C(w, r) // C(n, r) if w else m // q**r

    def score(x):
        return coeff * P(x, r) + sum(
            y * (J(n, w, k, x) if w else factorial(k) * K(n, q, k, n - x))
            for k, y in ints.items()
        )

    limit = max(map(score, xs[1:]))
    return " ".join(
        map(str, [r, t, coeff, limit, *[z for entry in ints.items() for z in entry]])
    )


def links(n, w, k, m):
    p = n - k
    y = w - k
    avg = m * P(w, k) // P(n, k)
    if avg > 350 or avg < 1:
        return

    def U(x):
        t = x * y // p
        return (2 * t + 1) * y * x - p * t * (t + 1)

    # The min load is linear between consecutive breakpoints.
    a = sorted(
        {
            x
            for b in range(max(0, avg * y // p - 2 * y - 1), avg * y // p + 2 * y + 4)
            for x in (b * p // y, (b * p + y - 1) // y)
        }
    )
    i = max(x for x in a if x <= avg)
    j = min(x for x in a if x > avg)
    while True:
        slopes = [
            (
                F(
                    (U(x) - U(i)) * (j - i) - (U(j) - U(i)) * (x - i),
                    (j - i) * (x - i) * (x - j),
                ),
                x,
            )
            for x in a
            if x < i or x > j
        ]
        if not slopes:
            break
        h = min(slopes)[0]
        if h >= F(y * y, p):
            break
        slope = F(U(j) - U(i), j - i) - h * (i + j)
        intercept = U(i) - h * i * i - slope * i
        A = lcm(h.denominator, slope.denominator, intercept.denominator)
        B, u, v = [int(A * z) for z in (h, slope, intercept)]
        # For x >= z the extension by a whole period preserves the inequality.
        z = max(0, (p * u // (A * y * y - B * p) - p) // 2 + 1)
        if (
            B
            and z <= 1500
            and all(A * U(x) >= B * x * x + u * x + v for x in range(z + p))
        ):
            yield A, B, u, v, z
        i = min([i] + [x for r, x in slopes if r == h])
        j = max([j] + [x for r, x in slopes if r == h])


def test(n, d, w, m, krange):
    R = cwlp(n, d, w)
    X = [w, *range(w - d // 2 + 1)]
    for k in krange:
        for A, B, u, v, z in links(n, w, k, m):
            rhs = m * u * P(w, k) + v * P(n, k)
            V = [m * m * (A * P(x, k + 1) - B * P(x, k)) - rhs for x in X]
            if V[0] < 0:
                continue
            optimum, terms = solve(R + [V])
            if optimum >= m:
                continue
            weights = {i: (x * m * m if i > w else x) for i, x in terms}
            if w + 1 not in weights:
                continue
            den = lcm(*(v.denominator for v in weights.values()))
            nums = {k: int(y * den) for k, y in weights.items()}
            div = gcd(*nums.values())
            nums = {k: y // div for k, y in nums.items()}
            coeff = nums.pop(w + 1)

            def score(x):
                return coeff * (A * P(x, k + 1) - B * P(x, k)) + sum(
                    y * J(n, w, r, x) for r, y in nums.items()
                )

            lim = max(map(score, X[1:]))
            if m * (score(w) + (m - 1) * lim) >= coeff * rhs:
                raise ArithmeticError
            return [k, A, B, u, v, z, coeff, lim, *[z for t in nums.items() for z in t]]


def best(n, d, w, b, a):
    kr = range(1, min(w, w - d // 2 + 2))
    if int(solve(cwlp(n, d, w))[0]) > b + max(80, b // 24):
        return None
    t = test(n, d, w, b, kr)
    if not t:
        return None
    lo = a or 1
    hi = b - 1
    while hi > lo:
        m = (hi + lo + 1) // 2
        cand = test(n, d, w, m, [t[0]])
        if cand:
            t = cand
            hi = m - 1
        else:
            lo = m
    return [hi, "N", *t]


def main():
    proved = {}
    cells = json.loads(Path("evidence/baselines.json").read_text())
    for cell in cells:
        q, n, d, w, old = key = (
            cell["q"],
            cell["n"],
            cell["d"],
            cell["w"],
            cell["upper"],
        )
        b = old
        why = ""
        for s in [0, 1] if w else [0]:
            prev = proved.get((q, n - 1, d, w - s))
            if prev is None:
                continue
            via = n * prev // (w if s else n - w) if w else q * prev
            if via < b:
                b = via
                why = "S " + str(s)
        # Any single excluded size suffices by deletion. Probe successively
        # smaller sizes. No monotonicity of LP feasibility is needed for validity.
        lo = cell["lower"] or 1
        m = b
        while lo < m:
            proof = trial(q, n, d, w, m)
            if proof:
                why = "D " + proof
                b = m - 1
            else:
                lo = m
            m = (lo + b + 1) // 2
        if w:
            linked = best(n, d, w, b, cell["lower"])
            if linked:
                b, *route = linked
                why = " ".join(map(str, route))
        if b < old:
            proved[q, n, d, w] = b
            print(*key, b, why, flush=True)


if __name__ == "__main__":
    main()
