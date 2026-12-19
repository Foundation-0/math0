#!/usr/bin/env python3
"""Exact lower bound for Erdos minimum overlap.

Derived from Astra2026, NW2026L and Sam2026m (see LICENSE and README).
The trig enclosures and preliminary branches use the original argument.
Guard quadrature uses cubic Bernstein controls. All coverage and row
checks use integers and rational numbers throughout.
"""

from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from zipfile import ZipFile
from itertools import product
from hashlib import sha256
import sys
import json
from fractions import Fraction as F
from math import factorial
from pathlib import Path

BASE = 10**32  # fixed-point scale for each trig iteration
ERR = F(1, 10**18)  # uniform error granted to sine and cosine
MILLION = 10**6
EPS = F(77, MILLION)
ETA0 = F(4, MILLION)
CAP = F("0.380685")
D = 10**15
T = [314 * D // 100, 25 * D, 30 * D, 55 * D // 2, 23 * D, 143 * D // 4]
DIGEST = "03793bd85456e22db47a2938a85085bf9899ffb1c9a415df9ca8eb97ad2b588b"


def ceil(q):
    return -((-q.numerator) // q.denominator)


def lower_abs(a, b):
    if a * b <= 0:
        return 0
    return min(abs(a), abs(b))


def require(test):
    if not test:
        raise ArithmeticError("certificate check failed")


@lru_cache(maxsize=256)
def trig(t, n):
    """cos(j t/n), j=0,...,2n, and sin(t), with a proved error bound."""
    require(0 < t and 1 <= n <= 10**6 and t / n <= F(1, 20))
    u = t / n
    # Terms through degrees 18,19 for cos and sin, respectively.
    c = int(BASE * sum((-1) ** j * u ** (2 * j) / factorial(2 * j) for j in range(10)))
    s = int(
        BASE
        * sum((-1) ** j * u ** (2 * j + 1) / factorial(2 * j + 1) for j in range(10))
    )
    require(u**19 / factorial(19) < F(1, BASE))
    # In complex norm the step error is <=4/BASE, floor rounding <=2/BASE.
    # For current error E <= 1 we have E_next <= E + 10/BASE.
    require(F(20 * n, BASE) <= ERR)
    a, b = BASE, 0
    cols = [a]
    for j in range(1, 2 * n + 1):
        a, b = (a * c - b * s) // BASE, (a * s + b * c) // BASE
        cols.append(a)
        if j == n:
            sn = b
    return cols, sn


def controls(y, j):
    """18 times the Bernstein controls of the four-point cubic on cell j."""
    a, b = y[j : j + 2]
    if j == 0:
        c, d = y[2:4]
        return (
            18 * a,
            7 * a + 18 * b - 9 * c + 2 * d,
            2 * a + 21 * b - 6 * c + d,
            18 * b,
        )
    if j == len(y) - 2:
        c, d = y[j - 1], y[j - 2]
        return (
            18 * a,
            2 * b + 21 * a - 6 * c + d,
            7 * b + 18 * a - 9 * c + 2 * d,
            18 * b,
        )
    l, r = y[j - 1], y[j + 2]
    return (18 * a, -2 * l + 15 * a + 6 * b - r, -l + 6 * a + 15 * b - 2 * r, 18 * b)


def evaluate(case, lo=F(0), hi=F(0)):
    guard = "B" in case
    n, d = case["n"], case["d"]
    require(d >= 1 and n >= 1 and n % d == 0)
    a, c, h, b = [F(v, D) for v in case["abcd"]]
    require(c <= 0 and -1 <= lo <= hi <= 1)
    left = min(a + c * (F(2, 3) + m * m / 2) + b * m for m in (lo, hi))
    # Common denominator. All trigonometric samples have denominator BASE.
    Hden = 60 * D**3 * BASE * n * n

    def fixed(q):
        t = q * Hden
        require(t.denominator == 1)
        return int(t)

    c0 = fixed(2 * a)
    c2 = fixed(2 * c / (n * n))
    X = [c0 + c2 * j * j for j in range(2 * n + 1)]
    Z = [fixed(4 * b)] * (n + 1)
    W = [fixed(h)] * (n + 1)
    xerr = zerr = werr = F(0)
    x2 = 4 * abs(c)
    z2 = w2 = F(0)

    x4 = w4 = F(0)
    tables = {}

    def cosine(t, cx, cz, cw):
        nonlocal xerr, zerr, werr, x2, z2, w2, x4, w4
        co, sn = trig(t, n)
        if "B" in case:
            tables[t] = co
        fx = fixed(cx / BASE)
        fz = fixed(cz / BASE)
        fw = fixed(cw / BASE)
        if fx:
            for j, q in enumerate(co):
                X[j] += fx * q
        if fz:
            for j in range(n + 1):
                Z[j] += fz * co[n - j]
        if fw:
            for j in range(n + 1):
                W[j] += fw * co[n - j]
        xerr += abs(cx) * ERR
        zerr += abs(cz) * ERR
        werr += abs(cw) * ERR
        x2 += abs(cx) * t * t
        z2 += abs(cz) * t * t
        w2 += abs(cw) * t * t
        x4 += abs(cx) * t**4
        w4 += abs(cw) * t**4
        return F(abs(sn), BASE)

    for row in case["waves"]:
        t, w, u, v = (F(q, D) for q in row)
        require(w >= 0)
        s = cosine(t, -2 * w, -4 * w * v * t, -4 * w * u)
        left -= w * ((s + ERR) ** 2 / t**2 + v * v + u * u)
    for row in case["chords"]:
        t, l, r, R, p, lw, rw = (F(q, D) for q in row)
        require(l <= r and min(R, p, lw, rw) >= 0)
        s = cosine(t, 2 * p, F(0), 2 * (p * (l + r) + lw - rw))
        left += p * (max(0, s - ERR) ** 2 / t**2 + l * r - R**2) + lw * l - rw * r
    for row in case["goals"]:
        t, R, w = (F(q, D) for q in row)
        require(w >= 0)
        cosine(t, F(0), 2 * w * t, F(0))
        left += w * R

    # The subadditivity corrections are constant on each open grid cell.
    steps = [0] * (2 * n + 1)
    for k, j, wi in case["sub"]:
        require(wi >= 0 and k >= 2 and j >= 0 and k * (j + 1) <= 2 * d)
        scale = n // d
        for l, r, q in [
            (j, j + 1, F(2 * k * wi, D)),
            (j * k, (j + 1) * k, F(-2 * wi, k * D)),
        ]:
            steps[l * scale] += fixed(q)
            steps[r * scale] -= fixed(q)
    offsets = []
    val = 0
    for j in range(2 * n):
        val += steps[j]
        offsets.append(val)
    # Piecewise estimates use the appropriate one-sided limits at jumps.
    # H(X,Y,Z) = (X+Y+max(|X|+|Y|,|Z|))/2 is convex.
    ih = iw = 0
    if guard:
        require(n >= 3 and not any(Z))
        for j in range(n):
            k = 2 * n - 1 - j
            ox, oy = 18 * offsets[j], 18 * offsets[k]
            # In guards Z=0, so H reduces to two positive parts.
            ih += sum(max(0, x + ox) for x in controls(X, j))
            ih += sum(max(0, y + oy) for y in controls(X, k))
            iw += sum(abs(w) for w in controls(W, j))
        denom = F(ih, 72 * n * Hden) + 8 * xerr + x4 / (8 * n**4)
        upperW = F(iw, 144 * n * Hden) + 2 * werr + w4 / (32 * n**4)
    else:
        for j in range(n):
            for k in (j, j + 1):
                x = X[k] + offsets[j]
                y = X[2 * n - k] + offsets[2 * n - 1 - j]
                ih += x + y + max(abs(x) + abs(y), abs(Z[k]))
                iw += abs(W[k])
        denom = F(ih, 4 * n * Hden) + 2 * xerr + zerr + (2 * x2 + z2) / (12 * n * n)
        upperW = F(iw, 4 * n * Hden) + werr / 2 + w2 / (24 * n * n)
    require(denom > 0)
    # Bounds for G(x) = |X(x)| + |X(2-x)| on each open cell.
    g = []
    dx = ceil((xerr + x2 / (8 * n * n)) * Hden)
    for j in range(n):
        k = 2 * n - 1 - j

        def lower(i):
            return max(0, lower_abs(X[i] + offsets[i], X[i + 1] + offsets[i]) - dx)

        g.append(lower(j) + lower(k))
    return left - upperW, denom, g, Hden, tables


def check_cauchy(row, g, g0, den, co):
    n = row["n"]
    require(len(g0) == n)
    B = row["B"]
    waves = row["waves"]
    # Adjoin the first moment, with coefficient rounded upwards.
    mass = (-row["abcd"][1] + 1) // 2
    atoms_to_pay = row["chords"] + [[0, 0, 0, 0, mass, 0, 0]]
    require(len(B) == len(atoms_to_pay))
    require(all(len(b) == len(waves) for b in B))
    require(all(w > 0 and v == 0 for _, w, _, v in waves))
    total = F(0)
    sq = [0] * n
    # In R each trigonometric term is scaled by BASE*D^2.
    for chord, b in zip(atoms_to_pay, B):
        t, _, _, R, rho, _, _ = chord
        require(R == 0)
        if rho == 0:
            continue
        total += sum(F(rho * q * q, w * D * D) for q, (_, w, _, _) in zip(b, waves))
        atoms = ([(t, 2 * t * D)] if t else []) + [
            (f, -2 * f * q) for q, (f, _, _, _) in zip(b, waves) if q
        ]
        values = [0 if t else 4 * BASE * D**2] * (n + 1)
        error = 0
        for f, coeff in atoms:
            table = co[F(f, D)]
            # Index i here denotes the argument 1-x.
            for i in range(n + 1):
                values[i] += coeff * table[i]
            error += abs(coeff) * (ERR + F(f * f, 8 * n * n * D * D))
        extra = ceil(BASE * error)
        for i in range(n):
            bound = max(abs(values[i]), abs(values[i + 1])) + extra
            sq[n - 1 - i] += rho * bound * bound
    require(total < 1)
    safety = F(int((1 - total) * 10**25), 10**25)
    threshold = safety * D * (BASE * D**2) ** 2 / (EPS * den**2)
    num = threshold.numerator
    div = threshold.denominator
    # Check the residual estimate pointwise, without dividing by G.
    e0 = int(den * ETA0)
    require(F(e0, den) == ETA0 and num > 0)
    lift = []
    for i in range(n):
        lhs = div * sq[i]
        fac = num * (g0[i] + e0)
        q = max(0, (lhs + fac - 1) // fac - g[i])
        require(lhs <= fac * (g[i] + q))
        lift.append(q)
    per_cell = F(
        sum(
            w * min((i + 1) * CAP.denominator, n * CAP.numerator)
            for i, w in enumerate(lift)
        ),
        2 * n * n * den * CAP.denominator,
    )
    return min(per_cell, F(max(lift), den) * (CAP - F(1, 4)))


def fixed_conditions(data):
    """Check the coverage of all branches using only the rational metadata."""
    D = data["scale"]
    cases = data["cases"]
    m = F("0.0045")
    t0 = F("3.14")
    small = F("0.384")
    big = F("0.395")
    limit = F("0.0063")
    specs = {"odd1": (m, F(1, 20)), "odd2": (F(1, 20), F(1))}
    for name in specs:
        require(not cases[name]["chords"] and not cases[name]["goals"])
    (row,) = cases["V3"]["goals"]
    freq, bound, w = (F(q, D) for q in row)
    require(freq == t0 and 0 <= bound <= limit and w >= 0)
    require(not cases["V3"]["chords"])
    specs["V3"] = (-m, m)
    for name, l0, r0 in [("low", 0, small), ("high", big, 1), ("pre", small, big)]:
        require(not cases[name]["goals"])
        for row in cases[name]["chords"]:
            t, l, r, R = (F(q, D) for q in row[:4])
            require(t == t0 and l <= l0 and r >= r0 and R >= limit)
        specs[name] = (-m, m)
    pre = cases["pre"]
    require(pre["abcd"][3] == 0 and all(v == 0 for _, _, _, v in pre["waves"]))
    return specs


def check_guard(item):
    name, row = item
    require(set(row) == {"n", "d", "abcd", "waves", "chords", "goals", "sub", "B"})
    require(not row["goals"] and row["abcd"][3] == 0)
    require(all(t in T and R == 0 for t, _, _, R, *_ in row["chords"]))
    a, b, g, den, co = evaluate(row)
    require(den == den0)
    cost = check_cauchy(row, g, G0, den, co)
    return name, (a - cost, b)


def init(g0, den):
    global G0, den0
    G0, den0 = g0, den


def read(path):
    require(sha256(Path(path).read_bytes()).hexdigest() == DIGEST)
    with ZipFile(path) as z:
        return [
            json.loads(z.read(f + ".json"))
            for f in [
                "certificate",
                "guard_rows",
                "global_main685_grid",
                "whole_coverage_receipt",
            ]
        ]


def check_rows(data, entries):
    require(data["scale"] == D and len(entries) == 149)
    cases = data["cases"]
    scores = {}
    for name, (left, right) in fixed_conditions(data).items():
        row = cases[name]
        require("B" not in row)
        a, b, g, den, _ = evaluate(row, left, right)
        if name == "pre":
            require(CAP * (b + ETA0 / 2) - a < EPS)
            g0, scale = g, den
        else:
            require(a > CAP * b)
            if name in ("low", "high"):
                scores[name] = (a, b)
    guards = {k: e["row"] for k, e in entries.items()}
    require(not scores.keys() & guards.keys())
    with ProcessPoolExecutor(
        max_workers=5, initializer=init, initargs=(g0, scale)
    ) as pool:
        scores.update(pool.map(check_guard, guards.items()))
    return scores


def geometry(grid, receipt):
    from math import prod

    edges = [(384 * D // 1000, 395 * D // 1000)] + [(-3 * D // 4, 3 * D // 4)] * 5
    axes = grid["axes"]
    require(len(axes) == 6)
    for axis, (lo, hi) in zip(axes, edges):
        for l, r in axis:
            require(lo == l < r)
            lo = r
        require(lo == hi)
    # Each array index denotes a different Cartesian product.
    missing = set(product(*(range(len(axis)) for axis in axes)))
    require(len(missing) == 56700)
    roots = []
    for k, indices in grid["certificates"].items():
        for index in indices:
            missing.remove(tuple(index))
            roots.append((k, [ax[i] for ax, i in zip(axes, index)]))
    require(len(missing) == 1305)
    groups = {idx: [] for idx in missing}
    for box, (j, parts) in receipt:
        if isinstance(j, str):
            require(parts == box)
            chunks = [(j, box)]
        else:
            require(0 <= j < 6)
            chunks = [(k, box[:j] + [[a, b]] + box[j + 1 :]) for a, b, k in parts]
        for key, chunk in chunks:
            require(len(chunk) == 6)
            idx = tuple(
                next(i for i, (a, b) in enumerate(axis) if a <= x < y <= b)
                for axis, (x, y) in zip(axes, chunk)
            )
            groups[idx].append(chunk)
            roots.append((key, chunk))

    def volume(b):
        return prod(y - x for x, y in b)

    for idx, group in groups.items():
        base = [ax[i] for ax, i in zip(axes, idx)]
        require(sum(map(volume, group)) == volume(base))
        for i, b in enumerate(group):
            for c in group[:i]:
                require(any(x >= v or u >= y for (x, y), (u, v) in zip(b, c)))
    require(len(roots) == 59041)
    return roots


def polys(data, entries, scores, target):
    require(0 < target < CAP)
    result = {}
    for key, (a, b) in scores.items():
        require(b > 0)
        row = entries[key]["row"] if key in entries else data["cases"][key]
        terms = [[0, 0, 0] for _ in T]
        for f, l, r, _, p, q, s in row["chords"]:
            u = terms[T.index(f)]
            u[0] -= p
            u[1] += p * (l + r) + D * (q - s)
            u[2] -= p * l * r + D * (q * l - s * r)
        result[key] = ((target * b - a) * D**3 // 1, terms)
    return result


def margin(poly, box):
    required, terms = poly
    return (
        sum(
            min((p * l + s) * l, (p * r + s) * r) + u
            for (p, s, u), (l, r) in zip(terms, box)
        )
        - required
    )


def coverage(roots, patch, polynomials):
    used = set()

    def visit(i, box, node):
        if type(node) is str:
            z = margin(polynomials[node], box)
            if z <= 0:
                raise ArithmeticError(f"nonpositive margin at root {i}, row {node}")
            used.add(node)
            return 1, z
        require(type(node) is list and len(node) == 4)
        j, x, left, right = node
        require(type(j) is int and 0 <= j < 6 and type(x) is int)
        a, b = box[j]
        require(a < x < b)
        n, z = visit(i, box[:j] + [[a, x]] + box[j + 1 :], left)
        m, w = visit(i, box[:j] + [[x, b]] + box[j + 1 :], right)
        return n + m, min(z, w)

    require(type(patch) is dict and patch.keys() <= {str(i) for i in range(len(roots))})
    checks = [
        visit(i, box, patch.get(str(i), key)) for i, (key, box) in enumerate(roots)
    ]
    print(
        "Roots",
        len(roots),
        "replacements",
        len(patch),
        "leaves",
        sum(n for n, _ in checks),
    )
    print(
        "Uncovered 0, rows used",
        len(used),
        "min scaled margin rounded up",
        min(z for _, z in checks),
    )


def main(path, target, patch_path):
    data, entries, grid, receipt = read(path)
    roots = geometry(grid, receipt)
    scores = check_rows(data, entries)
    if target == "-":
        target = input().strip()
    patch = json.loads(Path(patch_path).read_text())
    print("Preliminary branches, common budget and 149 guard rows passed")
    coverage(roots, patch, polys(data, entries, scores, F(target)))
    print("Verified strict lower bound above", target)


if __name__ == "__main__":
    main(*sys.argv[1:])
