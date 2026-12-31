"""Reconstruct the two orthogonal systems from their discrete measures."""

from fractions import Fraction
from functools import cache
import json
from math import comb, perm
from pathlib import Path
import re
import sys


def require(condition):
    if not condition:
        raise ValueError("invalid certificate")


@cache
def orthogonal(q, n, w):
    # Fix a reference word. Count words by intersection size or by agreements.
    grid = range((w or n) + 1)
    if w:
        mass = [comb(w, x) * comb(n - w, w - x) for x in grid]
    else:
        mass = [comb(n, x) * (q - 1) ** (n - x) for x in grid]

    def inner(a, b):
        return sum(x * y * z for x, y, z in zip(a, b, mass))

    basis = []
    for k in grid:
        v = [Fraction(comb(x, k)) for x in grid]
        for u in basis:
            unit = inner(v, u) / inner(u, u)
            v = [x - unit * y for x, y in zip(v, u)]
        peak = perm(w, k) * perm(n - w, k) if w else perm(n, k) * (q - 1) ** k
        normalized = [x * peak / v[-1] for x in v]
        require(all(x.denominator == 1 for x in normalized))
        basis.append(list(map(int, normalized)))
    return basis


def natural(t):
    require(re.fullmatch(r"0|[1-9][0-9]{0,149}", t))
    return int(t)


def dual(q, n, d, w, b, fields, nested):
    if nested:
        require(len(fields) >= 10)
        A, B, u = map(natural, fields[1:4])
        v = int(fields[4])
        z = natural(fields[5])
        require(str(v) == fields[4] and A > 0 and B > 0)
        fields = [fields[0], "0", *fields[6:]]
    require(len(fields) >= 6 and len(fields) % 2 == 0)
    r, t, c = map(natural, fields[:3])
    limit = int(fields[3])
    require(str(limit) == fields[3])
    deg = list(map(natural, fields[4::2]))
    mult = list(map(natural, fields[5::2]))
    top = w or n
    require(0 < r <= top and c > 0)
    require(deg == sorted(set(deg)) and 1 <= deg[0] <= deg[-1] <= top)
    require(min(mult) > 0)
    size = b + 1
    if nested:
        require(r < w)
        p, y = n - r, w - r
        gap = A * y * y - B * p
        require(gap > 0 and z == max(0, (p * u // gap - p) // 2 + 1))
        # On each residue class modulo p, the excess is a quadratic.
        # Locate its integer minimum without a cut-off on parent sizes.
        for residue in range(p):
            q0, rem = divmod(residue * y, p)
            base = (
                A * (p * q0 * q0 + rem * (2 * q0 + 1))
                - B * residue**2
                - u * residue
                - v
            )
            linear = 2 * residue * gap - u * p
            quad = p * gap
            first = max(0, (-linear) // (2 * quad))
            for j in (first, first + 1):
                require(quad * j * j + linear * j + base >= 0)
        total = c * (u * perm(w, r) * size + v * perm(n, r))
    else:
        # Balance loads with quotient and remainder, independently of the tangent.
        slots = perm(n, r) * (1 if w else q**r)
        used = size * perm(top, r)
        low, extras = divmod(used, slots)
        require(low == t)
        total = c * ((slots - extras) * low**2 + extras * (low + 1) ** 2)
        if q == 2 and not w and size % 2:
            total += sum(y * perm(n, k) for k, y in zip(deg, mult))

    tab = orthogonal(q, n, w)

    def score(x):
        part = perm(x, r)
        if nested:
            part *= A * (x - r) - B
        return c * part + sum(y * tab[k][x] for k, y in zip(deg, mult))

    worst = max(score(x) for x in range(top) if (2 * (w - x) if w else n - x) >= d)
    require(worst == limit)
    diagonal = score(top)
    margin = total - size * diagonal - size * b * worst
    require(margin > 0)
    return diagonal, worst, margin


def main():
    here = Path(__file__).resolve().parents[1]
    data = json.loads((here / "evidence/baselines.json").read_text())
    base = {(e["q"], e["n"], e["d"], e["w"]): e for e in data}
    claims = (here / "targets.tsv").read_text().splitlines()
    raw = Path(sys.argv[1]).read_bytes()
    require(len(raw) < 50000 and raw.endswith(b"\n"))
    lines = raw.decode("ascii").split("\n")[:-1]
    require(len(lines) == len(claims) > 0)
    checked = {}
    for expected, text in zip(claims, lines):
        row = text.split(" ")
        q, n, d, w, old, b = nums = tuple(map(natural, row[:6]))
        require(nums == tuple(map(int, expected.split("\t"))))
        point = nums[:4]
        require(point not in checked and b < old == base[point]["upper"])
        require(base[point]["lower"] <= b)
        require(2 <= q <= 5 and 0 < d <= n <= 64)
        require(w == 0 or (q == 2 and 1 < w <= n // 2 and d % 2 == 0))
        if row[6] in ("D", "N"):
            values = dual(q, n, d, w, b, row[7:], row[6] == "N")
        else:
            require(row[6] == "S" and len(row) == 8)
            bit = natural(row[7])
            require(bit <= min(1, w))
            source = checked[q, n - 1, d, w - bit]
            if w:
                den = w if bit else n - w
                require(den * b <= n * source < den * (b + 1))
            else:
                require(q * source == b)
            values = (bit, source)
        checked[point] = b
        print(*nums, row[6], *values)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, IndexError, OSError, ArithmeticError):
        sys.exit(1)
