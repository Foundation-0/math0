"""Recheck finite parity tables and exact constants in the structural arguments."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def check_intersections():
    seed = json.loads(Path(__file__).with_name("seeds.json").read_text())["new"]
    A, B = (set(map(tuple, seed[name])) for name in ("A", "B"))
    # The three text panels are a literal rendering of the same witness.
    panels = (
        Path(__file__)
        .with_name("README.md")
        .read_text()
        .split("```text")[1]
        .split("```")[0]
    )
    plotted = [set(), set(), set()]
    for line in panels.strip().splitlines()[1:]:
        label, *rows = line.split()
        require(len(rows) == 3, 'len(rows) == 3')
        for dest, row in zip(plotted, rows):
            require(len(row) == 9 and set(row) <= {"·", "●"}, 'len(row) == 9 and set(row) <= {"·", "●"}')
            dest.update((x, int(label[-1])) for x, c in enumerate(row, -1) if c == "●")
    require(plotted == [A, B, A], 'plotted == [A, B, A]')
    require(len(A & B) == 6, 'len(A & B) == 6')
    mid = Counter()
    diff = Counter()
    for a, b in A:
        for c, d in A:
            if (a, b) != (c, d):
                require((a + c) % 2 == (b + d) % 2 == 0, '(a + c) % 2 == (b + d) % 2 == 0')
                if ((a + c) // 2, (b + d) // 2) not in B:
                    mid[(a - c) // 2, (b - d) // 2] += 1
        for c, d in B:
            diff[a - c, b - d] += 1
            diff[c - a, d - b] += 1
    expected = {(x, y) for x in (-3, -2, -1, 1, 2, 3) for y in (-2, 2)}
    require({w for w in diff if diff[w] & 1} == expected, '{w for w in diff if diff[w] & 1} == expected')
    require({w for w in mid if mid[w] & 1} == expected, '{w for w in mid if mid[w] & 1} == expected')
    for pts, expected_counts in [(B, {4: 1, 8: 1, 12: 2, 14: 6, 16: 30})]:
        directions = set()
        for (x, y), (u, v) in combinations(sorted(pts), 2):
            k = gcd(u - x, v - y)
            directions.add(((u - x) // k, (v - y) // k))
        require(Counter(len({x * t - y * r for x, y in pts}) for r, t in directions)
            == expected_counts, 'Counter(len({x * t - y * r for x, y in pts}) for r, t in directions) == expected_counts')


def check_constants():
    # Degree-two polynomials agree if their values agree at three distinct inputs.
    # For bivariate identities the Cartesian product suffices.
    for D in (3, 4, 5):
        require(D * (D - 1) - (D - 2) * (D + 1) == 2, 'D * (D - 1) - (D - 2) * (D + 1) == 2')
        for M in (5, 6, 7):
            n = M + D
            K = Fraction(3 * n, 7)
            require(K * (M - K) == Fraction(3 * n * (4 * M - 3 * D), 49), 'K * (M - K) == Fraction(3 * n * (4 * M - 3 * D), 49)')
            require(98 * (Fraction(M * M - D * D, 2) - K * (M - K)) == n * (
                25 * M - 31 * D
            ), '98 * (Fraction(M * M - D * D, 2) - K * (M - K)) == n * ( 25 * M - 31 * D )')
    require((Fraction(625, 1922) - Fraction(9, 32)) * 1001 > 32 + Fraction(5, 2), '(Fraction(625, 1922) - Fraction(9, 32)) * 1001 > 32 + Fraction(5, 2)')
    require(Fraction(490 * 31, 25 * 56) < 11, 'Fraction(490 * 31, 25 * 56) < 11')
    require(Fraction(625, 1922) == Fraction(25, 31) ** 2 / 2, 'Fraction(625, 1922) == Fraction(25, 31) ** 2 / 2')
    require(56 == 25 + 31, '56 == 25 + 31')


if __name__ == "__main__":
    check_intersections()
    check_constants()
    print("Layer identities, planar intercepts and lower-bound constants passed")
