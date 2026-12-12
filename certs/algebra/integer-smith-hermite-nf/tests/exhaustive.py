"""Check small Smith factors directly and test invariance under generator changes."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from forms import column_hermite, row_hermite, smith, solve


def transpose(A):
    return [list(v) for v in zip(*A)]


def change_columns(A):
    # The leading two generators undergo a determinant -1 change, then rotate.
    return [[*v[2:], 2 * v[0] + 3 * v[1], v[0] + v[1]] for v in A]


def small_matrices():
    count = 0
    for m, n, radius in ((2, 2, 2), (2, 3, 1), (3, 2, 1)):
        for entries in product(range(-radius, radius + 1), repeat=m * n):
            A = [list(entries[i:i + n]) for i in range(0, m * n, n)]
            g = gcd(*entries)
            h = gcd(*(u[i] * v[j] - u[j] * v[i] for u, v in combinations(A, 2)
                      for i, j in combinations(range(n), 2)))
            expected = ([g] if g else []) + ([h // g] if h else [])
            if smith(A)["d"] != expected:
                raise ValueError("wrong Smith factors", A, expected)
            changed = transpose(change_columns(transpose(A)))
            if row_hermite(A)["H"] != row_hermite(changed)["H"]:
                raise ValueError("row form changed", A)
            if column_hermite(A)["H"] != column_hermite(change_columns(A))["H"]:
                raise ValueError("column form changed", A)
            count += 1
    return count


def large_integers():
    p = 2**191 + 1
    A = [[p, p + 1], [p - 1, p]]
    if solve(A, [1, 0]) != dict(kind="integer", x=[p, 1 - p]):
        raise ValueError("lost cancellation at determinant one")
    B = [[u, p * v] for u, v in A]
    if smith(B)["d"] != [1, p]:
        raise ValueError("lost large invariant")
    proof = solve(B, [1, 0])
    if proof["kind"] != "torsion" or proof["q"] != [[p, 1], [1 - p, p]]:
        raise ValueError("wrong rational solution")
    a, b = (Fraction(t, proof["den"]) for t in proof["num"])
    if a.denominator == 1 or any((a * u + b * v).denominator != 1 for u, v in zip(*B)):
        raise ValueError("invalid modular obstruction")
    if solve([[p], [2 * p]], [1, 0])["kind"] != "inconsistent":
        raise ValueError("missed rational inconsistency")


def malformed():
    count = 0
    for fn in (smith, row_hermite, column_hermite, solve):
        for A in (None, [], [[]], [[1], [1, 2]], [(1,)], [[True]], [[1.0]], [[Fraction(1)]]):
            try:
                if fn is solve:
                    solve(A, [0] * len(A or []))
                else:
                    fn(A)
            except ValueError:
                count += 1
            else:
                raise ValueError("accepted bad matrix", fn.__name__, A)
    for b in (None, [], [0, 0], (1,), [True], [1.0], [Fraction(1)]):
        try:
            solve([[1]], b)
        except ValueError:
            count += 1
        else:
            raise ValueError("accepted bad right hand side", b)
    return count


if __name__ == "__main__":
    large_integers()
    print(f"exhaustive matrices={small_matrices()} malformed rejected={malformed()} large integers OK")
