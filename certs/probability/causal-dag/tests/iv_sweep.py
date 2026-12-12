"""Exhaust the binary IV model on the denominator-four grid."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

from common import Reader, fmt, require
from iv import _read_endpoint, solve_iv, verify_iv


def grid_extrema():
    # Four equiprobable people, each with a full potential-outcome tuple.
    extrema = {}
    people = list(product((0, 1), repeat=4))
    count = 0
    for population in combinations_with_replacement(people, 4):
        count += 1
        cells = [0] * 8
        effect = 0
        for x0, x1, y0, y1 in population:
            cells[2 * x0 + (y0, y1)[x0]] += 1
            cells[4 + 2 * x1 + (y0, y1)[x1]] += 1
            effect += y1 - y0
        key = tuple(cells)
        lo, hi = extrema.get(key, (effect, effect))
        extrema[key] = min(lo, effect), max(hi, effect)
    require(count == 3876, "response grid size")
    return extrema


def falsification(b):
    for i, j in enumerate((5, 4, 7, 6)):
        excess = b[i] + b[j] - 1
        if excess > 0:
            name = f"falsify-{i:02b}"
            ray = [1] * 4 + [0] * 4
            ray[i], ray[j] = 0, -1
            payload = " ".join(map(fmt, [*b, excess, *ray]))
            reader = Reader(payload)
            verify_iv(name, reader)
            reader.finish()
            return f"{name} {payload}"
    raise ValueError("missing instrumental inequality violation")


def sweep():
    require(len(sys.argv) <= 2, "usage: iv_sweep.py [C-driver]")
    records = []
    extrema = grid_extrema()
    blocks = [row for row in product(range(5), repeat=4) if sum(row) == 4]
    checked = rejected = 0
    for left, right in product(blocks, repeat=2):
        cells = left + right
        b = [Fraction(v, 4) for v in cells]
        if cells not in extrema:
            records.append(falsification(b))
            try:
                solve_iv(b)
            except ValueError as err:
                require(str(err) == "no feasible IV basis", "unexpected solver error")
            else:
                raise ValueError("impossible IV table accepted")
            rejected += 1
            continue
        fields = ["bounds", *map(fmt, b)]
        for lower, solution, count in zip((True, False), solve_iv(b), extrema[cells],
                                          strict=True):
            value, masses, prices = solution
            endpoint = list(map(fmt, [value, *masses, *prices]))
            fields.extend(endpoint)
            reader = Reader(" ".join(endpoint))
            certified = _read_endpoint(reader, b, lower)
            reader.finish()
            require(certified == Fraction(count, 4), "incorrect IV endpoint")
        records.append(" ".join(fields))
        checked += 1
    require((checked, rejected, len(extrema)) == (889, 336, 889), "observation grid size")
    mode = "Python"
    if len(sys.argv) == 2:
        data = ("\n".join(records) + "\n").encode("ascii")
        subprocess.run([sys.argv[1]], input=data, check=True)
        mode = "Python+C"
    print(f"IV sweep passed {mode} mixtures=3876 feasible={checked} "
          f"endpoints={2 * checked} infeasible={rejected}")


if __name__ == "__main__":
    sweep()
