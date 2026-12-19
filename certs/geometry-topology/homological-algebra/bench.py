"""Single-thread timing and bit-for-bit checks on two exact filtered complexes."""

import argparse
import json
from pathlib import Path
from random import Random
import resource
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))

from src.native import PackedBoundary, available, pair_indices, reduce_native
from src.persistence import boundary, cubical, reduce_bits


def dense(width):
    """One vertex, width loops, then width dense attaching maps in degree two."""
    rng = Random(421)
    return ([0] * (width + 1) + [rng.getrandbits(width) << 1 for _ in range(width)],
            [0] + [1] * width + [2] * width)


def grid(side):
    heights = [[(x * x + 7 * y * y + x * y) % 113 for x in range(side)]
               for y in range(side)]
    cells = cubical(heights)
    columns = [sum(1 << i for i in col) for col in boundary(cells, "F2")]
    return columns, [cell.degree for cell in cells]


def elapsed_ms(function, *args):
    durations = []
    for _ in range(3):
        start = perf_counter_ns()
        function(*args)
        durations.append(perf_counter_ns() - start)
    return median(durations) / 1_000_000


def measure(columns, degrees):
    reference = reduce_bits(columns)
    pivots = [x.bit_length() - 1 for x in reference]
    packed = PackedBoundary(columns, degrees)
    deaths = {i: j for j, i in enumerate(pivots) if i >= 0}
    bars = [(i, deaths.get(i)) for i, low in enumerate(pivots) if low < 0]
    native = {}
    python_ms = elapsed_ms(reduce_bits, columns)
    for isa in available():
        reduced, low = reduce_native(columns, degrees, isa)
        if reduced != reference or low != pivots or pair_indices(low) != bars:
            raise ValueError(f"{isa} disagrees with Python")
        packed_ms = elapsed_ms(packed.run, isa)
        total_ms = elapsed_ms(reduce_native, columns, degrees, isa)
        native[isa] = {
            "packed_ms": packed_ms,
            "total_ms": total_ms,
            "speedup_vs_python": round(python_ms / total_ms, 3),
        }
    for row in native.values():
        for mode in ("packed", "total"):
            key = mode + "_ms"
            row[mode + "_speedup_vs_scalar"] = round(native["scalar"][key] / row[key], 3)
    pairs = sum(i >= 0 for i in pivots)
    return {
        "cells": len(columns),
        "pairs": pairs,
        "essential": len(columns) - 2 * pairs,
        "python_ms": python_ms,
        "native": native,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="send timings to standard output")
    args = parser.parse_args()
    result = {"dense": measure(*dense(3072)), "cubical": measure(*grid(41))}
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    result["peak_rss_mib"] = round(rss / (2**20 if sys.platform == "darwin" else 1024), 2)
    if not args.json:
        for name in ("dense", "cubical"):
            case = result[name]
            print(name, case["cells"], "cells,", case["pairs"], "pairs, zero differences")
    print(json.dumps(result, indent=2), file=sys.stdout if args.json else sys.stderr)


if __name__ == "__main__":
    main()
