"""Reconstruct every certificate in memory, then compare or write canonical JSONL."""

import argparse
import json
from math import comb
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parent


def rhombi():
    """Site percolation on triangular rhombi with NW–SE diagonals.

    A mask of colourings at each site lets us propagate one colour through
    all its same-colour neighbours in parallel.
    """
    rows = []
    for n in range(1, 5):
        m = n * n
        all_states = (1 << (1 << m)) - 1
        occupied = [all_states // ((1 << (1 << j)) + 1) << (1 << j) for j in range(m)]
        neighbours = [(i, j) for i in range(m) for j in range(m)
                      if (i // n - j // n, i % n - j % n) in
                      ((0, 1), (1, 0), (1, 1))]

        def cross(colour, start, goal):
            seen = [colour[v] if v in start else 0 for v in range(m)]
            for _ in range(m - 1):
                for a, b in neighbours:
                    seen[a] |= seen[b] & colour[a]
                    seen[b] |= seen[a] & colour[b]
            result = 0
            for v in goal:
                result |= seen[v]
            return result

        lr = cross(occupied, range(0, m, n), range(n-1, m, n))
        tb = cross([all_states ^ mask for mask in occupied], range(n), range(m-n, m))
        if lr ^ tb != all_states:
            raise ValueError("triangular colour alternative")
        counts = [0] * (m + 1)
        for byte, value in enumerate(lr.to_bytes((2**m + 7)//8, "little")):
            for bit in range(8):
                if value & (1 << bit):
                    counts[(8*byte + bit).bit_count()] += 1
        if any(c + counts[m-k] != comb(m, k) for k, c in enumerate(counts)):
            raise ValueError("triangular site duality")
        rows.append(dict(kind="triangular_site", n=n, sites=m, counts=counts,
                         probability_half="1/2"))
    return rows


def build():
    strip = run_path(str(ROOT / "union_find.py"))["enumerate_strip"]
    crossings = run_path(str(ROOT / "crossings.py"))
    events = run_path(str(ROOT / "events.py"))
    thresholds = run_path(str(ROOT / "thresholds.py"))
    datasets = {
        "crossings": crossings["records"](strip),
        "events": events["records"](),
        "thresholds": thresholds["records"](),
        "rhombi": rhombi(),
    }
    rejected = (crossings["mutations"](strip) + events["mutations"]()
                + thresholds["mutations"]())
    return datasets, rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the four data files")
    args = parser.parse_args()
    datasets, rejected = build()
    directory = ROOT / "data"
    if args.write:
        directory.mkdir(exist_ok=True)
    for name, rows in datasets.items():
        path = directory / f"{name}.jsonl"
        content = b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"),
                                       allow_nan=False) + "\n").encode("ascii")
                           for row in rows)
        if args.write:
            path.write_bytes(content)
        elif path.read_bytes() != content:
            raise ValueError(f"reproduction failed for {path.name}")
    rows = datasets["crossings"]
    print("generated" if args.write else "reproduced",
          f"records={sum(map(len, datasets.values()))}",
          f"configurations={sum(r['configurations'] for r in rows)}",
          f"flips={sum(r['flips'] for r in rows)}",
          f"rejected_faults={rejected}")


if __name__ == "__main__":
    main()
