"""Iterated phase fusion. Choose by (T, dependency T-depth, CX)."""

import sys
from pathlib import Path

from core import ROOT, metrics, read, stats, write
from fold import extract, refine, reorder, schedule


def improve(n, g, limit=4, fast=False):
    for i in range(limit):
        if fast:
            data = extract(n, reorder(reorder(g), True))
            choice = [g] + [
                schedule(n, data, j, 32 if j == 0 else 0) for j in (0, 1, 3)
            ]
            candidate = min(choice, key=lambda a: metrics(n, a))
        else:
            candidate = refine(n, g, 20 if len(g) < 1100 else 5)
        if candidate == g:
            break
        g = candidate
    return g


def windows(name, root, split, dest):
    w, g = read(root / (name + ".qc"))
    idx = 0
    out, segments = [], []
    cache = {}
    for line in (split / (name + ".tsv")).read_text().splitlines():
        x, y = map(int, line.split())
        block = g[idx : idx + y]
        idx += y
        if tuple(block) not in cache:
            cache[tuple(block)] = improve(len(w), block, 5, True)
        program = cache[tuple(block)]
        out.extend(program)
        segments.append(f"{x}\t{len(program)}\n")
    if idx != len(g):
        raise ValueError("inconsistent cut")
    write(name, w, out, dest / (name + ".qc"))
    (dest / (name + ".tsv")).write_text("".join(segments))
    print("counters", *stats, flush=True)


if __name__ == "__main__":
    for name in sys.argv[2:]:
        windows(name, ROOT / "circuits", ROOT / "splits", Path(sys.argv[1]))
