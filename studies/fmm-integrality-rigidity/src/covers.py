"""Exact minimum number of terms meeting all recorded fractional traces."""

import json
from pathlib import Path
from functools import lru_cache


def solve(record):
    n = json.loads(Path("schemes", record["file"] + ".json").read_text())["rank"]
    neighbors = [0] * n
    for i, j, *_ in record["edges"]:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i

    @lru_cache(None)
    def cover(mask):
        degree, i = (
            max(
                ((x & mask).bit_count(), i)
                for i, x in enumerate(neighbors)
                if mask >> i & 1
            )
            if mask
            else (0, 0)
        )
        if not degree:
            return 0
        adjacent = neighbors[i] & mask
        a = cover(mask ^ (1 << i)) | (1 << i)
        b = cover(mask ^ adjacent ^ (1 << i)) | adjacent
        return min(a, b, key=int.bit_count)

    forced = sum(1 << int(i) for i in record["singles"])
    answer = forced | cover(((1 << n) - 1) ^ forced)
    return dict(
        file=record["file"],
        edges=len(record["edges"]),
        singles=len(record["singles"]),
        minimum=answer.bit_count(),
        cover=[i for i in range(n) if answer >> i & 1],
    )


if __name__ == "__main__":
    for line in Path("results/invariants.jsonl").read_text().splitlines():
        print(json.dumps(solve(json.loads(line))), flush=True)
