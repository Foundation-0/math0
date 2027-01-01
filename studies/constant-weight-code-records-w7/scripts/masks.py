"""Verify the binary files by integer exclusive-or on every unordered pair."""
from itertools import combinations
from pathlib import Path
import re

DATA = Path(__file__).resolve().parents[1] / "data"


def check(width, size, previous):
    blob = (DATA / f"code{width}.txt").read_bytes()
    if len(blob) != (width + 1) * size or not blob.endswith(b"\n"):
        raise ValueError("wrong file size or terminator")
    binary = re.compile(b"[01]{%d}" % width)
    masks = []
    for row in blob[:-1].split(b"\n"):
        if binary.fullmatch(row) is None:
            raise ValueError("invalid bit string")
        number = int(row, 2)
        if number.bit_count() != 7:
            raise ValueError("weight")
        masks.append(number)
    if len(masks) != size or len(set(masks)) != size or size <= previous:
        raise ValueError("cardinality")
    histogram = [0] * (width + 1)
    for x, y in combinations(masks, 2):
        d = (x ^ y).bit_count()
        if d < 8:
            raise ValueError((x, y, d))
        histogram[d] += 1
    if not histogram[8] or 2 * sum(histogram) != size * (size - 1):
        raise ValueError("minimum or pair count")
    print(width, size, sum(histogram), *histogram[8:15:2])
    return sum(histogram)


if __name__ == "__main__":
    print("n words pairs d8 d10 d12 d14")
    total = (check(37, 924, 918) + check(38, 1099, 1080) + check(39, 1308, 1266)
             + check(40, 1561, 1512) + check(41, 1861, 1851)
             + check(42, 2181, 2109) + check(43, 2297, 2250))
    print("total", total)
