"""Audit every unordered pair of marks and retain a location for each distance."""
from itertools import combinations
from pathlib import Path
import sys

# Rows, gaps per row, attained scope, earlier bound
CLAIMS = (
    (6, 6, 143, 144),
    (7, 6, 169, 170),
    (8, 6, 194, 196),
    (9, 6, 219, 221),
    (10, 6, 245, 247),
    (11, 6, 271, 273),
    (13, 6, 320, 322),
    (9, 7, 316, 317),
    (10, 7, 350, 351),
    (11, 7, 389, 391),
    (13, 7, 460, 461),
    (14, 7, 497, 498),
)


def check(root):
    if {p.name for p in root.iterdir()} != {f"n{n}k{k}.txt" for n, k, _, _ in CLAIMS}:
        raise ValueError("wrong witness inventory")
    total = 0
    for n, k, m, prior in CLAIMS:
        path = root / f"n{n}k{k}.txt"
        raw = path.read_bytes()
        lines = raw.splitlines()
        if len(lines) != n or not m < prior:
            raise ValueError("row count or comparison")
        position = {}
        maximum = 0
        for line_number, line in enumerate(lines, 1):
            points = list(map(int, line.split()))
            if len(points) != k + 1 or points[0] != 0:
                raise ValueError("row width or origin")
            if line != " ".join(map(str, points)).encode("ascii"):
                raise ValueError("incorrect encoding")
            for (i, left), (j, right) in combinations(enumerate(points), 2):
                d = right - left
                if d <= 0 or right > m:
                    raise ValueError("order or range")
                if d in position:
                    raise ValueError(f"distance {d} recurs after {position[d]}")
                position[d] = (line_number, i, j)
                maximum = max(maximum, right)
        if maximum != m or len(position) != n * k * (k + 1) // 2:
            raise ValueError("incorrect scope or distance count")
        if raw != b"\n".join(lines) + b"\n":
            raise ValueError("noncanonical line ending")
        total += len(position)
    print(f"Pairs passed for {len(CLAIMS)} cells and {total} distances")


if __name__ == "__main__":
    try:
        check(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1] / "data")
    except (OSError, ValueError) as error:
        sys.exit(f"Rejected by pairs, {error}")
