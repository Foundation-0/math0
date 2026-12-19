"""Cross-check the sparse expansion with individual subdeterminants."""

from itertools import combinations
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import det, read_records


def scan(A, k):
    count = divisor = 0
    for rows in combinations(A, k):
        for cols in combinations(range(len(A[0])), k):
            minor = [[row[j] for j in cols] for row in rows]
            divisor = gcd(divisor, det(minor))
            count += 1
            if divisor == 1:  # No subsequent integer can lower this gcd.
                return divisor, count
    return divisor, count


def main():
    total = 0
    for f in read_records(ROOT / "data/forms.jsonl"):
        A, delta = f["A"], f["delta"]
        for k in range(1, min(len(A), len(A[0])) + 1):
            d, count = scan(A, k)
            total += count
            if d != (delta[k-1] if k <= len(delta) else 0):
                raise ValueError(f["name"], k, "minor gcd mismatch")
    print(f"direct Bareiss cross-check OK evaluated={total}")


if __name__ == "__main__":
    main()
