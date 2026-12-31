"""Strict increase in capacity under physical and row budgets at fixed distance."""
import csv
import json
from fractions import Fraction
from pathlib import Path


def rows():
    with open("data/board.csv") as f:
        return [(*map(int, r[:4]), r[4]) for r in list(csv.reader(f))[1:]]


def compare(a, board):
    n, k, d, w = (a[s] for s in ("n", "k", "d", "w"))
    eligible = [(m, j, slug) for m, j, delta, u, slug in board if u <= w and delta >= d]
    short = [r for r in eligible if r[0] <= n]
    best = max(j for _, j, _ in short)
    prior = [s for _, j, s in short if j == best]
    dp = [0]
    for b in range(1, n + 1):
        dp.append(max([dp[-1]] + [dp[b - m] + j for m, j, _ in short if m <= b]))
    nearest = min(m for m, j, _ in eligible if j >= k)
    ties = [s for m, j, delta, _, s in board if (m, j, delta) == (n, k, d)]
    print(n, k, d, w, Fraction(k*d*d, n), "best", best, prior, "sums", dp[-1],
          "next_n", nearest, "same_tuple", ties)
    if k <= dp[-1] or k <= best or nearest <= n:
        raise ValueError("strict improvement failed")


if __name__ == "__main__":
    table = rows()
    for path in sorted(Path("data/codes").glob("*.json")):
        compare(json.loads(path.read_text()), table)
