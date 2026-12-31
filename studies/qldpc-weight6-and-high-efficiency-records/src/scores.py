"""Score comparisons without imposing a minimum distance."""
import csv
from fractions import Fraction
from pathlib import Path


def read(name):
    with Path(name).open() as f:
        return [tuple(int(row[t]) for t in "nkdw") for row in csv.DictReader(f)]


def best(rows, budget, cap):
    return max((Fraction(k*d*d, n), n, k, d) for n, k, d, w in rows if n <= budget and w <= cap)


before = read("data/board.csv")+read("data/prior.csv")
now = read("results/comparison.csv")
print("budget,cap,prior_score,prior_n,prior_k,prior_d,new_score,new_n,new_k,new_d")
for w, budget in sorted({(w, n) for n, _, _, w in now} | {(6, 400), (8, 350)}):
    print(budget, w, *best(before, budget, w), *best(now, budget, w), sep=",")
