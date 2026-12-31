"""Exact capacity at a fixed qubit budget, minimum distance and maximum weight."""
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path


def reference(name, digest):
    path = Path("data", name+".csv")
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("reference changed")
    with path.open(newline="") as f:
        return [tuple(int(row[t]) for t in "nkdw") + (row.get("tier", "prior"),)
                for row in csv.DictReader(f)]


def capacity(blocks, n, d, w):
    items = {}
    for m, k, delta, cost, *_ in blocks:
        if m <= n and delta >= d and cost <= w:
            items[m] = max(items.get(m, 0), k)
    # Recurrence over the last summand. Keep an optimal decomposition.
    opt = [(0, ())]
    for b in range(1, n+1):
        winner = opt[-1]
        for m, k in items.items():
            if m <= b and opt[b-m][0]+k > winner[0]:
                winner = (opt[b-m][0]+k, opt[b-m][1]+((m, k),))
        opt.append(winner)
    # Repeat in a different order, allowing unlimited copies at each length.
    dp = [0]*(n+1)
    for m in sorted(items, reverse=True):
        for b in range(m, n+1):
            dp[b] = max(dp[b], dp[b-m]+items[m])
    if dp != [t[0] for t in opt]:
        raise ValueError("direct sums")
    return max(items.values(), default=0), dp[n], "+".join(f"{m}/{k}" for m, k in opt[-1][1])


if __name__ == "__main__":
    board = reference("board", "d3f9d6ecfebcae257fddf626f5abd1d0e1901ddf8e0cbdb401c42ee4cd63b4ed")
    earlier = reference("prior", "6854f9cf3dda8b5b1163b9634cc74704d00c16ac53487add76222271815e92c0")
    exact = [r for r in board if r[4] == "exact"]
    if len(board) != 8910 or len(exact) != 6356 or len(set(earlier)) != 44:
        raise ValueError("snapshot size")
    records = []
    for path in sorted(Path("data/codes").glob("*.json")):
        data = json.loads(path.read_bytes())
        records.append(tuple(data[t] for t in "nkdw"))
    if len(set(records)) != len(records) or not records:
        raise ValueError("empty collection or duplicate claims")
    print("n,k,d,w,score,exact_single,board_single,board_sum,prior_sum,gain,other_sum,prior_blocks")
    for rec in sorted(records, key=lambda row: (row[3], row[2], row[0])):
        n, k, d, w = rec
        single = capacity(exact, n, d, w)[0]
        both, board_sum, _ = capacity(board, n, d, w)
        _, previous, parts = capacity(board+earlier, n, d, w)
        others = [r for r in records if r != rec]
        rival = capacity(board+earlier+others, n, d, w)[1]
        if not single <= both <= board_sum <= previous <= rival < k:
            raise ValueError(f"no strict gain for {rec}")
        print(n, k, d, w, Fraction(k*d*d, n), single, both, board_sum, previous, k-previous,
              rival, parts, sep=",")
