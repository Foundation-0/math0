"""Integer comparisons, including arbitrary direct sums of shorter blocks."""
import csv
import json
from pathlib import Path
from fractions import Fraction



def load(path):
    with open(path, newline='') as f:
        return [tuple(map(int, row[:4])) + tuple(row[4:]) for row in list(csv.reader(f))[1:]]


board = load("data/board.csv")
earlier = load("data/earlier.csv")
if len(board) != 8910 or len(earlier) != 9:
    raise ValueError("reference sizes")


def capacity(source, n, d, w):
    items = {}
    for m, j, delta, cost, *_ in source:
        if m <= n and cost <= w and delta >= d:
            items[m] = max(j, items.get(m, 0))
    top = max(items.values(), default=0)
    dp = [0]
    for b in range(1, n + 1):
        dp.append(max([dp[-1]] + [dp[b-m] + j for m, j in items.items() if m <= b]))
    return top, dp[-1]


def report(records):
    for n, k, d, w in sorted(records):
        plain, combined = capacity(board, n, d, w)
        _, previous = capacity(board + earlier, n, d, w)
        _, other = capacity(board + earlier + [r for r in records if r != (n,k,d,w)], n, d, w)
        if other >= k or records.count((n,k,d,w)) != 1:
            raise ValueError((n, k, d, w, other))
        nearest = min((m for m,j,t,v,*_ in board if j>=k and t>=d and v<=w),default=None)
        print(n,k,d,w,Fraction(k*d*d,n),plain,combined,previous,other,nearest,sep=",")
    print("score maxima (all listed distances, then exact labels)")
    for w in range(5,9):
        for n in [158,180,320,max(r[0] for r in board)]:
            print(w,n,*(max((Fraction(j*t*t,m),u,tier) for m,j,t,v,u,tier in board
                         if m<=n and v<=w and (not exact or tier=='exact')) for exact in [False,True]))


if __name__=='__main__':
    records = []
    for file in sorted(Path('data/codes').glob('*.json')):
        a = json.loads(file.read_text())
        records.append(tuple(a[x] for x in ('n','k','d','w')))
    print("n,k,d,w,score,single,direct,earlier,other,nearest")
    report(records)
