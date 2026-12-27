"""Compress the direct-sum capacity curves into intervals of equal values."""
import csv
import json
from pathlib import Path


def read(path, exact=False):
    with open(path,newline="") as stream:
        return [tuple(map(int,r[:4])) for r in list(csv.reader(stream))[1:]
                if not exact or r[5]=="exact"]


def frontier(pool, w, d, limit):
    # Keep the shortest length for each new high in capacity.
    items = {}
    for n,k,t,u in pool:
        if u<=w and t>=d:
            items[n]=max(k,items.get(n,0))
    value=0
    blocks=[]
    single=[0]*(limit+1)
    for m in range(1,limit+1):
        if items.get(m,0)>value:
            value=items[m]
            blocks.append((m,value))
        single[m]=value
    best=single.copy()
    for m,k in blocks:
        for n in range(m,limit+1):
            if best[n-m]+k>best[n]:
                best[n]=best[n-m]+k
    return single,best


def main():
    board=read('data/board.csv')
    exact=read('data/board.csv',True)
    past=board+read('data/earlier.csv')
    new=[]
    for path in Path('data/codes').glob('*.json'):
        a=json.loads(path.read_text())
        new.append(tuple(a[i] for i in ('n','k','d','w')))
    limit=max(row[0] for row in board)
    print('w_max,d_min,n_first,n_last,single,board_sums,prior_sums,with_new_sums,gain,new_and_exact,robust_gain,new_only,new_only_gain')
    for w in range(5,9):
        for d in range(5,15):
            single,listed=frontier(board,w,d,limit)
            prior=frontier(past,w,d,limit)[1]
            total=frontier(past+new,w,d,limit)[1]
            lower=frontier(exact+new,w,d,limit)[1]
            alone=frontier(new,w,d,limit)[1]
            start=1
            for i in range(2,limit+2):
                if i<=limit and all(a[i]==a[start] for a in (single,listed,prior,total,lower,alone)):
                    continue
                print(w,d,start,i-1,single[start],listed[start],prior[start],
                      total[start],total[start]-prior[start],lower[start],
                      max(0,lower[start]-prior[start]),alone[start],
                      max(0,alone[start]-prior[start]),sep=',')
                start=i


if __name__=='__main__':
    main()
