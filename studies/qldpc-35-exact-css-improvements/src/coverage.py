"""Verify each budget interval with a budget-outer DP, retaining explicit block lists."""
import csv
import json
from pathlib import Path


def load(file):
    with Path(file).open(newline='') as f:
        return [tuple(map(int,r[:4]))+tuple(r[4:]) for r in list(csv.reader(f))[1:]]


def combine(rows,w,d,limit):
    eligible={}
    for m,k,t,v,*_ in rows:
        if t>=d and v<=w and k>eligible.get(m,(0,))[0]:
            eligible[m]=(k,t)
    items=sorted((n,k,t) for n,(k,t) in eligible.items())
    dp=[0]
    used=[()]
    for n in range(1,limit+1):
        best,blocks=dp[-1],used[-1]
        for m,k,t in items:
            if m>n:
                break
            if dp[n-m]+k>best:
                best=dp[n-m]+k
                blocks=used[n-m]+((m,k,t),)
        dp.append(best)
        used.append(blocks)
    return dp,used


def main():
    board=load('data/board.csv')
    old=board+load('data/earlier.csv')
    exact=[a for a in board if a[-1]=='exact']
    found=[]
    for f in sorted(Path('data/codes').glob('*.json')):
        a=json.loads(f.read_text())
        found.append((a['n'],a['k'],a['d'],a['w']))
    with Path('results/budgets.csv').open(newline='') as f:
        records=iter([list(map(int,r)) for r in list(csv.reader(f))[1:]])
    print('w_max,d_min,n_first,n_last,previous,new_only,combination')
    count=robust=total=0
    for w in range(5,9):
        for d in range(5,15):
            listed,_=combine(board,w,d,1000)
            prior,_=combine(old,w,d,1000)
            mixed,_=combine(old+found,w,d,1000)
            safe,_=combine(exact+found,w,d,1000)
            alone,blocks=combine(found,w,d,1000)
            direct=[0]*1001
            for n,k,t,v,*_ in board:
                if v<=w and t>=d:
                    direct[n]=max(k,direct[n])
            for n in range(1,1001):
                direct[n]=max(direct[n],direct[n-1])
            start=1
            while start<=1000:
                p,t,m,end,one,b,r,c,g,s,h,a,j=next(records)
                if (p,t,m)!=(w,d,start) or not m<=end<=1000:
                    raise ValueError('intervals')
                for i in range(m,end+1):
                    if (direct[i],listed[i],prior[i],mixed[i],safe[i],alone[i])!=(one,b,r,c,s,a):
                        raise ValueError((w,d,i))
                if (c-r,max(0,s-r),max(0,a-r))!=(g,h,j):
                    raise ValueError('gain')
                if j>0:
                    selected=blocks[m]
                    if sum(n for n,k,l in selected)>m or sum(k for n,k,l in selected)!=a:
                        raise ValueError('decomposition')
                    recipe=' + '.join(f'{n}-{k}-{l}' for n,k,l in selected)
                    print(w,d,m,end,r,a,recipe,sep=',')
                count+=(j>0)*(end-m+1)
                robust+=(h>0)*(end-m+1)
                total+=(g>0)*(end-m+1)
                start=end+1
    if next(records,None) is not None or (count,robust,total)!=(903,964,1060):
        raise ValueError((count,robust,total))


if __name__=='__main__':
    main()
