"""Verify the induced-subgraph cutoff using a walk polynomial and clique coloring."""
from pathlib import Path
from itertools import combinations, permutations
from math import comb
import json

def check(test):
    if not test:
        raise ValueError("certificate rejected")

def graph_limit(n, jumps, cap):
    check(type(n) is int and 1 < n < 120 and type(cap) is int and 0 < cap < n)
    check(type(jumps) is list and all(type(x) is int and 0 < 2*x <= n for x in jumps))
    check(sorted(set(jumps)) == jumps)
    edges = set(jumps) | {n-x for x in jumps}
    check(all((x-y)%n not in edges for x,y in combinations(edges,2)))
    # A clique in the complement is an independent set. Place one vertex at 0.
    nbr = [sum(1<<j for j in range(n) if i!=j and (j-i)%n not in edges) for i in range(n)]
    def has(P, r):
        if P.bit_count() < r:
            return False
        if r == 1:
            return True
        order = []
        remaining = P
        color = 0
        while remaining:
            color += 1
            same = remaining
            while same:
                v = same.bit_length()-1
                remaining ^= 1<<v
                same &= remaining & ~nbr[v]
                if color >= r:
                    order.append(v)
        for v in reversed(order):
            if has(P & nbr[v],r-1):
                return True
            P ^= 1<<v
        return False
    check(not has(nbr[0],cap))

def run(data):
    check(set(data)=={'polynomial','blocks','cutoff','minors'})
    gen = {i for i in range(1,941) if pow(i,188,941)==1}
    check(len(gen)==188 and all(941-a in gen for a in gen))
    c=data['polynomial']
    check(len(c)==7 and c[-1]==1 and all(type(x) is int for x in c))
    vec = [0]*941
    for z in reversed(c):
        vec = [sum(vec[(i-a)%941] for a in gen) for i in range(941)]
        vec[0] += z
    check(not any(vec))
    for j in range(7):
        check(sum(c[r]*comb(r,j)*(-2418)**(r-j)*(-1)**j*100**(6-r) for r in range(j,7))>0)
    reps=[0,1,2,3,4,6]
    labels=[pow(i,188,941) for i in range(941)]
    A=[[sum(100 for i in range(941) if labels[i]==1 and labels[(i+r)%941]==labels[s])
       +2418*(r==s) for s in reps] for r in reps]
    check(len(data['minors'])==6)
    for l in range(1,7):
        total=0
        for perm in permutations(range(l)):
            prod=1
            for i,j in enumerate(perm):
                prod*=A[i][j]*(-1)**sum(t>j for t in perm[:i])
            total+=prod
        check(total==data['minors'][l-1] and total>0)
    check(type(data['cutoff']) is int and data['cutoff']==476)
    for n,d,b in data['blocks']:
        graph_limit(n,d,b)
    attainable=[0]
    for a in range(1,189):
        attainable.append(max([attainable[-1]]+[attainable[a-b]+n for n,d,b in data['blocks'] if b<=a]))
    check(attainable[-1]>=941)
    for m in range(data['cutoff'],942):
        b=next(i for i,s in enumerate(attainable) if s>=m)
        check(b<=188 if m==941 else 100*188*m-2418*(941-m)>=94100*(b-1))
    return 'PASS induced orders 476..941'

if __name__=='__main__':
    print(run(json.loads(Path(__file__).with_name('certificate.json').read_text())))
