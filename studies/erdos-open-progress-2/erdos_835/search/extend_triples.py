"""Bounded bitset exact cover to add full translation orbits of triples."""
from itertools import combinations
from random import Random
P=17
rng=Random(314159)
with open('seed.txt',encoding='ascii') as inp:
    seed=[tuple(map(int,line.split())) for line in inp]
pairs=list(combinations(range(15),2))
V=set(range(P))
table={(0,1,2):seed[-1]}

def pair(i,a,b):
    d=(b-a)%P
    if d>8:
        return (b+seed[i][16-d])%P
    return (a+seed[i][d-1])%P

def extend(T,budget):
    available=[V-{pair(i,a,b) for a,b in combinations(T,2)} for i in range(15)]
    active=[(values,t) for S,values in table.items() for t in range(P)
            if len(set(T)&{(x+t)%P for x in S})>=2]
    choices=[]
    for n,(i,j) in enumerate(pairs):
        for c in sorted((available[i]&available[j])-{(v[n]+t)%P for v,t in active}):
            choices.append((n,c))
    rng.shuffle(choices)
    columns={x:0 for x in range(105)}
    columns.update({(i,c):0 for i in range(15) for c in available[i]})
    rows=[]
    for r,(n,c) in enumerate(choices):
        i,j=pairs[n]
        labels=(n,(i,c),(j,c))
        rows.append(labels)
        for x in labels:
            columns[x]|=1<<r
    if not all(columns.values()):
        return None
    masks=[~(columns[i]|columns[j]|columns[k]) for i,j,k in rows]
    result=[0]*105
    def search(possible):
        nonlocal budget
        if not columns:
            return True
        budget-=1
        best=1000
        for col in columns.values():
            options=possible&col
            if not options:
                return False
            size=options.bit_count()
            if size<best:
                best=size
                branch=options
        while branch and budget>0:
            bit=branch&-branch
            branch-=bit
            r=bit.bit_length()-1
            n,c=choices[r]
            result[n]=c
            saved={x:columns.pop(x) for x in rows[r]}
            if search(possible&masks[r]):
                return True
            columns.update(saved)
        return False
    if search((1<<len(choices))-1):
        return result
    return None

def norm(T):
    return min(tuple(sorted((x-y)%P for x in T)) for y in T)

allT={norm(T) for T in combinations(range(P),3)}
def weight(T):
    return sum(len(set(T)&{(x+t)%P for x in S})>=2 for S in table for t in range(P))
for limit in (5000,30000):
    pending=allT-set(table)
    while pending:
        T=min(sorted(pending),key=lambda s:(weight(s),s[2]!=2*s[1],s))
        pending.remove(T)
        ans=extend(T,limit)
        print(T,weight(T),bool(ans),len(table),flush=True)
        if ans:
            table[T]=ans
            with open('triples.txt','w',encoding='ascii') as out:
                for S,row in table.items():
                    print(*S,*row,file=out)
