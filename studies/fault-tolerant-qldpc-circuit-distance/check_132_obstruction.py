"""Verify the five-layer obstruction by constructing all local timing exclusions."""
from itertools import combinations, product
import json
from pathlib import Path
import runpy

BASE = Path(__file__).resolve().parent
RUP = runpy.run_path(str(BASE/'check_obstruction.py'))['replay']


def index(rows,opposite,proof):
    def word(row):
        return sum(1<<q for q in row)
    basis = {}
    def residual(v):
        while v and (v&-v) in basis:
            v ^= basis[v&-v]
        return v
    for row in rows:
        w = residual(word(row))
        if w:
            basis[w&-w] = w
    tests = list(map(word,opposite))
    pairs = {}
    for support in proof:
        if (len(support)!=14 or sorted(set(support))!=support or
                any(type(q) is not int or not 0<=q<132 for q in support)):
            raise ValueError('logical support')
        w = word(support)
        if not residual(w) or any((w&t).bit_count()%2 for t in tests):
            raise ValueError('logical action')
        group = set(support)
        for a,b in combinations(support,2):
            pairs.setdefault((a,b),[]).append(group)
            pairs.setdefault((b,a),[]).append(group)
    return pairs


def formula(X,Z,logs):
    rows = X+Z
    if not (len(X)==len(Z)==66 and all(len(row)==5 for row in rows)):
        raise ValueError('row profile')
    sets = list(map(set,rows))
    pairs = [index(X,Z,logs[0]),index(Z,X,logs[1])]
    inc = [{q:{i for i in range(s*66,(s+1)*66) if q in sets[i]} for q in range(132)}
           for s in range(2)]
    ticks = range(5)
    result = set()
    def put(*cl):
        result.add(tuple(sorted(cl)))
    def slot(i,q,t):
        return i*25+rows[i].index(q)*5+t+1
    for i,row in enumerate(rows):
        grid = [[slot(i,q,t) for t in ticks] for q in row]
        for line in grid+list(zip(*grid)):
            put(*line)
            for u,v in combinations(line,2):
                put(-u,-v)
    prec = {}
    for q in range(132):
        for a,b in combinations(sorted(inc[0][q]|inc[1][q]),2):
            v = 3301+len(prec)//2
            prec[a,b,q],prec[b,a,q] = v,-v
            for t in ticks:
                put(-slot(a,q,t),-slot(b,q,t))
                for i,j in ((a,b),(b,a)):
                    p = prec[i,j,q]
                    put(-slot(i,q,t),p,*(slot(j,q,u) for u in range(t)))
                    put(-slot(i,q,t),-p,*(slot(j,q,u) for u in range(t+1,5)))
    for i in range(66):
        for j in range(66,132):
            shared = sets[i]&sets[j]
            if shared:
                x,y = shared
                put(prec[i,j,x],-prec[i,j,y])
                put(prec[i,j,y],-prec[i,j,x])
    for i,row in enumerate(rows):
        own = i//66
        opposite = 1-own
        adj = inc[opposite]
        for a in row:
            for b in row:
                supports = pairs[own].get((a,b))
                if not supports:
                    continue
                for t,u,sign in ((0,1,1),(4,3,-1)):
                    avoid = (-slot(i,a,t),-slot(i,b,u))
                    put(*avoid,*(slot(j,b,t) for j in adj[b]))
                    for j in adj[b]:
                        block = (*avoid,-slot(j,b,t))
                        for q in sets[j]-{a,b}:
                            family = [F for F in supports if q in F]
                            if not family:
                                continue
                            other = adj[q]-{j}
                            put(*block,*(sign*prec[k,j,q] for k in other))
                            both = (*block,-slot(j,q,u))
                            put(*both,*(slot(k,q,t) for k in other))
                            if (b,q) in pairs[opposite]:
                                put(*both)
                            # Delay through j and any nonempty subset S of
                            # q's remaining incident opposite rows. Cancel
                            # each extra readout with its own free partner.
                            for size in range(1,len(other)+1):
                                for subset in combinations(sorted(other),size):
                                    picked = set(subset)|{j}
                                    order = [sign*prec[k,r,q] for k in adj[q]-picked
                                             for r in picked]
                                    for F in family:
                                        avail = F-{a,b,q}
                                        for partners in product(*(sets[r]&avail for r in subset)):
                                            if len(set(partners))!=size:
                                                continue
                                            put(*block,*order,*(sign*prec[k,r,w]
                                                for r,w in zip(subset,partners)
                                                for k in adj[w]-{r}))
    return sorted(result)


def verify_132_obstruction():
    root = BASE/'results'
    code = json.loads((root/'codes/132-2-14.json').read_bytes())
    cert = root/'obstruction'
    clauses = formula(code['hx'],code['hz'],json.loads((cert/'logicals132.json').read_bytes()))
    return len(clauses),RUP(clauses,cert/'depth5.lrat')


if __name__=='__main__':
    print(verify_132_obstruction())
