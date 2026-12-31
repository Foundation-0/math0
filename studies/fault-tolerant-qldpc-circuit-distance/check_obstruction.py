"""Replay the depth-six upper bound from logical supports and a unit proof."""
from itertools import combinations
import json
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def logical_pairs(own,other,proof):
    """For pair a,b return the union of all exhibited supports containing it."""
    def mask(row):
        return sum(1<<q for q in row)
    def remainder(v):
        while v:
            if v.bit_length() not in piv:
                break
            v ^= piv[v.bit_length()]
        return v
    piv = {}
    for row in own:
        w = remainder(mask(row))
        if w:
            piv[w.bit_length()] = w
    checks = list(map(mask,other))
    cover = {}
    for row in proof:
        require(len(row)==10 and row==sorted(set(row)) and
                all(type(q) is int and 0<=q<144 for q in row),'logical support')
        v = mask(row)
        require(remainder(v) and all((v&w).bit_count()%2==0 for w in checks),
                'logical action')
        for a,b in combinations(row,2):
            cover.setdefault((a,b),set()).update(row)
    return cover


def formula(X,Z,logicals):
    h = X+Z
    require(len(X)==len(Z)==64 and all(len(v)==6 for v in h),'row profile')
    cover = [logical_pairs(X,Z,logicals[0]),logical_pairs(Z,X,logicals[1])]
    incident = [[i for i,row in enumerate(h) if q in row] for q in range(144)]
    terms = set()
    def clause(*lits):
        terms.add(tuple(sorted(lits)))
    def one(vars):
        clause(*vars)
        for a,b in combinations(vars,2):
            clause(-a,-b)
    def edge(i,q,t):
        return 1+36*i+6*h[i].index(q)+t
    order = {}
    ticks = range(6)
    for i,row in enumerate(h):
        for q in row:
            one([edge(i,q,t) for t in ticks])
        for t in ticks:
            one([edge(i,q,t) for q in row])
    for q,rows in enumerate(incident):
        for i,j in combinations(rows,2):
            literal = 4609+len(order)//2
            order[i,j,q],order[j,i,q] = literal,-literal
            for t in ticks:
                clause(-edge(i,q,t),-edge(j,q,t))
                for a,b in ((i,j),(j,i)):
                    before = order[a,b,q]
                    clause(-edge(a,q,t),before,*(edge(b,q,u) for u in ticks if u<t))
                    clause(-edge(a,q,t),-before,*(edge(b,q,u) for u in ticks if u>t))
    for i,row in enumerate(X):
        for j,z in enumerate(Z,64):
            overlap = set(row).intersection(z)
            if overlap:
                a,b = overlap
                u,v = order[i,j,a],order[i,j,b]
                clause(u,-v)
                clause(-u,v)
    for i,row in enumerate(h):
        side = i//64
        for b in row:
            Js = [j for j in incident[b] if j//64!=side]
            for a in row:
                sites = cover[side].get((min(a,b),max(a,b)))
                if not sites:
                    continue
                for end,inner in ((0,1),(5,4)):
                    # An unblocked pair immediately gives a nine-fault witness.
                    avoid = (-edge(i,a,end),-edge(i,b,inner))
                    clause(*avoid,*(edge(j,b,end) for j in Js))
                    for j in Js:
                        # A free partner q can move its singleton through j.
                        for q in sites.intersection(h[j]).difference((a,b)):
                            prior = [k for k in incident[q] if k//64==j//64 and k!=j]
                            sign = 1 if end==0 else -1
                            clause(*avoid,-edge(j,b,end),
                                   *(sign*order[k,j,q] for k in prior))
                            # If q lies at the inner tick in j too, k must
                            # use the boundary tick. A second dangerous pair
                            # there would require a conflicting row type.
                            simultaneous = (*avoid,-edge(j,b,end),-edge(j,q,inner))
                            clause(*simultaneous,*(edge(k,q,end) for k in prior))
                            if (min(b,q),max(b,q)) in cover[1-side]:
                                clause(*simultaneous)
    return sorted(terms)


def replay(clauses,path):
    """Check each new clause by contradiction using the listed unit hints."""
    db = dict(enumerate(clauses,1))
    last,lines = len(db),0
    complete = False
    with path.open('rb') as f:
        for raw in f:
            row = list(map(int,raw.split()))
            key = row[0]
            split = row.index(0)
            lemma = tuple(row[1:split])
            require(not complete and key>last and row[-1]==0 and
                    all(0<abs(v)<=6288 for v in lemma),'proof syntax')
            false = set(lemma)
            contradiction = False
            for reason in row[split+1:-1]:
                require(reason in db and not contradiction,'proof hint')
                unit = 0
                for v in db[reason]:
                    if v not in false:
                        if unit or -v in false:
                            raise ValueError('nonunit reason')
                        unit = v
                if unit:
                    false.add(-unit)
                else:
                    contradiction = True
            require(contradiction,'missing conflict')
            db[key] = lemma
            lines += 1
            last = key
            complete = not lemma
    require(complete,'missing empty clause')
    return lines


def verify_obstruction():
    base = Path(__file__).resolve().parent/'results'
    code = json.loads((base/'codes/144-18-10.json').read_bytes())
    logs = json.loads((base/'obstruction/logicals.json').read_bytes())
    clauses = formula(code['hx'],code['hz'],logs)
    n = replay(clauses,base/'obstruction/depth6.lrat')
    return len(clauses),n


if __name__=='__main__':
    print(verify_obstruction())
