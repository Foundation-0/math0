"""Exhaust the necessary matchings for two additively labelled AP orbits."""
from itertools import combinations
from collections import Counter
from pathlib import Path

P=17
E=[{i,(i+1)%P,(2*i)%P} for i in range(2,P)]
edges=[[(i,y,sum(e)-x-y) for i,e in enumerate(E) if x in e for y in e if x!=y] for x in range(P)]
def paths(path,used,ends,missing,order=()):
    x=path[-1]
    if len(path)==P-1:
        if x in ends:
            yield path,missing,order
        return
    if len(path)>1 and x in ends:
        return
    for i,y,z in edges[x]:
        if (1<<i)&used or y in path or (y<3 and y not in ends):
            continue
        yield from paths(path+[y],used|(1<<i),ends,missing+[z],order+(i+2,))

maps={}
for st,en in [(2,0),(0,1),(1,0)]:
    count=0
    for path,left,labels in paths([st],0,{st,en},[]):
        count+=1
        palette={x:a%P for a,x in enumerate(path,2)}
        palette[3-st-en]=1
        vals=tuple(palette[x] for x in left)
        if all((y-x)%P not in (P-1,0,1,2) for x,y in enumerate(vals,2)):
            maps[vals]=tuple(palette[(i+j)%P] for i,j in combinations(labels,2))
    print('endpoints',st,en,'paths',count,'cumulative viable transitions',len(maps))

stock={}
pairs=list(combinations(range(1,P),2))
def generate(unused,choices=()):
    d=len(choices)+1
    if d==9:
        stock[choices]=sum(1<<pairs.index(tuple(sorted(((-x)%P,(j-x)%P))))
                           for j,x in enumerate(choices,1))
        return
    for x in range(1,P):
        edge={-x%P,(d-x)%P}
        if edge<=unused:
            generate(unused-edge,choices+(x,))
generate(set(range(1,P)))
print('starters',len(stock))

def cover(rows,occupied=0):
    if not rows:
        return ()
    row=min(rows,key=lambda r:sum(not stock[t]&occupied for t in r))
    rest=rows.copy()
    rest.remove(row)
    for t in row:
        if not stock[t]&occupied:
            ans=cover(rest,occupied|stock[t])
            if ans is not None:
                return (t,)+ans
    return None

def color(key,d):
    if d>8:
        return (key[16-d]+d)%P
    return key[d-1]

def conforms(key,d,vals):
    x=color(key,d)*pow(d,-1,P)%P
    return color(key,2*d)==d*vals[x-2]%P

def test(f,d=0,g=None):
    pool=[t for t in stock if conforms(t,1,f) and (not d or conforms(t,d,g))]
    return cover([[t for t in pool if t[0]==x] for x in range(2,P)])

if __name__=='__main__':
    for ratio in range(2,9):
        counts=Counter(test(f,ratio,g) is not None for f in maps for g in maps)
        print('ratio',ratio,'no cover',counts[False],'has cover',counts[True])
        if counts[True]:
            raise ValueError('unexpected cover')
    # Recompute the one-direction seed and compare it with the saved data.
    saved=Path(__file__).resolve().parent.parent.joinpath('data','partial','seed.txt').read_text(encoding='ascii')
    for f in maps:
        solution=test(f)
        if solution:
            lines=[' '.join(map(str,key)) for key in sorted(solution)]
            lines.append(' '.join(map(str,maps[f])))
            if '\n'.join(lines)+'\n'!=saved:
                raise ValueError('seed differs from data/partial/seed.txt')
            print('one direction seed reproduced')
            break
    else:
        raise ValueError('seed missing')
