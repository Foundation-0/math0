"""Independent bit-set enumeration for the W(11) inversion-row obstruction."""
import json
from itertools import combinations,product
from pathlib import Path

TABLE=Path(__file__).resolve().parent.parent/'results'/'cages'/'inversion.json'

def enumerate_rows():
    log={pow(2,i,11):i for i in range(10)}
    fields=[31<<(5*i) for i in range(10)]
    full=(1<<50)-1
    keep=[]
    for s in range(10):
        for c in range(5):
            blocked=sum(1<<(5*t+(-2*log[(s-t)%11]-c)%5) for t in range(10) if t!=s)
            keep.append(full^blocked)
    def coverage(valid):
        return all(valid&field for field in fields)
    def generate(domain,residual,t):
        if t==10:
            yield residual
            return
        available=fields[t]&domain
        while available:
            one=available&-available
            available-=one
            allowed=keep[one.bit_length()-1]&residual
            if coverage(allowed):
                yield from generate(domain,allowed,t+1)
    def rotate(mask,shift):
        # Shift each five-bit block by the same amount modulo five.
        lo=((1<<(5-shift))-1)*(full//31)
        return ((mask&lo)<<shift)|((mask&~lo)>>(5-shift))
    first=pairs=triples=bound=0
    twice={x:2*log[x]%5 for x in range(1,11)}
    cases=[0,0]
    def decomp(v):
        while v:
            u=v&-v
            v-=u
            yield u.bit_length()-1
    seen=set()
    def scaled(mask,c):
        # Replace every column s by c*s and subtract log(c) from each
        # allowable color. This is a bijection of completion problems.
        shifted=rotate(mask,(-log[c])%5)
        return sum(((shifted>>(5*i))&31)<<(5*(((i+1)*c)%11-1)) for i in range(10))
    def attempt(a,b):
        cases[0]+=1
        if (a,b) in seen:
            return None
        for c in range(1,11):
            seen.add((scaled(a,c),scaled(b,c)))
        widths=[a&rotate(b,twice[x]) for x in range(1,11)]
        def descend(domain,demand,slots):
            cases[1]+=1
            if demand<=0:
                return []
            options=[]
            for x,val in enumerate(domain,1):
                if val:
                    positions=[f&val for f in fields if f&val]
                    capacity=len(positions)
                    options.append((capacity if capacity==10 else min(3,capacity),x,positions))
            options.sort(reverse=True)
            if sum(item[0] for item in options[:slots])<demand:
                return None
            cap,x,positions=options[0]
            other=sum(item[0] for item in options[1:slots])
            child=domain[:]
            child[x-1]=0
            for count in [10,3,2,1]:
                if not demand-other<=count<=cap:
                    continue
                for chosen in combinations(positions,count):
                    for choice in product(*(decomp(z) for z in chosen)):
                        mask=full
                        for bit in choice:
                            mask&=keep[bit]
                        new=[v&rotate(mask,twice[(x-i)%11]) if v else 0 for i,v in enumerate(child,1)]
                        res=descend(new,demand-count,slots-1)
                        if res is not None:
                            return [(x,choice)]+res
            return descend(child,demand,slots)
        return descend(widths,18,8)

    for a in generate(full,full,0):
        first+=1
        # For each possible second row retain the separate forbidden-color
        # mask for use on the nine rows outside the marked triple.
        for b in generate(a,full,0):
            found=attempt(a,b)
            if found is not None:
                raise ValueError('compatible completion found')
            if not coverage(a&b):
                continue
            pairs+=1
            for c in generate(a&b,full,0):
                triples+=1
                capacities=[]
                for x in range(2,11):
                    allowed=a&rotate(b,2*log[x]%5)&rotate(c,2*log[x-1]%5)
                    width=sum(bool(allowed&field) for field in fields)
                    capacities.append(10 if width==10 else min(width,3))
                bound=max(bound,sum(sorted(capacities)[-7:]))
    return dict(viable_first=first,viable_pairs=pairs,triples=triples,max_extra=bound,complete_pairs=cases[0],python_nodes=cases[1])

def main():
    expected=json.loads(TABLE.read_text())
    actual=enumerate_rows()
    if actual!=expected or actual['max_extra']!=9:
        raise ValueError('inversion obstruction')
    print(f"W(11) inversion obstruction checked on {actual['complete_pairs']} pairs and {actual['triples']} triples, at most 37 residual deletions")

if __name__=='__main__':
    main()
