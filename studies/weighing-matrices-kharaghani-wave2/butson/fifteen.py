"""Re-enumerate the order-5 and order-7 symmetries of BH(15,12) independently."""
from functools import lru_cache
from itertools import product, combinations_with_replacement, permutations

# Each class in Z[x]/Phi12 has four coefficients. A signed digit in radix 64
# is sufficient here, with at most 15 summands in each coefficient equation.
D = 64
R = D**4
Z = [1,D,D**2,D**3,D**2-1,D**3-D]
Z += [-x for x in Z]


def check7():
    target=-1+2*D+D**2-D**3
    sets=[]
    for t in [target,-1-target]:
        keys=set()
        count=0
        for block in combinations_with_replacement(range(12),7):
            if sum(Z[e] for e in block)!=t:
                continue
            for w in set(permutations(block)):
                count+=1
                keys.add(tuple(sum(Z[w[i]-w[(i+h)%7]] for i in range(7)) for h in (1,2,3)))
        if (count,len(keys))!=(70560,10050):
            raise ValueError('order-7 census')
        sets.append(keys)
    if any(tuple(-1-x for x in key) in sets[1] for key in sets[0]):
        raise ValueError('order-7 candidate')
    print('Order 7 excluded by disjoint sets of 10050 PAF triples',flush=True)


def canonical(w):
    return min(tuple((w[(j+i)%5]-w[j])%12 for i in range(5)) for j in range(5))


@lru_cache(None)
def correlation(a,b):
    return tuple(tuple((a[i]-b[(i+h)%5])%12 for i in range(5)) for h in range(5))


# Arrays in (Z[x]/Phi12)^5 are packed in five radix-R places. Rotation is
# multiplication by R modulo R^5-1. Zero modulo R^5-1 forces every coefficient
# to vanish by the bound 15*(64^20-1)/63 < 64^20-1.
MOD=R**5-1


@lru_cache(None)
def alignments(a,b):
    e=correlation(a,b)
    powers=[sum(R**h*sum(Z[(t+k)%12] for t in f) for h,f in enumerate(e)) for k in range(4)]
    powers += [powers[2]-powers[0],powers[3]-powers[1]]
    powers += [-x for x in powers]
    return frozenset(x*R**h%MOD for x in powers for h in range(5))


def check5():
    reps=sorted({canonical((0,)+t) for t in product(range(12),repeat=4)})
    groups={}
    for w in reps:
        k=sum(Z[e]*R**h for h,row in enumerate(correlation(w,w)[1:3]) for e in row)
        groups.setdefault(k,[]).append(w)
    if (len(reps),len(groups))!=(4148,2138):
        raise ValueError('order-5 census')
    other={x:{y for y in groups if -x-y in groups} for x in groups}
    transforms={}
    for w in reps:
        transforms[w]=[canonical(tuple((w[j*u%5]*v)%12 for j in range(5))) for u in (1,2,3,4) for v in (1,5,7,11)]
    count=options=raw=0
    for x in sorted(groups):
        for y in sorted(other[x]):
            z=-x-y
            raw+=len(groups[x])*len(groups[y])*len(groups[z])
            for a,b,c in product(groups[x],groups[y],groups[z]):
                if not a<=b<=c:
                    continue
                if any(sorted(row)<[a,b,c] for row in zip(transforms[a],transforms[b],transforms[c])):
                    continue
                count+=1
                for i in other[x]:
                    for j in other[y].intersection(other[i]):
                        k=-i-j
                        if k not in other[z]:
                            continue
                        for d,e,f in product(groups[i],groups[j],groups[k]):
                            options+=1
                            # Row scaling and rotation permit normalizing the
                            # first term. The remaining two range independently.
                            first=sum(R**h*sum(Z[t] for t in v) for h,v in enumerate(correlation(a,d)))
                            right=alignments(c,f)
                            if any((-first-w)%MOD in right for w in alignments(b,e)):
                                raise ValueError('order-5 candidate')
    if (raw,count,options)!=(127572,1585,241334):
        raise ValueError((raw,count,options))
    print('Order 5 excluded after 241334 block choices and all relative alignments')


if __name__=='__main__':
    check7()
    check5()
