"""Independent verification by split enumeration over n! with all denominators."""
import sys
import json
from bisect import bisect_left
from math import factorial
from fractions import Fraction as Q


def check(flag):
    if not flag:
        raise ValueError("experiment")


def integers(cols):
    check(type(cols) is list and all(type(z) is int for z in cols))


def take_prefix(limit,budget):
    chosen=[]
    total=Q(0)
    for j in range(1,limit+1):
        nxt=total+Q(1,j)
        if nxt<budget:
            chosen.append(j)
            total=nxt
    return chosen,total


def options(indices,unit):
    sums={0}
    for k in indices:
        sums=sums.union(x+unit//k for x in sums)
    return sums


def closest(fixed,other,unit):
    best=unit
    for x in other:
        dest=unit-x
        i=bisect_left(fixed,dest)
        # Ignore the exact target if it occurs, looking on both sides.
        for j in range(max(0,i-1),min(i+2,len(fixed))):
            gap=abs(fixed[j]-dest)
            if gap and gap<best:
                best=gap
    return Q(best,unit)


def optimum(indices,unit):
    cut=len(indices)//2
    return closest(sorted(options(indices[:cut],unit)),options(indices[cut:],unit),unit)


def no_real(_):
    raise ValueError('bad JSON number')


def verify(sample,n):
    check(type(sample) is list and len(sample)==5 and type(sample[0]) is int and sample[0]==n)
    allowed=[k for k in range(1,n+1) if 2*k<=n or any(k%r==0 for r in range(2,k))]
    outcomes=[]
    for mode,record in enumerate(sample[1:]):
        check(type(record) is list and len(record)==4)
        integers(record[:3])
        a,b,taken,terms=record
        integers(terms)
        check(terms==sorted(set(terms)) and 1<=min(terms)<=max(terms)<=n)
        gap=sum((Q(1,k) for k in terms),Q(-1))
        check(gap and a==gap.numerator and b==gap.denominator)
        outcomes.append(abs(gap))
        if mode!=1:
            check(taken==-1)
        if mode==0:
            check(terms==take_prefix(n,Q(1))[0])
        if mode==2:
            check(set(terms)<=set(allowed))
    unit=factorial(n)
    tail=list(range(n-11,n+1))
    reserve=sum(Q(1,k) for k in tail)
    candidates=[]
    offsets=sorted(options(tail,unit))
    for k in range(17):
        prefix,value=take_prefix(n-12,1-reserve*k/16)
        if sample[2][2]==k:
            check([j for j in sample[2][3] if j<=n-12]==prefix)
        target=value*unit
        check(target.denominator==1)
        candidates.append(closest(offsets,[target.numerator],unit))
    check(0<=sample[2][2]<=16 and outcomes[1]==min(candidates))
    check(outcomes[2]==optimum(allowed,unit))
    check(outcomes[3]==optimum(list(range(1,n+1)),unit))


if __name__=='__main__':
    try:
        records=json.load(sys.stdin,parse_float=no_real,parse_constant=no_real)
        check(type(records) is list and len(records)==6)
        for i,record in enumerate(records):
            verify(record,20+4*i)
        print("PASS")
    except (ValueError,ArithmeticError,IndexError,TypeError):
        print("REJECT")
        sys.exit(1)
