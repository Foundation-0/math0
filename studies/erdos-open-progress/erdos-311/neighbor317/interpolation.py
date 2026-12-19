"""Independent rational interpolation check with split enumeration."""
from fractions import Fraction as Rat
from math import factorial
import json
import sys


def test(condition):
    if not condition:
        raise ArithmeticError("bad certificate")


def bad(x):
    raise ValueError(x)


def decode(items):
    ret = {}
    for field,val in items:
        test(field not in ret)
        ret[field] = val
    return ret


def ints(values,n):
    test(type(values) is list and len(values)==n and all(type(entry) is int for entry in values))
    return values


def verify(entry,signed):
    test(type(entry) is dict and sorted(entry) == ['C','charge','d','data','density','forms','masks'])
    degree = 4 if signed else 3
    d,c,bound = ints([entry['d'],entry['C'],entry['density']],3)
    test(d+1 == degree and c == (1 if signed else 2))
    names = entry['forms']
    test(type(names) is list and len(names)==degree)
    def evaluate(x,y):
        return [a*x+b*y for a,b in (ints(k,2) for k in names)]
    test(evaluate(0,1)==[0,1,-1,1][:degree] and evaluate(1,0)==[1,0,1,1][:degree])
    local = sorted({u-v for u in [0,1] for v in ([0,1] if signed else [0])})
    codes = ints(entry['masks'],len(local)**2)
    for index,code in enumerate(codes):
        i,j = divmod(index,len(local))
        test(0<code<1<<degree)
        for k,value in enumerate(evaluate(local[i],local[j])):
            test((code>>k)&1 == int(value==0))
    q0,q1,h0,h1 = ints(entry['charge'],4)
    # The slack identity is linear in the triple and degree at most two
    # in a. Three independent triples and three exact nodes suffice.
    for a in (Rat(),Rat(1,4*degree),Rat(1,2*degree)):
        q = q0+q1*a
        h = h0+h1*a
        test(q>=0 and h>=0)
        beta = 1-a
        for v,t,z in ((0,1,1),(1,1,2),(1,2,2)):
            dual = q*((degree-Rat(1,2))*t-beta*((degree-1)*v+z)) + h*(t-beta*z)
            test((bound*a*(z-v)-z+t)*beta == dual)
    test(bound==2*(degree-1))
    outputs = entry['data']
    test(type(outputs) is list and len(outputs)==11)
    for size,record in enumerate(outputs,1):
        count,p,q = ints(record,3)
        scale = factorial(size)
        def half(first):
            acc = [0]
            for k in range(first,size+1,2):
                term = scale//k
                acc = acc + [u+term for u in acc] + ([u-term for u in acc] if signed else [])
            return acc
        offset = 0 if signed else scale
        nums = {i+j-offset for i in half(1) for j in half(2)}
        nums.discard(0)
        actual = sorted({abs(m) for m in nums})
        closest = Rat(actual[0],scale)
        test(count==len(actual) and p==closest.numerator and q==closest.denominator)
        if size<=7:
            L = next(m for m in range(1,scale+1) if all(m%k==0 for k in range(1,size+1)))
            pool = sorted({m//(scale//L) for m in nums},key=abs)
            primes = [k for k in range(2,size+1) if 2*k>size and all(k%j!=0 for j in range(2,k))]
            for i,x in enumerate(pool):
                for y in pool[:i]:
                    if abs(y)==abs(x):
                        continue
                    H = abs(x*y*(x*x-y*y if signed else x-y))
                    test(H <= c*abs(y)*abs(x)**d and H>0 and all(H%r==0 for r in primes))


if __name__ == "__main__":
    try:
        packet = json.load(sys.stdin,object_pairs_hook=decode,parse_constant=bad,parse_float=bad)
        test(isinstance(packet,list) and len(packet)==2)
        verify(packet[0],False)
        verify(packet[1],True)
    except (ArithmeticError, ValueError, TypeError, KeyError, IndexError):
        sys.stdout.write('REJECT\n')
        sys.exit(1)
    sys.stdout.write('PASS\n')
