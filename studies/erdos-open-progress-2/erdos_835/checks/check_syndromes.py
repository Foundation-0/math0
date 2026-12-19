"""Direct integer tests of the single-class difference count, including k=4."""
from itertools import product
from math import comb

def check(ok, err):
    if not ok:
        raise ArithmeticError(err)

def witt():
    # Exhaust a 6-dimensional ternary code and take weight-six supports.
    vals=set()
    for v in product(range(3), repeat=6):
        z=[sum(v[1:])%3]
        for i in range(5):
            row=(0,1,-1,-1,1)
            z.append((v[0]+sum(row[(i-j)%5]*v[j+1] for j in range(5)))%3)
        s=sum(1<<i for i,x in enumerate(v+tuple(z)) if x)
        if s.bit_count()==6:
            vals.add(s)
    return vals

def verify(k,C):
    p=k+1
    n=1<<(2*k)
    middle=[x for x in range(n) if x.bit_count()==k]
    check(len(C)*p==len(middle) and C<=set(middle),"wrong class size")
    for t in range(n):
        if t.bit_count()==k-1:
            check(sum((t & x)==t for x in C)==1,"invalid system")
    periods=[]
    count=0
    for delta in range(n):
        if delta.bit_count()%2:
            continue
        d=delta.bit_count()//2
        count+=1
        m=sum((x in C)!=((x^delta) in C) for x in middle if (x^delta).bit_count()==k)
        M=comb(2*d,d)*comb(2*k-2*d,k-d)
        r=comb(k,d)
        term=0
        if 2*d==k:
            term=(k-1)*((-1)**d*r-2**k)*(p*int(delta in C)-1)
        check(r*p*p*m==2*(k*M*(r-(-1)**d)+r*term),"correlation")
        if m==0:
            periods.append(delta)
    check(periods==sorted({0,n-1}|(C)),("periods",periods[:20],n-1))
    print("k",k,"blocks",len(C),"even differences",count,"zero mismatch",len(periods))

planes={x for x in range(256) if x.bit_count()==4 and
        all((x&mask).bit_count()%2==0 for mask in (170,204,240))}
verify(2,{3,12})
verify(4,planes)
verify(6,witt())
# Controls: replacing any one block of the S(3,4,8) by a non-block must be rejected.
outside=sorted(x for x in range(256) if x.bit_count()==4 and x not in planes)
caught=0
for n,x in enumerate(sorted(planes)):
    try:
        verify(4,(planes-{x})|{outside[n]})
    except ArithmeticError:
        caught+=1
    else:
        raise ArithmeticError(("mutation accepted",x))
print("controls rejected",caught,"of",len(planes))
for k in (16,18,22,28,30,36,40,126,256):
    for d in range(1,k//2+1):
        w=comb(k,d)
        if comb(2*d,d)*(w+k*(-1)**d)>=2*(k+1)*w:
            break
    print("k",k,"forced distinct up to",d-1,"group order at least",comb(2*k,d-1))
