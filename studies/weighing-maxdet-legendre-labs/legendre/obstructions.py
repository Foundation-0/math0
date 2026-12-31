"""Small exhaustive LP compression obstructions. No external packages or input files.

A triple (n,g,d) excludes simultaneous invariance by multiplication by g modulo n
using the quotient modulo d. See NOTES.md for the reductions in parity_rows.
"""
from math import gcd

JOBS = (
    (115,6,5), (115,47,23),
    (145,16,5), (145,41,5), (145,88,29),
    (159,10,3),
    (161,8,7), (161,139,7),
    (169,14,13),
    (175,76,7), (175,99,5), (175,36,5),
    (177,4,3),
    (185,149,5), (185,6,5), (185,154,5), (185,11,5), (185,16,5),
    (187,21,17), (187,89,17),
    (195,118,39), (195,7,3), (195,11,5), (195,19,3),
)
PARITY = ((115,91,23), (159,52,53), (187,120,11))
AXIS = ((115,22,5),(145,28,5))
FROBENIUS = ((161,22,23),)


def orbits(n,g):
    if gcd(n,g)!=1:
        raise ValueError("nonunit multiplier")
    seen=set()
    for a in range(n):
        if a in seen:
            continue
        block=[]
        while a not in seen:
            seen.add(a)
            block.append(a)
            a=a*g%n
        yield block


def projected_rows(n,g,d):
    """All possible projected negative-support counts by projected orbit."""
    base=list(orbits(n,g))
    for block in orbits(d,g):
        values={0}
        for atom in base:
            c=sum(x%d==block[0] for x in atom)
            if c:
                values |= {v+c for v in values}
        yield block, sorted(values)


def parity_rows(n,g,d):
    """Use the mod-4 restriction on symmetric negative-support compressions."""
    if g%d!=d-1 or n%4!=3 or d%2!=1:
        raise ValueError("invalid symmetric case")
    m=n//d
    odd=((n-3)//4)%2
    for block in orbits(d,g):
        start=1 if block[0]==0 else odd
        values=list(range(start,m+1,2))
        if n==159 and d==53:
            # X=J+2U, Y=J+2V. U^2+V^2=20I+6J in the group ring.
            # Reduction mod 2 then mod 4 forces U_i,V_i odd off zero.
            if block[0]:
                values=[v for v in values if v%4==3]
        yield block, values


def minimum(size,weight):
    """Minimum sum of squares of size integers with the given sum."""
    if not size:
        return 0 if weight==0 else 10**9
    q,r=divmod(weight,size)
    return q*q*size+(2*q+1)*r


def doubling(n,g,d):
    """Symmetric projected supports X=I+2U, Y=I+2V, with U+V mod 2
    alternating or constant on the single doubling orbit modulo sign.
    """
    if n%8!=3 or g%d!=d-1 or n%d:
        raise ValueError("bad doubling hypothesis")
    h=d//2
    orbit={s*pow(2,i,d)%d for i in range(h) for s in (-1,1)}
    if len(orbit)!=d-1:
        raise ValueError("expected one orbit modulo sign")
    a=(n-3)//8
    b=a*(n//d)
    if b%2:
        if h%2!=1:
            raise ValueError("alternation not excluded")
        return
    if n//d!=5:
        raise ValueError("three-state count needs fibers of size 5")
    profiles=[]
    # U is symmetric, 0 <= U_i <= 2, sum U=(n-3)/4.
    for z in (0,1,2):
        for ones in range(h+1):
            for twos in range(h-ones+1):
                if z+2*ones+4*twos==(n-3)//4:
                    profiles.append((z+z*z+2*ones+8*twos,ones))
    for e,p in profiles:
        for f,q in profiles:
            if e+f==a+b and (p==q or p+q==h):
                raise ArithmeticError("doubling test inconclusive")


def exclude(n,g,d,parity):
    if n%d or n%2!=1:
        raise ValueError("invalid LP parameters")
    k=(n-1)//2
    lam=(k-1)*(n//d)
    diagonal=lam+k+1
    rows=list((parity_rows if parity else projected_rows)(n,g,d))
    rows.sort(key=lambda item:(len(item[1]),-len(item[0])))
    # A stronger single-row norm lower bound using the allowed support counts.
    costs={0:0}
    for block,choices in rows:
        new={}
        for t,e in costs.items():
            for x in choices:
                s=t+len(block)*x
                if s<=k:
                    new[s]=min(new.get(s,10**9),e+len(block)*x*x)
        costs=new
    if k not in costs or 2*costs[k]>diagonal:
        return 0
    ceiling=diagonal-costs[k]
    vectors=set()
    v=[0]*d
    shifts=range(d//2+1)

    def search(i,left,total,energy):
        if i==len(rows):
            if total!=k:
                raise ArithmeticError("sum pruning failure")
            p=tuple(sum(a*b for a,b in zip(v,v[j:]+v[:j])) for j in shifts)
            vectors.add(p)
            if (diagonal-p[0],)+tuple(lam-x for x in p[1:]) in vectors:
                raise ArithmeticError(f"inconclusive ((n,g,d)={(n,g,d)})")
            return
        block,choices=rows[i]
        left-=len(block)
        for x in choices:
            s=total+len(block)*x
            e=energy+len(block)*x*x
            if s>k or e+minimum(left,k-s)>ceiling:
                continue
            for a in block:
                v[a]=x
            search(i+1,left,s,e)
    search(0,d,0,0)
    return len(vectors)


def fixed_axis(n,g,d):
    """g acts transitively on the four nonzero classes and by -1 mod m."""
    m=n//d
    if d!=5 or n%d or gcd(d,m)!=1 or g%m!=m-1 or pow(g,2,d)!=d-1:
        raise ValueError("bad fixed-axis assumptions")
    k=(n-1)//2
    lam=k-1
    candidates=[]
    for t in range(m+1):
        z=k-4*t
        if 0<=z<=m:
            candidates.append((z,z*z+4*t*t))
    for z,e in candidates:
        for y,f in candidates:
            if e+f!=lam*m+k+1:
                continue
            if (lam%2 and z+y>=m-1) or (lam%2==0 and abs(z-y)<=1):
                raise ArithmeticError("fixed-axis test inconclusive")


def frobenius(n,g,d):
    """Check the hypotheses of the odd-degree characteristic-3 lemma twice."""
    if n%d or g%d!=d-1 or pow(3,11,d)!=1 or not d%3:
        raise ValueError("bad projection for Frobenius")
    m=n//d
    k=(n-1)//2
    a,b=k+1,m*(k-1)
    for _ in range(2):
        if a%3:
            raise ValueError("characteristic-3 lemma inapplicable")
        c=k*pow(d,-1,3)%3
        k=(k-c*d)//3
        m=(m-c)//3
        b-=2*d*c*c+12*c*k
        if a%9 or b%9:
            raise ValueError("nonintegral division")
        a,b=a//9,b//9
    if 0<=k<=m*d:
        raise ArithmeticError("Frobenius test inconclusive")


def verify():
    for n,g,d in JOBS:
        exclude(n,g,d,False)
    for n,g,d in PARITY:
        if n%8==3:
            doubling(n,g,d)
        else:
            exclude(n,g,d,True)
    for args in AXIS:
        fixed_axis(*args)
    for args in FROBENIUS:
        frobenius(*args)
    return len(JOBS)+len(PARITY)+len(AXIS)+len(FROBENIUS)


if __name__=='__main__':
    print('OBSTRUCTION',verify(),'restricted cases')
