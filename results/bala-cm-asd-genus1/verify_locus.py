"""Exact local tests. No imports from the ASD computations or reference scripts."""
from math import comb

def demand(ok, context):
    if not ok:
        raise ValueError(context)

def coeffs(N,M,s):
    # Pascal product in increasing powers of the base c.
    a = []
    upper = 1
    for k in range(N+1):
        a.append(comb(N,k)*comb(2*k,k)*upper)
        if k<N:
            for j in range(s*k+1,s*k+s+1):
                upper, rem = divmod(upper*(M+j),j)
                demand(rem==0,(M,j))
    return a[::-1]

def poly(a,c,q):
    v = 0
    for term in reversed(a):
        v = (v*c+term)%q
    return v

def ord5(v):
    if v==0:
        raise ValueError("zero has no finite order")
    count = 0
    while v%5==0:
        count+=1
        v//=5
    return count

def constant_term(N,c,q):
    # m=0 is CT (X+X^-1+2+c)^N. Independent of upper-binomial computation.
    return sum(comb(N,2*k)*comb(2*k,k)*pow(c+2,N-2*k,q)
               for k in range(N//2+1))%q

def main():
    roots = [x for x in range(125) if (poly(coeffs(5,0,1),x,125)-x-2)%125==0]
    demand(roots==[0,49,72,121,123],roots)
    table = [[0,25,100,0,50],[0,75,50,0,75],[0,35,70,115,80],
             [0,85,120,40,5],[0,75,60,105,95]]
    print('m=0 roots',roots)
    for s in (1,2,3,4,5,6,11,100):
        residues = [(poly(coeffs(5,-5,s),x,125)-x)%125 for x in roots]
        demand(residues==table[min(s,5)-1],(s,residues))
        print('m=-1',s,residues)
    # Test every one-digit child of a surviving parent through R=5.
    # At m=0 expand via CT at b and drop j with je >= 3R.
    branches=0
    for b in (0,-4):
        for r in range(2,6):
            q=5**(3*r)
            def perturb(N,d):
                return sum(comb(N,j)*pow(d,j,q)*(-1 if b else 1)**(N-j)*comb(2*(N-j),N-j)
                           for j in range(min(N,(3*r-1)//(r+1))+1))%q
            for digit in range(5):
                d=digit*5**(r+1)
                delta=(perturb(5**r,d)-perturb(5**(r-1),d))%q
                demand(ord5(delta)==3*r-1 if digit else delta==0,(b,r,d,delta))
                if r<=4:
                    demand(delta==(constant_term(5**r,b+d,q)-constant_term(5**(r-1),b+d,q))%q,
                           ('Laurent mismatch',r,b,d))
                branches+=1
    print('one-digit children through R=5',branches)
    positives=0
    for s in (1,2,3,4,5,6,11):
        for m in (-7,-1,0,1,5):
            for n in (1,2,5):
                for r in (1,2,3):
                    N=n*5**r
                    q=5**(3*r)
                    a=coeffs(N,m*N,s)
                    l=coeffs(N//5,m*(N//5),s)
                    for b in ((0,-4) if s<3 else (0,)):
                        for digit in (-1,0,1,3):
                            c=b+digit*5**(r+2)
                            demand(poly(a,c,q)==poly(l,c,q),(s,m,n,r,c))
                            positives+=1
    # Direct verification of shifted values with M held fixed.
    bounds=0
    for s in (1,2):
        for a in range(4):
            N=5**a
            for m in (-2,0,3):
                M=m*N
                shifted=coeffs(N,M,s)
                for j in range(1,N+1):
                    v=poly(coeffs(N-j,M,s),-4,5**(a+1))
                    t=2*j
                    h=0
                    while t>=5:
                        t//=5
                        h+=1
                    demand(v%5**max(0,a-h)==0,('bound',N,j,m,s))
                    if j==1:
                        der=poly([k*shifted[k] for k in range(1,N+1)],-4,5**(a+1))
                        demand((der-N*v)%5**(a+1)==0,('fixed shift',N,m))
                    bounds+=1
    # Negative controls: wrong center, too broad a ball, moving M in derivative.
    demand((poly(coeffs(5,-5,3),-4,125)+4)%125==115,'s=3')
    demand((constant_term(25,125,15625)-constant_term(5,125,15625))%15625!=0,'radius')
    demand(poly(coeffs(4,5,1),-4,125)!=poly(coeffs(4,4,1),-4,125),'moving M')
    print('ball samples',positives,'shift bounds',bounds,'negative controls 3 PASS')

if __name__=='__main__':
    main()
