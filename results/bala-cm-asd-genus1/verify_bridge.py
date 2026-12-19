"""Standalone checks via the Taylor coefficients of the logarithmic weight."""
from math import comb
from fractions import Fraction

def verify(statement, evidence):
    if not statement:
        raise ArithmeticError(evidence)

def residue(x,q):
    return x.numerator*pow(x.denominator,-1,q)%q

def theta(p,s,depth,limit):
    # H_alpha(0)=-log(4^(p-1))/p. Nonconstant terms from D log alpha = s/y.
    q=p**depth
    u=4**(p-1)-1
    h0=sum(Fraction((-u)**i,i*p) for i in range(1,2*depth+5))
    h=residue(h0,q)
    w=[1]
    out=[0]
    for i in range(limit):
        if i and i%s==0:
            k=i//s
            w.append(w[-1]*Fraction(2*k-1,2*k))
            h+=residue((w[k]-(w[k//p] if k%p==0 else 0))/k,q)
        out.append(h%q)
    return out

def original(N,L,s):
    # mN=-L, so all terms past the first zero can be dropped.
    return sum(comb(N,k)*(-4)**(N-k)*comb(2*k,k)*(-1)**(s*k)*comb(L-1,s*k)
               for k in range(1+min((L-1)//s,N)))

def paired(N,L,s,q,weights):
    # CT_z P F^N = -4 y CT_z F^(N-1).
    # y=sqrt(1-u) with u=t^s.
    yw=weights[:L+1]
    for j in range(1,L//s+1):
        b=-comb(2*j,j)//(2*j-1)*pow(4,-j,q)%q
        for h in range(s*j,L+1):
            yw[h]=(yw[h]+b*weights[h-s*j])%q
    g=[(-1)**i*comb(L,i)%q for i in range(L+1)]
    total=0
    for k in range(min(N-1,L//s)+1):
        factor=-4*comb(N-1,k)*(-4)**(N-1-k)*comb(2*k,k)
        total+=factor*sum(g[i]*yw[i-s*k] for i in range(s*k,L+1))
    return total%q

def main():
    count=0
    comparisons=0
    detected=0
    for p in (5,7,11,13):
        for s in (3,4):
            a=p-sum(1 for i in range(p) for j in range(p)
                    if (j*j-i**3-(1 if s==3 else -i))%p==0)
            limit=max(2*p**3,25*p*p)
            t=theta(p,s,5,limit)
            for j in range(1,limit//(p*p)+1):
                q=p
                while j%q==0:
                    q*=p
                verify((t[p*p*j]-a*t[p*j]+p*t[j])%q==0,('Cartier',s,p,j))
                count+=1
            for r in range(1,4 if p<=7 else 3):
                for n in (1,2):
                    N=n*p**r
                    L=N
                    delta=original(N,L,s)-original(N//p,L//p,s)
                    q=p**r
                    verify(delta%q==0,('integrality',s,p,N))
                    normalized=residue(Fraction(delta,N),q)
                    verify(paired(N,L,s,q,t)==normalized,('transfer',p,s,N))
                    comparisons+=1
                    # Replacing theta by H_alpha removes the essential G factor.
                    bad=[(t[i+1]-t[i])%q for i in range(L+1)]
                    detected+=int(paired(N,L,s,q,bad)!=normalized)
    verify(detected>0,'wrong measure survived')
    print('Cartier coefficients',count,'constant terms',comparisons,'wrong measure rejected',detected,'PASS')

if __name__=='__main__':
    main()
