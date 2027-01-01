"""Float sanity check (solver side) of MacWilliams + general-q shadow conventions on random projectors, q=2,3."""
import numpy as np, itertools
from math import comb
from lpcore import kraw, shadow_coef
rng=np.random.default_rng(1)
def hw(q):
    w=np.exp(2j*np.pi/q); X=np.roll(np.eye(q),1,axis=0); Z=np.diag([w**k for k in range(q)])
    return [(np.linalg.matrix_power(X,a)@np.linalg.matrix_power(Z,b),int(a!=0 or b!=0)) for a in range(q) for b in range(q)]
def enums(P,n,q):
    basis=hw(q); A=np.zeros(n+1); B=np.zeros(n+1); K=np.trace(P).real
    for combo in itertools.product(basis,repeat=n):
        E=np.array([[1]]); wt=0
        for M,w in combo: E=np.kron(E,M); wt+=w
        A[wt]+=abs(np.trace(E@P))**2; B[wt]+=np.trace(E@P@E.conj().T@P).real
    return A/K**2, B/K
worst={'MW':0,'SH':0,'BA':0}
for q,n,K in [(2,2,1),(2,3,1),(2,3,2),(2,4,3),(2,4,1),(3,2,1),(3,2,2),(3,3,1),(3,3,4)]:
    for trial in range(3):
        G=rng.normal(size=(q**n,K))+1j*rng.normal(size=(q**n,K)); Q,_=np.linalg.qr(G); P=Q@Q.conj().T
        A,B=enums(P,n,q)
        Bmw=[K/q**n*sum(kraw(j,i,n,q*q)*A[i] for i in range(n+1)) for j in range(n+1)]
        worst['MW']=max(worst['MW'],max(abs(B-Bmw)))
        S=[sum(shadow_coef(j,i,n,q)*A[i] for i in range(n+1)) for j in range(n+1)]
        worst['SH']=min(worst['SH'],min(S)); worst['BA']=min(worst['BA'],min(B-A))
        if K==1: worst['MW']=max(worst['MW'],max(abs(A-B)))   # K=1: A=B
print('max |B - MacWilliams(A)| =',worst['MW'],' min shadow S_j =',worst['SH'],' min(B-A) =',worst['BA'])
