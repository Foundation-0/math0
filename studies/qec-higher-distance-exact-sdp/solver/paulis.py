import numpy as np, itertools
I2=np.eye(2,dtype=complex); X=np.array([[0,1],[1,0]],dtype=complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]).astype(complex)
P1=[I2,X,Y,Z]
def pauli(lbl):
    m=np.array([[1]],dtype=complex)
    for c in lbl: m=np.kron(m,P1[c])
    return m
def labels(n): return list(itertools.product(range(4),repeat=n))
def mult(a,b):  # label of product (Hermitian) and phase: sigma_a sigma_b = w sigma_{a+b}
    tab={(1,2):(3,1j),(2,1):(3,-1j),(2,3):(1,1j),(3,2):(1,-1j),(3,1):(2,1j),(1,3):(2,-1j)}
    w=1;c=[]
    for x,y in zip(a,b):
        if x==0: c.append(y)
        elif y==0: c.append(x)
        elif x==y: c.append(0)
        else: z,ph=tab[(x,y)]; c.append(z); w*=ph
    return tuple(c),w
def rand_proj(n,K,rng):
    A=rng.normal(size=(2**n,K))+1j*rng.normal(size=(2**n,K)); Q,_=np.linalg.qr(A); return Q@Q.conj().T
