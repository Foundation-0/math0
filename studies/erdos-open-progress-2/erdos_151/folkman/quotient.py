"""Coset quotient, fraction-free pivots, and balanced cyclic gap recursion."""
import json
import pathlib

def det(A):
    B=[list(row) for row in A]
    last=1
    for i in range(len(B)-1):
        pivot=B[i][i]
        if not pivot:
            raise ValueError("zero pivot")
        for j in range(i+1,len(B)):
            for k in range(i+1,len(B)):
                x=B[j][k]*pivot-B[i][k]*B[j][i]
                if x%last:
                    raise ArithmeticError
                B[j][k]=x//last
        last=pivot
    return B[-1][-1]

def spectrum(minors,poly):
    S={x**5 % 941 for x in range(1,941)}
    orbits=[]
    unseen=set(range(941))
    while unseen:
        a=min(unseen)
        orbit={a*s%941 for s in S}
        if not orbit<=unseen:
            raise ValueError("not a partition")
        unseen-=orbit
        orbits.append(orbit)
    if list(map(len,orbits)) != [1]+[188]*5:
        raise ValueError("degree")
    Q=[]
    for X in orbits:
        rows={tuple(sum((y-x)%941 in S for y in Y) for Y in orbits) for x in X}
        if len(rows)!=1:
            raise ValueError("inequitable")
        Q.append(rows.pop())
    A=[[100*v+2418*(i==j) for j,v in enumerate(row)] for i,row in enumerate(Q)]
    ds=[det([row[:r] for row in A[:r]]) for r in range(1,7)]
    if ds!=minors or min(ds)<=0 or len(poly)!=7:
        raise ValueError("minor mismatch")
    for t in range(200,207):
        D=[[t*(i==j)-Q[i][j] for j in range(6)] for i in range(6)]
        if det(D)!=sum(v*t**k for k,v in enumerate(poly)):
            raise ValueError("characteristic polynomial")

def block(B):
    size,distances,alpha=B
    if any(type(t)!=int for t in [size,alpha,*distances]) or not 1<=alpha<size<=105:
        raise ValueError("block size")
    if sorted(set(distances))!=distances or not set(distances)<=set(range(1,size//2+1)):
        raise ValueError("distances")
    row=[sum(1<<j for j in range(size) if min(abs(i-j),size-abs(i-j)) in distances) for i in range(size)]
    for i in range(size):
        for j in range(i):
            if row[i]>>j&1 and row[i]&row[j]:
                raise ValueError("triangle")
    k=alpha+1
    def scan(mask,taken):
        if taken==k:
            raise ValueError("independence bound")
        permitted=(1<<((size*taken)//k+1))-1
        while mask&permitted and mask.bit_count()+taken>=k:
            v=(mask&-mask).bit_length()-1
            mask^=1<<v
            scan(mask&~row[v],taken+1)
    scan(((1<<size)-2)&~row[0],1)

def verify(C):
    if sorted(C)!=['blocks','cutoff','minors','polynomial'] or C['cutoff']!=476:
        raise ValueError("claim")
    spectrum(C['minors'], C['polynomial'])
    for B in C['blocks']:
        block(B)
    upper=[0]
    for m in range(1,942):
        upper.append(min(upper[max(0,m-n)]+k for n,_,k in C['blocks']))
        degree=188 if m==941 else (21218*m-2418*941)//94100+1
        if m>=C['cutoff'] and upper[m]>degree:
            raise ValueError("order gap")
    return 'PASS induced orders 476..941'

if __name__=="__main__":
    with pathlib.Path(__file__).with_name("certificate.json").open() as stream:
        print(verify(json.load(stream)))
