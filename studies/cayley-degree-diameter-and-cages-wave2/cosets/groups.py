"""Emit natural permutation generators and targets as whitespace-delimited records."""
from itertools import product
from math import factorial, gcd
from pathlib import Path
import json
import sys

def cycle(n,*cycles):
    p=list(range(n))
    for cyc in cycles:
        for i,x in enumerate(cyc):
            p[x]=cyc[(i+1)%len(cyc)]
    return p

def sym(n,alt=False):
    return [cycle(n,range(n-int(alt and n%2==0))),cycle(n,(0,n-1,1) if alt else (0,1))]

def cyclic(m):
    return [cycle(m,range(m))]

def dihedral(m):
    return cyclic(m)+[[-i%m for i in range(m)]]

def direct(a,b):
    m,n=len(a[0]),len(b[0])
    return [x+list(range(m,m+n)) for x in a]+[list(range(m))+[m+y for y in x] for x in b]

def wreath(a,b):
    m,n=len(a[0]),len(b[0])
    return [x+list(range(m,m*n)) for x in a]+[[m*y+i for y in x for i in range(m)] for x in b]

class Field:
    def __init__(self,q):
        p,r,coef={
            4:(2,2,[1,1]),8:(2,3,[1,1,0]),9:(3,2,[2,0]),
            16:(2,4,[1,1,0,0]),25:(5,2,[2,0]),27:(3,3,[1,1,0]),
            32:(2,5,[1,0,1,0,0]),49:(7,2,[6,0])
        }.get(q,(q,1,[0]))
        R=self.R=range(q)
        self.basis=[p**i for i in range(r)]
        digits=[[i//b%p for b in self.basis] for i in R]
        def enc(c):
            return sum(v%p*b for v,b in zip(c,self.basis))
        def mul(a,b):
            c=[0]*(2*r-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    c[i+j]+=x*y
            for i in range(2*r-2,r-1,-1):
                for j,y in enumerate(coef):
                    c[i-r+j]+=c[i]*y
            return enc(c)
        self.A=[[enc(x+y for x,y in zip(a,b)) for b in digits] for a in digits]
        self.M=[[mul(a,b) for b in digits] for a in digits]
        self.I=[0]+[v.index(1) for v in self.M[1:]]
        self.N=[v.index(0) for v in self.A]
        self.gen=next((z for z in R[1:] if z not in {v[x] for x,v in enumerate(self.M)}),1)
        self.p=p
    def pgl2(self,gl):
        R,A,M,I,N=self.R,self.A,self.M,self.I,self.N
        q=len(R)
        a=[A[x]+[q] for x in self.basis]
        a.append([q]+[N[I[x]] for x in R[1:]]+[0])
        if gl:
            a.append(M[self.gen]+[q])
        return a
    def sl2(self,aff=False,gl=False):
        R,A,M,N=self.R,self.A,self.M,self.N
        pts=list(product(R,repeat=2))[int(not aff):]
        ids={z:i for i,z in enumerate(pts)}
        a=[[ids[A[x][M[y][z]],y] for x,y in pts] for z in self.basis]
        a.append([ids[N[y],x] for x,y in pts])
        if aff:
            a.append([ids[A[x][1],y] for x,y in pts])
        if gl:
            powers={1}
            for z in R[1:]:
                powers={1}
                t=z
                while t not in powers:
                    powers.add(t)
                    t=M[t][z]
                if len(powers)==len(R)-1:
                    break
            a.append([ids[M[x][z],y] for x,y in pts])
        return a
    def psl3(self):
        R,A,M,I=self.R,self.A,self.M,self.I
        def norm(x,y,z):
            t=I[x or y or z]
            return M[t][x],M[t][y],M[t][z]
        pts=sorted({norm(*p) for p in list(product(R,repeat=3))[1:]})
        ids={p:i for i,p in enumerate(pts)}
        return [[ids[norm(A[x][M[y][z]],y,w)] for x,y,w in pts] for z in self.basis]+[
            [ids[norm(y,w,x)] for x,y,w in pts]]

def groups():
    for n in range(4,9):
        for alt in range(2):
            yield ('A' if alt else 'S')+str(n),factorial(n)//(1+alt),sym(n,alt)
    m11=[cycle(11,range(11)),cycle(11,(2,6,10,7),(3,9,4,5))]
    yield 'M11',7920,m11
    for q in [5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53]:
        K=Field(q)
        n=q*(q-1)*(q+1)
        yield 'PSL2_'+str(q),n//gcd(q-1,2),K.pgl2(False)
        if q%2==1:
            yield 'PGL2_'+str(q),n,K.pgl2(True)
        if q%2==1 and q<=17:
            yield 'SL2_'+str(q),n,K.sl2()
        if q<=9:
            yield 'ASL2_'+str(q),n*q*q,K.sl2(True)
        if q<=7:
            yield 'AGL2_'+str(q),n*q*q*(q-1),K.sl2(True,True)
    for q in [3,4]:
        yield 'PSL3_'+str(q),(q**3-1)*(q**3-q)*q*q//gcd(3,q-1),Field(q).psl3()

def extras():
    for name,size,a in groups():
        if size<10 or size>9000 or name=='PSL2_5':continue
        for m in (2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,24,25,27,29,31,32,35,36):
            if 90<=size*m<=6800:
                yield name+'xC'+str(m),size*m,direct(a,cyclic(m))
            if 3<=m<=12 and 130<=size*2*m<=5300:
                yield name+'xD'+str(m),size*2*m,direct(a,dihedral(m))
    for m in range(2,13):
        for n in range(2,10):
            if 60<=m**n*n<=11000:
                yield f'C{m}wrC{n}',m**n*n,wreath(cyclic(m),cyclic(n))
                if n>2 and m**n*n<5000:
                    yield f'C{m}wrD{n}',2*m**n*n,wreath(cyclic(m),dihedral(n))
                if n>2 and m**n*factorial(n)<12000:
                    yield f'C{m}wrS{n}',m**n*factorial(n),wreath(cyclic(m),sym(n))
            if m>=3 and 60<=(2*m)**n*n<=10000:
                yield f'D{m}wrC{n}',(2*m)**n*n,wreath(dihedral(m),cyclic(n))


def unitary(q):
    f=Field(q*q)
    A,M,N,I=f.A,f.M,f.N,f.I
    def power(x):
        y=1
        for _ in range(q):
            y=M[y][x]
        return y
    def normalize(x,y,z):
        m=I[z or x]
        return M[m][x],M[m][y],M[m][z]
    points=[(x,y,1) for x in f.R for y in f.R if A[x][power(x)]==N[M[y][power(y)]]]+[(1,0,0)]
    ix={p:i for i,p in enumerate(points)}
    perms=[[ix[normalize(z,N[y],x)] for x,y,z in points]]
    for a in [0]+f.basis:
        for b in f.R:
            if (a or b) and A[b][power(b)]==N[M[a][power(a)]]:
                perms.append([ix[normalize(A[A[x][M[N[power(a)]][y]]][M[b][z]],A[y][M[a][z]],z)] for x,y,z in points])
                if a:break
    return perms

def symplectic(q):
    def norm(x):
        t=pow(next(a for a in x if a),-1,q)
        return tuple(a*t%q for a in x)
    pts=sorted({norm(p) for p in product(range(q),repeat=4) if any(p)})
    ix={p:i for i,p in enumerate(pts)}
    def transvection(x,v):
        t=x[0]*v[1]-x[1]*v[0]+x[2]*v[3]-x[3]*v[2]
        return norm([(a+t*b)%q for a,b in zip(x,v)])
    return [[ix[transvection(x,v)] for x in pts] for v in pts if sum(v)<=2]

def exceptions():
    for q in (3,4):
        yield f'PSU3_{q}',q**3*(q**3+1)*(q*q-1)//gcd(3,q+1),unitary(q)
    yield 'PSp4_3',25920,symplectic(3)
    yield 'M12',95040,[cycle(12,range(11)),cycle(12,(2,6,10,7),(3,9,4,5)),
        cycle(12,(0,11),(1,10),(2,5),(3,7),(4,8),(6,9))]
    for q in (8,9,16,25,27,32,49):
        f=Field(q)
        def fro(x):
            a=1
            for _ in range(f.p):
                a=f.M[a][x]
            return a
        perm=[fro(x) for x in f.R]+[q]
        for full in range(1+q%2):
            yield ('PGL2F_' if full else 'PSL2F_')+str(q),len(f.basis)*q*(q*q-1)//(1 if full else gcd(2,q-1)),f.pgl2(full)+[perm]
    yield 'ASL2_3',216,Field(3).sl2(True)
    yield 'AGL2_3',432,Field(3).sl2(True,True)
    yield 'ASL2_4',960,Field(4).sl2(True)
    yield 'AGL2_4',2880,Field(4).sl2(True,True)
    yield 'A9',181440,sym(9,True)

def more():
    for name,size,a in groups():
        if size>4200 or size<60 or name in ('PSL2_5','PSL2_9','PGL2_5'):continue
        for token,b,t in [('A4',sym(4,True),12),('S4',sym(4),24),('A5',sym(5,True),60),('S5',sym(5),120)]:
            if 1400<=size*t<=26000:
                yield name+'x'+token,size*t,direct(a,b)
        for m in (2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,24,25,27,29,31,32,35,36):
            if 6800<size*m<=12500:
                yield name+'xC'+str(m),size*m,direct(a,cyclic(m))
            if 3<=m<=12 and 5300<size*2*m<=13500:
                yield name+'xD'+str(m),size*2*m,direct(a,dihedral(m))

def emit():
    data=json.loads((Path(__file__).resolve().parent.parent/'sources/tables.json').read_text())
    for title in ('Vertex_Symmetric_Digraphs','Cayley_Graphs','General_Graphs'):
        rows=data[title]['tables'][0][1:]
        for r in rows[:9 if title.startswith('Vertex') else 12]:
            print(*[int(x.replace(' ','')) for x in r[1:10]])
    family={'base':groups,'extra':extras,'exceptions':exceptions,'more':more}[sys.argv[1]]
    for name,n,g in family():
        print(name,n,len(g),len(g[0]))
        for p in g:
            if sorted(p)!=list(range(len(p))):
                raise ValueError(name)
            print(*p)
if __name__=='__main__':
    emit()
