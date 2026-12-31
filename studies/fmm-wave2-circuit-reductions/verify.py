import hashlib, re, json, gzip, urllib.request as ur
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import numpy as np

def need(ok):
    if not ok: raise ValueError("certificate rejected")

def verify(n,m,p,A,rank,counts,scale):
    a,b,c=n*m,m*p,n*p
    need([z.shape for z in A]==[(rank,t) for t in (a,b,c)])
    need([np.count_nonzero(z) for z in A]==counts)
    T=np.zeros((a,b,c),dtype=object)
    for x,y,z in zip(*A):
        i,j,k=[np.flatnonzero(v) for v in (x,y,z)]
        need(len(i)*len(j)*len(k)>0)
        T[np.ix_(i,j,k)]+=x[i,None,None]*y[None,j,None]*z[None,None,k]
    for i,j,k in product(range(n),range(m),range(p)):
        T[i*m+j,j*p+k,i*p+k]-=scale
    need(not np.count_nonzero(T))
    hits=0
    for h in range(3):
        for q,(r,t) in enumerate(zip(*np.nonzero(A[h]))):
            if q==80: break
            i=int(np.flatnonzero(A[h-2][r])[0])
            j=int(np.flatnonzero(A[h-1][r])[0])
            idx=[0]*3
            idx[h],idx[h-2],idx[h-1]=t,i,j
            old=A[h][r,t]
            new=-old if q%2 else 0
            v=T[tuple(idx)]+(new-old)*A[h-2][r,i]*A[h-1][r,j]
            hits+=int(v!=0)
    need(hits==240)
    print((n,m,p),rank,counts,sum(counts),T.size,"OK",hits,"/ 240")

s=Path("Wave2.lean").read_text().split("def rows")[1].split("def coeff")[0]
rows=list(map(int,re.findall(r"\d+",s)))
P=np.array([[(r//5**i%5+2)%5-2 for i in range(48)] for r in rows],object)
verify(4,4,4,np.split(P,3,axis=1),48,[200,200,216],4)

def run(n,code,out,ref=None):
    a=list(np.eye(n,dtype=object))
    def read(i):
        need(0<abs(i)<=len(a))
        return a[i-1] if i>0 else -a[-i-1]
    for i,j in code:
        a.append(read(i)+read(j))
        if ref is not None: need(np.array_equal(a[-1],ref[len(a)-1]))
    return np.array(list(map(read,out)),object),a

L=Path("gates.txt").read_text().strip()
maps=[]
hits=0
for n,count in [(12,57),(48,120),(75,123)]:
    body,L=L.split(":",1)
    out,_,L=L.strip().partition("\n")
    out=list(map(int,out.split()))
    signed=lambda v:(int(v)+500)%1000-500
    code=[(signed(t[:3]),signed(t[3:])) for t in body.split()]
    need(len(code)==count)
    x,ref=run(n,code,out)
    for t in range(n):
        col=[0]+[int(h==t) for h in range(n)]
        for i,j in code:
            col.append(sum(col[abs(v)]*(1 if v>0 else -1) for v in (i,j)))
            need(col[-1]==ref[len(col)-2][t])
    maps.append(x)
    for k,(i,j) in enumerate(code):
        bad=code.copy()
        bad[k]=(-i,j)
        try: run(n,bad,out,ref)
        except ValueError: hits+=1
need(hits==300 and not L.strip())
maps[2]=maps[2].T
need(all(abs(x).max()==1 for x in maps))
raw="".join("0+-"[t] for t in np.hstack(maps).flat)
need(hashlib.sha256(raw.encode()).hexdigest()==
     "6bfdf49d46a186d7eb9cc1e3b10e93e992f484e2e64b26faa8f53b902f74d0aa")
print("gate mutations",hits,"/ 300")
verify(2,6,8,maps,75,[258,549,273],1)

Z=[400252371295398560,73346245136143618979,73246804802987820049,
   73396279202098943062,76999783254157919620,329657850661183279425,
   48830788016626962699,72945992764852236002,1021243898560786822179,
   4203267461712259417,3101955806598335059,328256968085307811719,
   328707274208601596130,10812372801950492406,134184605650223579841,
   133734388680132735741,900603398032738110,134288373933381526770,
   141841352006230405809,765932923951967582820,2200537516719681511398,
   660572049285089262900,1000985309249868696729,1313027869860577888542,
   4604755169296825023,109869281573052108222,1977682465773599303304,
   1001033213252107084230,74346876027575517232,12157802725768168122,
   659226779414118847503,376887629230766392500,996928636274207808612,
   54150236825491866,1400883273619769154,1200759624241821352,
   4094007902109646911,2251442406247441812,145891985508683690418,
   341815516119854380593]
Y=np.array([[(r//3**i%3+1)%3-1 for i in range(45)] for r in Z],object)
verify(2,5,5,np.split(Y,[10,35],axis=1),40,[92,106,92],1)

url="https://raw.githubusercontent.com/heht24-cyber/fmm-oblique-records/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/schemes_classic_le16/9x11x11_m702_dyadic.json.gz"
j=json.loads(gzip.decompress(ur.urlopen(url).read()),parse_float=F)
D=256
A=[]
for c,w in zip("uvw",[99,121,99]):
 a=np.zeros((702,w),dtype=object)
 for i,row in enumerate(j[c+"_sparse"]):
    for k,v in row:
        t=F(v)*D
        if t.denominator!=1: raise ValueError()
        a[i,k]=t.numerator
 A.append(a)
u,v,w=A
B=[u.reshape(-1,9,11),v.reshape(-1,11,11),w.reshape(-1,9,11).transpose(0,2,1)]
for i,x,y,s in [(1,3,4,-1),(1,3,2,-1),(1,1,3,1),(1,1,0,-1),
 (1,4,7,-1),(0,0,6,-1),(0,1,7,-1),(0,2,8,-1),(2,1,2,-1),
 (2,8,10,1),(1,5,6,-1),(2,6,9,-1),(1,9,10,-1),(0,4,1,-1),
 (0,5,2,-1),(0,3,0,-1),(1,8,1,1),(2,0,4,-1)]:
 B[i][:,x,:]+=s*B[i][:,y,:]
 B[i-1][:,:,y]-=s*B[i-1][:,:,x]
need(sum(np.count_nonzero(x) for x in A)==30080)
for a,b,s in [(259,274,-1),(360,364,-1),(267,271,-1),
              (332,306,1),(641,635,-1),(650,624,-1)]:
 if not (w[a]==-w[b]).all():raise ValueError()
 u[a]+=s*u[b]
 v[b]+=s*v[a]
verify(9,11,11,A,702,[8055,12319,9655],256**3)
