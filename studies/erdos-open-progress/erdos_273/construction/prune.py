import json,sys,math
def prime(n):return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))
def expansion(n,r):
 g,L=n
 if not L:
  yield g,r%g
  return
 for j,ch in enumerate(L):
  if len(L)*g%ch[0]:raise ValueError('nondivisor')
  yield from expansion(ch,r+j*g)
def avoid(A):
 if not A:return 0
 d=min(q for q,a in A)
 if d==1:return None
 p=next(k for k in range(2,d+1)if d%k==0)
 U=[[]for _ in range(p)]
 S=[]
 for q,r in A:
  if q%p==0:U[r%p].append((q//p,r//p))
  else:S.append((q,r,pow(p,-1,q)))
 for x in sorted(range(p),key=lambda i:len(U[i])):
  if (1,0)in U[x]:continue
  y=avoid(U[x]+[(q,((r-x)*v)%q)for q,r,v in S])
  if y is not None:return p*y+x
 return None
def private(A,d,r):
 rest=[]
 for q,b in A:
  if q==d:continue
  g=math.gcd(q,d)
  if (r-b)%g==0:
   h=q//g
   rest.append((h,((b-r)//g*pow(d//g,-1,h))%h))
 v=avoid(rest)
 if v is not None:return v*d+r
 return None
def load(pre):
 with open(pre+'.json')as f:D=json.load(f)
 A=[]
 M=math.lcm(*(n[0]for n in D))
 B=bytearray(M)
 with open(pre+'.out')as f:
  for (d,L),line in zip(D,f,strict=True):
   g,r=map(int,line.split())
   if g!=d or M%d:raise ValueError('modulus')
   if r<0:continue
   B[r::d]=b'\1'*(M//d)
   A.extend(expansion((d,L),r))
 if not all(B):raise ValueError('projected holes')
 return sorted(A)
def report(A):
 print('rows',len(A),'qmax',max(A)[0],'period',math.lcm(*(d for d,a in A)),'reserved',[q for q in range(2,150) if prime(2*q+1)and q not in dict(A)])
if __name__=='__main__':
 A=load(sys.argv[1]);report(A)
 if len(dict(A))!=len(A)or not all(d>=3 and 0<=a<d and prime(2*d+1)for d,a in A):raise ValueError('invalid')
 for d,r in sorted(A,key=lambda t:(-max([p for p in range(2,101)if t[0]%p==0]),-t[0])):
  if private(A,d,r)is None:A.remove((d,r))
 report(A)
 with open(sys.argv[2],'w')as out:
  for d,a in A:print(d,a,file=out)
 if avoid(A)is not None:raise ValueError('failed recursive check')
 print('verified')
