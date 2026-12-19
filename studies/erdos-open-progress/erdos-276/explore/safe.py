import json,math
M=math.prod(c['prime'] for c in json.load(open('../earlier/verify/seed276.json'))['cover'])//2
a,b=1,129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870
for i in range(44): a,b=b,a+b
R=(2*a+b)*pow(b,-1,4*M)%(4*M)
k=480
t=((R-3)*pow(1<<(k+1),-1,M))%M
print(M,R,t,flush=True)
n=5000000
s=bytearray(n)
for j in range(3,20000,2):
 if M%j==0 or math.gcd(M,j)>1 or any(j%z==0 for z in range(3,math.isqrt(j)+1,2)): continue
 for c in (1,2):
  d=( -(c*((t<<k)+1)+(c-1))*pow(c*(M<<k),-1,j))%j
  s[d::j]=b'\1'*len(range(d,n,j))
for j in range(n):
 if s[j]: continue
 q=1+((t+M*j)<<k)
 if pow(2,q-1,q)!=1: continue
 T=2*q+1
 if pow(2,q,T)!=T-1: continue
 u=next((w for w in range(2,60) if pow(w,(q-1)//2,q)==q-1),None)
 if u and (1<<k)**2>q:
  print(j,k,u,q,T,flush=True)
  break
