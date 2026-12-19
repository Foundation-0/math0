from pathlib import Path
import json
s=Path('found.txt').read_text().splitlines()
M,R,t=map(int,s[0].split())
J,k,base,q,T=map(int,s[1].split())
q0=129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870
rows=[]
for c in json.loads(Path('../earlier/verify/seed276.json').read_text())['cover']:
 p=c['prime']
 f,g,x,y=0,1,T,(T*T+2*T+5)//4
 for i in range(5041):
  if x%p==0:r=i
  if i>0 and f==0:break
  f,g,x,y=g,(f+g)%p,y,(x+y)%p
 rows.append([p,i,r%i,q0%p])
cert=dict(q=q,T=T,shift=44,q0=q0,width=5040,k=k,base=base,J=J,M=M,R=R,bound=q*(q//300),rows=rows)
Path('../verify/certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
print(cert)
