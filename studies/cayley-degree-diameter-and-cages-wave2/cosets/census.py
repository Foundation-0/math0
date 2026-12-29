"""Check root eccentricities in the Potočnik, Spiga and Verret census."""
import hashlib
import re
import sys
from pathlib import Path
import urllib.request

URL='https://users.fmf.uni-lj.si/potocnik/ATDcensus-OnLine/Census-ATD-1k.txt'
SHA='5103629562b656fe28303ed8f8dff8dddea2b3daca271843fef435bd18274f46'

def records(source):
    digest=hashlib.sha256()
    for line in source:
        digest.update(line)
        n,i,kind=line.rstrip().split(b'|')
        if kind!=b'GrphDir':
            raise ValueError('unexpected graph type')
        n,i=int(n),int(i)
        row=next(source)
        digest.update(row)
        a=[int(x)-1 for x in re.findall(rb'[0-9]+',row)]
        if len(a)!=2*n or min(a)<0 or max(a)>=n:
            raise ValueError('unexpected labels')
        dd=[-1]*n
        dd[0]=0
        q=[0]
        for x in q:
            for y in (a[2*x],a[2*x+1]):
                if dd[y]<0:
                    dd[y]=dd[x]+1
                    q.append(y)
        if len(q)!=n:
            raise ValueError('not strongly connected from root')
        yield n,dd[q[-1]],f'ATD({n},{i})'
    if digest.hexdigest()!=SHA:
        raise ValueError('different census')

def summary():
    best=[(0,'')]*11
    with (Path(sys.argv[1]).open('rb') if len(sys.argv)>1 else urllib.request.urlopen(URL,timeout=180)) as f:
        count=0
        for n,d,title in records(f):
            count+=1
            for j in range(d,11):
                best[j]=max(best[j],(n,title))
    print('listed',count)
    generated=0
    for m in range(3,501):
        k=1
        while k<m and m*2**k<=1000:
            n=m*2**k
            d=m+k-1
            for j in range(d,11):
                best[j]=max(best[j],(n,f'GWD({m},{k})'))
            generated+=1
            k+=1
    print('generated',generated)
    for k in range(2,11):
        print(k,*best[k])
if __name__=='__main__':
    summary()
