"""Read pinned public data without executing upstream programs."""
from pathlib import Path
import re, json, csv, hashlib, itertools
from fractions import Fraction
F = Path('.work/fmm')
formats = list(itertools.combinations_with_replacement(range(2,7),3))
def key(d):return 'x'.join(map(str,d))
def num(v):
    q = Fraction(v)
    return q.numerator if q.denominator==1 else q
def read(path, d):
    a,b,c=d
    data=path.read_text()
    if path.suffix=='.mpl':
        rows=[[num(k) for k in re.findall(r'-?\d+(?:/\d+)?',v)] for v in re.findall(r'Matrix\(\d+, \d+, (\[.*?\])\)',data.split("Tensor:=")[1])]
        t=list(zip(*[iter(rows)]*3))
    elif path.suffix=='.m':
        t=[[[k for row in m for k in row] for m in z] for z in json.loads(data.replace('{','[').replace('}',']'))]
    elif path.suffix=='.exp':
        t=[[[int(f'{l}{i+1}{j+1}' in line) for i in range(m) for j in range(n)] for l,m,n in zip('abc',d,(b,c,a))] for line in data.splitlines() if line.strip()]
    else:
        s=json.loads(data)
        if "u_fresh" in s:
            parts=[]
            for l,size in zip('uvw',(a*b,b*c,s['m'])):
                basis=[[int(i==j) for j in range(size)] for i in range(size)]
                def expand(row):
                    return [sum(k["value"]*basis[k["index"]][i] for k in row) for i in range(size)]
                for r in s[l+'_fresh']:basis.append(expand(r))
                rows=list(map(expand,s[l]))
                parts.append(rows if l!='w' else list(zip(*rows)))
            t=list(zip(*parts))
        else:
            t=zip(*(s[l] for l in "uvw"))
    return [[[num(x) for x in u],[num(x) for x in v],[num(w[j*a+i]) for i in range(a) for j in range(c)]] for u,v,w in t]
def nnz(t):
    return sum(bool(x) for z in t for y in z for x in y)
def seed(name,t):
    p=Path('search/seeds')/(name+'.txt')
    with p.open('w') as f:
        print(*map(len,t[0]),file=f)
        for z in t: print(*(sum((x%2)<<i for i,x in enumerate(vec)) for vec in z),file=f)
def cut():
    s=json.loads((F/'schemes/status.json').read_text())
    old=json.loads(Path('.work/past.json').read_text())
    docs=(F/'docs/additions.md').read_text()
    l={tuple(e['format']):e['rank'] for e in json.loads(Path('.work/lille.json').read_text())['entries']}
    table={}
    for d in formats:
        a,b,c=d
        p=key(d)
        e=s[p]
        line=next(x for x in docs.splitlines() if '`'+p+'`' in x)
        count,file=re.search(r'\[(\d+)\]\(\.\./(.*?)\)',line).groups()
        minz=min((z for z in e['schemes']['ZT'] if z['rank']==e['ranks']['ZT']),key=lambda z:z['complexity'])
        q=e['ranks']['Q']
        qfile=next((z['source'] for z in e['schemes'].get('Q',[]) if z['rank']==q),None) if q<e['ranks']['ZT'] else None
        table[p]={**e['ranks'],'Lille':l.get(d),'historic_F2':old[p]['ranks'].get('Z2'),'naive':minz["complexity"],'sparse_source_sha256':hashlib.sha256((F/minz['source']).read_bytes()).hexdigest(),'cse':int(count),'cse_source':file,'Q_source':qfile}
        for lab,src in [('sparse',minz['source']),('cse',file),('rational',qfile)]:
            if not src:continue
            t=read(F/src,d)
            if len(t)!=(q if lab=='rational' else e['ranks']['ZT']):raise ValueError(src)
            cost=nnz(t)-2*len(t)-a*c
            if lab=='sparse' and cost!=minz['complexity']:raise ValueError((src,cost))
            Path(f'.work/{lab}{p}.json').write_text(json.dumps(t,default=str))
            code=p.replace('x','')
            if lab=='sparse' and code in '222 335 345 355 445 455 346 446 456 555 444'.split():
                older={'444':'binary.json','445':'445-60-mod2.exp','455':'455_73.m','456':'4x5x6_m89_Z2.json'}
                if code in older:
                    seed('MM'+code+'Z',t)
                    t=read(Path('.work')/older[code],d)
                    Path('.work/bin'+p+'.json').write_text(json.dumps(t))
                seed('MM'+code,t)
    Path('sources/formats.json').write_text(json.dumps(table,indent=2)+'\n')
if __name__=='__main__':cut()
def shear(t,d,axis,i,j,sign):
    import copy
    b=copy.deepcopy(t)
    for r in b:
        for mode,width,row in ((axis,d[(axis+1)%3],axis!=2),((axis-1)%3,d[axis-1],axis==0)):
            dest,src,v=(i,j,sign) if mode==axis else (j,i,-sign)
            for k in range(width):
                def idx(z):return z*width+k if row else k*d[axis]+z
                r[mode][idx(dest)]+=v*r[mode][idx(src)]
                if abs(r[mode][idx(dest)])>1:return None
    return b
def sparsify(t,d):
    while True:
        best=t
        for h,n in enumerate(d):
            for i,j in itertools.permutations(range(n),2):
                for v in [-1,1]:
                    b=shear(t,d,h,i,j,v)
                    if b and nnz(b)<nnz(best):best=b
        if best is t:return t
        t=best
