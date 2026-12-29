"""Assemble proof objects. The verifier imports none of this code."""
from catalogue import *
from circuits import parselive,synth
from rational import load
from seed_inputs import oblique
import structured,sys
from concurrent.futures import ProcessPoolExecutor

DEST=Path('results/schemes')
def clean(n):return n.numerator if n.denominator==1 else str(n)
def emit(job):
    name,kind,d,t,field,g,origin=job
    vals={v for z in t for y in z for v in y}
    if field is None:
        field='Q' if any(v.denominator!=1 for v in vals) else 'ZT' if vals<={0,1,-1} else 'Z'
    if g is None:g=synth(t)
    scalar=sum(x not in (1,-1,0) for stage in g for row in stage['g']+stage['o'] for x in row[::2])
    count=[len(a['g']) for a in g]
    cost=nnz(t)-len(t)*2-sum(any(y) for y in zip(*(z[2] for z in t)))
    z=dict(kind=kind,shape=d,field=field,rank=len(t),nnz=nnz(t),naive=cost,adds=count,scales=scalar,
           height=max(max(abs(v.numerator),v.denominator) for v in vals),source=origin,terms=t,circuits=g)
    (DEST/(name+'.json')).write_text(json.dumps(z,default=clean,separators=(',',':'))+'\n')
    print(name,field,len(t),nnz(t),cost,sum(count),flush=True)
def walk(path):
    dims,*rows=path.read_text().splitlines()
    sizes=list(map(int,dims.split()))
    if path.suffix=='.f2':
        t=[[[int(m)>>k&1 for k in range(n)] for m,n in zip(row.split(),sizes)] for row in rows]
    else:t=[[list(map(int,v.split(','))) for v in row.split()] for row in rows]
    tag=path.stem
    if tag.startswith('MM') or tag=='oblique344':
        kind,d='mm',list(map(int,re.search('[0-9]+',tag)[0]))
    else:
        kind={'block':'block','sym':'sym_ab','gram':'gram_ab','square':'upper_ab','tri':'tri'}[tag[:-1]]
        d=[4]
    return ('walk_'+tag+'_'+path.suffix[1:],kind,d,t,{'.f2':'F2','.f3':'F3','.lift':None}[path.suffix],None,path.name)
def plans():
    table=json.load(open('sources/formats.json'))
    for d in formats:
        p=key(d)
        e=table[p]
        src=json.load(open(F/e['cse_source']))
        yield ('cse_'+p,'mm',d,load('.work/cse'+p+'.json'),None,parselive(src),'addition table')
        wins=sorted(Path('.work').glob(f'win{p}_*.json'))
        file=wins[0] if wins else Path(f'.work/sparse{p}.json')
        yield ('sparse_'+p,'mm',d,load(file),None,None,file.stem)
        if e['Q_source']:
            yield ('q_'+p,'mm',d,load('.work/ratopt'+p+'.json'),None,None,'rational shears')
    small=lambda p:load('.work/sparse'+'x'.join(p)+'.json')
    mm={i:small(str(i)*3) for i in range(2,5)}
    for p in ('334','336'):mm[p]=small(p)
    for name,kind,n,t in structured.generate(mm):
        yield name,kind,[n],t,None,None,'structured'
    for k,scalar in [('complex',structured._complex()),('quaternion',structured._quaternion())]:
        t=structured._tensor_product(load('.work/ratopt4x4x4.json'),scalar)
        yield k+'4q',k,[4],t,None,None,'rational tensor product'
    yield 'strassen','mm',[2,2,2],mm[2],None,None,'classical'
    yield 'shear223','mm',[2,2,3],sparsify(load('.work/cse2x2x3.json'),(2,2,3)),None,None,'single shear'
    yield 'project344','mm',[3,4,4],oblique(mm[4]),None,None,'projection'
    for path in sorted(Path('search/verified').iterdir()):yield walk(path)
    yield 'dyadic_9x11x11','mm',[9,11,11],load('.work/he.json'),None,None,'oblique shears'
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=5) as ex:
        list(ex.map(emit,(job for job in plans() if len(sys.argv)==1 or re.search(sys.argv[1],job[0]))))
