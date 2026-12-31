from catalogue import *
from concurrent.futures import ProcessPoolExecutor
import subprocess,sys
def run(job):
    src,loops,index=job
    d=tuple(map(int,re.findall(r'\d+',src.name)[:3]))
    a,b,c=d
    t=json.loads(src.read_text())
    raw=' '.join(map(str,[*d,len(t)]+[x for z in t for y in z for x in y]))
    out=subprocess.check_output(['.work/sparsify',str(index),str(loops)],input=raw.encode()).decode().splitlines()
    cost=int(out[0])-2*len(t)-a*c
    res=[]
    for line in out[1:]:
        x=list(map(int,line.split()))
        res.append([x[:a*b],x[a*b:a*b+b*c],x[a*b+b*c:]])
    base=json.load(open('sources/formats.json'))[key(d)]['naive']
    if cost<base:
        print(src.name,index,base,'->',cost,flush=True)
        Path(f'.work/win{key(d)}_{cost:04}_{index}.json').write_text(json.dumps(res))
if __name__=='__main__':
    files=sorted([*Path('.work').glob('sparse*x*.json'),*Path('.work').glob('cse*x*.json')],reverse=True)
    with ProcessPoolExecutor(max_workers=6) as ex:
        list(ex.map(run,[(s,int(sys.argv[1]),i) for i,s in enumerate(files,1)]))
