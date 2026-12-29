from catalogue import *
from oblique import optimize
def load(src):
    return [[[num(x) for x in v] for v in r] for r in json.loads(Path(src).read_text())]
def run():
    changes={}
    table=json.load(open("sources/formats.json"))
    for d in formats:
        p=key(d)
        src=Path('.work/rational'+p+'.json')
        if not src.exists():continue
        t=load(src)
        cost=nnz(t)-2*len(t)-d[0]*d[2]
        print(p,len(t),cost)
        v,steps=optimize(t,d)
        changes[p]=dict(steps=steps,old=cost,new=nnz(v)-2*len(v)-d[0]*d[2])
        Path('.work/ratopt'+p+'.json').write_text(json.dumps(v,default=str))
    Path('results/rational_steps.json').write_text(json.dumps(changes,indent=2)+'\n')
if __name__=='__main__':run()
