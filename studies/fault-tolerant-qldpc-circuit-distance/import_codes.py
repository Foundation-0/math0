"""Supply the read-only candidates directory as the argument."""
import hashlib,json,sys
from pathlib import Path

def emit(kind,name,obj):
    path=Path("results")/kind/(name+".json")
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(obj,separators=(",",":"))+"\n")

def gross():
    # Terms in polynomial order. Round numbers follow Table 5.
    A=[(3,0),(0,1),(0,2)]
    B=[(0,3),(1,0),(2,0)]
    ticks=[[] for _ in range(7)]
    hx,hz=[],[]
    for i in range(72):
        def shift(u,v,s=1):
            return 6*((i//6+s*u)%12)+(i%6+s*v)%6
        left=[shift(*a) for a in A]
        right=[72+shift(*b) for b in B]
        hx.append(sorted(left+right))
        for t,q in zip((6,2,7,4,3,5),left+right):
            ticks[t-1].append([144+i,q])
        left=[shift(*b,-1) for b in B]
        right=[72+shift(*a,-1) for a in A]
        hz.append(sorted(left+right))
        for t,q in zip((3,4,5,1,6,2),left+right):
            ticks[t-1].append([q,216+i])
    emit('codes','144-12-12',dict(n=144,k=12,d=12,hx=hx,hz=hz))
    emit('schedules','144-12-12',dict(ticks=list(map(sorted,ticks)),method='Table 5, arXiv:2308.07915'))
if __name__=='__main__':
    for f in sorted(Path(sys.argv[1]).glob('*/codes/*.json')):
        c=json.loads(f.read_text())
        e=json.loads((f.parents[1]/'exact.json').read_text())
        n,k,d=c['n'],c['k'],e['dx']
        emit('codes',f'{n}-{k}-{d}',dict(n=n,k=k,d=d,hx=c['checks']['X'],hz=c['checks']['Z'],source_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),lx=e['LX'],lz=e['LZ']))
    gross()
