"""Explore other public starting points at the same ternary length."""
from hunt import *
def extra():
    s=json.load(open(F/'schemes/status.json'))
    for d in formats:
        e=s[key(d)]
        seen=set()
        for i,z in enumerate(e['schemes']['ZT']):
            if z['rank']!=e['ranks']['ZT']:continue
            if z['complexity'] in seen:continue
            seen.add(z['complexity'])
            file=F/z['source']
            if file.suffix not in {'.m','.json','.mpl'}:continue
            t=read(file,d)
            if nnz(t)-len(t)*2-d[0]*d[2]!=z['complexity']:raise ValueError(file)
            path=Path(f'.work/extra{key(d)}_{i}.json')
            path.write_text(json.dumps(t))
            yield path
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=5) as ex:
        list(ex.map(run,[(s,1400,i) for i,s in enumerate(extra(),1000)]))
