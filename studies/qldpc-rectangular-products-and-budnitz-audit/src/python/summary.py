"""Cross-check every expanded file and tabulate the reported ranks and degrees."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, require


def table():
    cases = {}
    for line in (ROOT/'results/replay.jsonl').read_text().splitlines():
        r = json.loads(line)
        cases[r['n'],r['k'],r['dX'],''] = ('input', r['w'], r['p'], r['ranks'][0])
    for line in (ROOT/'results/products.jsonl').read_text().splitlines():
        r = json.loads(line)
        cases[r['n'],r['k'],r['dX'],''] = ('product', r['w'], r['p'], r['rankX'])
    cases[2790,320,23,''] = ('exceptional',6,155,1235)
    cases[6660,740,25,''] = ('signed-A',6,185,2960)
    cases[6660,740,25,'-b'] = ('signed-B',6,185,2960)
    cases[6448,1616,26,''] = ('signed',8,403,2416)
    directory = ROOT/'data/codes'
    require({p.name for p in directory.iterdir()} ==
            {f'{n}-{k}-{d}{suffix}.json' for n,k,d,suffix in cases}, 'unlisted file')
    print('type,w,p,n,k,rank_X,rank_Z,d_X,d_Z,rows_X,rows_Z,col2_each,col3_each,col4_each,score,decimal,file')
    for (n,k,d,suffix), (name,w,p,r) in sorted(cases.items()):
        file = f'{n}-{k}-{d}{suffix}.json'
        c = json.loads((directory/file).read_bytes())
        require((n,k,d)==(c['n'],c['k'],c['distance']['d']) and n-2*r==k, 'parameters')
        deg = []
        rows = []
        for side,other in [('X','Z'),('Z','X')]:
            H = c['checks'][side]
            rows.append(len(H))
            require(rows[-1] >= r and all(len(row)==w for row in H), 'check size')
            counts = bytearray(n)
            for row in H:
                for q in row:
                    counts[q] += 1
            deg.append(Counter(counts))
            op = c['distance'][other]
            support = set(op['witness'])
            require(len(support)==len(op['witness'])==op['value']==d and
                    min(support)>=0 and max(support)<n, 'logical support')
            require(all(not len(support.intersection(row))%2 for row in H), 'nonzero syndrome')
        require(rows[0]==rows[1] and deg[0]==deg[1] and set(deg[0])<={2,3,4}, 'degrees')
        score = Fraction(k*d*d,n)
        print(name,w,p,n,k,r,r,d,d,*rows,deg[0][2],deg[0][3],deg[0][4],
              score,format(float(score),'.5f'),file,sep=',')
        del H,c
if __name__ == '__main__':
    table()
