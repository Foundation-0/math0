"""Reconcile all three runs, independently optimise direct sums and emit a table."""
import csv
import re
import json
from fractions import Fraction
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def key(t):
    return tuple(t[x] for x in ('n','k','d','w'))


def entries(file):
    with Path(file).open(newline='') as f:
        return [tuple(map(int, row[:4])) for row in list(csv.reader(f))[1:]]


def load(method):
    rows = list(map(json.loads,Path(f'results/{method}.jsonl').read_text().splitlines()))
    result = {(r['n'],r['k']):r for r in rows}
    require(len(result)==len(rows), 'ambiguous result')
    return result


def pack(ref, n, d, w):
    # Item-outer unbounded knapsack with explicit decomposition.
    options = {}
    for m,b,t,z in ref:
        if m<=n and z<=w and t>=d:
            options[m]=max(b,options.get(m,0))
    cap=[0]*(n+1)
    recipe=[()]*(n+1)
    for m,b in sorted(options.items()):
        for budget in range(m,n+1):
            score = cap[budget-m]+b
            if cap[budget]<score:
                cap[budget]=score
                recipe[budget]=recipe[budget-m]+((m,b),)
    return cap[n], ' + '.join(f'{m}/{b}' for m,b in recipe[n])


def run():
    board=entries('data/board.csv')
    old=entries('data/earlier.csv')
    records=[json.loads(f.read_text()) for f in sorted(Path('data/codes').glob('*.json'))]
    allcodes=list(map(key,records))
    require(len(set(allcodes))==len(allcodes)==35, 'inventory')
    x,y=map(load,('exhaust','join'))
    require(set(x)==set(y)=={r[:2] for r in allcodes},'oracle inventory')
    comparison=Path('results/comparison.txt').read_text().split('score maxima')[0]
    tab={tuple(map(int,r[:4])):r[4:] for r in list(csv.reader(comparison.splitlines()))[1:]}
    require(set(tab)==set(allcodes),'comparison inventory')
    sections = {}
    tag = None
    for line in Path('results/exact.txt').read_text().splitlines():
        if re.fullmatch(r'\d+-\d+-\d+',line):
            tag = line
            require(tag not in sections,'duplicate C++ record')
            sections[tag] = []
        else:
            sections[tag].append(line)
    require(len(sections)==len(records),'C++ inventory')
    summaries=[]
    cpp=dfs=prefixes=lookups=0
    for obj in records:
        n,k,d,w=key(obj)
        a,b=x[n,k],y[n,k]
        lines=iter(sections.pop(f'{n}-{k}-{d}'))
        rx,rz=b['ranks']
        require(next(lines)==f'n {n} k {k} w {w} rankX {rx} rankZ {rz}', 'C++ rank')
        require(a['max_total_degree']==b['degree'], 'joint degree')
        for i,s in enumerate('XZ'):
            require(a[s]['rank']==b['ranks'][i] and a[s]['max_col']==b['cols'][i], 'rank/degree')
            require(a[s]['max_row']==b['rows'][i]==w, 'check size')
            require(a[s]['d']==b[s]['distance']==d, 'distance')
            dfs+=a[s]['visits']
            prefixes+=b[s]['prefixes']
            lookups+=b[s]['lookups']
            header=next(lines).split()
            require(header[:2]==[s,'sampled'] and int(header[2])>=d,'sampled bound')
            for depth in range(1,d+1):
                row=next(lines).split()
                require(row[:3]==['limit',str(depth),'visits'] and row[4]=='zero','C++ log')
                cpp+=int(row[3])
                if depth<d:
                    require(row[6:]==['excluded'], 'lower weight not excluded')
                else:
                    require(row[6]=='logical' and list(map(int,row[7:]))==obj['witness'][s],'C++ witness')
        score,one,direct,previous,other,nearest=tab[key(obj)]
        require(score==str(Fraction(k*d*d,n)), 'score')
        best,recipe=pack(board,n,d,w)
        require(best==int(direct) and best<k,'sum of entries')
        require(pack(board+old,n,d,w)[0]==int(previous)<k,'earlier sum')
        more=[r for r in allcodes if r!=key(obj)]
        require(pack(board+old+more,n,d,w)[0]==int(other)<k,'combined sum')
        summaries.append((n,k,d,w,rx,rz,*b['cols'],b['degree'],score,one,direct,other,nearest,recipe))
        require(next(lines,None) is None,'extra C++ data')
    require(not sections, 'extra C++ records')
    print('n,k,d,w,rank_X,rank_Z,col_X,col_Z,max_total_degree,score,single,sum,all_other,next_n,board_sum_n/k')
    for values in sorted(summaries):
        print(*values,sep=',')
    print(f'codes={len(records)} sectors={2*len(records)} cpp_visits={cpp} dfs_visits={dfs} join_prefixes={prefixes} lookups={lookups}')


if __name__=='__main__':
    run()
