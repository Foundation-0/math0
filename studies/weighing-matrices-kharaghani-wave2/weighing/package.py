"""Convert the selected search outputs into portable single-record witnesses."""
from pathlib import Path
import csv
from hashlib import sha256
import json

out = Path('results')
out.mkdir(exist_ok=True)
index = []
selected = {int(row['n']):set(map(int,row['remaining_weights'].split()))
            for row in csv.DictReader(Path('frontier/comparison.csv').read_text().splitlines())
            if int(row['n']) in (180,184,216,232,248)}


def put(name, family, k, verdict, data):
    f = out/(name+'.json')
    raw = (json.dumps(data,separators=(',',':'))+'\n').encode('ascii')
    f.write_bytes(raw)
    index.append((family,data['n'],k,verdict,str(f),sha256(raw).hexdigest()))


def quadruples(name):
    data = {}
    for line in Path(f'padding/{name}/{name}.txt').read_text().splitlines():
        key,*qs = line.split()
        data[int(key)] = qs
    return data


ts = quadruples('lower')
bs = quadruples('upper')
codes = {3:((0,1,1,1),(-1,0,1,-1),(-1,-1,0,1),(-1,1,-1,0)),
         4:((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))}


def compose(m,w):
    for j in (4,3):
        if w%j or w//j not in ts or w//j > m:
            continue
        vs = [[('-0+'.index(c)-1) for c in x] for x in ts[w//j]]
        words = [''.join('-0+'[1+sum(x*y for x,y in zip(v,a))] for v in zip(*vs))
                 for a in codes[j]]
        break
    else:
        if w%4 != 2:
            raise ValueError(('missing padding',m,w))
        words = bs[w//4]
    return [x.ljust(m,'0') for x in words]


padding = {int(r['n']):set(map(int,r['padded'].split()))
           for r in csv.DictReader(Path('frontier/comparison.csv').read_text().splitlines())}
for n in (164,172,188):
    for w in sorted(padding[n]):
        put(f'W{n}_{w}','GS',w,'derived',dict(n=n,w=w,group=[n//4],words=compose(n//4,w)))
for w in sorted(selected[180] | padding[180]):
    k,*rows = Path(f'group/n{w}_hits').read_text().split()
    if int(k) != w:
        raise ValueError(k)
    put(f'W180_{w}','GS',w,'N1' if w in selected[180] else 'derived',dict(n=180,w=w,group=[3,3,5],words=rows))
for w in (148,160,164):
    k,*rows = Path(f'supplemental/n{w}_hits').read_text().split()
    if int(k) != w:
        raise ValueError(k)
    put(f'W180_{w}','GS',w,'N0' if w==160 else 'derived',dict(n=180,w=w,group=[3,3,5],words=rows))
for line in Path('.work/catalog.txt').read_text().splitlines():
    order,k,*rows = line.split()
    n,w = int(order),int(k)
    if w in selected[n] or w in padding[n]:
        put(f'W{n}_{w}','K',w,'N1' if n==184 else 'derived' if w in padding[n] else 'unrated',dict(n=n,w=w,words=rows))
if len(index) != 3+sum(map(len,selected.values()))+sum(map(len,padding.values())):
    raise ValueError('incomplete search output')
for line in Path('butson/mult_words.txt').read_text().splitlines():
    u,v = line.split()
    n = 2*len(u)
    put(f'BH{n}_10','BH',10,'N0',dict(n=n,q=10,u=list(map(int,u)),v=list(map(int,v))))
for n in (147,195):
    d = json.loads(Path(f'legendre/LP{n}.json').read_bytes())
    put(f'LP{n}','LP',2*n+2,'N0',dict(n=n,a=d['a'],b=d['b']))
with (out/'summary.csv').open('w',newline='') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(('family','n','weight_or_q_or_H_order','verdict','path','sha256'))
    w.writerows(sorted(index,key=lambda x:(x[1],x[2])))
print(len(index),sha256((out/'summary.csv').read_bytes()).hexdigest())
