"""Check that the independent transcripts agree exactly with the exported distances."""
from pathlib import Path
import csv
import json
from collections import Counter
from hashlib import sha256


def table(name):
    with open('results/'+name+'.csv') as f:
        return list(csv.DictReader(f))


def index(name):
    items=table(name)
    data={(int(r['n']),int(r['k']),int(r['d'])): r for r in items}
    if len(data)!=len(items):
        raise ValueError('repeated row')
    return data


data=json.loads(Path('data/points.json').read_bytes())
tags={tuple(map(int,s.split('-'))) for s in data}
tables={t:index(t) for t in ('comparison','cpp','discovery','python')}
if not all(set(t)==tags for t in tables.values()):
    raise ValueError('incomplete table')
for tag in tags:
    name='-'.join(map(str,tag))
    point=data[name]
    record=json.loads(Path('data/codes',name+'.json').read_bytes())
    n,k,d=tag
    rx,rz=(int(tables['cpp'][tag][r]) for r in ('rx','rz'))
    if n!=k+rx+rz or point['w']!=int(tables['comparison'][tag]['w']):
        raise ValueError(name)
    for tab in ('cpp','python','discovery'):
        row=tables[tab][tag]
        actual=[int(row[field]) for field in ('w','p','rx','rz','dx','dz')]
        expected=[point['w'],point['period'],rx,rz,
                  record['distance']['X']['value'],record['distance']['Z']['value']]
        if actual!=expected or expected[-2:]!=[d,d]:
            raise ValueError((name,tab))
cases=table('negative')
if Counter(r['code'] for r in cases)!=Counter({s:22+(data[s]['w']==5) for s in data}):
    raise ValueError('mutation set')
if len({(r['code'],r['case']) for r in cases})!=len(cases):
    raise ValueError('duplicate mutation')
for r in cases:
    if not r['cpp'] or not r['python'] or (r['case']=='nonminimum' and
            not r['cpp']==r['python']=='shorter logical'):
        raise ValueError('rejection')
if {r['code'] for r in table('construction')}!=set(data):
    raise ValueError('construction list')
print('codes',len(data),'sectors',len(data)*2,'rejected mutations',len(cases))
for key in ('cpp','discovery','python'):
    cols=['x_nodes','z_nodes'] if key!='python' else ['x_prefixes','z_prefixes']
    print(key,sum(int(r[col]) for r in tables[key].values() for col in cols))
print('witness translates',sum(2*t['period'] for t in data.values()))
print('theorems',len(table('axioms')),'axiom-free',sum(x['axioms']=='none' for x in table('axioms')))
modes=table('modes')
if [r['mode'] for r in modes]!=['-I -B','-I -O -B','-I -B -W error']:
    raise ValueError('mode list')
for r in modes:
    for name,col,num in [('python','transcript_sha256','records'),('negative','rejections_sha256','corruptions')]:
        if sha256(Path('results',name+'.csv').read_bytes()).hexdigest()!=r[col] or len(table(name))!=int(r[num]):
            raise ValueError((name,r['mode']))
sources=json.loads(Path('data/sources.json').read_bytes())
for file,section in [('board','index'),('prior','earlier_codes')]:
    raw=Path('data',file+'.csv').read_bytes()
    if sha256(raw).hexdigest()!=sources[section]['csv_sha256']:
        raise ValueError(file)
with open('data/board.csv') as handle:
    board=list(csv.DictReader(handle))
idx=sources['index']
if (len(board)!=idx['css'] or max(int(r['n']) for r in board)!=idx['max_n']
        or Counter(r['tier'] for r in board)!=Counter(exact=idx['exact'],ub=idx['upper_bound'])):
    raise ValueError('index')
for code in data:
    obj=json.loads(Path('data/codes',code+'.json').read_bytes())
    if obj['provenance']['authors']!=['Anonymous'] or obj['schema_version']!=sources['schema']['version']:
        raise ValueError('metadata')
    if obj['n']>1000 or data[code]['w']>8 or obj['distance']['d']>40:
        raise ValueError('budget')
print('board',len(board),'earlier',sources['earlier_codes']['rows'])
