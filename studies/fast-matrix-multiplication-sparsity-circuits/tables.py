"""Derive the tables and integer witnesses for the exponent brackets."""
from pathlib import Path
from math import prod
import csv,json
BASE=Path(__file__).resolve().parent
def obj(path):
    return json.loads((BASE/path).read_text())
def write_csv(name,rows):
    with (BASE/'results'/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)

def exponent(volumes,r):
    # Bound the root x of sum(v^(x/3)) = r. For two bases keep rational bounds
    # on each summand as well, to permit independent integer-only checking.
    scale=10000 if len(volumes)==1 else 1000
    d=3*scale
    if len(volumes)==1:
        target=r**d
        def classify(x):return (volumes[0]**x<target,[])
    else:
        den=100000
        rhs=den**d
        def classify(x):
            lower=[]
            for v in volumes:
                goal=v**x*rhs
                a,b=0,den*r
                while a+1<b:
                    m=(a+b)//2
                    if m**d<=goal:a=m
                    else:b=m
                lower.append(a)
            if sum(lower)+len(lower)<=r*den:return True,lower
            if sum(lower)>=r*den:return False,lower
            raise ValueError('raise precision')
    l,h=0,4*scale
    while h-l>1:
        m=(h+l)//2
        if classify(m)[0]:l=m
        else:h=m
    result=dict(volumes=volumes,rank=r,lo=l,hi=h,den=scale)
    if len(volumes)>1:
        result.update(floors_lo=classify(l)[1],floors_hi=classify(h)[1],unit=den)
    return result

def main():
    ref=obj('sources/standard.json')
    mini=obj('sources/formats.json')
    lower=obj('sources/lower.json')['rank_LB']
    pins=obj('sources/revisions.json')
    inventory={}
    wins=[]
    exponents={}
    for file in sorted((BASE/'results/schemes').glob('*.json')):
        name=file.stem
        t=obj(file)
        d=t['shape']
        p='x'.join(map(str,d))
        field=t['field']
        r=t['rank']
        tag='N0'
        if t['kind']=='mm':
            v=prod(d)
            key=f'{v}_{r}'
            if key not in exponents:exponents[key]=exponent([v],r)
            if name.startswith(('sparse_','q_','dyadic_','short_')):
                e=ref[p]
                cse=name.startswith('short_')
                before=e['cse'] if cse else e[field+'_naive']
                after=sum(t['adds']) if cse else t['naive']
                if r==e[field] and after<before:
                    tag='N1'
                    wins.append(dict(scheme=name,format=p,field=field,rank=r,
                        metric='additions' if cse else 'naive',prior=before,achieved=after,
                        prior_nnz=e[field+'_naive']+2*r+d[0]*d[2],nnz=t['nnz'],
                        circuit=sum(t['adds']),scales=t['scales'],commit=pins[0]['commit'],
                        second_commit=pins[1]['commit'] if name.startswith('dyadic_') else ''))
        elif t['kind']=='sum':
            key='sum'
            exponents[key]=exponent([prod(d[:3]),prod(d[3:])],r)
        else:key=''
        inventory[name]=dict(scheme=name,kind=t['kind'],shape=p,field=field,rank=r,nnz=t['nnz'],
          naive=t['naive'],left=t['adds'][0],right=t['adds'][1],output=t['adds'][2],circuit=sum(t['adds']),
          scales=t['scales'],height=t['height'],exponent=key,tag=tag)
    rows=[]
    for p,b in lower.items():
        z=inventory['sparse_'+p]
        q=inventory.get('q_'+p,z)
        e=ref[p]
        rows.append(dict(format=p,base='C',lower=b,upper=q['rank'],gap=q['rank']-b,
            witness=q['scheme'],ZT=e['ZT'],Z=e['Z'],Q=e['Q'],Lille=mini[p]['Lille'],
            historical_F2=mini[p]['historic_F2'],ZT_ref_naive=e['ZT_naive'],ZT_naive=z['naive'],
            ZT_sparse_circuit=z['circuit'],ZT_ref_circuit=e['cse']))
    write_csv('bracket.csv',rows)
    write_csv('inventory.csv',list(inventory.values()))
    write_csv('improvements.csv',wins)
    (BASE/'results/exponents.json').write_text(json.dumps(exponents,indent=2)+'\n')
if __name__=='__main__':main()
