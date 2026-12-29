"""Offline exact regression suite. No dependence on search code or optimization flags."""
import csv
import hashlib
import itertools
import json
import re
import sys
import importlib.util
from collections import Counter
from math import prod
from pathlib import Path
from fractions import Fraction

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("exact",ROOT/"verify_fmm_schemes_exact.py")
V=importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
check=V.check

def rows(name):
    with (ROOT/name).open(newline='') as f:return list(csv.DictReader(f))
def read(name):return V.read(ROOT/name)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def reject(fn,*args):
    try:fn(*args)
    except V.Invalid:return
    raise RuntimeError('accepted adversarial change')

def exercise(s,cache,counts):
    # Reuse the independent linear-map evaluation for localized coefficient edits.
    mod=V.FIELDS[s['field']]
    t=s['terms']
    for i,row in enumerate(t):
        for h,v in enumerate(row):
            for j,val in enumerate(v):
                have=(cache[h][i].get(j,0) if h!=2 else cache[h][j].get(i,0))
                x=V.number(val)
                check((x%mod if mod else x)==have,'cache')
                v[j]=0 if x else 1
                check(v[j]!=have,'undetected occupancy change')
                counts['support']+=1
                if not x and mod!=2:
                    v[j]=-1
                    check((v[j]%mod if mod else v[j])!=have,'undetected negative insertion')
                    counts['negative_insert']+=1
                if x and mod!=2:
                    v[j]=-x
                    check((v[j]%mod if mod else v[j])!=have,'undetected sign')
                    counts['sign']+=1
                v[j]=val
    for i in range(len(t)):
        u=t.pop(i)
        reject(V.verify,s)
        counts['drop']+=1
        t.insert(i,u)
    for r in (len(t)-1,len(t)+1):
        reject(V.verify,dict(s,rank=r))
        counts['rank']+=1
    sizes=(len(t[0][0]),len(t[0][1]),len(t))
    for stage,n in zip(s['circuits'],sizes):
        for i,g in enumerate(stage['g']):
            for k in (1,3):
                old=g[k]
                g[k]=n+i
                reject(V.reference,g[k],n+i)
                counts['cycle']+=1
                g[k]=old
        # A legal wire with the wrong sign (or a zero output in characteristic two).
        out=next(x for x in stage['o'] if x[0])
        old=out[0]
        out[0]=0 if mod==2 else -V.number(old)
        if isinstance(out[0],Fraction):out[0]=str(out[0])
        reject(V.verify,s)
        counts['wrong_map']+=1
        out[0]=old
    # Exercise complete verifier paths, in addition to all incremental edits.
    for h in range(3):
        vec=t[0][h]
        j=next(i for i,v in enumerate(vec) if v)
        old=vec[j]
        vec[j]=0
        reject(V.verify,s)
        counts['full_support']+=1
        if mod!=2:
            val=-V.number(old)
            vec[j]=str(val) if isinstance(val,Fraction) else val
            reject(V.verify,s)
            counts['full_sign']+=1
        vec[j]=old
    stage=next((c for c in s['circuits'] if c['g']),None)
    if stage:
        old=stage['g'][0][1]
        stage['g'][0][1]=-1
        reject(V.verify,s)
        counts['full_reference']+=1
        stage['g'][0][1]=old
    # Bypass all metadata and circuits and attack the tensor equation itself.
    q=[[[V.number(v) for v in y] for y in z] for z in t]
    dims,goal=V.target(s['kind'],s['shape'])
    def expand():
        V.tensor(q,dims,goal,mod,s['kind'] in V.QUADRATIC)
    for h in range(3):
        vec=q[-1][h]
        j=next(i for i,v in enumerate(vec) if v)
        old=vec[j]
        vec[j]=0 if mod==2 else -old
        reject(expand)
        counts['tensor_entry']+=1
        vec[j]=old
    q.pop()
    reject(expand)
    counts['tensor_drop']+=1

def powers(record):
    v=record['volumes']
    r=record['rank']
    lo,hi,d=record['lo'],record['hi'],record['den']
    check(hi==lo+1 and d>0,'exponent interval')
    if len(v)==1:
        check(v[0]**lo < r**(3*d) <= v[0]**hi,'power witness')
    else:
        unit=record['unit']
        for x,b in [(lo,record['floors_lo']),(hi,record['floors_hi'])]:
            check(len(b)==len(v),'summand count')
            for a,y in zip(v,b):
                check(y**(3*d)<=a**x * unit**(3*d)<(y+1)**(3*d),'root floor')
            check(sum(b)+len(v)<=r*unit if x==lo else sum(b)>=r*unit,'sum interval')

def check_manifest():
    manifest=ROOT/'SHA256SUMS'
    if not manifest.is_file():return
    files=set()
    for line in manifest.read_text().splitlines():
        h,p=line.split('  ',1)
        check(p not in files and digest(ROOT/p)==h,'file checksum '+p)
        files.add(p)
    for folder in ['results','search','sources','cse_search','lean']:
        for path in (ROOT/folder).rglob('*'):
            if path.is_file() and '__pycache__' not in path.parts:
                check(path.relative_to(ROOT).as_posix() in files,'unlisted '+path.name)

def check_proof(data):
    proof=(ROOT/'lean'/'FastMatMulCert.lean').read_text()
    check(re.findall('^import (.+)$',proof,re.M)==['Init'],'unexpected import')
    for definition,name in [('strassen','strassen'),('sparse223','shear223'),('sparse335','sparse_3x3x5')]:
        block=proof.split('def '+definition+' : Algorithm ')[1].split('set_option')[0]
        terms=[[json.loads(m) for m in re.findall(r'\[[\d,\-]+\]',line)] for line in block.splitlines() if line.startswith('  term ')]
        check(terms==data[name]['terms'],'proof data '+definition)

def check_shears(old,new,steps):
    # Directly apply each elementary row or column operation in output order.
    t=[[[V.number(z) for z in v] for v in row] for row in old['terms']]
    a,b,c=new['shape']
    support=old['nnz']
    for mode,i,j,s,saved in steps:
        check(mode in (0,1,2) and abs(s)==1 and i!=j,'unimodular move')
        for u,v,w in t:
            if mode==0:
                for k in range(b):u[i*b+k]+=s*u[j*b+k]
                for k in range(c):w[j*c+k]-=s*w[i*c+k]
            if mode==1:
                for k in range(c):v[i*c+k]+=s*v[j*c+k]
                for k in range(a):u[k*b+j]-=s*u[k*b+i]
            if mode==2:
                for k in range(a):w[k*c+i]+=s*w[k*c+j]
                for k in range(b):v[k*c+j]-=s*v[k*c+i]
        support-=saved
        check(support==sum(bool(x) for row in t for v in row for x in v),'support trace')
    check(t==[[[V.number(z) for z in v] for v in row] for row in new['terms']],'shear mismatch')

def audit_tables(data,idx):
    ref=read('sources/standard.json')
    lower=read('sources/lower.json')
    mini=read('sources/formats.json')
    pins=read('sources/revisions.json')
    lille=read('sources/lille.json')
    check(lower['field']=='C','wrong lower-bound field')
    all35={'x'.join(map(str,d)) for d in itertools.combinations_with_replacement(range(2,7),3)}
    brackets=rows('results/bracket.csv')
    check(len(brackets)==35 and set(lower['rank_LB'])=={b['format'] for b in brackets}==all35,'coverage')
    tight=0
    for b in brackets:
        p=b['format']
        z=data['sparse_'+p]
        u=data[b['witness']]
        refrow=ref[p]
        check(u['kind']=='mm' and u['field'] in ('Q','Z','ZT') and p=='x'.join(map(str,u['shape'])),'wrong tensor')
        l,h=int(b['lower']),int(b['upper'])
        check(b['base']=='C' and lower['rank_LB'][p]==l<=h==u['rank']==refrow['Q'] and h-l==int(b['gap']),'interval')
        tight+=int(l==h)
        check(z['field']=='ZT' and z['rank']==refrow['ZT'] and z['naive']<=refrow['ZT_naive'],'sparse witness')
        for k in ('ZT','Z','Q'):check(int(b[k])==refrow[k]==mini[p][k],'catalog')
        check(int(b['Lille'])==lille[p] and int(b['historical_F2'])==mini[p]['historic_F2'],'sources')
        check(list(map(int,[b[k] for k in ('ZT_ref_naive','ZT_naive','ZT_sparse_circuit','ZT_ref_circuit')]))==
              [refrow['ZT_naive'],z['naive'],sum(z['adds']),refrow['cse']],'cost lookup')
    for name,s in data.items():
        if name.startswith('cse_'):
            e=ref[name[4:]]
            check(s['field']=='ZT' and s['rank']==e['cse_rank'] and s['naive']==e['cse_naive']
                  and sum(s['adds'])==e['cse'],'comparator circuit')
    wins=rows('results/improvements.csv')
    check(len(wins)==len({w['scheme'] for w in wins}) and {w['scheme'] for w in wins}==
          {name for name,r in idx.items() if r['tag']=='N1'},'claim list')
    for row in wins:
        p=row['format']
        t=data[row['scheme']]
        field=t['field']
        check(t['kind']=='mm' and p=='x'.join(map(str,t['shape'])) and row['field']==field,'wrong comparison')
        check(row['commit']==pins[0]['commit'] and int(row['rank'])==ref[p][field]==t['rank'],'rank match')
        check(int(row['nnz'])==t['nnz'] and int(row['circuit'])==sum(t['adds']) and int(row['scales'])==t['scales'],'claimed cost')
        check(int(row['prior_nnz'])==ref[p][field+'_naive']+2*t['rank']+prod(t['shape'][::2]),'reference support')
        if row['metric']=='naive':
            orig=ref[p][field+'_naive']
            old=data['prior_'+row['scheme']]
            check((old['field'],old['shape'],old['rank'],old['naive'],old['nnz'])==
                  (field,t['shape'],t['rank'],orig,int(row['prior_nnz'])),'original factor comparison')
            if field=='Q':
                steps=read('results/oblique_steps.json') if row['second_commit'] else read('results/rational_steps.json')[p]['steps']
                check_shears(old,t,steps)
            new=t['naive']
        else:
            check(row['metric']=='additions' and field=='ZT' and t['terms']==data['cse_'+p]['terms'],'circuit comparison')
            orig=ref[p]['cse']
            new=sum(t['adds'])
        check(new==int(row['achieved'])<int(row['prior'])==orig,'strict improvement')
        if row['second_commit']:
            item,=[x for x in read('sources/oblique.json') if x['format']==p]
            check(row['second_commit']==pins[1]['commit'] and item['rank']==t['rank'],'oblique format')
    return tight,len(wins)

def audit_raw(data):
    # Compare the portable decimal masks with the signed and finite-field files.
    raw=rows('search/selected.csv')
    for row in raw:
        path=ROOT/'search/verified'/row['file']
        check(digest(path)==row['sha256'],'candidate checksum')
        s=data['walk_'+path.name.replace('.','_')]
        check(s['source']==path.name and s['nnz']==int(row['nnz']) and s['rank']==int(row['rank']),'walk summary')
        sizes,*lines=path.read_text().splitlines()
        check(list(map(int,sizes.split()))==list(map(len,s['terms'][0])),'seed shape')
        for line,r in zip(lines,s['terms'],strict=True):
            for token,v in zip(line.split(),r,strict=True):
                if path.suffix=='.f2':
                    check(int(token)==sum(x<<i for i,x in enumerate(v)),'binary term')
                else:check(list(map(int,token.split(',')))==v,'signed term')
    return len(raw)

def main():
    files=sorted((ROOT/'results/schemes').glob('*.json'))
    entries=rows('results/inventory.csv')
    idx={r['scheme']:r for r in entries}
    check(len(files)==len(entries)>0 and set(idx)=={f.stem for f in files},'inventory')
    data={}
    counts=Counter()
    fields=Counter()
    eqs=0
    h=hashlib.sha256()
    exponents=read('results/exponents.json')
    for rec in exponents.values():powers(rec)
    for path in files:
        name=path.stem
        h.update((name+' '+digest(path)+'\n').encode())
        s=V.read(path)
        cache=[[],[],[]]
        try:
            eqs+=V.verify(s,cache)
            exercise(s,cache,counts)
        except Exception as e:raise V.Invalid(name) from e
        data[name]=s
        fields[s['field']]+=1
        r=idx[name]
        check(r['kind']==s['kind'] and r['shape']=='x'.join(map(str,s['shape'])) and r['field']==s['field'],'inventory fields')
        for key in ('rank','nnz','height','naive','scales'):check(int(r[key])==s[key],'inventory '+key)
        check([int(r[k]) for k in ('left','right','output','circuit')]==s['adds']+[sum(s['adds'])],'inventory gates')
        if s['kind'] in ('mm','sum'):
            root=exponents[r['exponent']]
            volumes=[prod(s['shape'][i:i+3]) for i in range(0,len(s['shape']),3)]
            check(root['volumes']==volumes and root['rank']==s['rank'],'wrong exponent')
        else:check(not r['exponent'],'inapplicable exponent')
    check_proof(data)
    tight,wins=audit_tables(data,idx)
    walks=audit_raw(data)
    check_manifest()
    print('Exact verification PASS')
    print('schemes',len(files),'coordinates',eqs,'walks',walks,'power_intervals',len(exponents))
    print('fields',json.dumps(fields,sort_keys=True))
    print('complex_brackets 35 closed',tight,'strict_comparisons',wins,'proof_data_matches 3')
    print('rejected',json.dumps(counts,sort_keys=True))
    print('total_rejected',sum(counts.values()),'accepted_mutations 0')
    print('scheme_set_sha256',h.hexdigest())
if __name__=='__main__':main()
