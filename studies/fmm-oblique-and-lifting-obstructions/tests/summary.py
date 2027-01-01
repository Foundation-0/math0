"""Reconcile the recorded costs with the exact inputs, witnesses and gate lists."""
from pathlib import Path
from math import prod, gcd
import csv

def check(ok):
    if not ok:
        raise ValueError("inconsistent certificate data")

def read(path):
    return [tuple(map(int,line.split())) for line in path.read_text().splitlines()]

def sums():
    print('map rows raw target unused_output_positions')
    for f in sorted(Path('results').glob('lift_*.rows')):
        name=f.stem[5:]
        header,*data=read(Path('seeds')/(name+'.fac'))
        m,k,n,s,p,r,d=header
        check((m,k,s,p,d)==(4,4,0,2,1))
        width=n*4
        chosen,=read(f)
        a=b=0
        cols=set(range(width))
        for x in chosen:
            i,h=divmod(x,width**2)
            j,l=divmod(h,width)
            cols.discard(l)
            a+=sum(t[i]*t[16+j]*t[16+width+l] for t in data)
            b+=int(i%4==j//n and i//4==l//n and j%n==l%n)
        check(a%4==2 and b%4==0)
        print(name,len(chosen),a,b,','.join(map(str,sorted(cols))) or '-')

def costs():
    print('seed products direct_sums peak nonintegral_terms')
    for path in sorted(Path('seeds').glob('*.fac')):
        (m,k,n,s,p,r,d),*terms=read(path)
        u,v=[(m*k,k*n),(10,10),(6,6)][s]
        check(len(terms)==r)
        w=sum(sum(map(abs,t)) for t in terms)-2*r-m*n
        h=max(max(map(abs,t)) for t in terms)
        count=sum(prod((gcd(*t[:u]),gcd(*t[u:u+v]),gcd(*t[u+v:])))%d!=0 for t in terms)
        print(path.stem,r,w,h,count)

def compare():
    with open('results/portal_tables.csv') as f:
        catalog={row['format']:row for row in csv.DictReader(f)}
    with open('results/portal_issue37.csv') as f:
        claims={row['format']:row for row in csv.DictReader(f)}
    check(len(claims)==31 and len(catalog)==728)
    for key in ['2x6x8','3x8x8']:
        entry=claims[key]
        h,*w=read(Path('circuits')/('rect'+key+'.slp'))
        costs=[]
        for _ in range(3):
            g=w[0][0]
            costs.append(g)
            w=w[g+2:]
        check(not w and h[5]==int(entry['rank'])==int(catalog[key]['circuit_rank']))
        check(sum(costs)==int(entry['replayed_candidate']))
        check(int(entry['issue37'])<sum(costs)<int(catalog[key]['sums']))
    with open('results/oblique_witnesses.csv') as f:
        data={r['path']:r for r in csv.DictReader(f)}
    with open('results/portal.csv') as f:
        verified={r['file']:r for r in csv.DictReader(f)}
    check(len(data)==58 and len(verified)==60)
    for path,info in data.items():
        test=verified[path]
        check(info['sha256']==test['sha256'] and info['rank']==test['rank'])
    print('archive_coefficients',sum(int(x['equations']) for x in verified.values()))

sums()
costs()
compare()
