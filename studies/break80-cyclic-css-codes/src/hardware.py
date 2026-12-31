"""Test every shift tuple in three sparse templates within 72 to 240 qubits."""
import csv
import math
import runpy
import subprocess
import sys

proof = runpy.run_path('src/ceiling.py')
with open('results/windows.csv') as f:
    limits = {(b, int(r['d'])):int(r['max_k']) for r in csv.DictReader(f)
              if r['w']=='6' for b in range(int(r['n_from']),int(r['n_to'])+1)}


def rank(rows,p,u):
    # The first row in each block specifies a p-bit cyclic shift in each field.
    basis = {}
    ends = sum(1 << (p*j+p-1) for j in range(18))
    for row in rows:
        v = sum(1 << (j*p+sum(a*b for a,b in zip(form,u,strict=True))%p)
                for j,form in row)
        for _ in range(p):
            r = v
            while r and r.bit_length() in basis:
                r ^= basis[r.bit_length()]
            if r:
                basis[r.bit_length()] = r
            v = ((v & ~ends)<<1) | ((v & ends)>>(p-1))
    return len(basis)


def check(lines, c, p, m, forms):
    n = c*p
    units = [v for v in range(1,p) if math.gcd(v,p)==1]
    expected = sum(math.gcd(v-1,p)**m for v in units)//len(units)
    smallest,largest,upper,checked,last = n,0,0,0,-1
    size = (n+63)//64
    for line in lines:
        code,t,k,*bits = line.split()
        code,t,k = int(code),int(t),int(k)
        if not last<code<p**m or t not in (0,1) or len(bits)!=2*size:
            raise ValueError('format')
        last = code
        u = proof['digits'](code,m,p)
        if any([a*j%p for j in u]<u for a in units):
            raise ValueError('order')
        v,z = [proof['unpack'](s,p,c) for s in (bits[:size],bits[size:])]
        wt = sum(x.bit_count() for x in v)
        if not sum((x&y).bit_count() for x,y in zip(v,z))%2:
            raise ValueError('trivial')
        for word,side in [(v,'ZX'[t]),(z,'XZ'[t])]:
            if not proof['vanishes'](word,forms[side],u,p):
                raise ValueError('syndrome')
        if k != n-sum(rank(rows,p,u) for rows in forms.values()):
            raise ValueError('dimension')
        if wt>16 or (wt>=8 and k>limits[n,wt]):
            raise ValueError((n,k,wt,u))
        smallest,largest,upper = min(smallest,k),max(largest,k),max(upper,wt)
        checked += 1
    if expected!=checked:
        raise ValueError('coverage')
    return p**m,checked,smallest,largest,upper


print('source,p,n,assignments,orbits,min_k,max_k,max_witness')
for key in ('204-34-10','238-34-12','192-24-11'):
    spec = proof['templates'][key]
    c = int(key.split('-')[0])//spec['period']
    forms,_,m = proof['derive'](spec,c)
    r = len(forms['X'])
    for p in range((72+c-1)//c,240//c+1):
        data = [[c,r,6,m,p,0],[limits[c*p,d] for d in range(8,17)]]
        data.extend([j,*f] for row in forms['X']+forms['Z'] for j,f in row)
        payload = ''.join(' '.join(map(str,row))+'\n' for row in data)
        with subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                              text=True) as proc:
            proc.stdin.write(payload)
            proc.stdin.close()
            item = check(proc.stdout,c,p,m,forms)
            if proc.wait():
                raise ValueError('enumeration failed')
            print(key,p,c*p,*item,sep=',',flush=True)
