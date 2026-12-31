"""Produce or independently check pairs of anticommuting operators."""
import json
import math
from pathlib import Path
import runpy
import subprocess
import sys

derive = runpy.run_path('src/lifts.py')['expressions']
templates = json.loads(Path('data/templates.json').read_bytes())
tasks = [("154-14-8",p,12) for p in range(1,30)] + [("984-82-13",p,12) for p in range(1,27)]


def digits(a, m, p):
    return [a//(p**j) % p for j in reversed(range(m))]


def unpack(bits, p, c):
    word = 0
    for chunk in reversed(bits):
        x = int(chunk,16)
        if x<0 or x>=1<<64:
            raise ValueError('chunk')
        word = (word << 64) + x
    if word >= 1 << (p*c):
        raise ValueError('padding')
    return [(word >> (p*j)) & ((1<<p)-1) for j in range(c)]


def vanishes(v, rows, u, p):
    for row in rows:
        s = 0
        for j,form in row:
            if v[j]:
                shift = sum(a*b for a,b in zip(u,form,strict=True)) % p
                s ^= (v[j] | (v[j] << p)) >> shift
        if s & ((1<<p)-1):
            return False
    return True


def verify(stream, key, p, limit, forms, c, m):
    # An independent proof of coverage uses the number of orbits from Burnside.
    units = [j for j in range(1,p+1) if math.gcd(p,j)==1]
    count = sum(math.gcd(p,j-1)**m for j in units)//len(units)
    width = (c*p+63)//64
    last = -1
    largest = total = 0
    for line in stream:
        a,t,*bits = line.split()
        a,t = int(a),int(t)
        if not last<a<p**m or t not in (0,1) or len(bits)!=2*width:
            raise ValueError('format')
        u = digits(a,m,p)
        if any([j*x%p for x in u]<u for j in units):
            raise ValueError('not minimal')
        last = a
        v,z = unpack(bits[:width],p,c),unpack(bits[width:],p,c)
        wt = sum(x.bit_count() for x in v)
        if wt>limit or sum((x&y).bit_count() for x,y in zip(v,z))%2!=1:
            raise ValueError('weight or intersection')
        if not vanishes(v,forms['ZX'[t]],u,p) or not vanishes(z,forms['XZ'[t]],u,p):
            raise ValueError('syndrome')
        largest = max(largest,wt)
        total += 1
    if count!=total:
        raise ValueError((key,p,total,count))
    return [key,p,p**m,total,largest]


if __name__=='__main__':
    print('source,period,assignments,orbits,upper_bound')
    for key,p,limit in tasks:
        if len(sys.argv)>2 and key!=sys.argv[2]:
            continue
        spec=templates[key]
        c=int(key.split('-')[0])//spec['period']
        forms,_,m=derive(spec,c)
        r,w=len(forms['X']),len(forms['X'][0])
        data=[[c,r,w,m,p,limit]] + [[j,*v] for row in forms['X']+forms['Z'] for j,v in row]
        text=''.join(' '.join(map(str,line))+'\n' for line in data)
        with subprocess.Popen([sys.argv[1]],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                              text=True) as proc:
            proc.stdin.write(text)
            proc.stdin.close()
            item=verify(proc.stdout,key,p,limit,forms,c,m)
            if proc.wait():
                raise ValueError('producer failed')
            print(*item,sep=',',flush=True)
