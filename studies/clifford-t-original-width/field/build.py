"""Construct original-width GF multiplier benchmark circuits from 12-bit cubics."""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
from pathlib import Path
import os

os.environ['CUDA_VISIBLE_DEVICES'] = ''
BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
SEED = [96,128,224,1049,1067,1108,1151,1219,1242,1593,1611,1683,1706,1716,
        1791,2106,2127,2201,2211,2235,2292,2835,2852,2911,2939,3018,3033,
        3635,3652,3738,3753,3775,3835,3866,3887,3931,3956,4041,4051]


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def transform(columns,value):
    return reduce(xor,(columns[x.bit_length()-1] for x in bits(value)),0)


def embedding(n):
    limit = 1<<n
    mod = {8:0x11d,16:0x1002d}[n]
    def product(a,b):
        c = 0
        while b:
            if b&1:
                c ^= a
            b >>= 1
            a <<= 1
            if a&limit:
                a ^= mod
        return c
    def power(a,k):
        y = 1
        while k:
            if k&1:
                y = product(y,a)
            a = product(a,a)
            k >>= 1
        return y
    beta = next(a for a in range(2,limit) if power(a,4)==a^1)
    basis = [power(beta,i) for i in range(4)]
    # Change from binary polynomial basis to 1,theta,... over the subfield.
    tower = [product(power(2,k//4),basis[k%4]) for k in range(n)]
    inverse = {}
    for i,col in enumerate(tower):
        mask = 1<<i
        while col and col.bit_length() in inverse:
            vec,comb = inverse[col.bit_length()]
            col ^= vec
            mask ^= comb
        if not col:
            raise ValueError('tower basis')
        inverse[col.bit_length()] = col,mask
    def coords(col):
        mask = 0
        while col:
            vec,comb = inverse[col.bit_length()]
            col ^= vec
            mask ^= comb
        return mask
    points = [transform(basis,i) for i in range(n//2-1)]
    # Dual basis for the high coefficient of a product in GF(16).
    dual = [next(transform(basis,t) for t in range(16)
                 if all(coords(product(transform(basis,t),b))>>3 == (j==k)
                        for j,b in enumerate(basis))) for k in range(4)]
    for a in points:
        evaluation = [product(power(a,i//4),basis[i%4]) for i in range(n)]
        images = [coords(transform(evaluation,coords(1<<j))) for j in range(n)]
        u = [sum(((v>>k)&1)<<j for j,v in enumerate(images)) for k in range(4)]
        factor = 1
        for b in points:
            if b!=a:
                factor = product(factor,product(2^b,power(a^b,limit-2)))
        yield u+[v<<n for v in u]+[product(factor,v)<<(2*n) for v in dual]


def phases(n):
    odd = set()
    start = 0
    for coord in embedding(n):
        group = {transform(coord,p) for p in [0]+SEED}
        odd ^= {start^p for p in group}
        new = [start^p for p in group if (start^p) and (start^p) in odd]
        start = min(new,key=lambda x:(x.bit_count(),x))
    odd.discard(0)
    coefficients = Counter({p:1 for p in odd})
    # Remaining quadratic terms are Clifford. Write each CZ with S parities.
    for a,b in combinations([1<<j for j in range(3*n)],2):
        total = sum((p&a!=0 and p&b!=0) for p in odd)
        if total%2:
            raise ValueError('non-Clifford residual')
        if total%4:
            coefficients[a|b] -= 2
            coefficients[a] += 2
            coefficients[b] += 2
    for i in range(3*n):
        a = 1<<i
        coefficients[a] -= sum(w for p,w in coefficients.items() if p&a)
    return {p:v%8 for p,v in coefficients.items() if v%8}


def program(n):
    # Restore the benchmark's linear action on the incoming c register.
    gates = []
    for i in reversed(range(n-1)):
        for j in ({8:[4,3,2],16:[5,3,2]}[n]):
            gates.append(('cx',2*n+i,2*n+(i+j)%n))
    h = [('h',2*n+i) for i in range(n)]
    gates += h
    terms = phases(n)
    table = [(),('t',),('s',),('s','t'),('z',),('sdg','tdg'),('sdg',),('tdg',)]
    while terms:
        frequency = Counter(b for p in terms for b in bits(p))
        pivot = max(frequency,key=lambda b:(frequency[b],-b))
        index = pivot.bit_length()-1
        pending = {p for p in terms if p&pivot}
        last = pivot
        while pending:
            p = min(pending,key=lambda m:((m^last).bit_count(),m))
            gates.extend(('cx',b.bit_length()-1,index) for b in bits(p^last))
            gates.extend((g,index) for g in table[terms.pop(p)])
            pending.remove(p)
            last = p
        gates.extend(('cx',b.bit_length()-1,index) for b in bits(pivot^last))
    return gates+h


def write_files(location):
    location.mkdir(parents=True,exist_ok=True)
    for n in (8,16):
        names = [f'{r}{i}' for r in 'abc' for i in range(n)]
        qc = ['.v '+' '.join(names),'.i '+' '.join(names),'','BEGIN']
        asm = ['OPENQASM 2.0;', 'include "qelib1.inc";',f'qreg q[{3*n}];']
        code = program(n)
        for g,*ix in code:
            qc.append(' '.join([{'cx':'tof','t':'T','tdg':'T*','h':'H','z':'Z','s':'P','sdg':'P*'}[g]]
                               + [names[i] for i in ix]))
            asm.append(g+' '+','.join(f'q[{i}]' for i in ix)+';')
        name = f'gf2^{n}_mult'
        (location/(name+'.qc')).write_text('\n'.join(qc+['END','']))
        (location/(name+'.qasm')).write_text('\n'.join(asm+['']))
        print(name,Counter(g[0] for g in code))


if __name__=='__main__':
    write_files(BASE/'circuits')
