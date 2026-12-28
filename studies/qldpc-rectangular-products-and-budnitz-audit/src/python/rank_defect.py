"""Exact Laurent minors, the exceptional field and logicals at periods 31 and 62."""
from functools import cache
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, six, matrices, require, bitword, rem, orthogonal, echelon

basis = [tuple(int(i==j) for j in range(4)) for i in range(4)]
mats = [[dict(row) for row in six(*a)[0]] for a in basis]
zero = (0,0,0,0)


@cache
def det(J):
    if not J:
        return {zero}
    row = len(J)-1
    out = set()
    for j in J:
        if j not in mats[0][row]:
            continue
        for u in det(tuple(k for k in J if k!=j)):
            out ^= {tuple(u[i]+m[row][j] for i,m in enumerate(mats))}
    return out


def product2(*values):
    z = 1
    for v in values:
        y = 0
        while v:
            y ^= z << ((v & -v).bit_length()-1)
            v &= v-1
        z = y
    return z


def remainder(x, y):
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x


def main():
    J = (0,1,2,3,4,6,7)
    require(det(J) == {(1,0,0,0)}, 'pivot')
    minors = {j:det(J+(j,)) for j in range(18) if j not in J}
    require(minors[5] == {zero,(1,-1,2,0),(2,0,2,0)}, 'column 5')
    require(minors[15] == {(1,-1,2,0),(1,0,0,0),(1,0,1,0),(1,0,2,0)}, 'column 15')
    require(minors[13] == {(0,0,-2,0),(0,0,-1,0),(1,-1,3,0),(1,0,0,0),(1,0,2,0)}, 'column 13')
    require(minors[10] == {zero,(0,0,0,1),(1,-1,2,1),(1,-1,4,0),(1,0,1,1)}, 'column 10')
    # Bit i is the coefficient of y^i. f = 1+y+y^2, g = 1+y+y^3.
    f,g,F = 7,11,59
    elimination = product2(4,g,g)^product2(3,f,g)^product2(3,3)
    require(elimination == product2(2,f,F), 'elimination')
    require(all(remainder(F,q) for q in range(2,8)), 'factor of degree 1 or 2')
    require(remainder((1<<31)^1, F)==0 and remainder(3,F)!=0, 'order')
    logs = (25,23,1,18)
    for j,terms in minors.items():
        x = 0
        for u in terms:
            x ^= 1 << (sum(i*z for i,z in zip(u,logs)) % 31)
        require(remainder(x,F) == 0, f'minor {j}')
    print('Unit pivot in rows 0..6, columns',J)
    print('Eliminant y*(1+y+y^2)*(1+y+y^3+y^4+y^5), exceptional exponents',logs)
    print('All 11 augmented minors vanish in the order-31 field component')
    support = [31,72,77,128,165,170,280,281,374,498]
    for p in [31,62]:
        seen = 0
        for extra in product(range(0,p,31),repeat=4):
            pars = tuple(i+j for i,j in zip(logs,extra))
            if p==62 and all(x%2==0 for x in pars):
                continue
            X,Z,D = matrices(6,p,*pars)
            r = bitword(a//31*p+a%31+j*31 for a in support for j in range(p//31))
            B = echelon(map(bitword,Z))
            require(len(D)-2*len(B) == 2*p+10, 'exceptional rank')
            require(rem(r,B) and orthogonal(r,map(bitword,X)), 'short logical')
            seen += 1
        print('period',p,'normalised cases',seen,'logical weight',r.bit_count())


    seen = set()
    for line in (ROOT/'results/defect93.txt').read_text().splitlines():
        i,b,c,d,e,_,w,*q = map(int,line.split())
        pars = (b,c,d,e)
        require(tuple(a%31 for a in pars)==logs and all(0<=a<93 for a in pars), 'residue')
        tag = sum((v%3)*3**j for j,v in enumerate(pars))
        opposite = sum((-v%3)*3**j for j,v in enumerate(pars))
        require(i==tag and 0<tag<opposite and tag not in seen, 'sign representative')
        X,Z,D = matrices(6,93,*pars)
        require(sorted(set(q))==q and 0<=q[0]<=q[-1]<len(D) and len(q)==w<=22,'support')
        z = bitword(q)
        require(orthogonal(z,map(bitword,X)) and rem(z,echelon(map(bitword,Z))), 'short logical')
        seen.update((tag,opposite))
    require(seen==set(range(1,81)), 'missing residue class')
    print('period 93 normalised cases 40 up to sign, each logical weight at most 22')


    seen = set()
    for line in (ROOT/'results/defect124.txt').read_text().splitlines():
        i,b,c,d,e,_,w,*q = map(int,line.split())
        pars = b,c,d,e
        require(tuple(a%31 for a in pars)==logs and all(0<=a<124 for a in pars), 'residue')
        tag = sum((v%4)*4**j for j,v in enumerate(pars))
        require(i == tag, 'residue label')
        X,Z,D = matrices(6,124,*pars)
        require(sorted(set(q))==q and 0<=q[0]<=q[-1]<len(D) and len(q)==w<=22,'support')
        z = bitword(q)
        require(orthogonal(z,map(bitword,X)) and rem(z,echelon(map(bitword,Z))), 'short logical')
        seen.add(tag)
    require(seen=={i for i in range(256) if i & 85}, 'missing primitive tuples')
    print('period 124 normalised cases 240, each logical weight at most 22')


if __name__ == '__main__':
    main()
