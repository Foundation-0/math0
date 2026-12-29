"""Independent exact verification. Only the Python standard library and C++17."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
I = range(8)
TRIPLES = list(product(I,repeat=3))


def read(name):
    return json.loads((DATA / (name+'.json')).read_text())


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def transpose(a):
    return list(zip(*a))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mult(a,b):
    cols = transpose(b)
    return [[dot(x,y) for y in cols] for x in a]


def determinant(rows):
    m = [list(row) for row in rows]
    d,sign = 1,1
    for i in range(len(m)-1):
        h = next((j for j in range(i,len(m)) if m[j][i]),None)
        if h is None:
            return 0
        if i!=h:
            m[i],m[h] = m[h],m[i]
            sign = -sign
        p = m[i][i]
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                val = m[j][k]*p-m[i][k]*m[j][i]
                check(val%d==0,'nonexact division')
                m[j][k] = val//d
        d = p
    return sign*m[-1][-1]


def rank(rows,p=0):
    piv = {}
    for row in rows:
        v = list(row) if not p else [x%p for x in row]
        for j,x in enumerate(v):
            if not x:
                continue
            if j not in piv:
                if p:
                    u = pow(x,-1,p)
                    v = [u*y%p for y in v]
                piv[j] = v
                break
            w = piv[j]
            if p:
                v[j:] = [(a-x*b)%p for a,b in zip(v[j:],w[j:])]
            else:
                t = [a*w[j]-x*b for a,b in zip(v[j:],w[j:])]
                g = gcd(*t) or 1
                v[j:] = [a//g for a in t]
    return len(piv)


def sparse_rank(equations,p):
    basis = {}
    for eq in equations:
        row = {i:v%p for i,v in eq.items() if v%p}
        while row:
            j = min(row)
            if j not in basis:
                u = pow(row[j],-1,p)
                basis[j] = {k:(u*x)%p for k,x in row.items()}
                break
            m = row[j]
            for k,x in basis[j].items():
                y = (row.get(k,0)-m*x)%p
                if y:
                    row[k] = y
                else:
                    row.pop(k,None)
    return len(basis)


def unfold(t,mode):
    n = len(t)
    return [[[t[(i,j,k)[-mode]][(i,j,k)[1-mode]][(i,j,k)[2-mode]]
              for k in range(n)] for j in range(n)] for i in range(n)]


def flatten(t,mode):
    return [sum(s,[]) for s in unfold(t,mode)]


def tensor(terms):
    n = len(terms[0][0])
    t = [[[0]*n for _ in range(n)] for _ in range(n)]
    for a,b,c in terms:
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        for k,z in enumerate(c):
                            t[i][j][k] += x*y*z
    return t


def parse(name):
    d = read(name)
    terms = [tuple([Fraction(x) for x in v] for v in tr)
             for tr in zip(d['U'],d['V'],d['W'],strict=True)]
    check(len(terms)==d['rank'],'term count')
    return terms


def terms_file(name,n,bound):
    a = [[int(x) for x in line.split()] for line in (DATA/name).read_text().splitlines()]
    check(len(a)==n and all(len(row)==24 and max(map(abs,row))<=bound for row in a),name)
    check(all(any(row[h:h+8]) for row in a for h in (0,8,16)), 'zero term')
    return [[row[:8],row[8:16],row[16:]] for row in a]


def transform(terms, maps):
    return [[[dot(row,x) for row in m] for m,x in zip(maps,tr)] for tr in terms]


def scheme(t,c):
    a,b = [],[]
    for tr in parse('q444'):
        ds = tuple(lcm(*(x.denominator for x in v)) for v in tr)
        check(ds in ((1,1,1),(2,2,1)), 'denominators')
        check(all(gcd(*(int(y*d) for y in x))==1 for x,d in zip(tr,ds)), 'primitive')
        if ds==(1,1,1):
            check(all(abs(x)<=1 for v in tr for x in v),'A coefficients')
            a.append([[int(y) for y in v] for v in tr])
        else:
            b.append(tr)
    check((len(a),len(b))==(32,16),'split')
    ta,tb = tensor(a),tensor(b)
    mm = [[[0]*16 for _ in range(16)] for _ in range(16)]
    for i,j,k in product(range(4),repeat=3):
        mm[4*i+j][4*j+k][4*k+i] = 1
    for i,j,k in product(range(16),repeat=3):
        check(mm[i][j][k]-ta[i][j][k]==tb[i][j][k], 'Brent equation')
        tb[i][j][k] = mm[i][j][k]-ta[i][j][k]
    check(sum(bool(x) for row in flatten(tb,0) for x in row)==1212,'ambient support')
    check(Counter(x for row in flatten(t,0) for x in row)==
          {-2:3,-1:86,0:342,1:76,2:5},'core histogram')
    selectors = [[[int(i==j) for j in range(16)] for i in s] for s in c['rows']]
    maps = c['embeddings']
    small = transform(b,selectors)
    check(tensor(small)==t and transform(small,maps)==[list(x) for x in b], 'dyadic projection')
    for i in range(3):
        check(mult(selectors[i],maps[i])==[[int(x==y) for x in I] for y in I],'retraction')
        check(all(type(x)==int for row in maps[i] for x in row),'integral section')
        flat = flatten(t,i) if i!=1 else [sum(map(list,transpose(m)),[]) for m in unfold(t,i)]
        check(abs(determinant([[row[j] for j in c['minor'][i]] for row in flat]))==1,
              'unit minor')
    z = terms_file('integer17.txt',17,2)
    check(tensor(z)==t, 'integer witness')
    binary = terms_file('binary17.txt',17,1)
    check(binary==[[[x%2 for x in v] for v in row] for row in z], 'binary reduction')
    bsum = tensor(binary)
    check(all((t[i][j][k]-bsum[i][j][k])%2==0 for i,j,k in TRIPLES),'binary identity')
    # A ternary lift of this reduction can change only signs. Each sign
    # change adds 2 to that entry modulo four. Cross terms vanish.
    positions = [(r,m,h) for r,row in enumerate(binary)
                 for m,v in enumerate(row) for h,x in enumerate(v) if x]
    def signs(augmented):
        for ijk in TRIPLES:
            i,j,k = ijk
            eq = {j0:1 for j0,(r,m,h) in enumerate(positions)
                  if ijk[m]==h and all(binary[r][l][ijk[l]] for l in range(3))}
            if augmented:
                eq[len(positions)] = (t[i][j][k]-bsum[i][j][k])//2
            yield eq
    check((sparse_rank(signs(False),2),sparse_rank(signs(True),2))==(110,111),
          'sign systems')
    ambient = transform(z,maps)
    check(tensor(ambient)==tb and tensor(a+ambient)==mm,'ambient replacement')
    check(max(abs(x) for tr in ambient for v in tr for x in v)==2,'ambient height')
    check(tensor(terms_file('ternary18.txt',18,1))==t, 'ternary witness')
    check(tensor(terms_file('seed.txt',32,1))==t, 'seed')
    bases = read('bases')
    check(len(bases)==3 and all(abs(determinant(m))==1 for m in bases),'alternate bases')
    check(max(abs(x) for tr in transform(z,bases) for v in tr for x in v)==1,'alternate height')
    for tr in [a,[parse('q444')[j] for j in c['mixed']]]:
        check(len(tr)==32,'alternative split size')
        sub = tensor(tr)
        for i in range(3):
            f = flatten(sub,i)
            check(all(Fraction(x).denominator==1 for row in f for x in row),'integral split')
            check(rank([[int(x) for x in row] for row in f],1009)==16,'alternative rank')
    print('Scheme, Smith factors, alternative splits and witnesses passed')


def combine(s,x):
    return [[sum(v*m[i][j] for v,m in zip(x,s)) for j in I] for i in I]


def census(t):
    for m in range(3):
        s = unfold(t,m)
        check(rank(s[0])==4,'rational singular slice')
        for p in (2,3):
            hist = Counter(rank(combine(s,x),p) for x in product(range(p),repeat=8) if any(x))
            expected = {4:81,5:6,6:96,8:72} if p==2 else (
                {4:140,5:304,6:900,7:2448,8:2768} if m<2 else
                {4:140,5:224,6:1216,7:2224,8:2756})
            check(hist==expected,'slice census')
    print('All binary and ternary-field directions passed')


def lower(t,c):
    # For A B^-1 C - C B^-1 A use the adjugate to clear denominators.
    a,b,d = [combine(t,x) for x in c['comm']]
    def cofactor(i,j):
        return (-1)**(i+j)*determinant([[b[u][v] for v in I if v!=j] for u in I if u!=i])
    adj = [[cofactor(j,i) for j in I] for i in I]
    s,u = mult(mult(a,adj),d),mult(mult(d,adj),a)
    check(gcd(determinant(b)*determinant([[x-y for x,y in zip(v,w)] for v,w in zip(s,u)]),6)==1,
          'commutator')
    mats = [combine(t,row) for row in c['koszul']]
    triples = list(combinations(range(7),3))
    def equations():
        for h in combinations(range(7),4):
            for i in I:
                row = {}
                for l,j in enumerate(h):
                    r = triples.index(h[:l]+h[l+1:])
                    for k in I:
                        row[8*r+k] = (-1)**l*mats[j][i][k]
                yield row
    check(sparse_rank(equations(),3)==280,'Koszul modulo three')
    check(sparse_rank(equations(),2)==240,'Koszul modulo two')
    print('Commutator and exterior powers passed')


def algebra(t):
    def equations(parts):
        for idx in TRIPLES:
            eq = {}
            for mode,sign,offset,flip in parts:
                for r in I:
                    arg = list(idx)
                    arg[mode] = r
                    u,v,w = arg
                    a,b = (r,idx[mode]) if flip else (idx[mode],r)
                    j = offset+8*a+b
                    eq[j] = eq.get(j,0)+sign*t[u][v][w]
            yield eq
    for i,j in combinations(range(3),2):
        check(sparse_rank(equations([(i,1,0,False),(j,-1,64,False)]),1009)==127,
              'pair nucleus')
    check(sparse_rank(equations([(0,1,0,False),(1,1,64,False),(2,1,128,False)]),1009)==190,
          'infinitesimal stabiliser')
    check(sparse_rank(equations([(0,1,0,True),(1,1,0,True),(2,-1,0,False)]),1009)==64,
          'derivations')
    def assoc(a,b,c,j):
        return sum(t[a][b][k]*t[k][c][j]-t[b][c][k]*t[a][k][j] for k in I)
    for m in range(3):
        check(rank(([assoc(*((a,b)[:m]+(i,)+(a,b)[m:]),j) for i in I]
                    for a,b,j in TRIPLES),1009)==8,'element nucleus')
    print('Nuclei, derivations and infinitesimal stabiliser passed')


if __name__=='__main__':
    t,c = read('core'),read('structure')
    scheme(t,c)
    census(t)
    lower(t,c)
    algebra(t)
    for script in ('polynomials','subsets','binary'):
        runpy.run_path(str(ROOT/'tests'/(script+'.py')),run_name='__main__')
    print('PASS')
