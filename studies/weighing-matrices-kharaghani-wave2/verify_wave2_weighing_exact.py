"""Standalone offline verification, with no imports from discovery or packaging code."""
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = 'dab5401f21f04f589c5d7134388571d19e8a7cddd9c99848afadec9eec607aeb'
COUNTS = Counter()
TESTS = Counter()
K = ((1,2,4,3,6,5,8,7),(-2,1,3,-4,5,-6,7,-8),
     (-4,-3,1,2,-8,7,6,-5),(-3,4,-2,1,7,8,-5,-6),
     (-6,-5,8,-7,1,2,-4,3),(-5,6,-7,-8,-2,1,3,4),
     (-8,-7,-6,5,4,-3,1,2),(-7,8,5,6,-3,-4,-2,1))
GS = ((1,2,3,4),(-2,1,4,-3),(-3,-4,1,2),(-4,3,-2,1))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rejected(label, fn, *args):
    try:
        fn(*args)
    except ValueError:
        TESTS[label] += 1
        return
    raise ValueError('surviving mutation '+label)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def same_bytes(b,h):
    require(digest(b)==h,'digest')


def unique(pairs):
    require(len(dict(pairs))==len(pairs),'duplicate JSON key')
    return dict(pairs)


def valid(x,alphabet):
    return type(x) is int and x in alphabet


def row_alphabet(x,n,alphabet):
    require(type(x) is list and len(x)==n and all(valid(a,alphabet) for a in x),'row alphabet')


def shifts(m):
    # Entries at [i][j] are j-i. The noncyclic coordinates are little endian.
    if m == 45:
        return [[(j-i)%3 + 3*((j//3-i//3)%3) + 9*((j//9-i//9)%5)
                 for j in range(m)] for i in range(m)]
    return [[(j-i)%m for j in range(m)] for i in range(m)]


def correlation(a,d):
    return sum(row[i]*row[j] for row in a for i,j in enumerate(d))


def defect(a,d):
    return sum(u[i]*v[j]-v[i]*u[j] for u,v in zip(a[::2],a[1::2])
               for i,j in enumerate(d))


def blocks(a,sub):
    m = len(sub)
    pattern = K if len(a)==8 else GS
    rev = list(reversed(range(m))) if pattern is K else [d[0] for d in sub]
    mat = []
    for u,layout in enumerate(pattern):
        for i in range(m):
            row = []
            for v,code in enumerate(layout):
                vec = a[abs(code)-1]
                s = 1 if code>0 else -1
                if abs(code) <= (2 if pattern is K else 1):
                    row.extend(s*vec[sub[i][j]] for j in range(m))
                elif min(u,v) < (2 if pattern is K else 1):
                    row.extend(s*vec[sub[i][rev[j]]] for j in range(m))
                else:
                    row.extend(s*vec[sub[rev[j]][i]] for j in range(m))
            mat.append(row)
    return mat


def gram(mat,n,w,binary=False):
    require(len(mat)==n and valid(w,range(1,n+1)),'Gram size or weight')
    # Exact dot = common support minus twice the opposite signs.
    masks = []
    for row in mat:
        row_alphabet(row,n,(-1,1) if binary else (-1,0,1))
        occupied = positive = 0
        for x in row:
            occupied = (occupied<<1) | (x!=0)
            positive = (positive<<1) | (x==1)
        masks.append((occupied,positive))
    for i,(u,a) in enumerate(masks):
        for j,(v,b) in enumerate(masks):
            common = u & v
            dot = common.bit_count()-2*(common & (a^b)).bit_count()
            require(dot==(w if i==j else 0),'Gram mismatch')
    COUNTS['real entries'] += n*n


def real_damage(mat,w,is_w):
    # All single-cell changes. One affected dot is enough for rejection.
    for col in zip(*mat):
        support = [i for i,v in enumerate(col) if v]
        require(len(support)==w and w>=2,'column weight')
        a,b = support[:2]
        for i,x in enumerate(col):
            if x:
                witness = a if i!=a else b
                require((-x-x)*col[witness]!=0,'flip cross term')
                TESTS['sign flip'] += 1
                if is_w:
                    require(w-x*x!=w,'deletion')
                    TESTS['support change'] += 1
            elif is_w:
                for y in (-1,1):
                    require(w+y*y!=w,'insertion')
                    TESTS['support change'] += 1
            require(not valid(2,(-1,0,1)),'alphabet mutation')
            TESTS['invalid entry'] += 1


def broken_block(mat,sub,a,w):
    # A diagonal spike in block (0,0) fails to commute with A.
    j = next(i for i in range(1,len(a)) if a[i])
    damaged = [r[:] for r in mat]
    damaged[0][0] = -a[0] if a[0] else 1
    ab = sum(a[k]*damaged[k][j] for k in range(len(a)))
    ba = sum(damaged[0][k]*a[sub[k][j]] for k in range(len(a)))
    require(ab!=ba,'mutation must break commutation')
    rejected('noncommuting block',gram,damaged,len(mat),w)


def weighing(d,kind,n,w):
    fields = {'n','w','words'} | ({'group'} if kind=='GS' else set())
    require(set(d)==fields and valid(d['w'],(w,)),'weight or fields')
    if kind=='GS':
        dims = [3,3,5] if n==180 else [n//4]
        require(d['group']==dims and all(type(t) is int for t in dims+d['group']),'group')
    size = 8 if kind=='K' else 4
    seq = d['words']
    m = n//size
    require(type(seq) is list and len(seq)==size and size*m==n,'block count')
    require(all(type(s) is str and len(s)==m and set(s)<=set('+-0') for s in seq),'generator')
    a = [['-0+'.index(c)-1 for c in s] for s in seq]
    origin = 'group' if w in (167,168,173,175,176,177) else 'supplemental'
    if kind=='GS' and n==180:
        require((ROOT/origin/f'n{w}_hits').read_text().split()==[str(w)]+seq,'development data')
    if kind=='GS' and n!=180:
        for lag in range(1,m):
            require(sum(x[i]*x[i+lag] for x in a for i in range(m-lag))==0,'aperiodic padding')
    sub = shifts(m)
    require(sum(sum(t)**2 for t in a)==w,'trivial character')
    for i,delta in enumerate(sub):
        require(correlation(a,delta)==(0 if i else w),'aggregate PAF')
        if kind=='K':
            require(defect(a,delta)==0,'amicability')
    if kind=='K':
        require(a[1]==a[3] and a[0][1]==a[2][-1]==0 and a[0][-1]==a[2][1]!=0,'paired holes')
        for i in range(m):
            require(a[0][i]+a[2][i]==a[0][-i]+a[2][-i],'even sum')
            require(all(a[r][i]==a[r][-i] for r in (1,4,5,6,7)),'even words')
        # This mutation preserves weight, sums and every autocorrelation.
        rotated = [a[0][1:]+a[0][:1]]+a[1:]
        require(any(defect(rotated,x) for x in sub),'no defect from rotation')
        rejected('PAF preserving block rotation',gram,blocks(rotated,sub),n,w)
    mat = blocks(a,sub)
    gram(mat,n,w)
    broken_block(mat,sub,a[0],w)
    real_damage(mat,w,True)
    diagonal = sum(x*x for x in mat[0])
    for wrong in range(n+2):
        if wrong!=w:
            require(diagonal!=wrong,'wrong weight')
            TESTS['wrong weight'] += 1


def legendre(d,n,k):
    require(set(d)=={'n','a','b'} and k==2*n+2,'pair fields')
    a,b = d['a'],d['b']
    for word in (a,b):
        row_alphabet(word,n,(-1,1))
        require(sum(word)==1,'pair sum')
        for x in word:
            require(sum(word)-2*x!=1,'pair change')
            TESTS['pair change'] += 1
    for t in range(n):
        require(sum(a[i]*a[(i+t)%n]+b[i]*b[(i+t)%n] for i in range(n))
                ==(2*n if not t else -2),'pair correlation')
    mat = [[1,1]+[-1]*(2*n),[1,-1]+[-1]*n+[1]*n]
    for i in range(n):
        f,g = a[i:]+a[:i],b[i:]+b[:i]
        mat.append([1,1]+f+g)
        mat.append([1,-1]+g[::-1]+[-v for v in reversed(f)])
    gram(mat,k,k,True)
    real_damage(mat,k,False)


def residue(poly):
    # Phi_10(X) = X^4 - X^3 + X^2 - X + 1.
    p = poly[:]
    for i in range(9,3,-1):
        for j,s in enumerate((1,-1,1,-1)):
            p[i-4+j] -= s*p[i]
    return p[:4]


def phases(d,n,q):
    require(set(d)=={'n','q','u','v'} and valid(d['q'],(10,)) and q==10 and n%2==0,'BH fields')
    m = n//2
    u,v = d['u'],d['v']
    for row in (u,v):
        row_alphabet(row,m,range(q))
    a = [[u[(j-i)%m] for j in range(m)]+[v[(j-i)%m] for j in range(m)] for i in range(m)]
    a += [[(5-v[(i-j)%m])%q for j in range(m)]+[-u[(i-j)%m]%q for j in range(m)] for i in range(m)]
    for i,row in enumerate(a):
        row_alphabet(row,n,range(q))
        for j,other in enumerate(a):
            c = [0]*q
            for x,y in zip(row,other):
                c[(x-y)%q] += 1
            if i==j:
                c[0] -= n
            require(not any(residue(c)),'cyclotomic product')
            COUNTS['complex entries'] += 1
            if j==(i+1)%n:
                for x,y in zip(row,other):
                    for step in range(1,q):
                        z = c[:]
                        z[(x-y)%q] -= 1
                        z[(x-y+step)%q] += 1
                        require(any(residue(z)),'surviving phase')
                        TESTS['phase shift'] += 1
                    require(not valid(q,range(q)),'phase alphabet')
                    TESTS['phase alphabet'] += 1


def counterexample():
    a = [[1,0,0],[0,1,0]] + [[0,0,0] for _ in range(6)]
    sub = shifts(3)
    require([correlation(a,x) for x in sub]==[2,0,0],'example PAF')
    W = blocks(a,sub)
    require(sum(x*y for x,y in zip(W[0],W[4]))==1,'example off diagonal')
    rejected('false eight-block premise',gram,W,24,2)


def main():
    counterexample()
    raw = (ROOT/'results/summary.csv').read_bytes()
    same_bytes(raw,PIN)
    expected = set()
    for line in csv.DictReader((ROOT/'frontier/comparison.csv').read_text().splitlines()):
        n = int(line['n'])
        for w in map(int,line['padded'].split()):
            expected.add(('K' if n>200 else 'GS',n,w,'derived'))
        if n in (180,184,216,232,248):
            for w in map(int,line['remaining_weights'].split()):
                expected.add(('GS' if n==180 else 'K',n,w,'N1' if n<=184 else 'unrated'))
    expected.update(('GS',180,w,'N0' if w==160 else 'derived') for w in (148,160,164))
    expected.update(('LP',n,2*n+2,'N0') for n in (147,195))
    expected.update(('BH',n,10,'N0') for n in (34,38,50))
    seen = {'results/summary.csv'}
    for kind,order,param,status,path,h in list(csv.reader(raw.decode('ascii').splitlines()))[1:]:
        n,k = int(order),int(param)
        key = (kind,n,k,status)
        require(key in expected and path not in seen,'index')
        expected.remove(key)
        seen.add(path)
        p = ROOT/path
        require(not p.is_symlink() and p.parent==ROOT/'results','location')
        src = p.read_bytes()
        same_bytes(src,h)
        rejected('changed record',same_bytes,src+b' ',h)
        d = json.loads(src,object_pairs_hook=unique)
        require(type(d) is dict and valid(d.get('n'),(n,)),'order')
        if kind=='LP':
            legendre(d,n,k)
        elif kind=='BH':
            phases(d,n,k)
        else:
            weighing(d,kind,n,k)
        # Mathematically equivalent records can have different byte strings.
        # Test invalid generator data via the mathematical path without the digest.
        if kind in ('K','GS'):
            bad = dict(d,words=d['words'][:])
            bad['words'][0] = '2'+bad['words'][0][1:]
            rejected('bad generator symbol',weighing,bad,kind,n,k)
            bad = dict(d,w=k-1)
            rejected('bad generator weight',weighing,bad,kind,n,k)
        elif kind=='BH':
            bad = dict(d,u=[k]+d['u'][1:])
            rejected('bad exponent',phases,bad,n,k)
        else:
            bad = dict(d,a=[2]+d['a'][1:])
            rejected('bad pair symbol',legendre,bad,n,k)
        COUNTS[kind] += 1
        COUNTS[status] += 1
    require(not expected and seen=={str(p.relative_to(ROOT)) for p in (ROOT/'results').iterdir()},'coverage')
    print('Catalog SHA256',PIN)
    print('Verified',json.dumps(dict(COUNTS),sort_keys=True))
    print('Rejected',sum(TESTS.values()),json.dumps(dict(TESTS),sort_keys=True))
    print('PASS')


if __name__=='__main__':
    main()
