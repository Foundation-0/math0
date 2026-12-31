#!/usr/bin/env python3
"""Offline exact verification and in-memory negative controls. Standard library only."""
import csv
import hashlib
import json
import math
import re
import sys
from pathlib import Path
import runpy
from collections import Counter
from functools import lru_cache

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / 'results'
SUMMARY_SHA = '095715e023bf34447489520a08082a7234c3e76d79b5faab2b71c491838c57b5'
QS = (3, 4, 5, 6, 7, 8, 9, 10, 12)
OPEN = {int(n): set(map(int, ws)) for n, *ws in
        (s.split() for s in (ROOT/'designs/frontier.txt').read_text().splitlines())}


class Invalid(ValueError):
    """Malformed artifact, mathematical mismatch, or rejected identity."""


def need(ok, reason):
    if not ok:
        raise Invalid(reason)


def rows(file):
    with (ROOT/file).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


MAX = {int(r['n']): int(r['best']) for r in rows('maxdet/records.csv')}
LAB = {int(r['n']): (int(r['energy']), r['bits']) for r in rows('labs/benchmark.csv')}


def unique(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), 'duplicate JSON key')
    return d


def invalid_number(s):
    raise Invalid('non-integer JSON literal')


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_float=invalid_number,
                      parse_constant=invalid_number)


def integer(x):
    need(type(x) is int, 'expected exact integer')
    return x


def signs(v, n):
    need(type(v) is list and len(v) == n and
         all(type(x) is int and x in (-1, 1) for x in v), 'binary word')
    return int(''.join('1' if x < 0 else '0' for x in v), 2)


def bareiss(matrix):
    """Pivoted, fraction-free elimination. Each division must have zero remainder."""
    a = [[1 if c == '+' else -1 for c in row] for row in matrix]
    n, sign, prev = len(a), 1, 1
    for k in range(n-1):
        if not a[k][k]:
            r = next((i for i in range(k+1, n) if a[i][k]), None)
            if r is None:
                return 0
            a[k], a[r] = a[r], a[k]
            sign = -sign
        top = a[k]
        p = top[k]
        for row in a[k+1:]:
            scale = row[k]
            for j in range(k+1, n):
                row[j], rem = divmod(p * row[j] - scale * top[j], prev)
                if rem:
                    raise Invalid('nonintegral Bareiss step')
        prev = p
    return sign * a[-1][-1]


def shape(M, n, alphabet):
    pattern = re.compile(r'[+0-]+' if '0' in alphabet else r'[+-]+')
    need(type(M) is list and len(M) == n and all(
        type(r) is str and len(r) == n and pattern.fullmatch(r)
        for r in M), 'matrix dimensions or alphabet')


def maxdet(d):
    n, M = d['n'], d['matrix']
    need(d['kind'] == 'maxdet' and integer(d['best']) == MAX[n], 'reference det')
    shape(M, n, '+-')
    value = abs(bareiss(M))
    need(value == integer(d['det']) and value >= MAX[n], 'absolute determinant')
    if n == 45:
        bal = [r if r.count('+') == 27 else r.translate(SWAP) for r in M]
        need(all(r.count('+') == 27 for r in bal) and
             all(col.count('+') == 27 for col in zip(*bal)), 'regular equality witness')
    return 'N1' if value > MAX[n] else 'N0'


SWAP = str.maketrans('+-', '-+')
SUP = str.maketrans('+-', '11')
NEG = str.maketrans('+-', '01')


def gram(packed, w):
    """A ternary dot product is overlap minus twice the number of disagreements."""
    prev = []
    for s, x in packed:
        if s.bit_count() != w:
            raise Invalid('diagonal Gram entry')
        for t, y in prev:
            u = s & t
            if u.bit_count() != 2 * (u & (x ^ y)).bit_count():
                raise Invalid('off-diagonal Gram entry')
        prev.append((s,x))


@lru_cache(None)
def translations(n):
    p, r = {180:(3,5), 196:(7,1), 200:(5,2)}[n]
    m = n//4
    def translate(j,i,s):
        x = (j%p + s*(i%p))%p
        y = (j//p%p + s*(i//p%p))%p
        z = (j//(p*p) + s*(i//(p*p)))%r
        return x+p*(y+p*z)
    return [[tuple(translate(j,i,s) for j in range(m)) for i in range(m)] for s in (-1,1)]


def structured_gram(M,w):
    """Exact Gram reduction for the three group-developed N0 collections.

    Check the shifts entry by entry. Within a block row, all contributions
    depend on the row difference (autocorrelations are even). Between two
    block rows, the two diagonal block columns depend only on the row sum,
    the other two only on the difference. Each part must vanish separately.
    """
    n = len(M)
    m = n//4
    sub, add = translations(n)
    for u in range(4):
        base = M[u*m].encode()
        for v in range(4):
            block = base[v*m:(v+1)*m]
            shifts = sub if v==u else add
            for i in range(1,m):
                expected = bytes(map(block.__getitem__,shifts[i]))
                if M[u*m+i][v*m:(v+1)*m].encode() != expected:
                    raise Invalid('block shift')
    packed = [(int(r.translate(SUP),2),int(r.translate(NEG),2)) for r in M]
    masks = [((1<<m)-1) << ((3-u)*m) for u in range(4)]
    for u in range(4):
        s,x = packed[u*m]
        need(s.bit_count()==w, 'block weight')
        for v in range(u,4):
            both = masks[u] | masks[v]
            for j in range(int(u==v),m):
                t,y = packed[v*m+j]
                common = s&t
                diff = (x^y)&common
                need(common.bit_count()==2*diff.bit_count(), 'block Gram')
                if u!=v:
                    need((common&both).bit_count()==2*(diff&both).bit_count(),'opposite shifts')


def weighing(d):
    n, w, M = d['n'], integer(d['w']), d['matrix']
    need(1 <= w <= n, 'weight range')
    shape(M, n, '+-0')
    if n in (180,196,200) and '--full' not in sys.argv:
        structured_gram(M,w)
    else:
        gram(((int(r.translate(SUP), 2), int(r.translate(NEG), 2)) for r in M), w)
    # Only claim priority in the separately reviewed order-184 subset.
    if n == 184 and w != 111:
        need(w in {95,127,143,159} and w in OPEN[n] and w > n//2 and
             (w-1)//2 % 8 == 7, 'frontier gate')
        # Check even the overly generous tensor test using just order,
        # weight and the necessary square-weight condition at odd orders.
        for a in range(2,n):
            if n%a: continue
            b=n//a
            for x in range(1,a+1):
                if w%x or w//x>b: continue
                y=w//x
                if a%2 and math.isqrt(x)**2!=x: continue
                if b%2 and math.isqrt(y)**2!=y: continue
                raise Invalid('potential tensor construction')
        return 'N1'
    return 'N0'


def poly_div(a, b):
    r = list(a)
    need(b[-1] == 1, 'expected monic polynomial')
    q = [0] * (len(a)-len(b)+1)
    for j in reversed(range(len(q))):
        c = q[j] = r[j+len(b)-1]
        for i, t in enumerate(b):
            r[j+i] -= c*t
    return tuple(q), tuple(r[:len(b)-1])


@lru_cache(None)
def phi(q):
    f = (-1,) + (0,)*(q-1) + (1,)
    for k in range(1, q):
        if q % k == 0:
            f, rem = poly_div(f, phi(k))
            need(not any(rem), 'cyclotomic recursion')
    return f


def butson(d):
    n, q, M = d['n'], integer(d['q']), d['matrix']
    need(n <= 36 and q in QS and type(M) is list and len(M) == n, 'BH parameters')
    f = phi(q)
    for i, r in enumerate(M):
        need(type(r) is list and len(r) == n and all(
             type(x) is int and 0 <= x < q for x in r), 'exponent range or dimension')
        # Include the diagonal. The other triangle is obtained by conjugation.
        for j in range(i+1):
            coeff = [0]*q
            for u, v in zip(r, M[j]):
                coeff[(u-v) % q] += 1
            if j == i:
                coeff[0] -= n
            need(not any(poly_div(coeff, f)[1]), 'nonzero cyclotomic remainder')
    return 'N0'


def legendre(d):
    n = d['n']
    a, b = signs(d['a'], n), signs(d['b'], n)
    need(n % 2 and n-2*a.bit_count() == n-2*b.bit_count() == 1, 'LP sums')
    mask = (1 << n)-1

    def rot(x, k):
        return ((x | (x << n)) >> k) & mask

    for k in range(1, n):
        dist = (a ^ rot(a,k)).bit_count() + (b ^ rot(b,k)).bit_count()
        need(2*n - 2*dist == -2, 'periodic correlation')
    # Rows (++,A_i,B_i) and (+-,reverse B_i,-reverse A_i), plus two borders.
    N = 2*n+2
    full = (1 << N)-1
    def pack(u,v,t):
        return (t << (2*n)) | (u << n) | v
    h = [pack(mask,mask,0),pack(mask,0,1)]
    ra, rb = (int(format(x, f'0{n}b')[::-1],2) for x in (a,b))
    for i in range(n):
        h.append(pack(rot(a,i),rot(b,i),0))
        h.append(pack(rot(rb,n-i),mask ^ rot(ra,n-i),1))
    need(len(h) == N, 'border dimension')
    gram([(full,x) for x in h], N)
    return 'N0'


def energy(x, n):
    # Little-endian overlap masks work in either overall word orientation.
    e = 0
    for k in range(1, n):
        m = n-k
        c = m-2*(((x >> k) ^ x) & ((1 << m)-1)).bit_count()
        e += c*c
    need(e >= n//2 and (e-n//2) % 4 == 0, 'LABS parity')
    return e


def labs(d):
    n = d['n']
    t, bits = LAB[n]
    e = energy(signs(d['sequence'],n), n)
    need(integer(d['benchmark']) == t and e == integer(d['energy']) <= t, 'energy')
    need(len(bits) == n and set(bits) <= set('01') and energy(int(bits,2), n) == t,
         'benchmark energy')
    return 'N1' if e < t else 'N0'


def check_doc(d, folder):
    n = integer(d['n'])
    need(n >= 1, 'order')
    if folder == 'maxdet':
        func, file = maxdet, f'{n}.json'
    elif folder == 'labs':
        func, file = labs, f'{n}.json'
    elif folder == 'legendre':
        func, file = legendre, f'LP{n}.json'
    elif folder == 'weighing_butson' and d['kind'] == 'W':
        func, file = weighing, f"W{n}_{d['w']}.json"
    elif folder == 'weighing_butson' and d['kind'] == 'BH':
        func, file = butson, f"BH{n}_{d['q']}.json"
    else:
        raise Invalid('unknown family')
    label = func(d)
    need(d['verdict'] == label, 'wrong novelty label')
    return file


def integrity(raw, expected):
    need(hashlib.sha256(raw).hexdigest() == expected, 'witness digest')


def reject(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return
    raise Invalid('negative control accepted')


def mutations(d, folder, digest):
    # Test the math independently of content addressing. Include a second test
    # with an equivalent, still mathematically valid but different object.
    n = d['n']
    count = 0
    if folder == 'legendre':
        for key in ('a','b'):
            v = d[key].copy()
            v[0] *= -1
            reject(legendre, dict(d, **{key:v}))
            for j in range(1, n):
                if d[key][0] == d[key][j]:
                    continue
                v = d[key].copy()
                v[0], v[j] = v[j], v[0]
                try:
                    legendre(dict(d, **{key:v}))
                except Invalid as exc:
                    need(str(exc) == 'periodic correlation', 'expected PAF rejection')
                    break
            else:
                raise Invalid('no rejected opposite-sign transposition')
            count += 2
        equiv = dict(d, a=d['a'][1:]+d['a'][:1])
    elif folder == 'labs':
        v = d['sequence']
        reject(labs, dict(d, sequence=[-v[0]]+v[1:]))
        reject(labs, dict(d, energy=d['energy'] + 4))
        equiv = dict(d, sequence=[-x for x in v])
        count += 2
    else:
        M = d['matrix']
        r = M[0]
        if d['kind'] == 'BH':
            q = d['q']
            bad = [(r[0]+1)%q]+r[1:]
            reject(butson, dict(d, matrix=[bad]+M[1:]))
            reject(butson, dict(d, matrix=[[q]+r[1:]]+M[1:]))
            alt = [(x+1)%q for x in r]
        else:
            alt = r.translate(SWAP)
            if folder == 'maxdet':
                # Duplicating columns forces a zero pivot. At n=1 there is
                # no in-alphabet mutation changing the absolute determinant.
                bad = [s[0]+s[0]+s[2:] for s in M] if n>1 else ['0']
                reject(maxdet, dict(d, matrix=bad))
                reject(maxdet, dict(d, matrix=M[1:]))
            else:
                j = next(k for k,x in enumerate(r) if x != '0')
                bad = r[:j]+alt[j]+r[j+1:]
                reject(weighing, dict(d, matrix=[bad]+M[1:]))
                bad = r[:j]+'0'+r[j+1:]
                reject(weighing, dict(d, matrix=[bad]+M[1:]))
        count += 2
        equiv = dict(d, matrix=[alt]+M[1:])
    reject(integrity, json.dumps(equiv, separators=(',',':')).encode()+b'\n', digest)
    return count+1


def summarize(folder,d,raw,file):
    n = d['n']
    family = d.get('kind',folder)
    param = d.get('w',d.get('q',''))
    value = d.get('det', d.get('energy', {'legendre':-2,'W':param,'BH':n}.get(family)))
    reference = d.get('best',d.get('benchmark','open' if d['verdict']=='N1' else 'known'))
    merit = ''
    if family == 'labs':
        t = math.gcd(n*n,2*value)
        merit = f'{n*n//t}/{2*value//t}'
    return list(map(str,[family,n,param,value,reference,merit,d['verdict'],
                         folder+'/'+file,hashlib.sha256(raw).hexdigest()]))


HEADER = ['family','n','w_or_q','exact_value','benchmark','merit_factor','verdict','path','sha256']


def oct_check():
    from itertools import combinations
    # Every odd weight >=169 would require noncentral zeros at <=3 radii.
    # Even the enlarged set containing 0 and three arbitrary opposite pairs
    # must have every difference. None of these sets does.
    sizes = []
    for radii in combinations(range(1,12),3):
        z = [0,*radii,*(-x for x in radii)]
        sizes.append(len({(i-j)%23 for i in z for j in z}))
    need(len(sizes)==165 and max(sizes)<23,'eight symmetric cores obstruction')
    for w in (95,111,127,143,159):
        obj = decode((RESULTS/f'weighing_butson/W184_{w}.json').read_bytes())
        file,number=obj['source'].split(':')
        seed=(ROOT/file).read_text().splitlines()[int(number)-1].split()
        need(seed[:2]==['23',str(w)] and len(seed)==10,'octonion parameters')
        words = seed[2:]
        need(''.join(words)==obj['matrix'][0], 'first octonion row')
        z = [[{'-':-1,'+':1,'0':0}[c] for c in word] for word in words]
        need(all(len(v)==23 and v[1:]==v[:0:-1] for v in z),'even word')
        for h in range(23):
            need(sum(v[j]*v[(j+h)%23] for j in range(23) for v in z)==(0 if h else w),
                 'octonion PAF')
    print('OBSTRUCTION eight symmetric cores, radii triples',len(sizes),'max differences',max(sizes))


def audit_generators():
    # Extra search logs. These are not used as novelty baselines.
    count=0
    for fname in ('hits','dense','extra','final','prime','pairs','oct','oct2','two'):
        for line in (ROOT/f'designs/{fname}.txt').read_text().splitlines():
            parts=line.split()
            if fname in ('oct','oct2','two'):
                p=1
                r=len(parts[-1])
                q,w=map(int,parts[:2])
                words=parts[2:]
                need(q==(23 if fname.startswith('oct') else len(words)*r),'length tag')
            else:
                p,r,w=map(int,parts[:3])
                words=parts[3:]
            m=p*p*r
            need(all(len(row)==m and set(row)<=set('+-0') for row in words),'orbit word')
            v=[[{'-':-1,'+':1,'0':0}[ch] for ch in row] for row in words]
            for h in range(m):
                ix=[(i%p+h%p)%p+p*((i//p%p+h//p%p)%p+p*((i//(p*p)+h//(p*p))%r))
                    for i in range(m)]
                need(sum(sum(x*y[j] for x,j in zip(y,ix)) for y in v)==(w if h==0 else 0),
                     f'group PAF in {fname}')
            count+=1
    print('PASS search log generator sets',count)


def check_logs():
    trials = rows('labs/trials.csv')
    need(len(trials)==96, 'trial count')
    need(sum(int(r['neighbors']) for r in trials)==8237613056 and
         sum(int(r['neighbors']) for r in trials if int(r['n'])<=115)==5855248384,
         'trial totals')
    keys = set()
    for r in trials:
        n, mode = int(r['n']), r['mode']
        keys.add((n,mode))
        need(int(r['benchmark']) == LAB[n][0], 'trial baseline')
        for s, e in [('bits','best_energy'),('blind_bits','blind_energy')]:
            b = r[s]
            need(len(b)==n and set(b)<=set('01') and
                 energy(int(b,2),n)==int(r[e])>=LAB[n][0], 'trial mismatch')
            if mode=='skew':
                j=n//2
                need(all((b[j-k]!=b[j+k]) == bool(k%2) for k in range(1,j+1)), 'skew')
    need(keys=={(n,mode) for n in LAB for mode in ('general','skew')
                if mode=='general' or n%2}, 'trial coverage')
    shells = rows('labs/shells.csv')
    seen=set()
    for r in shells:
        n, k = int(r['n']),int(r['radius'])
        seen.add((n,k))
        e, bits = LAB[n]
        pos = list(map(int,r['flip_indices'].split()))
        need(len(pos)==len(set(pos))==k and all(0<=i<n for i in pos), 'shell indices')
        x = int(bits,2)^sum(1<<(n-1-i) for i in pos)
        need(int(r['evaluated'])==math.comb(n,k) and int(r['center_energy'])==e and
             energy(x,n)==int(r['min_energy'])>e, 'shell witness')
    need(len(shells)==320 and seen=={(n,k) for n in LAB for k in range(1,6)}, 'shell coverage')
    need(sum(int(r['evaluated']) for r in shells)==6449079792 and
         [min(int(r['min_energy'])-int(r['center_energy']) for r in shells
              if int(r['radius'])==i) for i in range(1,6)]==[28,108,144,144,128],
         'shell totals')
    search = rows('maxdet/search.csv')
    need(len(search)==45, 'search coverage')
    for key,total in [('row_or_column_pairs',30360),('gram_partitions',466550),
                      ('pass_square',275),('restarts',1280),('flip_scores',25872590),
                      ('accepted_flips',20659)]:
        need(sum(int(r[key]) for r in search)==total,'determinant totals')
    for n,r in enumerate(search,1):
        need(n==int(r['n']) and int(r['search_peak']) <= MAX[n] == int(r['record']),
             'determinant search comparison')
        if '+' in r['EW_masks']:
            m=n//2
            a,b=map(int,r['EW_masks'].split('+'))
            mask=(1<<m)-1
            def distance(x,k):
                return (x^(((x<<m|x)>>k)&mask)).bit_count()
            need(all(n-2*(distance(a,k)+distance(b,k))==2 for k in range(1,m)), 'EW Gram')
    seeds=[]
    jobs=[]
    for line in (ROOT/'legendre/compression.txt').read_text().splitlines():
        tag,*fields=line.split()
        v=list(map(int,fields))
        if tag=='case':
            n,d,g,limit=v
            jobs.append(line[5:])
            m=n//d
            need(n==d*m and math.gcd(g,n)==1,'quotient')
            emitted=0
        elif tag=='seed':
            emitted+=1
            pair=(v[:d],v[d:])
            need(len(v)==2*d and all(abs(x)<=m and (m-x)%2==0 for x in v)
                 and all(sum(u)==1 and all(u[i]==u[g*i%d] for i in range(d)) for u in pair),
                 'compressed signs')
            for h in range(d):
                corr=sum(x*u[(i+h)%d] for u in pair for i,x in enumerate(u))
                need(corr==(2*n+2 if not h else 0)-2*m,'compressed PAF')
            if n not in {85,87,117,129,133,147}:
                seeds.append((n,d,v))
        else:
            need(tag=='counts' and len(v)==5 and emitted==min(2,v[1]) and v[4]==0,
                 'compression totals')
    need(jobs==(ROOT/'legendre/jobs.txt').read_text().splitlines(),'job list')
    logs=(ROOT/'legendre/tabu.txt').read_text().splitlines()
    need(len(logs)==len(seeds)==36,'decompression trial count')
    for line,(n,d,seed) in zip(logs,seeds):
        length, width, steps, runs, cost, word = line.split()
        need(list(map(int,(length,width,steps,runs)))==[n,d,9000,32],'tabu job')
        need(len(word)==2*n and set(word)==set('+-'), 'tabu string')
        need([2*word[b*n+j:(b+1)*n:d].count('+')-n//d for b in (0,1)
              for j in range(d)]==seed, 'lift projection')
        a,b=(int(v.translate(NEG),2) for v in (word[:n], word[n:]))
        need(a.bit_count()==b.bit_count()==n//2,'tabu sums')
        mask=(1<<n)-1
        score=0
        for i in range(1,1+n//2):
            dist=sum((x^(((x<<n|x)>>i)&mask)).bit_count() for x in (a,b))
            score+=((n+1-dist)//2)**2
        need(score==int(cost)>0, 'tabu residual')


def audit_tables():
    need(OPEN==runpy.run_path(str(ROOT/'designs/frontier.py'))['frontier'](),
         'frontier snapshot')
    status=runpy.run_path(str(ROOT/'designs/status.py'))
    grid=status['table']()
    with (ROOT/'designs/bh_status.csv').open(newline='') as f:
        need(list(csv.reader(f))==[list(map(str,r)) for r in grid], 'BH grid')
    for f in (RESULTS/'weighing_butson').glob('BH*.json'):
        d=decode(f.read_bytes())
        need(grid[d['n']][1+QS.index(d['q'])]=='E','BH status')
    tally=Counter(cell for r in grid[1:] for cell in r[1:])
    print('BH screen', *[f'{c}={tally[c]}' for c in 'EPDXU?'])


def main():
    integrity((RESULTS/'summary.csv').read_bytes(),SUMMARY_SHA)
    catalog = rows('results/summary.csv')
    files = {str(p.relative_to(RESULTS)) for p in RESULTS.rglob('*.json')}
    need(len(catalog)==len(files) and files=={r['path'] for r in catalog},'manifest coverage')
    need(set(MAX)==set(range(1,46)) and set(LAB)==set(range(67,131)), 'ranges')
    counts = Counter()
    ntests = 0
    for r in catalog:
        f = RESULTS/r['path']
        folder = f.parent.name
        raw=f.read_bytes()
        d=decode(raw)
        try:
            file=check_doc(d,folder)
            need(f.name==file and [r[k] for k in HEADER]==summarize(folder,d,raw,file),
                 'manifest mismatch')
            ntests+=mutations(d,folder,r['sha256'])
        except Invalid as exc:
            raise Invalid(f'{f.name} {exc}') from exc
        counts[(r['family'],r['verdict'])]+=1
    for bad in (b'{"n":3,"n":4}',b'1.0',b'NaN'):
        reject(decode,bad)
    check_logs()
    oct_check()
    audit_tables()
    if "--full" in sys.argv:
        audit_generators()
    restricted=runpy.run_path(str(ROOT/'legendre/obstructions.py'))['verify']()
    need(restricted==30, 'compression exclusions')
    for k,v in sorted(counts.items()):
        print(*k,v)
    print('OBSTRUCTION LP restricted',restricted)
    print('PASS witnesses',len(files),'mutations',ntests+3,'including equivalent-object digest controls')


if __name__ == '__main__':
    main()
