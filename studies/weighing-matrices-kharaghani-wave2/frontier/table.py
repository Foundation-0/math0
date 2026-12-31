"""Offline comparison of the indicated constructions and tables."""
import csv
from math import isqrt
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parent
public = {}
for line in (ROOT/'public.txt').read_text().splitlines():
    kind, n, *weights = line.split()
    public[kind,int(n)] = set(map(int,weights))


def seeds(n):
    if n%4 == 0 and n <= 160:
        return set(range(1,n+1))
    if n == 2:
        return {1,2}
    q = n-1
    if n%4 == 2:
        divisor = next((p for p in range(2,isqrt(q)+1) if q%p == 0), q)
        while q%divisor == 0:
            q //= divisor
        if q == 1:
            return {1,n-1}
    return {1}


def table3(n):
    known = {0,n-1}
    if n == 192:
        known.update(range(n+1))
    if n%8 == 4:
        known.update(range(n//4,n+1,n//4))
    for a in range(1,n//2+1):
        known |= seeds(a) & seeds(n-a)
        if a >= 2 and n%a == 0:
            known.update(x*y for x in seeds(a) for y in seeds(n//a))
    gs = public.get(('gs',n),set()) - known
    return len(known),len(gs),set(range(n+1)) - known - gs


SQUARES = {i*i for i in range(16)}
TWO = {a+b for a in SQUARES for b in SQUARES}
THREE = {a+b for a in TWO for b in SQUARES}
PRIOR = {95,127,143,159}
# The 1997 survey, Lemmas 20 and 24 and Theorem 15(viii).
E92 = {61,77,78,82,85,86,89}
E100 = E92 | {90,91,93,94,97,98,99}
E108 = (E100 - {90}) | {100,101,102,106}
SKEW = {184:(91,E92),216:(107,E108),232:(99,E100),248:(99,E100)}
EXTRA = {184:{111}|PRIOR,216:{111,123,143,155,159,165,175,187},232:{123,159},248:{175,183}}
UPDATES = {164:{160},172:set(),188:{104,125,128,130,160,178,180}}
OPEN180 = {167,168,173,175,176,177}


def no_tensor(n,w):
    def allowed(d,k):
        if d%2 and (d-k)*(d-k-1)<d-1:
            return False
        return k <= d and (d%4 == 0 or k in (TWO if d%2 == 0 else SQUARES))
    return not any(allowed(d,k) and allowed(n//d,w//k)
                   for d in range(2,isqrt(n)+1) if n%d == 0
                   for k in range(1,d+1) if w%k == 0)


def compare(n,raw):
    if n in (196,200) or n <= 160:
        return set()
    left = raw - public.get(('c1',n),set()) - public.get(('atlas',n),set())
    if n == 180:
        return left & OPEN180
    if n in SKEW:
        top,exceptions = SKEW[n]
        left -= {2*k+1 for k in range(top+1) if k in THREE-exceptions}
        left -= EXTRA[n]
        left.discard(125)
    return left - UPDATES.get(n,set())


def padding(n):
    # t <= 47. Beyond 47 only odd t = 53,55,57 are needed here.
    # All odd t up to 87 follow from BS((t+1)/2,(t-1)/2).
    m = n//4
    lengths = set(range(24,min(47,m)+1)) | set(range(49,m+1,2))
    return ({factor*t for t in lengths for factor in (3,4)}
            | {4*h+2 for h in range(24,min(43,m-1)+1)})


def listing(s):
    return ' '.join(map(str,sorted(s)))


def build():
    out = ['n,baseline,classical,additional_gs,baseline_gaps,excluded,remaining,remaining_weights,padded']
    cnt = gs = cells = 0
    for n in [*range(104,201,4),216,232,248]:
        if n <= 160:
            label,c,g,raw = 'closed',n+1,0,set()
        elif n <= 200:
            label = 'Table 3'
            c,g,raw = table3(n)
            cnt += c
            gs += g
            cells += n+1
        else:
            label = 'derived'
            raw = set(range(n//2+1,n-1,2))
            c,g = n+1-len(raw),0
        left = compare(n,raw)
        padded = left & padding(n)
        left -= padded
        out.append(f'{n},{label},{c},{g},{listing(raw)},{listing(raw-left)},{len(left)},{listing(left)},{listing(padded)}')
    if (cells,cnt,gs) != (1830,1243,307):
        raise ValueError((cells,cnt,gs))
    return '\n'.join(out)+'\n'


def residual(table):
    with (ROOT.parent/'results/summary.csv').open() as f:
        supplied = {(int(row['n']),int(row['weight_or_q_or_H_order']))
                    for row in csv.DictReader(f) if row['family'] in ('GS','K')}
    out = ['n,w']
    for row in csv.DictReader(table.splitlines()):
        n = int(row['n'])
        for w in map(int,row['remaining_weights'].split()):
            if (n,w) not in supplied:
                out.append(f'{n},{w}')
    if len(out)!=47:
        raise ValueError('remaining count')
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    result = build()
    if '--residual' in sys.argv:
        print(residual(result),end='')
    elif '--check' in sys.argv:
        if residual(result) != (ROOT/'residual.csv').read_text():
            raise ValueError('residual mismatch')
        if result != (ROOT/'comparison.csv').read_text():
            raise ValueError('frontier mismatch')
        for n,weights in [(180,OPEN180-padding(180)),(184,compare(184,table3(184)[2]))]:
            if not all(2*w>n and no_tensor(n,w) for w in weights):
                raise ValueError('elementary route')
        print('Table 3 checked 1830 = 1243 + 307 + 280')
    else:
        print(result,end='')
