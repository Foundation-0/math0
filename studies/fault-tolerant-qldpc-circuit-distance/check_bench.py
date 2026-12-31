"""Check trial bindings, counts and score intervals using rational arithmetic."""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import runpy

_ROOT = Path(__file__).resolve().parent
_FIXED = "d305d4e09fe06a2e724c3365f4bdea2a6e1f2a8fca9731b3638c812eb8cbe132"


def _require(yes, message):
    if not yes:
        raise ValueError(message)


def _digest(name):
    return hashlib.sha256((_ROOT / name).read_bytes()).hexdigest()


def _intervals(row, k):
    # Invert the Wilson score polynomial at both recorded endpoints.
    n = row['shots']
    f = F(row['fail'], n)
    z2 = F('1.959963984540054')**2
    eps = F(1,10**15)
    def score(x):
        return n*(x-f)**2-z2*x*(1-x)
    a,b = row['wilson95']
    _require(0 <= a <= f <= b <= 1, 'Wilson endpoint order')
    _require(score(a-eps) >= 0 >= score(a+eps), 'lower Wilson root')
    _require(score(b+eps) >= 0 >= score(b-eps), 'upper Wilson root')
    _require(abs(row['block']-f) < eps, 'failure rate')
    l,r = row['normalized95']
    t = row['normalized']
    _require(0 <= l <= t <= r <= 1, 'normalized order')
    for p,q in ((f,t),(a,l),(b,r)):
        _require(abs(1-(1-q)**k-p) < eps, 'normalization')


def verify_bench():
    directory = _ROOT / 'results/benchmarks'
    replay = runpy.run_path(str(_ROOT / 'audit_decoder.py'))['audit_code']
    _require(_digest('BENCHMARK.md') == _FIXED, 'registered protocol')
    _require((directory / 'protocol.sha256').read_text() == _FIXED+'  BENCHMARK.md\n',
             'registration receipt')
    expected = set()
    total = 0
    for i, slug in enumerate(('144-12-12','144-18-10','132-2-14','150-30-11','160-32-10')):
        code = 'results/codes/'+slug+'.json'
        circuit = 'results/schedules/'+slug+'.json'
        c = json.loads((_ROOT / code).read_bytes())
        ticks = json.loads((_ROOT / circuit).read_bytes())['ticks']
        anc = len(c['hx']) + len(c['hz'])
        gates = sum(map(len,ticks))
        idle = 2*c['n'] + len(ticks)*(c['n']+anc) - 2*gates
        sizes = [2*anc,idle,gates]
        first = None
        records = []
        for u in (1,2,3,5):
            path = directory / f'{slug}_{u}.json'
            expected.add(path)
            row = json.loads(path.read_bytes(), parse_float=F)
            records.append(row)
            _require(row['code']==slug and row['u']==u and row['seed']==7131000+i*100+u,
                     'incorrect cell')
            for label,src in (('driver','run_bench.py'),('source','benchmark.cpp'),
                              ('code',code),('schedule',circuit),('protocol','BENCHMARK.md')):
                _require(row[label+'_sha256']==_digest(src),label+' binding')
            n = row['shots']
            _require(type(n) is int and n==131072, 'shot count')
            total += n
            x,z,b,f = (row[key] for key in ('x','z','both','fail'))
            _require(len(row['osd'])==2 and all(type(j) is int and 0<=j<=n
                     for j in (x,z,b,f,*row['osd'])), 'decoder counts')
            _require(b<=min(x,z) and f==x+z-b,'block accounting')
            _require(row['sites']==sizes and len(row['hits'])==3, 'location count')
            for count,hits in zip(sizes,row['hits']):
                _require(type(hits) is int and 0<=hits<=count*n, 'location samples')
            cols = row['columns']
            _require(len(cols)==2 and all(type(a) is int and a>0 for a in cols)
                     and (first is None or cols==first), 'decoder columns')
            first = cols
            _intervals(row,c['k'])
        replay(c,ticks,records)
    _require(set(directory.glob('*.json'))==expected, 'receipt inventory')
    return len(expected), total


if __name__ == '__main__':
    print(verify_bench())
