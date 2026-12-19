"""Check or export the nonternary small-case table."""
import runpy
from pathlib import Path
from hashlib import sha256
import sys

def exported():
    engine=runpy.run_path('small_a.py')
    expected=iter(Path('small.txt').read_text().splitlines())
    out=[]
    for q in (5,7,9,11,13,15):
        for a in range(13-q.bit_length(),36):
            x,y=engine['shorter'](q,a)
            h=sha256((hex(x)+hex(y)).encode()).hexdigest()
            if next(expected)!=f'{q} {a} {-(-10**9*x//y)} {h}':
                raise ValueError((q,a))
            out.append(f'  | {q}, {a} => ({hex(x)}, {hex(y)})')
        if not next(expected).startswith(f'middle {q} '):
            raise ValueError(q)
    return '\n'.join(out)

if __name__=='__main__':
    path=Path('lean/Bridge.lean')
    start,tail=path.read_text().split('-- TABLE START\n')
    _,end=tail.split('-- TABLE END\n')
    new=start+'-- TABLE START\n'+exported()+'\n-- TABLE END\n'+end
    if sys.argv[1:]==['--write']:
        path.write_text(new)
    elif path.read_text()!=new:
        raise ValueError('stale table')
    print('Bridge.lean inputs match small.txt and A')
