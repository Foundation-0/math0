"""Generate exact ternary coefficient proofs from signed circuit wires."""
from pathlib import Path
import sys

def mask(row):
    value = 0
    for i, x in enumerate(row):
        if x not in (-1, 0, 1):
            raise ValueError("factor is not ternary")
        if x:
            value |= 1 << (2 * i + (x < 0))
    if not value:
        raise ValueError("empty factor")
    return value

def read(path):
    stream = iter(path.read_text().splitlines())
    def line(n):
        xs = list(map(int, next(stream).split()))
        if len(xs) != n:
            raise ValueError("wrong circuit row length")
        return xs

    a, b, c, s, p, r, unit, d = line(8)
    if (s,p,unit,d) != (0,0,1,1) or min(a,b,c,r) < 1 or r > 510:
        raise ValueError("expected an ordinary integer circuit")
    gates = []
    def stage(width, targets):
        values = [tuple(int(i == j) for j in range(width)) for i in range(width)]
        def fetch(t):
            if t == 0 or abs(t) > len(values):
                raise ValueError("invalid wire")
            v = values[abs(t)-1]
            return v if t > 0 else tuple(-z for z in v)
        count, = line(1)
        if count < 0:
            raise ValueError("negative count")
        gates.append(count)
        for _ in range(count):
            left, right, scale = line(3)
            if scale != 1:
                raise ValueError("nonintegral gate")
            values.append(tuple(x+y for x,y in zip(fetch(left),fetch(right),strict=True)))
        return [fetch(t) for t in line(targets)]
    u = stage(a*b, r)
    v = stage(b*c, r)
    w = list(zip(*stage(r, a*c), strict=True))
    if next(stream,None) is not None:
        raise ValueError("extra lines")
    rows = [(mask(i), mask(j), mask(k)) for i, j, k in zip(u,v,w,strict=True)]
    return (a,b,c,r), rows, gates


def proof(path):
    (a,b,c,r), rows, gates = read(path)
    name = 'rect' + str(a) + 'x' + str(b) + 'x' + str(c)
    terms = ',\n  '.join(f'({u}, {v}, {w})' for u,v,w in rows)
    return f'''
-- {path.name} expands from {gates[0]} + {gates[1]} + {gates[2]} signed sums.
def {name} : List Term := [
  {terms}]

theorem {name}_terms : {name}.length = {r} := by decide +kernel

theorem {name}_identity : ∀ i j k, i < {a}*{b} → j < {b}*{c} → k < {a}*{c} →
    coefficient i j k {name} = target {a} {b} {c} i j k :=
  sound (by rw [{name}_terms]; decide) (by decide +kernel)

#print axioms {name}_identity
'''


def main():
    paths = sorted(Path("circuits").glob("rect*.slp"))
    if not paths:
        raise ValueError("no rectangular circuits")
    body = Path(__file__).with_suffix('.in').read_text()
    Path(sys.argv[1]).write_text(body + ''.join(map(proof, paths)) + "\nend Rectangles\n")

if __name__ == "__main__":
    main()
