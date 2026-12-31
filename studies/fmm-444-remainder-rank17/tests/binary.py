"""Exhaust rank-16 binary supports from the certified integer core."""
from pathlib import Path
from functools import reduce
from operator import xor
import json
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    return json.loads((ROOT / 'data' / (name + '.json')).read_text())


def require(ok, where):
    if not ok:
        raise ValueError(where)


def span(rows):
    out = [0]
    for v in rows:
        out += [v ^ w for w in out]
    return out


def outer(u, v):
    return sum(v << (8*j) for j in range(8) if (u >> j) & 1)


def rank(m):
    piv = [0]*9
    for _ in range(8):
        v, m = m & 255, m >> 8
        while v and piv[v.bit_length()]:
            v ^= piv[v.bit_length()]
        if v:
            piv[v.bit_length()] = v
    return sum(bool(v) for v in piv)


def actions(matrices):
    # Read the three linear maps by images of row basis vectors.
    result = []
    for a, b, c in load('actions'):
        u, v, w = map(span, (a, b, c))
        require(all(set(p) == set(range(256)) for p in (u,v,w)), 'singular action')
        def eval_row(x, y):
            return reduce(xor, ((matrices[x] >> (8*j)) & 255
                               for j in range(8) if y >> j & 1), 0)
        for x in [1 << j for j in range(8)]:
            for y in [1 << j for j in range(8)]:
                require(eval_row(u[x],v[y]) == w[eval_row(x,y)], 'action identity')
        # v[y] dot dual[t] = y dot t
        dual = [sum(((v.index(1 << i) & t).bit_count() % 2) << i
                    for i in range(8)) for t in range(256)]
        result.append((u,dual,w))
    return result


def cover(reps, matrices, r):
    group = actions(matrices)
    covered = set()
    for x, pairs in reps:
        require(r[x] == 4 and len(pairs) == 4, 'rank-four representative')
        base = (x,tuple(sorted(tuple(p) for p in pairs)))
        require(base not in covered, 'overlapping orbits')
        queue = [base]
        covered.add(base)
        for y, parts in queue:
            require(reduce(xor,(outer(a,b) for a,b in parts)) == matrices[y],
                    'bad factorisation')
            for u,v,w in group:
                key = (u[y],tuple(sorted((v[a],w[b]) for a,b in parts)))
                if key not in covered:
                    queue.append(key)
                    covered.add(key)
    require(len(covered) == r.count(4)*15*14*12*8//24 == 68040, 'incomplete cover')


def verify():
    matrices = span([sum((t & 1) << (8*i+j) for i,row in enumerate(s)
                         for j,t in enumerate(row)) for s in load('core')])
    r = list(map(rank,matrices))
    reps, flags = load('orbits'), load('flags')
    require(len(reps) == len(flags) == 357, 'orbit inputs')
    cover(reps, matrices, r)
    tables = [str(len(reps))]
    for (x, pairs), basis in zip(reps, flags):
        require(len(basis) == 7 and set(span(basis+[x])) == set(range(256)),
                'invalid complement')
        corrections = span([outer(a,b) for a,b in pairs])
        tables.append(' '.join(str(rank(matrices[y]^m))
                               for y in span(basis) for m in corrections))
    order = span([3,20,165,9,96,1,4,32])
    require(len(set(order)) == 256, 'basis')
    with tempfile.TemporaryDirectory(dir=ROOT.parent) as work:
        def run(source, data):
            exe = Path(work) / source
            subprocess.run(['c++','-std=c++17','-O3','-march=native',
                            ROOT/'tests'/(source+'.cpp'),'-o',exe],check=True)
            return subprocess.run([exe],input=data,text=True,check=True,
                                  stdout=subprocess.PIPE).stdout.splitlines()
        leaves = run('restrict','\n'.join(tables))
        ids = [int(row.split()[0]) for row in leaves]
        require(ids == [81]*25+[83]*5, 'restriction totals')
        tests = ['16 8 '+' '.join(str(max(5,r[y])) for y in order)]
        for row in leaves:
            fields = row.split()
            require(len(fields)==129, 'restriction size')
            tests.append('12 7 '+' '.join(fields[1:]))
        output = run('weights','\n'.join(tests))
        require(len(output)==31 and all(line.split()[-1]=='0' for line in output),
                'support remaining')
        require(list(map(int,output[0].split())) == [1,9,95,442,30378,973866,0],
                'prefix counts')
    print('Binary exclusion passed for minimum weight 4 and for weights at least 5')


if __name__ == '__main__':
    verify()
