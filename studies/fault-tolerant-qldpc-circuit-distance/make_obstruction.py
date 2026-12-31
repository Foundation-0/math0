"""Optional regeneration of the boundary-hook RUP proofs from witness supports.

Run from this project root with SAT bindings installed and the path of the
proof trimmer as the argument. Append 132 for the five-layer experiment. Replay requires only the standard library.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from pysat.solvers import Solver

BASE = Path('results/obstruction')
WORK = Path('work/obstruction')


def encode(code, witnesses):
    rows = code['hx']+code['hz']
    logicals = [list(map(set,family)) for family in witnesses]
    m, d = len(code['hx']), len(rows[0])
    names = {}
    def opposite(i):
        return range(m,2*m) if i<m else range(m)
    def time(i,q,t):
        return names.setdefault((i,q,t),len(names)+1)
    def lt(i,j,q):
        if j<i:
            return -lt(j,i,q)
        return names.setdefault(('order',i,j,q),len(names)+1)
    clauses = set()
    def add(*values):
        clauses.add(tuple(sorted(values)))
    for i,row in enumerate(rows):
        for q in row:
            add(*(time(i,q,t) for t in range(d)))
            for u,v in combinations(range(d),2):
                add(-time(i,q,u),-time(i,q,v))
        for t in range(d):
            add(*(time(i,q,t) for q in row))
            for a,b in combinations(row,2):
                add(-time(i,a,t),-time(i,b,t))
    for q in range(code['n']):
        incident = [i for i,row in enumerate(rows) if q in row]
        for j,k in combinations(incident,2):
            for t in range(d):
                add(-time(j,q,t),-time(k,q,t))
                for r,s in ((j,k),(k,j)):
                    add(-time(r,q,t),-lt(r,s,q),*(time(s,q,u) for u in range(t+1,d)))
                    add(-time(r,q,t),lt(r,s,q),*(time(s,q,u) for u in range(t)))
    for i in range(m):
        for j in opposite(i):
            shared = sorted(set(rows[i])&set(rows[j]))
            if shared:
                a,b = shared
                add(lt(i,j,a),-lt(i,j,b))
                add(-lt(i,j,a),lt(i,j,b))
    for i,row in enumerate(rows):
        for a,b in permutations(row,2):
            for F in logicals[i//m]:
                if a not in F or b not in F:
                    continue
                for t,v in ((0,1),(d-1,d-2)):
                    gates = (-time(i,a,t),-time(i,b,v))
                    blockers = [j for j in opposite(i) if b in rows[j]]
                    add(*gates,*(time(j,b,t) for j in blockers))
                    for j in blockers:
                        for q in (set(rows[j])&F)-{a,b}:
                            earlier = [k for k in opposite(i) if k!=j and q in rows[k]]
                            block = (*gates,-time(j,b,t))
                            add(*block,*(lt(k,j,q) if t==0 else lt(j,k,q) for k in earlier))
                            add(*block,-time(j,q,v),*(time(k,q,t) for k in earlier))
                            if any(b in G and q in G for G in logicals[j//m]):
                                add(*block,-time(j,q,v))
                            if d!=5:
                                continue
                            # Move q through j plus a nonempty collection
                            # of additional opposite rows. Each must admit
                            # a distinct partner in this very same support.
                            for size in range(1,len(earlier)+1):
                                for extra in combinations(earlier,size):
                                    rest = set(earlier)-set(extra)
                                    sign = 1 if not t else -1
                                    cut = [sign*lt(k,r,q) for k in rest for r in (j,*extra)]
                                    options = [(set(rows[r])&F)-{a,b,q} for r in extra]
                                    for chosen in product(*options):
                                        if len(set(chosen))!=size:
                                            continue
                                        add(*block,*cut,*(sign*lt(k,r,w)
                                            for r,w in zip(extra,chosen)
                                            for k in opposite(i) if k!=r and w in rows[k]))
    return len(names),sorted(clauses)


def prove(path,clauses,trimmer):
    log = path.with_suffix('.drup')
    core = path.with_suffix('.core')
    lrat = path.with_suffix('.lrat')
    with Solver('g4',bootstrap_with=clauses,with_proof=True) as solver:
        if solver.solve() is not False:
            raise ValueError('no contradiction')
        log.write_text('\n'.join(solver.get_proof())+'\n')
    subprocess.run([trimmer,path,log,'-c',core,'-L',lrat],check=True)
    return core,lrat


def generate(trimmer,small_code=False):
    WORK.mkdir(parents=True,exist_ok=True)
    tempfile.tempdir = str(WORK.resolve())
    slug = '132-2-14' if small_code else '144-18-10'
    supports = 'logicals132.json' if small_code else 'logicals.json'
    code = json.loads(Path(f'results/codes/{slug}.json').read_bytes())
    witnesses = json.loads((BASE/supports).read_bytes())
    nv,clauses = encode(code,witnesses)
    cnf = WORK/'full.cnf'
    with cnf.open('w') as f:
        print('p cnf',nv,len(clauses),file=f)
        for clause in clauses:
            print(*clause,0,file=f)
    core,trace = prove(cnf,clauses,trimmer)
    if small_code:
        lines = [x for x in trace.read_text().splitlines() if ' d ' not in x]
        out = WORK/'depth5.lrat'
        out.write_text('\n'.join(lines)+'\n')
        if out.read_bytes()!=(BASE/'depth5.lrat').read_bytes():
            raise ValueError('regenerated proof differs')
        print('Identical proof',len(lines))
        return
    compact = [list(map(int,l.split()[:-1])) for l in core.read_text().splitlines()
               if l and l[0] not in 'cp']
    cnf2 = WORK/'small.cnf'
    cnf2.write_bytes(core.read_bytes())
    _,small = prove(cnf2,compact,trimmer)
    numbering = {c:i for i,c in enumerate(clauses,1)}
    ids = {i:numbering[tuple(sorted(c))] for i,c in enumerate(compact,1)}
    last = len(clauses)
    out = WORK/'depth6.lrat'
    with out.open('w') as f:
        for line in small.read_text().splitlines():
            if ' d ' in line:
                continue
            words = list(map(int,line.split()))
            split = words.index(0)
            last += 1
            ids[words[0]] = last
            print(last,*words[1:split],0,*(ids[k] for k in words[split+1:-1]),0,file=f)
    if out.read_bytes()!=(BASE/'depth6.lrat').read_bytes():
        raise ValueError('regenerated proof differs')
    print('Identical proof',last-len(clauses))


if __name__=='__main__':
    generate(sys.argv[1],sys.argv[2:]==['132'])
