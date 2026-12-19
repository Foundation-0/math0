"""Run both proof checkers on the same corpus. A crash never counts as a rejection."""
import json
import ast
import copy
import sys
from pathlib import Path
import hashlib
from tempfile import TemporaryDirectory
import subprocess
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
FILE = ROOT/'certificate.json'
MODES = (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error'])

def controls():
    doc = json.loads(FILE.read_bytes())
    raw = FILE.read_text()
    for key in doc:
        d = doc.copy()
        d.pop(key)
        yield 'missing '+key, json.dumps(d)
    for address in ([('weights',i,j) for i,j in enumerate([0,1,3,5,3,2])] +
                    [('phases',i,h) for i in range(4) for h in range(2)] +
                    [('phases',i,2,j) for i in range(4) for j in [0,5,-1]] +
                    [(k,j) for k in ('H','G','F','num','den','bound','bracket') for j in (0,-1)]):
        d = copy.deepcopy(doc)
        node = d
        for k in address[:-1]:
            node = node[k]
        node[address[-1]] += 1 if address[-1]!=-1 else -1
        yield 'perturb '+str(address),json.dumps(d)
    for key,v in [('bracket',doc['bracket'][1::-1]+[10**19]),('bound',[1,0]),
                  ('weights',doc['weights'][::-1]),('H',doc['H']+[0]),
                  ('num',doc['num'][:-1]),('phases',doc['phases'][1:])]:
        yield 'malformed '+key,json.dumps(dict(doc,**{key:v}))
    for token in ('true','null','"4"','4.0','4e0','NaN','Infinity','[4]'):
        yield 'wrong type '+token,raw.replace('[[4,','[['+token+',',1)
    yield 'duplicate','{"G":[],'+raw[1:]
    yield 'extra','{"solved":true,'+raw[1:]
    yield 'junk',raw+'[]'

def call(mode,cli,bad=False):
    p=subprocess.run(['timeout','-k','5','50',sys.executable,*mode,*cli],cwd=ROOT,
                     text=True,capture_output=True,check=False)
    if bad:
        valid=p.returncode==1 and not p.stdout and p.stderr.startswith('REJECT ')
    else:
        valid=p.returncode==0 and not p.stderr
    if not valid:
        raise RuntimeError((cli,p.returncode,p.stdout,p.stderr))
    return p.stdout,p.stderr

def scan():
    sources=[p for p in ROOT.rglob('*.py') if '.lake' not in p.parts]
    for p in sources:
        for node in ast.walk(ast.parse(p.read_text())):
            if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant) and
                                               type(node.value) in (float,complex)):
                raise ValueError((p,node.lineno))
    if any(ROOT.rglob('__pycache__')) or any(ROOT.rglob('*.pyc')):
        raise ValueError('bytecode cache')
    print('Python sources checked',len(sources))

def main():
    cases=list(controls())
    if len(set(v for _,v in cases))!=len(cases) or FILE.read_text() in {v for _,v in cases}:
        raise ValueError('duplicate or ineffective control')
    print('Python',sys.version.split()[0],'SHA256',hashlib.sha256(FILE.read_bytes()).hexdigest())
    with TemporaryDirectory(dir=ROOT) as d, ThreadPoolExecutor(max_workers=5) as pool:
        corpus=[]
        for i,(tag,txt) in enumerate(cases):
            path=Path(d)/f'{i}.json'
            path.write_text(txt)
            corpus.append(path)
        for checker in ('oracle_a.py','oracle_b.py'):
            first=None
            for mode in MODES:
                good=call(mode,[checker,FILE])
                if good!=('PASS\n',''):
                    raise RuntimeError((checker,good))
                outcome=list(pool.map(lambda p:call(mode,[checker,p],True),corpus))
                if first is not None and first!=outcome:
                    raise ValueError('parity failure')
                first=outcome
                print(checker,*mode,'PASS',len(cases),'rejected',flush=True)
    for mode in MODES:
        st=call(mode,['search/finite_check.py'])[0]
        if st!=(ROOT/'search/finite.log').read_text():
            raise ValueError('finite A')
        if call(mode,['oracle_b.py',FILE,'--finite'])[0]!=(
            'FINITE 69 134330 PASS\nFINITE 655 757976713988725475901370 PASS\nPASS\n'):
            raise ValueError('finite B')
        print('finite products',*mode,'both PASS')
        if call(mode,['probe_311_neighbors.py'])[0]!=(ROOT/'311_NEIGHBORS_CERT.json').read_text():
            raise ValueError('neighbor sweep parity')
        if call(mode,['nonlinear/qsearch.py'])[0]!=(ROOT/'nonlinear/search.log').read_text():
            raise ValueError('nonlinear search parity')
    print('Neighbor sweep and quadratic search identical in all three modes')
    scan()
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    for j,(label,_) in enumerate(cases,1):
        print(j,label)

if __name__=='__main__':
    main()
