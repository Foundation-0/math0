"""R4 parity and negative checks. Run ./replay.sh first for fresh native results."""
import ast
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REFERENCE = ROOT/'certificate.json'
MODES = [('-I','-B'), ('-I','-O','-B'), ('-I','-B','-W','error')]


def audit():
    for path in ROOT.rglob('*.py'):
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant)
                                               and type(node.value) in (float,complex)):
                raise RuntimeError((path,node.lineno))
    for filename in ('oracle_a.cpp','oracle_b.c','digits/rotate.cpp'):
        code = (ROOT/filename).read_text()
        if re.search(r'\b(?:assert|float|double|_Float\d+)\b|\d\.\d|\b\d+[eE][+-]?\d+', code):
            raise ValueError(filename)
    if any(ROOT.rglob('__pycache__')) or any(ROOT.rglob('*.pyc')):
        raise RuntimeError('bytecode cache')
    raw = (ROOT/'census.txt').read_bytes()
    for name in ('trace_a.txt','trace_b.txt'):
        if (ROOT/name).read_bytes()!=raw:
            raise RuntimeError(name)


def negatives():
    official = json.loads(REFERENCE.read_bytes())
    rows = official['rows']
    edits = [
        ('zero exponent',('first_k',),0),
        ('skip two',('first_k',),2),
        ('allow vacuity',('first_n',),2),
        ('skip first solution',('first_n',),5),
        ('omit equality example 7',('known',1),9),
        ('misclassify one as prime',('known',),[3]+official['known']),
        ('omit 105',('known',),official['known'][:-1]),
        ('invent late example',('known',),official['known']+[107]),
        ('shift initial boundary',('padding',),4095),
        ('unproved endpoint',('through',),official['through']+1),
        ('omit last block',('rows',),rows[:-1]),
        ('skip block 128',('rows',),rows[:112]+rows[113:]),
        ('duplicate block',('rows',),rows+[rows[-1]]),
        ('wrong exponent',('rows',12,0),29),
        ('spurious forced prime',('rows',100,1),rows[100][1]*7),
        ('remove primitive prime',('rows',-1,1),rows[-1][1]//149),
        ('wrong parity',('rows',36,2),rows[36][2]+rows[36][1]),
        ('skip first odd multiple',('rows',112,2),rows[112][2]+2*rows[112][1]),
        ('off by one length',('rows',131,3),rows[131][3]-1),
        ('wrapped unsigned length',('rows',131,3),rows[131][3]%(2**63)),
        ('change intermediate count',('rows',115,4),rows[115][4]+1),
        ('change second count',('rows',114,5),rows[114][5]-1),
        ('unrecorded residual',('rows',0,5),1),
        ('claim 499 suffices',('limit',),499),
        ('nonminimal prime cutoff',('limit',),521),
        ('composite peak divider',('rows',-1,6),507),
        ('change earliest hard case',('rows',119,7),rows[119][7]+1),
        ('move past end',('rows',-1,7),rows[-1][3]),
        ('truncate extension',('extend_to',),official['extend_to']-1),
        ('include untested multiplier',('extend_to',),official['extend_to']+1),
        ('witness off by two',('witness',0),official['witness'][0]-2),
        ('wrong power',('witness',1),148),
        ('wrong factor',('witness',2),503),
        ('improper quotient',('witness',3),1),
        ('false quotient',('witness',3),official['witness'][3]+1),
        ('miscount all candidates',('totals',0),official['totals'][0]-1),
        ('miscount first survivors',('totals',1),official['totals'][1]+1),
        ('miscount second survivors',('totals',2),official['totals'][2]+2),
        ('boolean version',('version',),True),
        ('zero as boolean',('rows',0,6),False),
        ('numeric text',('limit',),'509'),
        ('missing cofactor',('witness',3),None),
        ('negative prime',('rows',-1,6),-509),
        ('extraneous field',('solved',),True),
    ]
    for title,path,value in edits:
        bad = deepcopy(official)
        slot = bad
        for key in path[:-1]:
            slot=slot[key]
        slot[path[-1]]=value
        if json.dumps(bad)==json.dumps(official):
            raise RuntimeError(title)
        yield title,json.dumps(bad)
    plain = REFERENCE.read_text()
    yield 'duplicate key','{"limit":509,'+plain[1:]
    yield 'floating token',plain.replace('"limit": 509','"limit": 509.0')
    yield 'infinity',plain.replace('"limit": 509','"limit": Infinity')
    yield 'trailing object',plain+'{}'


def run(name,flags,claim,valid):
    args=['timeout','-k','5','15',sys.executable,*flags,str(ROOT/name),str(claim)]
    result=subprocess.run(args,capture_output=True,check=False)
    trace=(result.returncode,result.stdout,result.stderr)
    required=(0,b'PASS\n',b'') if valid else (1,b'',b'REJECT\n')
    if trace!=required:
        raise RuntimeError((name,flags,valid,trace))
    return trace


def main():
    audit()
    tests=list(negatives())
    if len(tests)<25 or len(set(raw for _,raw in tests))!=len(tests):
        raise RuntimeError('control count')
    for name in ('certificate.json','census.txt','check_a.py','check_b.py','verify.py'):
        print(hashlib.sha256((ROOT/name).read_bytes()).hexdigest(),name)
    print('Python',sys.version.split()[0])
    reference=None
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        path=Path(temp)/'bad.json'
        for name in ('check_a.py','check_b.py'):
            for flags in MODES:
                log=[run(name,flags,REFERENCE,True)]
                for title,raw in tests:
                    path.write_text(raw)
                    try:
                        log.append(run(name,flags,path,False))
                    except RuntimeError as err:
                        raise RuntimeError(title) from err
                if reference is None:
                    reference=log
                if log!=reference:
                    raise RuntimeError('parity mismatch')
                print(name,*flags,'PASS',len(tests),'rejections',flush=True)
    audit()
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    print(len(tests),'different controls,',6*len(tests),'rejections')
    for index,(title,_) in enumerate(tests,1):
        print(index,title)


if __name__=='__main__':
    main()
