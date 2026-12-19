"""Exact-arithmetic controls for the two density certificates."""
from pathlib import Path
from copy import deepcopy
import ast
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WIT = (ROOT/'witness.json').read_bytes()
FLAGS = (('-I','-B'), ('-I','-O','-B'), ('-I','-B','-W','error'))


def controls():
    truth = json.loads(WIT)
    for side in (0,1):
        fields = [('d',),('C',),('density',)] + [('charge',k) for k in range(4)]
        fields += [('forms',i,j) for i in (0,1,2) for j in (0,1)]
        fields += [('masks',k) for k in range(len(truth[side]['masks']))]
        fields += [('data',i,j) for i in (0,6,10) for j in (0,1,2)]
        for indices in fields:
            case = deepcopy(truth)
            loc = case[side]
            for k in indices[:-1]:
                loc = loc[k]
            loc[indices[-1]] += 1
            yield f'{side} {indices}', json.dumps(case).encode()
    yield 'missing side', json.dumps(truth[:-1]).encode()
    yield 'unexpected key', WIT.replace(b'{',b'{"extra": 0,',1)
    yield 'duplicate key', WIT.replace(b'{',b'{"d": 2,',1)
    yield 'noninteger', WIT.replace(b'2',b'2.0',1)
    yield 'boolean', WIT.replace(b'1',b'true',1)
    yield 'nonfinite', WIT.replace(b'2',b'NaN',1)
    yield 'extra data', WIT+b'[]'


def main():
    for src in ROOT.glob('*.py'):
        for node in ast.walk(ast.parse(src.read_bytes())):
            if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant) and
                                               type(node.value) in (float,complex)):
                raise RuntimeError((src,node.lineno))
    bad = list(controls())
    if len(bad)<25 or len({data for _,data in bad}|{WIT})!=len(bad)+1:
        raise RuntimeError('ineffective controls')
    print('SHA256',hashlib.sha256(WIT).hexdigest(),sys.version.split()[0])
    for source in ('integral.py','interpolation.py'):
        for args in FLAGS:
            cmd = ['timeout','-k','5','15',sys.executable,*args,str(ROOT/source)]
            for idx,(name,data) in enumerate([('valid',WIT)]+bad):
                proc = subprocess.run(cmd,input=data,check=False,capture_output=True)
                expected = (1,b'REJECT\n',b'') if idx else (0,b'PASS\n',b'')
                if (proc.returncode,proc.stdout,proc.stderr) != expected:
                    raise RuntimeError((name,proc))
            print(source,*args,'PASS +',len(bad),'rejections')
    if any(ROOT.rglob('__pycache__')) or any(ROOT.rglob('*.pyc')):
        raise RuntimeError('unexpected bytecode')
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    for index,(name,_) in enumerate(bad,1):
        print(index,name)


if __name__=='__main__':
    main()
