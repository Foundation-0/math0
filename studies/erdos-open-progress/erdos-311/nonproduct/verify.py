"""Run both checks with malformed and arithmetically inconsistent experiments."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EVIDENCE=(HERE/'runs.json').read_bytes()


def tests():
    base=json.loads(EVIDENCE)
    for method in range(1,5):
        for mistake in range(7):
            example=copy.deepcopy(base)
            row=example[0][method]
            if mistake==0:
                row[0]=-row[0]
            elif mistake==1:
                row[1]+=1
            elif mistake==2:
                row[2]=99
            elif mistake==3:
                row[3].append(row[3][-1])
            elif mistake==4:
                row[3].pop()
            elif mistake==5:
                row[3].reverse()
            else:
                row[3][0]=0
            yield f'method {method} fault {mistake}',json.dumps(example).encode()
    yield 'height',EVIDENCE.replace(b'20,',b'21,',1)
    yield 'boolean',EVIDENCE.replace(b'20,',b'true,',1)
    yield 'decimal',EVIDENCE.replace(b'20,',b'20.0,',1)
    yield 'extra',EVIDENCE+b'[]'


def main():
    for src in HERE.glob('*.py'):
        for term in ast.walk(ast.parse(src.read_bytes())):
            if isinstance(term,ast.Assert) or (isinstance(term,ast.Constant) and type(term.value) in (float,complex)):
                raise RuntimeError((src,term.lineno))
    bad=list(tests())
    if len(bad)<25 or len({data for _,data in bad}|{EVIDENCE})!=len(bad)+1:
        raise RuntimeError('ineffective controls')
    print('SHA256',hashlib.sha256(EVIDENCE).hexdigest(),sys.version.split()[0])
    for source in ('blocks.py','split.py'):
        for args in (('-I','-B'),('-I','-O','-B'),('-I','-B','-W','error')):
            cmd=['timeout','-k','5','75',sys.executable,*args,str(HERE/source)]
            for i,(label,data) in enumerate([('expected',EVIDENCE)]+bad):
                result=subprocess.run(cmd,input=data,capture_output=True,check=False)
                pattern=(1,b'REJECT\n',b'') if i else (0,b'PASS\n',b'')
                if (result.returncode,result.stdout,result.stderr)!=pattern:
                    raise RuntimeError((label,result))
            print(source,*args,'PASS and',len(bad),'rejections')
    if any(HERE.rglob('*.pyc')) or any(HERE.rglob('__pycache__')):
        raise RuntimeError('bytecode')
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    for label,_ in bad:
        print(label)


if __name__=='__main__':
    main()
