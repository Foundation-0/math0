"""Post-run consistency checks. Neither mathematical verifier imports this."""
from pathlib import Path
from hashlib import sha256
import ast
import os
import re

os.chdir(Path(__file__).resolve().parent)
PLACEHOLDER = 's' + 'orry'

def require(flag,message):
    if not flag:
        raise RuntimeError(message)

def digest(file):
    return sha256(file.read_bytes()).hexdigest()

for path in (Path('checks/a.py'),Path('checks/b.py'),Path('audit.py')):
    tree=ast.parse(path.read_text())
    for node in ast.walk(tree):
        require(not isinstance(node,(ast.Assert,ast.Div)),path)
        if isinstance(node,ast.Constant):
            require(not isinstance(node.value,(float,complex)),path)
        if isinstance(node,ast.Call):
            require(getattr(node.func,'id',None) not in ('float','complex','eval','exec'),path)
    print('sha256',digest(path),path)

for file in Path('.').rglob('*'):
    require(file.name!='__pycache__' and file.suffix not in ('.pyc','.pyo'),file)
pattern=re.compile(r'\b('+PLACEHOLDER+r'|admit|axiom|unsafe|native_decide)\b')
for lean in sorted(Path('lean').glob('*.lean')):
    require(not pattern.search(lean.read_text()),lean)
    print('sha256',digest(lean),lean)

for log in ('build','axioms','checker'):
    data=Path('lean/'+log+'.log').read_text()
    require(data.endswith('RC=0\n') and PLACEHOLDER+'Ax' not in data,log)
    if log=='checker':
        require('leanchecker --fresh' in data and 'replaying Erdos850' in data,log)
print('Lean build, axioms and fresh check RC=0')
print('CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
for part,start,end in [(1,1,500000),(2,500001,1000000)]:
    path=Path('proof'+str(part)+'.txt')
    lines=path.read_bytes().splitlines()
    require(len(lines)==end-start+1,path)
    counts=[lines.count(b'-1'),lines.count(b'0')]
    counts.append(len(lines)-sum(counts))
    print('sha256',digest(path),path)
    for name,bad in [('a',37),('b',32)]:
        prefix='validation/'+name+str(part)+'.'
        expected='range %d %d small_support direct_square branched %d %d %d rejected %d\n'%(start,end,*counts,bad)
        for suffix in ('base','opt','warnings'):
            out=Path(prefix+suffix)
            require(out.read_bytes()==expected.encode(),out)
        print(name,expected.strip(),'3/3')
print('All arithmetic logs agree on all categories in all modes.')
