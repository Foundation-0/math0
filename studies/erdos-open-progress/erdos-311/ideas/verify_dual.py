"""Run independent validation in all three interpreter modes."""
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import copy
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT/'dual.json'

def controls():
    true_data = json.loads(SOURCE.read_bytes())
    for desc,target in [
        ('missing digit',true_data['sixths'][1:]),
        ('unattainable sixth',[0,1,3,5,6,8,9,11]),
        ('repeated digit',[0,2,3,5,6,8,9,9]),
        ('boolean zero',[False,2,3,5,6,8,9,11])]:
        yield desc,json.dumps(dict(true_data,sixths=target))
    yield "missing transition row",json.dumps(dict(true_data,next=true_data['next'][:-1]))
    for desc,y,z,x in [
        ("X",3,5,0), ("X-Y",3,5,3), ("X-Z",3,5,5), ("X-Y-Z",3,5,8),
        ("X-Y+Z",8,5,3), ("X+Y-Z",5,8,3), ("outside alphabet",0,0,1),
        ("null transition",11,11,None), ("bad transition type",2,9,True)]:
        d=copy.deepcopy(true_data)
        d["next"][d["sixths"].index(y)][d["sixths"].index(z)]=x
        yield "tail "+desc,json.dumps(d)
    for j in range(7):
        def edit(field, val):
            d = copy.deepcopy(true_data)
            d["support"][j][field]=val
            return json.dumps(d)
        i,w,m = true_data['support'][j]
        yield f'mass +1 on {j}', edit(2,m+1)
        yield f'bad binary digit {j}',edit(1,"1"+w[1:])
        yield f'bad later digit {j}',edit(1,w[:-1]+"4")
        yield f'flip first bit {j}',edit(1,"0"+w[1:])
        yield f'bad duration {j}',edit(0,19-i)
        d=copy.deepcopy(true_data)
        d['support'][j][2]+=1
        d['support'][(j+1)%7][2]-=1
        if i!=d['support'][(j+1)%7][0] or len(w)!=len(d['support'][(j+1)%7][1]):
            yield f'preserve total crossing phases {j}',json.dumps(d)
    for k in ['test_rate','ratio']:
        d = copy.deepcopy(true_data)
        d[k][0]+=1
        yield f'alter {k}',json.dumps(d)
    for name,err in [('negative total',-1),('string','1'),('null',None),('bool',True)]:
        yield name,json.dumps(dict(true_data,total=err))
    tx=SOURCE.read_text()
    yield "duplicate key",'{"support":[],'+tx[1:]
    yield "trailing object",tx+"{}"
    yield "unsupported field",'{"ok":true,'+tx[1:]
    yield "noninteger",tx.replace("215217015056249937","1.2",1)
    yield "nonfinite",tx.replace("215217015056249937","NaN",1)

def run(oracle,mode,file,accept):
    cmd=['timeout','-k','5','20',sys.executable,*mode, str(ROOT/oracle), str(file)]
    p=subprocess.run(cmd,capture_output=True)
    if accept:
        ok=(p.returncode==0 and p.stdout==b'PASS\n' and not p.stderr)
    else:
        ok=(p.returncode==1 and p.stderr.startswith(b'REJECT ') and not p.stdout)
    if not ok:
        raise RuntimeError((cmd,p.returncode, p.stdout,p.stderr))
    return p.returncode,p.stdout,p.stderr

def main():
    for f in ROOT.glob('*.py'):
        for node in ast.walk(ast.parse(f.read_bytes())):
            if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant) and
                                               type(node.value) in (float,complex)):
                raise ValueError((f,node.lineno))
    tests=list(controls())
    if len({value for _,value in tests})!=len(tests) or len(tests)<25:
        raise RuntimeError('controls')
    print('Dual witness SHA256',hashlib.sha256(SOURCE.read_bytes()).hexdigest())
    print('Python',sys.version.split()[0])
    with TemporaryDirectory(dir=ROOT) as work:
        path=Path(work)/'invalid.json'
        for oracle in ['by_integer.py','by_fraction.py']:
            first=None
            for mode in [('-I','-B'),('-I','-O','-B'),('-I','-B','-W','error')]:
                trace=[run(oracle,mode,SOURCE,True)]
                for name,value in tests:
                    path.write_text(value)
                    try:
                        trace.append(run(oracle,mode,path,False))
                    except RuntimeError as e:
                        raise RuntimeError(name) from e
                if first and first!=trace:
                    raise RuntimeError('mode mismatch')
                first=trace
                print(oracle,*mode,'PASS',len(tests),'rejected')
    if any(ROOT.rglob('*.pyc')) or any(ROOT.rglob('__pycache__')):
        raise RuntimeError('bytecode present')
    print('R4_PARITY=3/3 CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0')
    for i,(name,_) in enumerate(tests,1):
        print(i,name)

if __name__=='__main__':
    main()
