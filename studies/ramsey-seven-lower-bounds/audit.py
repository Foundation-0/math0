"""Cross-check external programs. Run in the directory containing the matrices."""
import hashlib
import itertools
from pathlib import Path
import re
import subprocess
import sys
import tempfile

def need(condition, context):
    if not condition:
        raise RuntimeError(str(context))

spec = {'j58':['J5','J8'], 'j67':['J6','J7'], 'k8':['J5','K8'], 'k9':['J5','K9'],
        'square':['K4','K4','B22'], 'double':['B22','B22','K4','K4'],
        'pair':['B23']*3, 'triple':['B33']*3}
ref = Path('counts.txt').read_bytes()
modes = [['-I','-B'], ['-I','-O','-B'], ['-I','-B','-W','error']]
commands = [[sys.argv[1]]] + [[sys.executable, *flags, script]
                              for script in ('sets.py','faces.py') for flags in modes]
lean = '\n'.join(p.read_text() for p in Path('lean').glob('*.lean'))
damage = []
seen = set()
for ident, targets in spec.items():
    data = Path(ident+'.txt').read_bytes()
    fresh = subprocess.check_output([sys.argv[2], ident])
    need(data==fresh, 'rebuild '+ident)
    m = data.replace(b'\n',b'')
    n = data.index(b'\n')
    for code in (range(1) if len(targets)==2 else range(len(targets))):
        key = ident if len(targets)==2 else ident+str(code)
        packed = re.findall(r'^def '+key+r' : Nat := ([0-9]+)$',lean,re.M)
        need(len(packed)==1, key)
        need(int(packed[0])==sum(1<<i for i,x in enumerate(m) if x==48+code),key)
    # Plant a forbidden non-induced copy in each colour. Test all three
    # locations independently, always keeping symmetry and a clean diagonal.
    for color, shape in enumerate(targets):
        for offset in (0,1,2):
            v = bytearray(data)
            if shape.startswith('B'):
                s,t = map(int,shape[1:])
                edges = itertools.product(range(s),range(s,s+t))
            else:
                edges = itertools.combinations(range(int(shape[1])),2)
            for i,j in edges:
                a,b = offset+i,offset+j
                value = 48+color
                if shape.startswith('J') and (i,j)==(0,1):
                    value = 49-color
                v[(n+1)*a+b] = v[(n+1)*b+a] = value
            bad=bytes(v)
            need(bad!=data and bad not in seen, (ident,shape,offset))
            seen.add(bad)
            damage.append((ident,bad,b'forbidden\n'))
    for bad in (data[:-1],data+b'\n',b'0'+data[1:],b'x9'+data[2:],
                b'x'+(b'0' if data[1]!=48 else b'1')+data[2:],data.replace(b'\n',b'\r\n')):
        damage.append((ident,bad,b'format\n'))
print('Reconstruction and proof bits agree for',len(spec),'matrices.', flush=True)
with tempfile.TemporaryDirectory(dir='.') as temp:
    path=Path(temp)/'changed.txt'
    for num,cmd in enumerate(commands,1):
        out=subprocess.check_output(cmd)
        need(out==ref,cmd)
        for idx,(ident,corrupt,why) in enumerate(damage):
            path.write_bytes(corrupt)
            run=subprocess.run([*cmd,ident,str(path)],capture_output=True)
            need(run.returncode==1 and run.stderr==why,(cmd,idx,ident,run.stderr))
        print('Run',num,'matched and rejected',len(damage),'corruptions.',flush=True)
print('Transcript SHA256',hashlib.sha256(ref).hexdigest())
print(len(seen),'distinct symmetric colourings and',len(damage)-len(seen),'malformed inputs.')
print(len(damage)*len(commands),'rejections in total.')
