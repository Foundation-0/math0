"""Optional check of the five dense ternary files cited in open reports."""
import csv
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import subprocess
import sys

def require(ok):
    if not ok:
        raise ValueError('inconsistent ternary submission')

def verify(path, exe):
    claim = json.loads(path.read_bytes())
    a,b,c = claim['n']
    r = claim['m']
    require(claim.get('z2',False) is False)
    require(path.name == f'{a}x{b}x{c}_m{r}_ZT.json')
    u,v,w = [claim[name] for name in 'uvw']
    require(len(u) == len(v) == len(w) == r)
    lines = [f'{a} {b} {c} {r} 1']
    direct = -2*r-a*c
    for triple in zip(u,v,w):
        for j,(row,width) in enumerate(zip(triple,[a*b,b*c,c*a])):
            require(len(row) == width and all(type(t) is int and -1 <= t <= 1 for t in row))
            nz = [f'{(i%a)*c+i//a if j==2 else i} {t}' for i,t in enumerate(row) if t]
            lines.append(' '.join([str(len(nz)), *nz]))
            direct += len(nz)
    subprocess.run([exe], input='\n'.join(lines)+'\n', text=True, check=True, stdout=subprocess.PIPE)
    return direct, prod((a,b,c))**2, sha256(path.read_bytes()).hexdigest()

def main():
    folder,exe = sys.argv[1:]
    root = Path(__file__).resolve().parents[1]
    with (root/'results/portal_tables.csv').open() as f:
        table = {r['format']:int(r['ZT']) for r in csv.DictReader(f) if r['ZT']}
    out = csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['issue','file','committed_ZT','verified_ZT','direct_sums','equations','sha256'])
    for issue,dims,r in [(43,'4x11x12',356),(43,'12x15x15',1638),(43,'8x11x16',905),
                         (43,'2x8x10',124),(44,'2x8x8',97)]:
        file = Path(folder)/f'{dims}_m{r}_ZT.json'
        require(r<table[dims])
        out.writerow([issue,file.name,table[dims],r,*verify(file,exe)])

if __name__ == '__main__':
    main()
