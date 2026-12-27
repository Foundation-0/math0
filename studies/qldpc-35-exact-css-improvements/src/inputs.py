"""Sparse support lists for the optional cut searches."""
import json
import sys
from pathlib import Path

def send(path):
    n,k,d = map(int,path.stem.split('-')[:3])
    obj = json.loads(path.read_text())
    x,z = obj['X'],obj['Z']
    print(path.stem,n,len(x),len(z),max(map(len,x+z)))
    for row in x+z:
        print(len(row),*row)
    print(d)

if sys.argv[1:] == ['deep']:
    for key in '160-8-14-w6 168-10-14 192-12-14 168-14-14 146-18-14 168-20-14 180-22-14'.split():
        send(Path('data/parents',key+'.json'))
elif sys.argv[1:] == ['bonus']:
    for path in sorted(Path('data/bonus').glob('*.json')):
        send(path)
else:
    raise SystemExit('expected deep or bonus')
