"""Offline replay. Each child inherits isolation, optimization and warning policy."""
from pathlib import Path
import ast
import csv
import hashlib
import json
import subprocess
import sys

ROOT=Path(__file__).resolve().parent

def require(ok,reason):
    if not ok:raise ValueError(reason)

def check_files():
    sums=ROOT/'SHA256SUMS'
    if sums.exists():
        inventory=set()
        for line in sums.read_text().splitlines():
            digest,name=line.split('  ',1)
            require(name not in inventory and not name.startswith('/') and '..' not in Path(name).parts,'bad path')
            inventory.add(name)
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'digest '+name)
        for path in (ROOT/'results').rglob('*'):
            if path.is_file():require(str(path.relative_to(ROOT)) in inventory,'unlisted result')
    for p in list(ROOT.glob('*.py'))+list(ROOT.glob('[!.]*/*.py')):
        tree=ast.parse(p.read_bytes(),filename=p.name)
        require(not any(isinstance(t,ast.Assert) for t in ast.walk(tree)),'optimization-sensitive check')
    for file in (ROOT/'results').rglob('*'):
        if file.is_file():require(file.suffix in ('.json','.csv'),'unexpected result format')

def replay(path):
    cmd=[sys.executable,'-I','-B']
    if sys.flags.optimize:cmd+=['-'+'O'*sys.flags.optimize]
    for option in sys.warnoptions:cmd+=['-W',option]
    result=subprocess.run(cmd+[path],cwd=ROOT,stdout=subprocess.PIPE,check=True)
    print(result.stdout.decode().strip(),flush=True)

def check_index():
    results=ROOT/'results'
    data=json.loads((ROOT/'sources/tables.json').read_bytes())
    source=json.loads((results/'cages/table.json').read_bytes())
    keys=set()
    files=set()
    with (results/'comparisons.csv').open(newline='') as stream:
        for row in csv.DictReader(stream):
            kind=row['table']
            d,k=int(row['degree']),int(row['diameter_or_girth'])
            f=row['witness']
            w=json.loads((results/f).read_bytes())
            files.add(f)
            key=kind,d,k
            require(key not in keys and row['tag']=='N1','comparison key')
            keys.add(key)
            if kind=='Cages':
                old=source['rows'][str(d)][source['girths'].index(k)]['order']
                url,time=source['page']['url'],source['table']['retrieved']
                require((w['degree'],w['girth'])==(d,k),'cage parameters')
                new=w['order']
                gain=old-new
            else:
                require((w['d'],w['D'])==(d,k),'graph parameters')
                require(kind in ('Cayley_Graphs','General_Graphs','Vertex_Symmetric_Digraphs'),'table')
                require(w['undirected']==(kind!='Vertex_Symmetric_Digraphs'),'orientation')
                require(kind!='Cayley_Graphs' or 'S' in w,'regular subgroup')
                url,time=data[kind]['url'],data[kind]['utc']
                t=data[kind]['tables'][0]
                old=int(t[d-(2 if w['undirected'] else 1)][k-1].replace(' ',''))
                new=w['n']
                gain=new-old
            require(gain>0 and (old,new,gain)==tuple(int(row[x]) for x in ('baseline','order','gain')),'gain')
            require((url,time)==(row['url'],row['retrieved_utc']),'citation')
    require(len(keys)==25 and len(files)==21,'table totals')
    print('Verified 25 strict comparisons and 21 distinct witnesses',flush=True)

def main():
    check_files()
    print('Offline exact replay',flush=True)
    for test in ['verify_wave2_interconnects_exact.py','lifts/check.py']:
        replay(test)
    check_index()
    print('PASS')

if __name__=='__main__':main()
