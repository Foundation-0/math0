"""Repeat the expanded-circuit and timing checks, then optionally verify file hashes."""
import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise ValueError(why)


def repeat(name):
    results = []
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        r = subprocess.run([sys.executable,*flags,name],cwd=ROOT,capture_output=True)
        require(not r.stderr and not r.returncode, 'failed '+name)
        results.append(r.stdout)
    require(results[0] and results.count(results[0])==3, 'parity')
    print(name,'3/3',hashlib.sha256(results[0]).hexdigest())
    return results[0]


def main():
    os.environ.update(OMP_NUM_THREADS='1',CUDA_VISIBLE_DEVICES='')
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    for f in ROOT.glob('*.py'):
        for node in ast.walk(ast.parse(f.read_bytes())):
            require(not isinstance(node,ast.Assert), 'assertion')
            if isinstance(node,ast.Constant):
                require(type(node.value) not in (float,complex), 'scalar')
    text = repeat('alignment.py')
    require(text==(ROOT/'alignment.txt').read_bytes(), 'timing report')
    for ends,total,bad in [(132,2772,902),(128,976,240)]:
        expected = 'dangerous ends %d of %d successful ends %d incidences '%(ends,ends,ends)
        hist = [line.split(expected)[1] for line in text.decode().splitlines() if expected in line]
        require(len(hist)==2 and hist[0]==hist[1],'sector agreement')
        census = dict(ast.literal_eval(hist[0]))
        require(census['impossible']==bad and sum(census.values())==total,'counts')
    rows = repeat('products.py').decode().splitlines()
    require(len(rows)==5,'product count')
    for line in rows:
        file,digest = line.split()
        require(hashlib.sha256((ROOT/'products'/file).read_bytes()).hexdigest()==digest,'product')
    print('PASS expanded circuits and timing witnesses')
    if sys.argv[1:]==['--manifest']:
        names = set()
        for row in (ROOT/'SHA256SUMS').read_text().splitlines():
            d,f = row.split('  ',1)
            require(f not in names and (ROOT/f).resolve().is_relative_to(ROOT),'filename')
            names.add(f)
            require(hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==d,'digest '+f)
        require(len(names)>30,'manifest size')
        print('PASS manifest',len(names))


if __name__=='__main__':
    main()
