"""Optional pinned search replay. Run from a fresh copy of the release."""
import os
from pathlib import Path
import subprocess
import sys

def run(*args):
    subprocess.run(args,check=True)

def script(path,*args):
    run(sys.executable,'-B',path,*args)

if __name__=='__main__':
    os.chdir(Path(__file__).resolve().parent)
    Path('.work').mkdir(exist_ok=True)
    os.environ['TMPDIR']=str(Path('.work').resolve())
    script('references.py','fetch')
    script('catalogue.py')
    script('seed_inputs.py')
    script('search/run.py')
    script('search/orbit_check.py')
    script('search/audit.py')
    run('g++','-std=c++17','-O3','-march=native','sparsify.cpp','-o','.work/sparsify')
    for n in ['140','1900']:script('hunt.py',n)
    script('widen.py')
    script('rational.py')
    script('oblique.py')
    script('generate.py')
    script('direct.py')
    script('cse_search/exchange.py')
    script('collect_cse.py')
    script('tables.py')
    script('comparators.py')
    script('tables.py')
    run(sys.executable,'-I','-B','run_r4_all.py')
