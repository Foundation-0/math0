"""Rebuild the selected witness, or replay every full C++ search with --all."""
from pathlib import Path
import csv
import json
import os
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
RESULTS=HERE.parent/'results'/'cages'
FULL=sys.argv[1:]==['--all']

def demand(ok,message):
    if not ok:
        raise ValueError(message)

def execute(name,*args,data=None):
    command=([sys.executable,'-I','-B',str(HERE/name)] if name.endswith('.py') else [str(folder/name)])
    return subprocess.run(command+list(map(str,args)),input=data,capture_output=True,check=True).stdout

def compile_tool(name):
    subprocess.run(['g++','-std=c++17','-O3','-march=native','-Wall','-Wextra','-Werror',
                    str(HERE/(name+'.cpp')),'-o',str(folder/name)],check=True)

with tempfile.TemporaryDirectory(dir=HERE) as tmp:
    folder=Path(tmp)
    os.environ['TMPDIR']=str(folder)
    compile_tool('route')
    compile_tool('rows')
    log=execute('rows').decode().splitlines()
    rows=log[-1].split()
    counts=json.loads((RESULTS/'inversion.json').read_text())
    demand(int(log[-2].split()[2])==counts['complete_pairs'],'normalized pairs')
    demand([int(rows[i]) for i in (3,8,10,12)]==
           [counts[k] for k in ('viable_first','viable_pairs','triples','max_extra')],'normalized triples')
    obj=json.loads((RESULTS/'regular_20_7.json').read_text())
    profile=''.join(' '.join(map(str,obj[field]))+'\n' for field in ('search','rows','cols','colors')).encode()
    if FULL:
        compile_tool('grid')
        profile=execute('grid',19,85000,700)
        alternate=execute('grid',13,50000,200)
        demand(alternate.splitlines()[-4].split()[0]==b'22','residual grid')
        compile_tool('experiments')
        trials=execute('experiments',data=execute('input.py')).decode().splitlines()
        tables={'lift':[],'excision':[],'bi':[]}
        for line in trials:
            kind,*row=line.split()
            tables[kind].append(row)
        for key,actual in tables.items():
            with (RESULTS/(key+'.csv')).open(newline='') as f:
                demand(actual==list(csv.reader(f))[1:],key)
        print('Full search receipts match')
    graph=execute('build.py',folder,data=profile)
    execute('summarize.py',folder,data=execute('route',data=graph))
    for name in ('regular_20_7.json','quality_20_7.json'):
        demand((folder/name).read_bytes()==(RESULTS/name).read_bytes(),name)
    print('Cage witness and quality receipts match')
