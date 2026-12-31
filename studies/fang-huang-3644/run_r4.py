"""Run the three audits in all three interpreter modes and compare raw bytes."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT=Path(__file__).resolve().parent
MODES={'isolated':['-I','-B'],'optimized':['-I','-O','-B'],'warnings':['-I','-B','-W','error']}
SCRIPTS=['verify_fh3644.py','independent_recheck.py','mutate_fh3644.py']

def execute(job):
    name,mode=job
    command=[*MODES[mode],name]
    proc=subprocess.run([sys.executable,*command],cwd=ROOT,capture_output=True,check=False)
    return dict(argv=command,exit=proc.returncode,stderr_bytes=len(proc.stderr),
                stdout_bytes=len(proc.stdout),stdout_sha256=hashlib.sha256(proc.stdout).hexdigest()),proc.stdout

def audit():
    jobs=[(script,mode) for mode in MODES for script in SCRIPTS]
    with ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(execute,jobs))
    first={}
    rows=[]
    for (name,_),(row,stdout) in zip(jobs,results):
        row['identical']=stdout==first.setdefault(name,stdout)
        row['pass']=row['identical'] and bool(stdout) and row['exit']==row['stderr_bytes']==0
        rows.append(row)
    passed=sum(1 for item in rows if item['pass'])
    data=dict(python=sys.version.split()[0],runs=rows,passed=passed,total=len(jobs))
    (ROOT/'R4.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    if passed!=9:raise SystemExit('R4 failure, inspect R4.json')
    print('9/9 passed, empty stderr and byte-identical stdout within each script')

if __name__=='__main__':audit()
