"""Run the independent verifier under three interpreter configurations."""
import ast
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

root=Path(__file__).resolve().parent
modes=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]

def audit_sources():
    for path in sorted(root.glob('*.py')):
        if any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(path.read_bytes()))):
            raise ValueError(path.name)
    for path in root.glob('*.cpp'):
        if re.search(r'\bassert\s*\(',path.read_text()):raise ValueError(path.name)
    lean=(root/'lean'/'FaultTolerantCircuit.lean').read_bytes()
    if re.search(rb'\b(sorry|admit|axiom|native_decide|Mathlib)\b',lean):
        raise ValueError('Lean placeholder or external import')
    receipt=(root/'results/lean.txt').read_text()
    if hashlib.sha256(lean).hexdigest() not in receipt or '4.37.1' not in receipt or not receipt.endswith('PASS\n'):
        raise ValueError('compilation receipt')

def check(mode):
    result=subprocess.run([sys.executable,*mode,'verify_ft_qldpc_exact.py'],
                          cwd=root,env=dict(os.environ,CUDA_VISIBLE_DEVICES=''),
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if result.returncode or result.stderr:raise RuntimeError(result.stderr.decode())
    return result.stdout

def main():
    audit_sources()
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        outputs=list(pool.map(check,modes))
    if len(set(outputs))!=1:raise ValueError('parity failure')
    audit_sources()
    print(outputs[0].decode(),end='')
    for mode,data in zip(modes,outputs):
        print('python3',' '.join(mode),hashlib.sha256(data).hexdigest())
    print('PASS byte-identical stdout, empty stderr, zero bare assertions')
    print('PASS Lean 4.37.1 source binding')
if __name__=='__main__':main()
