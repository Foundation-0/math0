#!/usr/bin/env python3
"""Run from any directory. The deterministic transcript is only replaced on success."""
import ast
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

root=Path(__file__).resolve().parent
env=dict(os.environ, CUDA_VISIBLE_DEVICES='', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
files=sorted(root.rglob('*.py'))
for p in files:
    for node in ast.walk(ast.parse(p.read_bytes(),filename=str(p))):
        if isinstance(node,ast.Assert):
            raise SystemExit(f'bare assertion in {p} at line {node.lineno}')
lines=[f'CPU only | Python sources {len(files)} | bare asserts 0']
for check,more in [('verify_orthogonal_designs_exact.py',[]),('verify_orthogonal_designs_exact.py',['--full']),('designs/pair10.py',[])]:
    previous=None
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        args=[*flags,check,*more]
        t=perf_counter_ns()
        output=subprocess.run([sys.executable,*args],env=env,cwd=root,check=True,
                              text=True,capture_output=True)
        elapsed=(perf_counter_ns()-t)//1000000
        print('python3',*args,elapsed,'ms',flush=True)
        if output.stderr or (previous is not None and output.stdout!=previous):
            raise SystemExit('R4 mismatch or diagnostics: '+output.stderr)
        if check=='designs/pair10.py' and output.stdout!=(root/'designs/pair10.txt').read_text():
            raise SystemExit('BH(2m,10) restricted search mismatch')
        previous=output.stdout
        lines.append('$ python3 '+' '.join(args))
        lines.extend(previous.splitlines())
    lines.append('PASS identical output in all three modes')
(root/'R4.txt').write_text('\n'.join(lines)+'\n',encoding='utf8')
