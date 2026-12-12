"""Regenerate in clean directories, once per isolated interpreter mode."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
expected = (ROOT/'data/certificates.txt').read_bytes()
summary = b'verified 60 records\n'
with tempfile.TemporaryDirectory() as tmp:
    for i, flags in enumerate(([], ['-O'], ['-W', 'error'])):
        case = Path(tmp)/str(i)
        shutil.copytree(ROOT/'knotcert', case/'knotcert', ignore=shutil.ignore_patterns('__pycache__'))
        shutil.copyfile(ROOT/'run.py', case/'run.py')
        env = dict(PATH=os.environ['PATH'], HOME=str(case), CUDA_VISIBLE_DEVICES='',
                   LC_ALL='C', OMP_NUM_THREADS='1', WEIGHTS='0')
        prefix = [sys.executable, '-I', '-B', *flags, 'run.py']
        generated = subprocess.check_output([*prefix, 'emit'], env=env, cwd=case)
        if generated != expected:
            raise ValueError(f"replay mismatch {i}")
        (case/'new.txt').write_bytes(generated)
        for cmd in ([*prefix, 'verify', 'new.txt'], [ROOT/'build/knot_cert', 'new.txt']):
            if subprocess.check_output(cmd, env=env, cwd=case) != summary:
                raise ValueError("verifier output mismatch")
        print(f"replay {i+1} bytes={len(generated)} sha256={hashlib.sha256(generated).hexdigest()}")
