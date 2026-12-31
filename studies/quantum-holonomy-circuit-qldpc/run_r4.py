"""Run all certificates serially. Exit on warnings or an output mismatch."""
import ast
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys

root = Path(__file__).resolve().parent
verifier = root / 'verify_meta02_exact.py'


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    os.environ.update(OMP_NUM_THREADS='1', CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1')
    for path in (Path(__file__), verifier):
        for node in ast.walk(ast.parse(path.read_bytes())):
            ensure(not isinstance(node, ast.Assert), 'bare assertion')
            if isinstance(node, ast.Constant):
                ensure(type(node.value) not in (float, complex), 'noninteger scalar')
    reference = None
    for args in (['-I','-B'], ['-I','-O','-B'], ['-I','-B','-W','error']):
        p = subprocess.run([sys.executable,*args,verifier.name],capture_output=True,cwd=root)
        if p.returncode or p.stderr:
            sys.stderr.buffer.write(p.stderr)
            raise RuntimeError('replay failed')
        ensure(b'PASS 32 sector minima' in p.stdout, 'incomplete')
        if reference is None:
            reference = p.stdout
            sys.stdout.buffer.write(reference)
        ensure(reference==p.stdout,'parity failure')
        print(' '.join(args),hashlib.sha256(p.stdout).hexdigest(),flush=True)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    ensure(peak < 1048576, 'RSS limit')
    print('PASS three identical byte streams and empty diagnostic streams')
    print('Maximum child RSS in KiB',peak)


if __name__ == '__main__':
    main()
