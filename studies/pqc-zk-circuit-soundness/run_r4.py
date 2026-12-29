"""Replicate the full independent check in three isolated interpreter modes."""
import ast
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
FILES = ('synthesize.py', 'verify_meta09_exact.py', 'run_r4.py')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    os.chdir(ROOT)
    os.environ.update(OMP_NUM_THREADS='1', CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1',
                      MKL_NUM_THREADS='1', TMPDIR=str(ROOT))
    if hasattr(os, 'sched_setaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    _,hard = resource.getrlimit(resource.RLIMIT_AS)
    soft = 512*1024**2
    resource.setrlimit(resource.RLIMIT_AS,(min(hard,soft) if hard >= 0 else soft,hard))
    for name in FILES:
        tree = ast.parse(Path(name).read_bytes())
        for node in ast.walk(tree):
            if (isinstance(node,(ast.Assert,ast.Div)) or
                (isinstance(node,ast.Constant) and type(node.value) in (float,complex))):
                raise ValueError('non-integral operation or assertion in '+name)
    transcript = None
    for mode in ([],['-O'],['-W','error']):
        cmd = [sys.executable,'-I','-B',*mode,FILES[1]]
        result = subprocess.run(cmd,capture_output=True,check=False)
        if result.returncode or result.stderr or not result.stdout.endswith(b'PASS\n'):
            sys.stderr.buffer.write(result.stderr)
            raise RuntimeError('verification failed')
        if transcript is not None and transcript != result.stdout:
            raise RuntimeError('parity mismatch')
        transcript = result.stdout
    log = Path('R4.txt')
    if log.exists() and log.read_bytes() != transcript:
        raise ValueError('stored receipt differs')
    if not log.exists():
        log.write_bytes(transcript)
    print('3 identical runs',len(transcript),'bytes',digest(transcript))
    manifest = Path('SHA256SUMS')
    if manifest.exists():
        entries = manifest.read_text().splitlines()
        names = set()
        for line in entries:
            h,name = line.split('  ')
            if name in names or Path(name).name != name or digest(Path(name).read_bytes()) != h:
                raise ValueError('manifest mismatch '+name)
            names.add(name)
        if not set(FILES+('R4.txt','parameters.json','certificates.json',
                          'CryptoCircuitSoundness.lean')).issubset(names):
            raise ValueError('incomplete manifest')
        print('SHA256SUMS verified',len(names),'files')


if __name__ == '__main__':
    main()
