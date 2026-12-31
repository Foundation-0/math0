"""Run from any directory. The receipt contains no times or host-dependent paths."""
import ast
import hashlib
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
MODES = [('-I','-B'),('-I','-O','-B'),('-I','-B','-W','error')]
PROGRAMS = [('frontier/table.py','--check'), ('verify_wave2_weighing_exact.py',),
            ('padding/check.py',), ('supplemental/check.py',), ('weighing/obstruction.py',),
            ('legendre/proof.py',), ('butson/check.py','--full'), ('butson/fifths.py',)]


def audit():
    for f in ROOT.rglob('*.py'):
        if any(part.startswith('.') for part in f.relative_to(ROOT).parts):
            continue
        tree = ast.parse(f.read_bytes(),filename=f.name)
        for node in ast.walk(tree):
            if isinstance(node,ast.Assert):
                raise ValueError((f.name,node.lineno))
    for rel,h in [('frontier/comparison.csv','2757054a92b0b63062600338bc312746c7fcb8e76fd61e4685b0fee280baf0ce'),
                  ('frontier/public.txt','e90ea64e33f7a6c661560812cbb760c49051bc183c7be71095a1554d9deea076')]:
        if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()!=h:
            raise ValueError(rel)


def run(mode):
    raw = []
    for program in PROGRAMS:
        proc = subprocess.run([sys.executable,*mode,*program],cwd=ROOT,capture_output=True)
        if proc.returncode or proc.stderr or not proc.stdout.endswith(b'\n'):
            raise RuntimeError((mode,program,proc.returncode,proc.stderr.decode()))
        raw.append(proc.stdout)
    return b''.join(raw)


def main():
    audit()
    with ThreadPoolExecutor(max_workers=len(MODES)) as pool:
        receipts = list(pool.map(run,MODES))
    if len(set(receipts))!=1:
        raise ValueError('receipt mismatch')
    for flags,data in zip(MODES,receipts):
        print(' '.join(flags),hashlib.sha256(data).hexdigest())
    print('Three identical receipts. No bare assertions.')
    print(receipts[0].decode(),end='')


if __name__=='__main__':
    main()
