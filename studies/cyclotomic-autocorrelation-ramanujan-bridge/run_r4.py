"""Three isolated, serial replays. Compare the output and all input bytes."""
import ast
from hashlib import sha256
import os
from pathlib import Path
import resource
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def check(ok, why):
    if not ok:
        raise ValueError(why)


def snapshot():
    names = ('seeds.json','normal.json','bins.txt','certificates.json','CyclotomicAutocorrBridge.lean')
    files = list(ROOT.glob('*.py'))+[ROOT.joinpath(s) for s in names]
    return {f.name:sha256(f.read_bytes()).digest() for f in files}


def audit():
    for f in ROOT.glob('*.py'):
        for node in ast.walk(ast.parse(f.read_bytes())):
            check(not isinstance(node,(ast.Assert,ast.Div)), 'unchecked assertion or division')
            if isinstance(node,ast.Constant):
                check(type(node.value) not in (float,complex), 'inexact literal')
            if isinstance(node,ast.Name) and f.name != 'run_r4.py':
                check(node.id not in ('float','complex'), 'inexact arithmetic')


def main():
    audit()
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
               MKL_NUM_THREADS='1', CUDA_VISIBLE_DEVICES='')
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 768*1024*1024
    resource.setrlimit(resource.RLIMIT_AS,(cap if soft < 0 else min(soft,cap),hard))
    baseline = snapshot()
    target, = ROOT.glob('verify_*_exact.py')
    outputs = []
    for flags in (['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']):
        proc = subprocess.run([sys.executable,*flags,str(target)],cwd=ROOT,
                              env=env,capture_output=True,check=False)
        check(proc.returncode == 0 and not proc.stderr,proc.stderr.decode(errors='replace'))
        check(snapshot() == baseline, 'input changed')
        outputs.append(proc.stdout)
    check(outputs[0] and len(set(outputs)) == 1,'parity failure')
    receipt = outputs[0]+('3 identical runs  '+sha256(outputs[0]).hexdigest()+'\n').encode()
    published = ROOT.joinpath('R4.txt')
    if published.exists():
        check(published.read_bytes() == receipt,'published transcript changed')
    sys.stdout.buffer.write(receipt)


if __name__ == '__main__':
    main()
