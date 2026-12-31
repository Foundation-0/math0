"""Reproduce registered trials from the saved check matrices and CNOT layers."""
import concurrent.futures as cf
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys

SLUGS = ('144-12-12','144-18-10','132-2-14','150-30-11','160-32-10')
ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/benchmarks'
WORK = ROOT / 'work/bench'
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', TMPDIR=str(WORK))
PROTOCOL = 'd305d4e09fe06a2e724c3365f4bdea2a6e1f2a8fca9731b3638c812eb8cbe132'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encode(c, ticks):
    buf = [c['n'], len(c['hx']), len(c['hz']), len(ticks)]
    for row in c['hx'] + c['hz']:
        buf.extend([len(row), *row])
    for layer in ticks:
        buf.append(len(layer))
        for a, b in layer:
            buf.extend([a,b])
    return (' '.join(map(str, buf))+'\n').encode()


def metrics(x, n, k):
    z = 1.959963984540054
    f = x/n
    offset = z*z/(2*n)
    delta = z*math.sqrt((f*(1-f)+offset/2)/n)
    interval = [0.0 if not x else (f+offset-delta)/(1+2*offset),
                1.0 if x == n else (f+offset+delta)/(1+2*offset)]
    def equiv(t):
        return -math.expm1(math.log1p(-t)/k) if t<1 else 1.0
    return dict(block=f, wilson95=interval, normalized=equiv(f),
                normalized95=list(map(equiv, interval)))


def run(task):
    slug, u = task
    code = ROOT / f'results/codes/{slug}.json'
    schedule = ROOT / f'results/schedules/{slug}.json'
    c = json.loads(code.read_bytes())
    ticks = json.loads(schedule.read_bytes())['ticks']
    seed = 7131000 + 100*SLUGS.index(slug) + u
    result = json.loads(subprocess.check_output(
        [str(WORK / 'benchmark'), str(u), '131072', str(seed)],
        env=ENV, input=encode(c, ticks)))
    result.update(metrics(result['fail'], result['shots'], c['k']))
    result.update(code=slug, code_sha256=sha(code), schedule_sha256=sha(schedule),
                  source_sha256=sha(ROOT / 'benchmark.cpp'), protocol_sha256=PROTOCOL,
                  driver_sha256=sha(ROOT / 'run_bench.py'))
    (OUT / f'{slug}_{u}.json').write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    print(slug, u, result['fail'], result['osd'], flush=True)


if __name__ == '__main__':
    if sha(ROOT / 'BENCHMARK.md') != PROTOCOL:
        raise SystemExit('protocol changed')
    WORK.mkdir(exist_ok=True,parents=True)
    OUT.mkdir(exist_ok=True,parents=True)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-pedantic',
                    str(ROOT/'benchmark.cpp'),'-o',str(WORK/'benchmark')],env=ENV,check=True)
    wanted = sys.argv[1:] or SLUGS
    with cf.ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(run, [(slug,u) for u in (5,3,2,1) for slug in wanted]))
