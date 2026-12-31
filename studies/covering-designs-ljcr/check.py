"""Rebuild the deterministic witnesses and exercise both independent oracles."""
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.update(CUDA_VISIBLE_DEVICES='', OMP_NUM_THREADS='2')
rows = json.loads(Path('sources.json').read_text(encoding='utf8'))['designs']
modes = [['-I', '-B'], ['-I', '-O', '-B'], ['-I', '-B', '-W', 'error']]
scripts = ['oracle_a.py', 'oracle_b.py']


def variants(original, n):
    lines = original.splitlines(keepends=True)
    yield b''.join(lines[1:])
    old = list(map(int, lines[0].split()))
    new = sorted(old[:-1] + [next(i for i in range(n) if i not in old)])
    yield (' '.join(map(str, new)) + '\n').encode() + b''.join(lines[1:])
    yield b' '.join(lines[0].split()[:-1]) + b'\n' + b''.join(lines[1:])
    yield original[:len(original)//2]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    expected = None
    for mode in modes:
        for script in scripts:
            out = subprocess.check_output([sys.executable, *mode, script])
            if expected is None:
                expected = out
            require(expected == out, 'stdout mismatch')
    print(expected.decode('ascii'), end='', flush=True)
    print('Identical output in six runs', flush=True)
    tests = 0
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / 'search'
        subprocess.run(['g++', '-O3', '-std=c++17', '-fopenmp', '-Wall', '-Wextra',
                        '-Werror', 'search.cpp', '-o', binary], check=True)
        for rec in rows:
            v, k, t, b = (rec[x] for x in ('v', 'k', 't', 'b'))
            lower = 1
            for i in reversed(range(t)):
                lower = (lower * (v-i) + k-i-1) // (k-i)
            require(lower == rec['schonheim'] and math.comb(v, t) == rec['subsets']
                    and rec['subsets'] <= 60000, 'bad parameters')
            require(lower <= rec['ljcr_lower'] <= b < rec['comparison'] <= rec['ljcr_upper']
                    and rec['ljcr_upper']-b == rec['gain_ljcr']
                    and rec['comparison']-b == rec['gain_comparison'], 'bad comparison')
            name = rec['file']
            data = (root / 'blocks' / name).read_bytes()
            replay = subprocess.check_output([binary, str(v), str(k), str(t)])
            require(replay == data, 'replay failed for ' + name)
            target = Path(folder) / name
            for damaged in variants(data, v):
                target.write_bytes(damaged)
                for script in scripts:
                    for mode in modes:
                        attempt = subprocess.run([sys.executable, *mode, script, target],
                                                 capture_output=True)
                        require(attempt.returncode > 0, 'tamper accepted or crash')
                        tests += 1
            print('Replay and rejection tests passed for', name, flush=True)
    print(tests, 'tamper attempts rejected')


if __name__ == '__main__':
    main()
