"""Compile the replay and checker. Compare all outputs and test corrupted files."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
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
rows = json.loads(Path('sources.json').read_bytes())['designs']
modes = [['-I', '-B'], ['-I', '-O', '-B'], ['-I', '-B', '-W', 'error']]
commands = [[sys.executable, *mode, script] for mode in modes
            for script in ['oracle_a.py', 'oracle_b.py']]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def variants(raw, v, t):
    lines = raw.splitlines(keepends=True)
    yield b''.join(lines[1:]), b'block count'
    blocks = [tuple(map(int, s.split())) for s in lines]
    freq = Counter(x for block in blocks for x in combinations(block, t))
    # A valid size-preserving change must destroy a uniquely covered subset.
    for j, block in enumerate(blocks):
        private = next((x for x in combinations(block, t) if freq[x] == 1), None)
        if private:
            new = sorted(set(block).difference([private[0]]) |
                         {next(i for i in range(v) if i not in block)})
            if tuple(new) not in blocks:
                lines[j] = (' '.join(map(str, new)) + '\n').encode()
                yield b''.join(lines), b'hole'
                break
    else:
        raise RuntimeError('no destructive mutation found')
    yield b' '.join(lines[0].split()[:-1]) + b'\n' + b''.join(lines[1:]), b'shape'
    yield b' '.join(lines[0].split()[:-1]) + b' ' + str(v).encode() + b'\n' + b''.join(lines[1:]), b'range'


def main(folder):
    expected = subprocess.check_output(commands[0])
    for cmd in commands[1:]:
        require(subprocess.check_output(cmd) == expected, 'stdout mismatch')
    print(expected.decode(), end='', flush=True)
    for name in ['search', 'verify']:
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                        name+'.cpp', '-o', folder/name], check=True)
    report = b''
    tests = 0
    cells = set()
    for row in rows:
        v, k, t, b = [row[key] for key in ('v', 'k', 't', 'b')]
        require((v, k, t) not in cells, 'repeated cell')
        cells.add((v, k, t))
        upper = row['ljcr_upper']
        require(row['ljcr_lower'] <= b < upper and upper-b == row['gain_ljcr']
                and math.comb(v, t) == row['subsets'] <= 75000, 'invalid comparison')
        parameters = list(map(str, (v, k, t)))
        path = Path('blocks')/row['file']
        raw = path.read_bytes()
        verifier = [folder/'verify', *parameters, str(b)]
        report += subprocess.check_output([*verifier, path])
        if 'start' in row:
            start = Path('starts')/row['start']
            require(sha256(start.read_bytes()).hexdigest() == row['start_sha256'], 'input digest')
            subprocess.check_output([folder/'verify', *parameters, str(upper), start])
        require(subprocess.check_output([folder/'search', *parameters]) == raw, 'replay mismatch')
        target = folder/path.name
        for damaged, reason in variants(raw, v, t):
            target.write_bytes(damaged)
            for cmd in [verifier, *commands]:
                result = subprocess.run([*cmd, target], capture_output=True)
                require(result.returncode == 1, 'accepted corruption or crashed')
                if cmd == verifier:
                    require(reason in result.stderr, 'unexpected rejection')
                elif reason == b'hole':
                    require(b'uncovered mask' in result.stderr or b'missing (' in result.stderr,
                            'mutation did not reach the coverage check')
                tests += 1
        print('Replayed and tested', path.name, flush=True)
    require(report == expected, 'C++ stdout mismatch')
    print('C++ and all six Python runs agree')
    print(tests, 'tamper attempts rejected')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
