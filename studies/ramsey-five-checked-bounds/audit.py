"""Compare the three implementations, the compressed records and the proof inputs."""
from pathlib import Path
import itertools
import re
import subprocess
import sys
import tempfile


def require(ok, message):
    if not ok:
        raise SystemExit(message)


binary, expand = sys.argv[1:]
commands = [[binary]]
for program in ['oracle_a.py', 'oracle_b.py']:
    for mode in [[], ['-O'], ['-W', 'error']]:
        commands.append([sys.executable, '-I', '-B', *mode, program])

cases = {'six': (58, 2), 'squareJ': (25, 3), 'triangleJ': (30, 3),
         'squareFive': (24, 3), 'squareSix': (30, 3)}
expected = ''.join(f'{label} {n} OK\n' for label, (n, _) in cases.items()).encode()
for command in commands:
    p = subprocess.run(command, capture_output=True)
    require(p.returncode == 0 and p.stdout == expected and not p.stderr, f'{command} failed')
print(expected.decode(), end='')
print('7 matching output streams')
source = Path('lean/Bounds.lean').read_text()
inputs = Path('seeds.txt').read_bytes()
matrices = {}
for label, (n, count) in cases.items():
    g = Path('witnesses', label + '.txt').read_bytes()
    matrices[label] = g
    replay = subprocess.check_output([expand, label], input=inputs)
    require(g == replay, f'{label} reconstruction')
    section = source.split(f'namespace {label}\n')[1].split(f'end {label}\n')[0]
    integers = re.findall(r'^def mask([abc]) : Nat := (\d+)$', section, re.M)
    require(len(integers) == (1 if count == 2 else 3), f'{label} mask count')
    for index, (letter, data) in enumerate(integers):
        require(letter == 'abc'[index] and
                f'def {letter} := adj {n} mask{letter}\n' in section, 'mask declaration')
        bits = sum(1 << j for j, ch in enumerate(g.replace(b'\n', b'')) if ch == 48 + index)
        require(int(data) == bits, f'{label} proof bits')
    if count == 2:
        require('def b := nonedge 58 maska\n' in section, 'complement')
    # Each reported colouring has connected graphs in every colour.
    for c in range(count):
        reached = {0}
        pending = [0]
        while pending:
            v = pending.pop()
            for i in range(n):
                if i not in reached and g[v*(n+1)+i] == 48+c:
                    reached.add(i)
                    pending.append(i)
        require(len(reached) == n, f'{label} disconnected colour {c}')
print('5 reconstructions, 13 masks and 14 connected colour graphs checked')

tests = []
coverage = set()
for line in Path('flips.txt').read_text().splitlines():
    label, *fields = line.split()
    i, j, old, new = map(int, fields)
    n, colours = cases[label]
    g = bytearray(matrices[label])
    p, q = i*(n+1)+j, j*(n+1)+i
    require(0 <= i < j < n and old != new and 0 <= new < colours
            and g[p] == g[q] == old+48, line)
    coverage.add((label, old, new))
    g[p] = g[q] = new+48
    tests.append((label, g, b'copy\n'))
require(coverage == {(name, a, b) for name, (_, c) in cases.items()
                     for a, b in itertools.permutations(range(c), 2)}, 'missing direction')
flips = len(tests)
for label, raw in matrices.items():
    n, k = cases[label]
    asymmetric = bytearray(raw)
    asymmetric[1] = 48 + (raw[1] - 47) % k
    bad = bytearray(raw)
    bad[1] = bad[n+1] = 48 + k
    for sample in [raw[:-1], raw + b'\n', raw[1:], b'0'+raw[1:], bad, asymmetric]:
        tests.append((label, sample, b'format\n'))

with tempfile.TemporaryDirectory() as work:
    target = Path(work, 'changed.txt')
    for num, (label, sample, reason) in enumerate(tests):
        target.write_bytes(sample)
        for cmd in commands:
            p = subprocess.run([*cmd, label, target], capture_output=True)
            require(p.returncode == 1 and not p.stdout and p.stderr == reason,
                    f'wrong rejection {num} {label} {cmd}: {p.stderr!r}')
print(f'{flips} symmetric edge changes and {len(tests)-flips} format errors per run')
print(f'{len(tests)*len(commands)} expected rejections')
