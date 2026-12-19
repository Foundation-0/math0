"""Rebuild the integer witness and compare two all-shift scans."""
from array import array
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import lzma
import sys

HERE = Path(__file__).resolve().parent
N = 7012352
D = 2**53
SCALE = (N // 2) * D**2
PARENT = (108335997260103009388467743579042406793, 1116174)
PARENT_DIGEST = '2a27c99792f4c5c5f230dc9797959133a0e9cc620ee79e974a923e2bc36bda2d'
FINAL = (108335997260102918662185122852675529149, -726642)
DIGEST = 'f91931a694ae53cdf4f02fc85144e3266afd0b4d189bc2cb4ac091035c2e8f9b'
CEILING = '0.380854886788634912'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def apply(heights, lines):
    updates = {}
    for line in lines:
        index, change = map(int, line.split())
        require(0 <= index < len(heights), 'index')
        require(index not in updates, 'duplicate')
        require(change != 0, 'empty change')
        require(0 <= heights[index] + change <= D, 'range')
        updates[index] = change
    require(len(updates) > 0 and sum(updates.values()) == 0, 'balance')
    for i, delta in updates.items():
        heights[i] += delta
    return len(updates)


def ceiling(peak):
    digits = -(-peak * 10**18 // SCALE)
    return f'{digits // 10**18}.{digits % 10**18:018d}'


def confirm(peak, lag, count, second, expected):
    require((peak, lag) == expected, 'wrong peak or lag')
    require(0 < second < peak <= SCALE and count == 1, 'not unique')


def compare(directory, heights, digest, expected):
    require(len(heights) == N and sha256(heights).hexdigest() == digest, 'digest')
    path = directory / 'heights.bin'
    path.write_bytes(heights)
    report = run([directory / 'scan', path], capture_output=True, check=True)
    peak, lag, count, second = map(int, report.stdout.split())
    confirm(peak, lag, count, second, expected)
    result = run([directory / 'ntt', path, str(peak), str(lag)],
                 check=True, capture_output=True, text=True)
    fields = dict(pair.split('=') for pair in result.stdout.split())
    require(int(fields['shifts']) == 2*N-1 and fields['direct'] == 'ok', 'scan')
    require(int(fields['runner_up']) == second, 'runner-up')
    confirm(*(int(fields[k]) for k in ('max', 'lag', 'count', 'runner_up')), expected)
    print(digest, result.stdout.strip())
    print('Exact overlap', Fraction(peak, SCALE), 'ceiling', ceiling(peak))


def controls(directory, heights):
    # Exercise each parser independently of the SHA-256 checks.
    rejected = 0
    for lines, reason in [
        (['-1 1', '1 -1'], 'index'),
        (['4 1', '1 -1'], 'index'),
        (['0 1', '0 -1'], 'duplicate'),
        (['1 0'], 'empty change'),
        (['0 -1', '1 1'], 'range'),
        (['1 -1', '3 1'], 'range'),
        (['1 5', '2 -6'], 'balance'),
        ([], 'balance'),
    ]:
        try:
            apply([0, D//2, D//2, D], lines)
        except ValueError as exc:
            require(str(exc) == reason, 'wrong rejection')
            rejected += 1
    peak, lag = FINAL
    for claim in [(peak-1, lag, 1, 1), (peak, -lag, 1, 1),
                  (peak, lag, 2, 1), (peak, lag, 1, peak)]:
        try:
            confirm(*claim, FINAL)
        except ValueError:
            rejected += 1
    path = directory / 'heights.bin'
    for label, offset, data, length in [
        ('short', 0, b'', 8*N-1),
        ('long', 8*N, b'X', 8*N+1),
        ('range', 0, (D+1).to_bytes(8, 'little'), 8*N),
        ('mass', 0, (heights[0] ^ 1).to_bytes(8, 'little'), 8*N),
    ]:
        path.write_bytes(heights)
        with path.open('r+b') as out:
            out.seek(offset)
            out.write(data)
            out.truncate(length)
        for program, args in [('scan', []), ('ntt', [str(peak), str(lag)])]:
            test = run([directory / program, path, *args], capture_output=True)
            require(test.returncode == 1, (program, label))
            rejected += 1
    require(rejected == 20, 'control count')
    print('Rejected 20/20 negative controls.')


def main():
    require(len(sys.argv) <= 2, 'usage: verify.py [output.bin]')
    h = array('Q')
    require(sys.byteorder == 'little' and h.itemsize == 8, 'use little-endian uint64')
    h.frombytes(lzma.decompress((HERE / 'parent.bin.xz').read_bytes()))
    with TemporaryDirectory() as temp:
        folder = Path(temp)
        run(['cc', '-std=c11', '-O3', HERE / 'scan.c', '-lgmp', '-o', folder / 'scan'],
            check=True)
        run(['c++', '-std=c++17', '-O3', '-pthread', HERE / 'ntt.cpp',
             '-o', folder / 'ntt'], check=True)
        compare(folder, h, PARENT_DIGEST, PARENT)
        with lzma.open(HERE / 'changes.txt.xz', 'rt', encoding='ascii') as changes:
            size = apply(h, changes)
        print('Changed heights', size)
        compare(folder, h, DIGEST, FINAL)
        require(ceiling(PARENT[0]) == '0.380854886788635231', 'old bound')
        require(ceiling(FINAL[0]) == CEILING, 'new bound')
        require(Fraction(FINAL[0], SCALE) < Fraction(CEILING)
                < Fraction(PARENT[0], SCALE), 'no strict gain')
        print('Decrease', Fraction(PARENT[0] - FINAL[0], SCALE))
        controls(folder, h)
        if len(sys.argv) == 2:
            with Path(sys.argv[1]).open('xb') as output:
                h.tofile(output)


if __name__ == '__main__':
    main()
