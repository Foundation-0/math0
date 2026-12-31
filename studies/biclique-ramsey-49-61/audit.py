"""Run each verifier as a separate process. No verifier imports the others."""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODES = [('-I', '-B'), ('-I', '-O', '-B'), ('-I', '-B', '-W', 'error')]


def corrupt(small, large):
    # Six symmetric, single-edge changes. Each one introduces a forbidden subgraph.
    for side, n in [(0, 49), (1, 61)]:
        for u, v in [(0, 1), (0, 3), (1, 2)]:
            pair = [small, large]
            data = bytearray(pair[side])
            data[u*(n+1)+v] ^= 1
            data[v*(n+1)+u] ^= 1
            pair[side] = bytes(data)
            yield True, pair
    yield False, (small[0:1] + b'0' + small[2:], large)
    yield False, (small, b'1' + large[1:])
    yield False, (small[:1] + b'2' + small[2:], large)
    yield False, (small, large[:-1])
    yield False, (small + b'\n', large)
    yield False, (small, large.replace(b'\n', b'\r\n'))


def run():
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        base = Path(work)
        env = dict(os.environ, TMPDIR=work)
        exe = base / 'verify'
        subprocess.run(['g++', '-std=c++17', '-O3', ROOT / 'check.cpp', '-o', exe],
                       env=env, check=True)
        jobs = [([exe], b'forbidden biclique')]
        for mode in MODES:
            for file, err in [('intersect.py', b'forbidden biclique'),
                              ('incidences.py', b'too many right vertices')]:
                jobs.append((['python3', *mode, ROOT / file], err))
        original = (ROOT / 'p49.txt', ROOT / 'p61.txt')
        expected = (ROOT / 'histograms.txt').read_bytes()
        variants = list(corrupt(*(p.read_bytes() for p in original)))
        if len(variants) != 12 or sum(int(f) for f, _ in variants) != 6:
            raise RuntimeError('missing test cases')
        changed = (base / 'small', base / 'large')
        for args, message in jobs:
            name = ' '.join(Path(str(s)).name for s in args)
            good = subprocess.run([*args, *original], env=env, capture_output=True)
            if good.returncode or good.stdout != expected or good.stderr:
                raise RuntimeError((name, good.returncode, good.stdout, good.stderr))
            for number, (semantic, payload) in enumerate(variants, 1):
                for target, content in zip(changed, payload):
                    target.write_bytes(content)
                bad = subprocess.run([*args, *changed], env=env, capture_output=True)
                if bad.returncode != 1 or not bad.stderr or (semantic and message not in bad.stderr):
                    raise RuntimeError((name, number, bad.returncode, bad.stderr))
            print(name, 'matched, 12/12 rejected', flush=True)
        print('7 matching outputs, 84 rejections')


if __name__ == '__main__':
    run()
