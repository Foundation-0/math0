"""Check sorted tuples by explicit set difference."""
from itertools import combinations
from math import comb
from hashlib import sha256
from json import load
from pathlib import Path
from sys import argv


def verify(filename, row):
    n, width, degree, expected = map(int, filename.stem.split('_'))
    if [n, width, degree, expected] != [row['v'], row['k'], row['t'], row['b']]:
        raise RuntimeError('wrong parameters')
    payload = filename.read_bytes()
    records = payload.decode('ascii').split('\n')
    if records.pop() or len(records) != expected:
        raise RuntimeError('bad length')
    universe = tuple(range(n))
    todo = set(combinations(universe, degree))
    total = comb(n, degree)
    if len(todo) != total or row['subsets'] != total:
        raise RuntimeError('bad universe')
    seen = set()
    for record in records:
        block = tuple(int(s) for s in record.split())
        if len(block) != width or tuple(sorted(set(block))) != block:
            raise RuntimeError('wrong cardinality or order')
        if block[0] < 0 or block[-1] >= n or block in seen:
            raise RuntimeError('repeated block or point out of range')
        seen.add(block)
        todo.difference_update(combinations(block, degree))
    if todo:
        raise RuntimeError('missing ' + str(min(todo)))
    if len(seen) != expected or sha256(payload).hexdigest() != row['sha256']:
        raise RuntimeError('changed certificate')
    print(n, width, degree, expected, total, 'OK')


root = Path(__file__).resolve().parent
with (root / 'sources.json').open(encoding='utf8') as stream:
    catalogue = load(stream)['designs']
if argv[1:]:
    inputs = list(map(Path, argv[1:]))
else:
    inputs = sorted((root / 'blocks').glob('*'))
    if not inputs or [f.name for f in inputs] != sorted(d['file'] for d in catalogue):
        raise RuntimeError('inventory mismatch')
for src in inputs:
    match, = [d for d in catalogue if d['file'] == src.name]
    verify(src, match)
