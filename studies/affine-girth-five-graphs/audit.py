"""Rebuild the graphs and test three independent programs against one file format."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
MODES = [('-I', '-B'), ('-I', '-O', '-B'), ('-I', '-B', '-W', 'error')]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_proof_input(text, n, m, data):
    section = text.split(f'namespace N{n}\n')[1].split(f'end N{n}\n')[0]
    word = int(re.search(r'def graph : Nat := (0x[0-9a-f]+)', section)[1], 16)
    require(f'theorem bound : Witness graph {n} {m} :=' in section, 'statement')
    require('#print axioms bound' in section, 'axiom report')
    rows = []
    ports = []
    for _ in range(n):
        degree = word % 256
        require(degree <= 16, 'port overflow')
        word >>= 8
        items = [(word >> (16*i)) % 65536 for i in range(degree)]
        rows.append([x % 256 for x in items])
        ports.append([x // 256 for x in items])
        require(word % 2**256 < 2**(16*degree), 'unused bits')
        word >>= 256
    require(word == 0, 'trailing row')
    parts = [f'{n} {m}\n']
    for i, row in enumerate(rows):
        require(row == sorted(set(row)), 'row not canonical')
        for p, j in enumerate(row):
            q = ports[i][p]
            require(j != i and rows[j][q] == i and ports[j][q] == p, 'reverse port')
            if i < j:
                parts.append(f'{i} {j}\n')
    require(data == ''.join(parts).encode(), 'proof and edge list disagree')


def damage(file, folder):
    lines = file.read_text().splitlines()
    n, m = map(int, lines[0].split())
    edges = [tuple(map(int, x.split())) for x in lines[1:]]
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    def insert(label, edge, omit=None):
        altered = edges.copy()
        if omit is not None:
            altered.remove(omit)
        altered.append(edge)
        altered.sort()
        path = folder / f'{n}-{label}'
        path.write_text(f'{n} {len(altered)}\n' + ''.join(f'{u} {v}\n' for u, v in altered))
        return path

    # The header matches the damaged file. Also make substitutions with
    # unchanged edge counts, preserving the short path used to close the cycle.
    b, c, d = next((b, c, d) for b in sorted(adj[0])
                   for c in sorted(adj[b] - {0}) for d in sorted(adj[c] - {b})
                   if d not in adj[0] and not (adj[d] & adj[0]))
    require(d not in adj[0] and not (adj[d] & adj[0]), 'expected distance three')
    spare = next(e for e in edges if set(e).isdisjoint({0, b, c, d}))
    for name, endpoint in [('triangle', c), ('square', d)]:
        yield insert(name, (0, endpoint))
        yield insert(name+'-swap', (0, endpoint), spare)
    yield insert('duplicate', edges[0])
    yield insert('loop', (0, 0))
    yield insert('range', (0, n))
    truncated = folder / f'{n}-short'
    truncated.write_text('\n'.join(lines[:-1])+'\n')
    yield truncated


def main(folder):
    os.chdir(BASE)
    env = dict(os.environ, TMPDIR=str(folder), OMP_NUM_THREADS='2', CUDA_VISIBLE_DEVICES='')
    for program in ('walks', 'replay'):
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra',
                        program+'.cpp', '-o', folder/program], check=True, env=env)
    outcome = subprocess.run([folder/'replay', 'masks.txt', folder], check=True,
                             capture_output=True, text=True, env=env)
    records = json.loads(Path('baselines.json').read_text())
    sources = json.loads(Path('sources.json').read_text())['sources']
    ae = json.loads(subprocess.check_output([sys.executable, '-I', '-B', 'ae_compare.py']))
    require(ae == json.loads(Path('ae_comparisons.json').read_text()), 'AlphaEvolve comparators')
    nearby = {n: (count, score, plus, minus) for n, count, score, plus, minus in
              (map(int, line.split()) for line in Path('checks/nearby.txt').read_text().splitlines())}
    require({str(n): v[0] for n, v in nearby.items() if v[0]} == records['archive_input_counts'],
            'archive entry totals')
    lean = Path('lean/Girth.lean').read_text()
    require([r['n'] for r in records['rows']] == list(range(186, 221)), 'orders')
    require(lean.count('theorem bound :') == len(records['rows']), 'proof count')
    valid, invalid, expected = [], [], []
    comparisons = []
    for row in records['rows']:
        n, m = row['n'], row['edges']
        current = Path('graphs')/f'{n}.edges'
        content = current.read_bytes()
        require(sha256(content).hexdigest() == row['sha256'], 'digest')
        require(content == (folder/current.name).read_bytes(), 'reconstruction')
        check_proof_input(lean, n, m, content)
        require(row['previous'].keys() <= sources.keys(), 'missing source')
        house = max((a['m'] for a in sources['House']['matches'] if a['n'] == n), default=None)
        require(house == row['previous'].get('House'), 'catalogue maximum')
        _, listed, plus, minus = nearby.get(n, (0, 0, 0, 0))
        require(m > max(listed, plus, minus), 'adjacent order test')
        require((plus or None) == row['best_by_adding_one'] and
                (minus or None) == row['best_by_deleting_one'], 'comparison table')
        old = max(row['previous'].values(), default=None)
        require(old == row['direct_max'], 'previous count')
        require(row['gain_over_direct'] == (None if old is None else m-old), 'margin')
        require((old is None) == (n > 210), 'coverage')
        a = ae[str(n)]
        require(a['edges'] == row['ae_derived'], 'AlphaEvolve count')
        candidates = [(a['edges'], 'AlphaEvolve '+a['operation'])]
        if old is not None:
            candidates.append((old, 'direct'))
        for k in ('bong_with_attachment', 'best_by_adding_one', 'best_by_deleting_one'):
            if row[k] is not None:
                candidates.append((row[k], k))
        require(max(candidates) == (row['checked_comparator'], row['comparator_source']), 'combined comparator')
        require(m-row['checked_comparator'] == row['gain_over_checked_comparator'], 'combined margin')
        for v, k in ((226, 13), (203, 12)):
            if n <= v:
                cap = v*k//2 - (v-n)*k + records['small_exact'][v-n]
                require(m > cap == row[f'induced_cap_{v}'], 'deletion comparison')
        if n >= 210:
            require(m > row['bong_with_attachment'] == 1298 + records['small_exact'][n-208],
                    'attachment comparison')
        require(row['cross_edges'] + row['internal_edges'] == m, 'edge split')
        comparisons.append(f"{n} {m} {row['gain_over_best_restriction']} "
                           f"{row['gain_over_fixed_pattern']}")
        valid.append(current)
        invalid.extend(damage(current, folder))
        expected.append(' '.join(str(row[k]) for k in
                        ('n', 'edges', 'girth', 'minimum_degree', 'maximum_degree', 'pentagons')))
    require(Path('checks/counts.txt').read_text().splitlines() == expected, 'count table')
    require(outcome.stdout.splitlines() == comparisons, 'internal pattern comparison')
    require(valid == sorted(Path('graphs').iterdir()), 'unexpected graph')
    print(f'Mask reconstruction, proof inputs and comparisons agree for {len(valid)} graphs.')
    programs = [[folder/'walks']]
    programs.extend([sys.executable, *mode, script+'.py']
                    for script in ['layers', 'paths'] for mode in MODES)
    for command in programs:
        label = ' '.join(command[1:]) if len(command) > 1 else 'walks'
        for files, target, status in ((valid, expected, 0), (invalid, ['REJECT']*len(invalid), 1)):
            result = subprocess.run(command+files, capture_output=True, text=True, env=env)
            require(result.returncode == status and result.stdout.splitlines() == target
                    and not result.stderr, f'{label} parity failure {result.stderr[:240]}')
        print(f'{label} verified {len(valid)} and rejected {len(invalid)}.')
    print('Edges', sum(r['edges'] for r in records['rows']))
    print('Pentagons', sum(r['pentagons'] for r in records['rows']))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=BASE) as temporary:
        main(Path(temporary))
