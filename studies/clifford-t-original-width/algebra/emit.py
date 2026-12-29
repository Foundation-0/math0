"""Emit explicit primitive gates for each algebra witness, independently of the checker."""
import os
os.environ['CUDA_VISIBLE_DEVICES'] = ''
from itertools import combinations
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def gadget(mask, reverse=False):
    wires = [j for j in range(mask.bit_length()) if mask >> j & 1]
    pivot = wires.pop()
    compute = [('cx', j, pivot) for j in wires]
    return compute + [('tdg' if reverse else 't', pivot)] + compute[::-1]


def cubic(record):
    n = record['n']
    masks = record['parities']
    out = [g for m in masks for g in gadget(m)]
    for j in range(n):
        linear = sum(m >> j & 1 for m in masks)
        phase = {0: None, 2: 'sdg', 4: 'z', 6: 's'}[linear % 8]
        if phase:
            out.append((phase, j))
    for i, j in combinations(range(n), 2):
        pair = sum((m >> i & 1) * (m >> j & 1) for m in masks)
        if pair % 4 == 2:
            # S(x) S(y) S^dagger(x xor y) is CZ(x,y).
            out.extend([('s', i), ('s', j), ('cx', i, j), ('sdg', j), ('cx', i, j)])
    return out


def write(name, n, gates):
    target = BASE / 'circuits'
    target.mkdir(exist_ok=True)
    wires = ' '.join(f'q{i}' for i in range(n))
    qc = ['.v ' + wires, '.i ' + wires, '', 'BEGIN']
    qasm = ['OPENQASM 2.0;', 'include "qelib1.inc";', f'qreg q[{n}];']
    table = {'cx': 'tof', 't': 'T', 'tdg': 'T*', 's': 'S', 'sdg': 'S*', 'z': 'Z'}
    for op, *pins in gates:
        qc.append(' '.join([table[op], *(f'q{j}' for j in pins)]))
        qasm.append(op + ' ' + ','.join(f'q[{j}]' for j in pins) + ';')
    (target / f'{name}.qc').write_text('\n'.join(qc + ['END', '']))
    (target / f'{name}.qasm').write_text('\n'.join(qasm + ['']))


def main():
    data = json.loads((BASE / 'certificates.json').read_text())
    for name, record in data['forms'].items():
        write(name, record['n'], cubic(record))
    for name, cycle in data['ccz'].items():
        gates = []
        for a, b, c in cycle:
            for m in (a, b, c, a ^ b ^ c):
                gates.extend(gadget(m))
            for m in (a ^ b, b ^ c, c ^ a):
                gates.extend(gadget(m, True))
        write(name, max(max(term) for term in cycle).bit_length(), gates)
    for name, masks in data['t'].items():
        write(name, max(map(abs, masks)).bit_length(),
              [g for m in masks for g in gadget(abs(m), m < 0)])


if __name__ == '__main__':
    main()
