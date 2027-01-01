"""Independent F2 polynomial, Z8 phase, lower-bound, and gate checks. No imports from emit.py."""
import os
os.environ['CUDA_VISIBLE_DEVICES'] = ''
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from operator import xor
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
TARGETS = {
    'A8': (8, '013 016 057 124 235 467', {4: 49, 6: 206}),
    'B8': (8, '014 016 023 045 124 157 256 367', {4: 21, 6: 234}),
    'C8': (8, '013 024 056 126 237 457', {4: 35, 6: 220}),
    'D9': (9, '036 057 146 158 238 247 256 346 578', {4: 21, 6: 322, 8: 168}),
    'E10': (10, '016 026 035 038 049 079 127 136 138 157 248 267 279 345 349',
            {4: 15, 6: 360, 8: 648}),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            pos = x.bit_length()
            if pos not in basis:
                basis[pos] = x
                break
            x ^= basis[pos]
    return len(basis)


def monomials(n, degree):
    return [sum(1 << i for i in t) for t in combinations(range(n), degree)]


def slice_ranks(n, triples):
    ranks = {}
    for direction in range(1, 1 << n):
        matrix = [0] * n
        for t in triples:
            for i, j, k in permutations(t):
                if direction >> i & 1:
                    matrix[j] ^= 1 << k
        ranks[direction] = rank(matrix)
    return ranks


def lower_bound(n, ranks, required):
    # Algebraic deductions and their hypotheses are given in README.md.
    require(len(ranks) == (1 << n) - 1 and min(ranks.values()) >= 4, 'contraction floor')
    # At length 20, E[(w-10)^2] >= 5, but only 0 and 20 have squared gap > 4.
    allowed_20 = [w for w in range(21) if w % 4 == 0 and (w in (0, 20) or 6 <= w <= 14)]
    require(allowed_20 == [0, 8, 12, 20], '20 weights')
    size = 1 << n
    require(4 * size + 2 * (100 - 4) < 5 * size, '20 moment contradiction')
    if required == 21:
        return
    require(required == 23, 'unsupported optimum')
    # At length 22, D has size 2^n, weights 0,8,12,16 and <=1 zero coordinate.
    require([w for w in range(6, 17) if w % 4 == 0] == [8, 12, 16], '22 weights')
    low = {v for v, r in ranks.items() if r == 4}
    for active in (21, 22):
        # Four times the second moment times |D|, computed without division.
        lhs = (active + (active - 20) ** 2) * size
        possible = [a for a in range(len(low) + 1) if 4 * (4 * size + 96 + 32 * a) >= lhs]
        if possible:
            require(possible == [len(low)], 'insufficient rank-four count obstruction')
            require(any((u ^ v) in low for u, v in combinations(low, 2)),
                    'missing rank-four additive triple')


def check_form(name, spec):
    n, text, expected = TARGETS[name]
    triples = [list(map(int, t)) for t in text.split()]
    require(spec['n'] == n and spec['triples'] == triples, 'changed cubic target')
    masks = spec['parities']
    cost = 21 if n == 8 else 23
    require(len(masks) == len(set(masks)) == cost, 'parity count')
    require(all(0 < m < 1 << n for m in masks), 'bad parity')
    want = {sum(1 << i for i in t) for t in triples}
    for d in (1, 2, 3):
        for term in monomials(n, d):
            require(sum(m & term == term for m in masks) % 2 == int(term in want),
                    f'wrong signature at {term}')
    ranks = slice_ranks(n, triples)
    require(Counter(ranks.values()) == expected, 'contraction profile')
    lower_bound(n, ranks, cost)
    return n, cost, [4 * (sum(x & t == t for t in want) % 2) for x in range(1 << n)]


def check_ccz(name, terms):
    n = 5 if name == 'ccz5' else 7
    length = int(name[3:])
    require(len(terms) == length, 'CCZ length')
    spaces, cubics = [], []
    total = 0
    for row in terms:
        require(len(row) == 3 and all(0 < m < 1 << n for m in row) and rank(row) == 3,
                'CCZ controls')
        space = {reduce(xor, sub) for k in (1, 2, 3) for sub in combinations(row, k)}
        require(all(len(space & other) <= 1 for other in spaces), 'mergeable pair')
        spaces.append(space)
        # Store the coefficient of monomial M in bit M. x_i^2=x_i means index union.
        poly = 0
        factors = [[1 << i for i in range(n) if x >> i & 1] for x in row]
        for i, j, k in product(*factors):
            poly ^= 1 << (i | j | k)
        total ^= poly
        cubics.append(poly & sum(1 << t for t in monomials(n, 3)))
    require(total == 0 and rank(cubics) == length - 1, 'CCZ polynomial or circuit rank')
    for x in range(1 << n):
        require(sum(all((m & x).bit_count() % 2 for m in row) for row in terms) % 2 == 0,
                'CCZ truth table')
    return n, 7 * length, [0] * (1 << n)


def check_t(name, signed):
    n = 4 if name == 't15' else 6
    length = int(name[1:])
    masks = [abs(m) for m in signed]
    require(len(masks) == len(set(masks)) == length and all(0 < m < 1 << n for m in masks),
            'T support')
    terms = [t for d in (1, 2, 3) for t in monomials(n, d)]
    cols = [sum(1 << t for t in terms if m & t == t) for m in masks]
    require(reduce(xor, cols) == 0 and rank(cols) == length - 1, 'T moment rank')
    for x in range(1 << n):
        require(sum(1 if v > 0 else -1 for v in signed if (abs(v) & x).bit_count() % 2) % 8 == 0,
                'T phase identity')
    return n, length, [0] * (1 << n)


def read_gates(path, n):
    lines = path.read_text().splitlines()
    if path.suffix == '.qc':
        wires = ' '.join(f'q{i}' for i in range(n))
        require(lines[:4] == ['.v ' + wires, '.i ' + wires, '', 'BEGIN'] and lines[-1] == 'END',
                'QC interface')
        names = {'tof': 'cx', 'T': 't', 'T*': 'tdg', 'S': 's', 'S*': 'sdg', 'Z': 'z'}
        for line in lines[4:-1]:
            op, *pins = line.split()
            require(all(re.fullmatch(r'q[0-9]+', p) for p in pins), 'QC pin')
            yield names[op], tuple(int(p[1:]) for p in pins)
    else:
        require(lines[:3] == ['OPENQASM 2.0;', 'include "qelib1.inc";', f'qreg q[{n}];'],
                'QASM interface')
        for line in lines[3:]:
            match = re.fullmatch(r'(cx|s|sdg|z|t|tdg) q\[([0-9]+)\](?:,q\[([0-9]+)\])?;', line)
            require(match is not None, 'QASM operation')
            op, a, b = match.groups()
            yield op, (int(a), int(b)) if b is not None else (int(a),)


def simulate(gates, n, cost, expected):
    counts = Counter(op for op, pins in gates)
    require(counts['t'] + counts['tdg'] == cost, 'gate T count')
    delta = {'s': 2, 'sdg': -2, 'z': 4, 't': 1, 'tdg': -1}
    for op, pins in gates:
        require(len(set(pins)) == len(pins) == (2 if op == 'cx' else 1) and
                all(0 <= i < n for i in pins), 'bad wire or arity')
    for x, target in enumerate(expected):
        value, phase = x, 0
        for op, pins in gates:
            if op == 'cx':
                value ^= (value >> pins[0] & 1) << pins[1]
            elif value >> pins[0] & 1:
                phase += delta[op]
        require(value == x and phase % 8 == target, f'wrong basis output or phase at {x}')
    return counts['cx']


def signed_parities(n, gates):
    rows = [1 << j for j in range(n)]
    labels = []
    for op, pins in gates:
        if op == 'cx':
            rows[pins[1]] ^= rows[pins[0]]
        elif op in ('t', 'tdg'):
            labels.append(rows[pins[0]] * (1 if op == 't' else -1))
    return labels


def no_short_ccz():
    # Every 4-term relation under consideration lies in dimension <=6.
    # Enumerate 3-spaces by reduced column echelon bases.
    cubes = {}
    for pivots in combinations(range(6), 3):
        forbidden = sum(1 << p for p in pivots)
        rows = [[tail | (1 << p) for tail in range(1 << p) if not tail & forbidden]
                for p in pivots]
        for a, b, c in product(*rows):
            plane = {a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}
            cube = 0
            for i, j, k in permutations(range(6), 3):
                if (a >> i) & (b >> j) & (c >> k) & 1:
                    cube ^= 1 << ((1 << i) | (1 << j) | (1 << k))
            cubes[cube] = plane
    require(len(cubes) == 1395, 'Grassmannian size')
    left = 1 << 7
    for right in (1 << 56, 1 << 25):
        require(left ^ right not in cubes, 'unexpected 3-term cycle')
        for third in cubes:
            fourth = left ^ right ^ third
            if fourth in cubes:
                require(any(len(cubes[x] & cubes[y]) > 1
                            for x, y in combinations([left, right, third, fourth], 2)),
                        'unexpected 4-term cycle')


def no_intermediate_t():
    # For affine span dimension 5 the indicator has degree <= 1, for 6 degree <= 2.
    for total in [18, 20, 22]:
        require(total not in (0, 16, 32), 'affine weight')
        w2 = (64 - 2 * total) ** 2
        require(w2 and w2 not in {1 << (6 + r) for r in range(7)}, 'quadratic weight')
    # Larger affine spans, |C| >= 256 and |D| >= 128.
    for length in (18, 20):
        peak = max((w - length // 2) ** 2 for w in range(8, length - 7))
        require(4 * (2 * (length // 2) ** 2 + 254 * peak) < 256 * length,
                'short identity variance')
    require(all(4 * (4 * 128 + 96) < 128 * (k + (k - 20) ** 2) for k in range(23)),
            '22-point variance')


def main():
    no_short_ccz()
    no_intermediate_t()
    data = json.loads((BASE / 'certificates.json').read_text())
    require(set(data['forms']) == set(TARGETS) and set(data['ccz']) == {'ccz5', 'ccz19', 'ccz23'}
            and set(data['t']) == {'t15', 't23'}, 'missing witnesses')
    for key, checker in [('forms', check_form), ('ccz', check_ccz), ('t', check_t)]:
        for name, record in data[key].items():
            n, cost, phase = checker(name, record)
            qc, qasm = [BASE / 'circuits' / (name + '.' + ext) for ext in ['qc', 'qasm']]
            gates = list(read_gates(qc, n))
            require(gates == list(read_gates(qasm, n)), 'QC/QASM mismatch')
            cnots = simulate(gates, n, cost, phase)
            labels = signed_parities(n, gates)
            if key == 'forms':
                require(labels == record['parities'], 'cubic parity mismatch')
            elif key == 't':
                require(labels == record, 'signed support mismatch')
            elif key == 'ccz':
                for pos, (a, b, c) in enumerate(record):
                    group = labels[7 * pos:7 * (pos + 1)]
                    require(group[:3] == [a, b, c], 'CCZ input labels')
                    for x in range(1 << n):
                        phase_in = sum((1 if m > 0 else -1) for m in group
                                       if (abs(m) & x).bit_count() & 1)
                        want = 4 * all((x & m).bit_count() & 1 for m in (a, b, c))
                        require(phase_in % 8 == want, 'incorrect CCZ expansion')
            hashes = ' '.join(sha256(p.read_bytes()).hexdigest() for p in (qc, qasm))
            print(f'{name} wires={n} T={cost} CX={cnots} exact={len(phase)} inputs SHA256 {hashes}')
    corrupted = dict(data['forms']['A8'], triples=data['forms']['A8']['triples'][:-1])
    try:
        check_form('A8', corrupted)
    except ValueError as error:
        require(str(error) == 'changed cubic target', 'unexpected corruption reason')
    else:
        raise ValueError('accepted removed cubic term')
    print('PASS algebra: 5 optima, 5 irreducible cycles, dropped cubic rejected')


if __name__ == '__main__':
    main()
