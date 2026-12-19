"""Recompute both sides, compare the complete outputs and test deliberate faults."""
import ast
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from runpy import run_path
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
STUDIES = ('orbit', 'peak', 'paley', 'three', 'four')


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def run(name):
    flags = ['-I', '-B']
    if sys.flags.optimize:
        flags.append('-O')
    if 'error' in sys.warnoptions:
        flags.extend(['-W', 'error'])
    path = HERE / (name + '.py')
    return subprocess.check_output([sys.executable, *flags, str(path)])


def audit():
    for path in HERE.glob('*.py'):
        tree = ast.parse(path.read_text(encoding='utf-8'))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), path.name)
            if isinstance(node, ast.Constant):
                require(not isinstance(node.value, (float, complex)), path.name)


def controls(reports):
    # One derivative equation alone and the relaxation allowing one.
    def sigma(seq):
        return sum(Q(1, n) for n in seq)

    def prime(x):
        return x > 1 and all(x % p for p in range(2, isqrt(x)+1))

    def hits(P, R):
        a, b = prod(P), prod(R)
        return [all(map(prime, P+R)), a*sigma(P) == b, b*sigma(R) == a]

    require(hits([2, 3], [5]) == [True, True, False], 'one direction')
    require(hits([2, 3], [1, 5]) == [False, True, True], 'unit')
    require(hits([2, 3], [5, 7]) == [True, False, False], 'matched size')
    # Structural tests on the exceptional family and on both square filters.
    D = [0, 0]
    both = []
    for n in range(2, 10001):
        p = next((q for q in range(2, isqrt(n)+1) if n % q == 0), n)
        D.append(n//p + p*D[n//p])
        a, b = D[n]+2*n, D[n]-2*n
        if b < 0 or isqrt(b)**2 != b or isqrt(a)**2 != a:
            continue
        u, v = (isqrt(a)+isqrt(b))//2, (isqrt(a)-isqrt(b))//2
        g = gcd(u, v)
        A, B = u//g, v//g
        require(g*g*A*B == n and gcd(A, B) == 1, 'square split')
        require(Q(B-D[A], A)+Q(A-D[B], B) == Q(2*D[g], g), 'shift sum')
        both.append(n)
    for p in (2, 3):
        m = p**(2*p)
        for q in (2, 3, 5, 7, 11, 13):
            require(D[m*q]-2*m*q == m, 'exceptional slope')
    require(32 in both and 48 not in both, 'two versus one square')
    # Every minimax peak codebook simultaneously minimises the quartic cost.
    peak = reports['peak']
    require(peak['pool'] == 148 and len(peak['frames']) == 4, 'peak census')
    require(peak['edge_rows'] == [11998, 31604, 33908, 53726], 'active rows')
    signatures = []
    for frame in peak['frames']:
        signatures.append(len({x ^ y for x, y in combinations(frame, 2)}))
        require(set(peak['edge_rows']) <= set(frame), 'missing active row')
        for mask in frame:
            a = [1-2*(mask >> j & 1) for j in range(16)]
            square = [sum(a[i]*a[k-i] for i in range(16) if 0 <= k-i < 16)
                      for k in range(31)]
            require(sum(x*x for x in square) == 336, 'fourth moment')
    require(signatures == [27, 15, 15, 27], 'peak classes')
    # A rational cosine witnesses the strict lower endpoint.
    x = Q(-866897, 10**6)
    a, b, value = Q(1), x, 16
    for c in (-1, 0, 3, 0, -1, 0, 3, 0, 1, 0, -3, 0, -3, 0, 1):
        value += 2*c*b
        a, b = b, 2*x*b-a
    require(31591075 < value*10**6 < 31591076, 'cosine sample')
    # Exercise ties and exact multiples in the Euclidean comparison.
    separates = run_path(str(HERE/'three.py'))['separates']
    for m in range(2, 33):
        for a in range(-m, m+1):
            gap = m
            for z in range(1, m+1):
                gap = min(gap, a*z % m, -a*z % m)
                require(not separates(a, m, z, 0, gap), 'gap endpoint')
                require(gap == 0 or separates(a, m, z, 0, gap-1), 'gap predecessor')
    rows = reports['orbit']['classes']
    for code in ('three', 'four'):
        require(reports[code]['minimum'] == (213 if code == 'three' else 70),
                'cardinality statement')
    require(len(reports['four']['cases']) == 16, 'four-prime coverage')
    require(len(reports['three']['cases']) == 6, 'three-prime coverage')
    require([entry['q'] for entry in rows] == [15, 27, 45, 78, 57], 'class labels')
    for record in rows:
        frame = record['orbit_witness']
        if record['q'] in (15, 27):
            require(all(sum(((16-j) - 2*((x ^ (x >> j)) &
                    ((1 << (16-j))-1)).bit_count())**2 for j in range(1, 16)) == 40
                        for x in frame), 'seed energies')
    require([min(rows[i]['original']) for i in (0, 3)] == [248, 120], 'fixed rows')
    require(reports['orbit']['controls'] == dict(barker13=6, random16=120, rs16=40),
            'comparison words')
    for data in reports['paley'].values():
        energy = min(row[0] for row in data['rows'])
        lower = max(row[3] for row in data['rows'])
        size = data['order']
        require(lower**2*(size**2+2*energy) > 10**8 * size**2, 'mean bound')
    return {'simultaneous_square_inputs_through_10000': both,
            'peak_signatures': signatures, 'best_row_merit_ratio': str(Q(248, 120)),
            'one_direction': hits([2, 3], [5]), 'with_unit': hits([2, 3], [1, 5]),
            'matched_size': hits([2, 3], [5, 7])}


def mutants():
    # Each edit runs on a fresh in-memory copy. Only a changed value or
    # a named mathematical check may kill a mutant. Syntax errors propagate.
    cases = [
        ('orbit', '2 * (((word', '1 * (((word', 'controls()', 'correlation scale'),
        ('orbit', '0b0000011001010', '0b0000011001000', 'controls()', 'Barker sign'),
        ('orbit', '(23, 46, 75)', '(23, 46, 74)', 'signature(representatives()[3])', 'basis row'),
        ('orbit', '255 ^ x', '254 ^ x', 'signature(representatives()[0])', 'half signs'),
        ('peak', '16-j-2*', '16-j-1*', 'ac(11998)', 'lag count'),
        ('peak', '4*(b[i-1]', '3*(b[i-1]', 'below(SPECIAL, HIGH)', 'Chebyshev recurrence'),
        ('peak', '== 8) for j', '== 7) for j', 'list(frames(witness))', 'orthogonality'),
        ('paley', 'k*k % p', 'k % p', 'paley(19)', 'character'),
        ('paley', "'+----'", "'+---+'", 'williamson(5)', 'circulant sign'),
        ('paley', '6*n*E', '5*n*E', 'describe(paley(19))', 'sixth moment'),
        ('three', 'a % b, b', 'a % b, b+1', 'gap_checks()', 'modulus'),
        ('three', 'current <= z', 'current < z', 'gap_checks()', 'convergent endpoint'),
        ('three', 'large > limit', 'large >= limit', 'gap_checks()', 'strict remainder'),
        ('four', 'largest + 2', 'largest + 1', 'constant(Q(8, 13))', 'separation'),
        ('four', 'p*r + 2*(p+r)', 'p*r + (p+r)', 'cores(primes(3100))', 'derivative'),
        ('four', 'd*u % q', 'd % q', 'cores(primes(3100))', 'excluded primes'),
    ]
    killed = []
    for name, old, new, probe, label in cases:
        src = (HERE / (name+'.py')).read_text(encoding='utf-8')
        require(old in src, ('stale mutation', label))

        def evaluate(code):
            env = {'__name__': 'test', 'witness': WITNESS}
            exec(compile(code, name+'.py', 'exec'), env)
            env['gap_checks'] = lambda: [
                env['separates'](a, b, z, j, m) for a in range(1, 6)
                for b in range(6, 15) for z in range(1, 6)
                for j in (0, 1) for m in range(5)]
            return eval(probe, env)

        original = evaluate(src)
        try:
            changed = evaluate(src.replace(old, new, 1))
        except AssertionError:
            killed.append(label)
        else:
            require(changed != original, ('survived', label))
            killed.append(label)
    return killed


WITNESS = [4792, 7442, 8494, 11998, 18248, 18658, 29828, 31604,
           33908, 35716, 47074, 47176, 53726, 56878, 57874, 60856]


def main():
    audit()
    names = [key+suffix for key in STUDIES for suffix in ('', '_oracle')]
    with ThreadPoolExecutor(max_workers=6) as workers:
        raw = dict(zip(names, workers.map(run, names)))
    for key in STUDIES:
        require(raw[key] == raw[key+'_oracle'], ('oracle mismatch', key))
    reports = {key: json.loads(raw[key]) for key in STUDIES}
    result = dict(reports=reports, controls=controls(reports), rejected=mutants(),
                  digests={key: sha256(raw[key]).hexdigest() for key in STUDIES})
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
