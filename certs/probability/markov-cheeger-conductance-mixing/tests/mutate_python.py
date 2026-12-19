"""Compile one source change at a time. Never write to a certificate or source."""

from fractions import Fraction as F
import json
import struct


def ensure(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def read(path):
    with open(path, 'rb') as stream:
        return stream.read()


def load(path, before=None, after=None):
    source = read(path).decode()
    if before is not None:
        ensure(source.count(before) == 1 and before != after, 'bad anchor ' + before)
        source = source.replace(before, after)
    namespace = {'__name__': 'under_test'}
    exec(compile(source, path, 'exec'), namespace)
    return namespace


def rejects(call, reason):
    try:
        call()
    except ValueError as exc:
        ensure(type(exc) is ValueError and str(exc) == reason, f'{exc} != {reason}')
    else:
        raise RuntimeError('missed rejection: ' + reason)


def inject(path, witness, reference, changes):
    """None means the mutation must finish and produce a different answer."""
    ensure(witness(load(path)) == reference, 'unmodified control ' + path)
    for before, after, reason in changes:
        mutant = load(path, before, after)
        if reason is None:
            ensure(witness(mutant) != reference, 'survived: ' + before)
        else:
            rejects(lambda: witness(mutant), reason)
    return len(changes)


def source_tests(oracle, graphs, examples, table):
    records = {r['name']: r for r in graphs}
    rows = {name: r['neighbours'] for name, r in records.items()}

    def graph(name, changes):
        def compute(module):
            result, _ = module['certify'](name, rows[name])
            return oracle['encode'](result)
        return inject('oracle.py', compute, oracle['encode'](records[name]), changes)

    count = inject('oracle.py', lambda m: dict(m['graphs']()), rows, [
        ('[(m - 1, m)]', '[(0, m)]', None),
        ('(i+2) % 5 + 5', '(i+1) % 5 + 5', None),
    ])
    count += graph('B3', [
        ('for column in zip(*P)]', 'for column in P]', 'stationarity'),
        ('[[p*x for x in row]', '[[x for x in row]', 'detailed balance'),
        ('P[i][j]**2/pi[j]', 'P[i][j]**2/pi[i]', 'symmetric similarity'),
        ('(i == j))/2', '(i == j))/3', 'probability law'),
        ('for j in n) / 2', 'for j in n) / 3', 'Dirichlet identity on a connected chain'),
        ('(f[i] - mean)**2', '(f[i] - mean)**4', 'cut identity'),
        ('neighbours & ~mask', 'neighbours & mask', 'cut identity'),
        ('ties += 1', 'ties += 2', None),
        ('1 - sum(lower)', '1 - max(lower)', None),
        ('m*(m-1) + 1', 'm*(m-1) + 2', 'bridge conductance'),
        ('lazy, 2*volume', 'lazy, volume', 'one-way bridge flux'),
        ('"mixing_lower": t+1', '"mixing_lower": t', None),
        ('"lazy_gap": [str(t / 2)', '"lazy_gap": [str(t / 4)', None),
        ('str(2 / t)', 'str(1 / t)', None),
    ])
    count += graph('K4', [
        ('2 * vol <= total', '2 * vol < total', None),
        ('z) == 0 for layer in layers)', 'z) == 0 for layer in layers[:1])',
         'incomplete spectrum'),
        ('x - d)\n                for x', 'x + d)\n                for x',
         'lazy characteristic polynomial'),
        ('rayleigh <= 2 * phi', 'rayleigh <= phi', 'Cheeger and cut Rayleigh bounds'),
    ])
    count += graph('C4', [
        ('signs[i] != signs[j]', 'signs[i] == signs[j]', 'periodicity'),
        ('== -signs[i]', '== signs[i]', 'parity mode'),
        ('min(plain) >=', 'min(plain) >', 'periodic TV obstruction'),
    ])
    count += graph('C5', [
        ('B[i][i] += c', 'B[i][i] -= c', 'Cayley–Hamilton residual'),
        ('a != b for a, b', 'a == b for a, b', 'Sturm count'),
        ('F(1, 1 << 48)', 'F(1, 1 << 24)', None),
        ('1 - hi, 1 - lo', '1 - lo, 1 - hi', 'Cheeger and cut Rayleigh bounds'),
        ('str(1 / t) for t in reversed(gap)', 'str(1 / t) for t in gap', None),
    ])
    count += inject('oracle.py', lambda m: oracle['encode'](m['examples']()),
                    oracle['encode'](examples), [
        ('- Q[(i+1) % 3][i]', '- Q[i][(i+1) % 3]', 'directed current'),
        ('(-b, a-b)', '(-b, a+b)', 'complex eigenpair'),
        ('mu[3] -= pi[3]', 'mu[2] -= pi[3]', 'one-step equality'),
        ('zip(mu, nu)) / 2', 'zip(mu, nu)) / 3', None),
        ('q % 2', 'q % 2 == 0', 'ties to even and exponent carry'),
        ('bit_length() - 24', 'bit_length() - 23', 'input precision'),
        ('c = b + u', 'c = b - u', 'exact cut ranking'),
        ('_binary32(x + _binary32(y + z))', '_binary32(_binary32(x + y) + z)', 'addition order'),
        ('acc + rnd(x * y)', 'acc + x * y', 'lost row normalisation'),
    ])

    count += inject('oracle.py', lambda m: m['rounding_words'](examples['binary32']),
                    table[-39*4:], [
        ('exponent + 127', 'exponent + 126', None),
        ('+ step["binary32_exit"]', '+ step["binary32_mass"]', None),
    ])

    # Use the digest-bound bytes for one irregular graph with half-volume ties.
    offset = 8
    for i, record in enumerate(graphs):
        n = len(record['neighbours'])
        identity = i, n, (1 << n) - 2
        ensure(struct.unpack_from('<3I', table, offset) == identity, 'batch header')
        offset += 12
        if record['name'] == 'B3':
            break
        offset += 40 * identity[2]
    subsets = oracle['cuts'](rows['B3'])[0]
    expected = table[offset:offset + 40 * len(subsets)]
    count += inject('oracle.py', lambda m: m['batch'](rows['B3'], records['B3'], subsets),
                    expected, [
        ('"<10i"', '">10i"', None),
        ('pack(v, b, spread', 'pack(b, v, spread', None),
        ('v*(W-v)', 'v*(W+v)', 'Rayleigh tests'),
        ('phi.denominator*b -', 'phi.denominator*b +', None),
        ('W*incoming - v*d', 'W*incoming + v*d', 'conditional TV bound'),
        ('incoming + d*bits[i]', 'incoming - d*bits[i]', 'conditional TV bound'),
        ('(f[i]-f[j])**2', '(f[i]+f[j])**2', None),
        ('- mean**2', '+ mean**2', 'Rayleigh tests'),
        ('2*low*v*v', '3*low*v*v', None),
        ('- high*spread', '+ high*spread', None),
    ])
    independent = inject('crosscheck.py', lambda m: dict(m['graphs']()), rows, [
        ('(2, 3)', '(1, 4)', None),
    ])
    minimum = lambda m: m['minimum'](rows['B3'])
    baseline = {k: records['B3']['minimum'][k]
                for k in ('mask', 'phi', 'rayleigh', 'eligible', 'ties')}
    independent += inject('crosscheck.py', minimum, baseline, [
        ('- 2 * internal', '- internal', None),
        ('2 * vol <= total', '2 * vol < total', None),
    ])

    def spectral(name, changes):
        r = records[name]
        return inject('crosscheck.py', lambda m: m['verify_spectrum'](
            rows[name], r['minimum'], r['spectrum']), None, changes)

    independent += spectral('K2', [('sign = -sign', 'sign = sign',
                                    'polynomial disagrees with determinant')])
    independent += spectral('C5', [
        ('i != j for i, j in zip', 'i == j for i, j in zip', 'root count'),
        ('repeated = repeated_factor(poly)', 'repeated = [1]',
         'multiple distinct roots in one bracket'),
    ])
    return count, independent


def certificate_tests(oracle, checker, files, graphs, examples):
    # Each graph field, both bridge walks, each example field, and the
    # final drift step. Sample the first member of homogeneous arrays.
    def fields(obj, path=()):
        if isinstance(obj, dict):
            for key, value in obj.items():
                yield from fields(value, (*path, key))
        elif isinstance(obj, list):
            yield from fields(obj[0], (*path, 0))
        else:
            yield path

    def changed(value):
        if type(value) is bool:
            return not value
        if type(value) is int:
            return value + 1
        if value == 'K2':
            return 'K3'
        return str(F(value) + 1)

    def binary_check(name, data):
        ensure(files[name] != data, 'unchanged certificate')
        rejects(lambda: oracle['verify']({name: data}), 'certificate differs: ' + name)

    # These fields must also fail independently of any byte comparison.
    reasons = {'name': 'graph name', 'neighbours': 'graph edges',
               'characteristic': 'polynomial disagrees with determinant',
               'roots': 'root enclosure', 'multiplicity': 'root count',
               'gap': 'gap', 'lazy_gap': 'gap', 'relaxation': 'relaxation time',
               'lazy_relaxation': 'relaxation time'}
    for key in ('eligible', 'mask', 'phi', 'rayleigh', 'ties'):
        reasons[key] = 'K2 ' + key

    bridge = next(i for i, r in enumerate(graphs) if r['name'] == 'B3')
    graph_paths = list(fields(graphs[0], (0,)))
    graph_paths.extend(fields(graphs[bridge]['bridge'], (bridge, 'bridge')))
    example_paths = list(fields(examples))
    example_paths.extend(fields(examples['binary32']['powers'][3], ('binary32', 'powers', 3)))
    count = semantic = 0
    for filename, paths in (('certs/graphs.json', graph_paths),
                            ('certs/examples.json', example_paths)):
        for path in paths:
            copy = json.loads(files[filename])
            parent = copy
            for step in path[:-1]:
                parent = parent[step]
            parent[path[-1]] = changed(parent[path[-1]])
            binary_check(filename, oracle['encode'](copy))
            if path[0] == 0:
                reason = next((reasons[k] for k in reversed(path) if k in reasons), None)
                if reason:
                    rejects(lambda: checker['replay'](copy), reason)
                    semantic += 1
            count += 1

    for filename in ('certs/batch.sha256', 'SHA256SUMS'):
        data = files[filename]
        binary_check(filename, (b'0' if data[:1] != b'0' else b'1') + data[1:])
        count += 1
    return count, semantic


def invalid_tests(oracle, checker):
    z, h, u = F(0), F(1, 2), F(1)
    pi = [h, h]
    flip = [[z, u], [u, z]]
    oracle['reversible'](flip, pi)
    oracle['spectrum'](flip, u, 2*u, True)
    cases = [
        ('tv', (pi, [h, h, z]), 'TV dimensions'),
        ('act', (pi, [[u], [h, h]]), 'walk dimensions'),
        ('flow', (flip, [u, u]), 'probability law'),
        ('flow', (flip, [z, u]), 'state space'),
        ('flow', (flip, [F(3, 4), F(1, 4)]), 'stationarity'),
        ('flow', (flip[:1], pi), 'state space'),
        ('flow', ([[u], [u, z]], pi), 'row width'),
        ('flow', ([[h, z], [u, z]], pi), 'probability law'),
        ('flow', ([[2*u, -u], [u, z]], pi), 'probability law'),
        ('flow', ([[0, 1], [u, z]], pi), 'probability law'),
        ('reversible', ([[z, u, z], [z, z, u], [u, z, z]], [F(1, 3)] * 3),
         'detailed balance'),
        ('distances', ([[1], [0], [3], [2]], 0), 'disconnected graph'),
        ('spectrum', (flip, u, 2*u, False), 'periodicity'),
        ('spectrum', (flip, u, u, True), 'Cheeger and cut Rayleigh bounds'),
        ('spectrum', (flip, z, 2*u, True), 'Cheeger and cut Rayleigh bounds'),
        ('_binary32', (-h,), 'positive dyadic expected'),
        ('_binary32', (F(1, 3),), 'positive dyadic expected'),
        ('_binary32', (F(1, 1 << 127),), 'outside the normal exponent range'),
        ('_binary32', (F((1 << 128) - 1),), 'rounded overflow'),
    ]
    for fn, args, reason in cases:
        rejects(lambda: oracle[fn](*args), reason)
    rejects(lambda: checker['replay']([]), 'graph count')
    rejects(lambda: json.loads('{"mask":1,"mask":2}', object_pairs_hook=checker['unique_fields']),
            'duplicate field')
    return len(cases) + 2


def main():
    oracle, checker = load('oracle.py'), load('crosscheck.py')
    names = ('certs/graphs.json', 'certs/examples.json', 'certs/batch.sha256', 'SHA256SUMS')
    files = {name: read('build/' + name) for name in names}
    oracle['verify'](files)
    table = read('build/batch.bin')
    ensure(oracle['digest'](table, 'build/batch.bin') == files['certs/batch.sha256'],
           'batch digest mismatch')
    graphs, examples = json.loads(files[names[0]]), json.loads(files[names[1]])
    checker['replay'](graphs)
    source, independent = source_tests(oracle, graphs, examples, table)
    cert, semantic = certificate_tests(oracle, checker, files, graphs, examples)
    invalid = invalid_tests(oracle, checker)
    total = source + independent + cert
    print(f'Python mutations killed {total}/{total} (100%) — {source} oracle, '
          f'{independent} independent checker, {cert} certificate and digest '
          f'({semantic} also rejected by independent replay)')
    print(f'Invalid fixtures rejected {invalid}/{invalid}')


if __name__ == '__main__':
    main()
