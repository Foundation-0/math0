"""Rebuild, verify and challenge the exact certificates in a single process."""

import argparse
import ast
import json
import sys
from hashlib import sha256
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
# Isolated interpreters omit the script directory from the module search path.
if __name__ == "__main__":
    sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))

import binary32
import binomial
import ingham
import primes
import summatory

MODULES = (binomial, primes, summatory, binary32, ingham)
CERTIFICATE = ROOT.joinpath('data', 'certificates.json')
SUMS = ROOT.joinpath('SHA256SUMS')


def check_arithmetic():
    for source in ROOT.glob('*.py'):
        tree = ast.parse(source.read_bytes(), filename=source.name)
        for node in ast.walk(tree):
            if (isinstance(node, (ast.Assert, ast.Div))
                    or isinstance(node, ast.Constant) and isinstance(node.value, (float, complex))):
                raise ValueError(f'unsupported proof syntax in {source.name}')


def exact_tree(value):
    if type(value) is dict:
        for child in value.values():
            exact_tree(child)
    elif type(value) is list:
        for child in value:
            exact_tree(child)
    elif type(value) not in (int, str):
        raise ValueError('only integers and strings are valid certificate leaves')


def encode(data):
    exact_tree(data)
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + '\n').encode('utf-8')


def reject_literal(text):
    raise ValueError('non-integer literal ' + text)


def decode(raw):
    data = json.loads(raw, parse_float=reject_literal, parse_constant=reject_literal)
    if encode(data) != raw:
        raise ValueError('non-canonical certificate')
    if type(data) is not dict or set(data) != {m.__name__ for m in MODULES}:
        raise ValueError('certificate sections')
    return data


def manifest():
    """Account for the entire source tree, including new files and this driver."""
    def files(directory):
        for path in directory.iterdir():
            if path in (SUMS, ROOT.joinpath('.git'), ROOT.joinpath('build')):
                continue
            if path.is_symlink():
                raise ValueError(f'unexpected link {path.name}')
            if path.is_dir():
                yield from files(path)
            elif path.is_file():
                yield path.relative_to(ROOT).as_posix()
            else:
                raise ValueError(f'unexpected entry {path.name}')

    rows = []
    for name in sorted(files(ROOT)):
        digest = sha256(ROOT.joinpath(name).read_bytes()).hexdigest()
        rows.append(f'{digest}  {name}\n')
    return ''.join(rows).encode('utf-8')


def rejected(test, name, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise ValueError('surviving mutation in ' + name)


def challenge(data):
    total = 0
    for module in MODULES:
        section = data[module.__name__]
        names = set()
        for name, altered in module.mutations(section):
            if altered == section or name in names:
                raise ValueError('ineffective mutation ' + name)
            names.add(name)
            rejected(module.verify, name, altered)
        if not names:
            raise ValueError('empty mutation suite')
        total += len(names)
        print(f'{module.__name__} rejected {len(names)} certificate mutations')

    # Exercise arithmetic checks as well as the stored fields. These faults
    # leave the certificate intact and change the computation underneath it.
    for name, altered in (
        ('legendre', lambda n, p: n // p),
        ('digits', lambda n, p: n % p),
        ('carries', lambda n, p: int(2 * (n % p) >= p)),
    ):
        with patch.object(binomial, name, altered):
            rejected(binomial.verify, name, data['binomial'])
        total += 1
    rows = ingham.FILE.read_bytes().splitlines()
    bad = str(int(rows[0]) + 10**95).encode()
    for name, altered in (('missing zero', rows[1:]), ('displaced zero', [bad, *rows[1:]])):
        rejected(ingham.evaluate, name, b'\n'.join(altered), ingham.PHASE)
        total += 1
    print(f'Python mutations killed {total}/{total} (including 5 arithmetic and input faults)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', nargs='?', default='verify',
                        choices=('check', 'verify', 'regenerate'))
    action = parser.parse_args().action
    check_arithmetic()
    if action != 'verify':
        generated = encode({m.__name__: m.generate() for m in MODULES})
        if action == 'check' and generated != CERTIFICATE.read_bytes():
            raise ValueError('regenerated certificate differs')
    raw = generated if action == 'regenerate' else CERTIFICATE.read_bytes()
    data = decode(raw)
    for module in MODULES:
        module.verify(data[module.__name__])
    if action == 'check':
        challenge(data)
    if action == 'regenerate':
        full = binary32.full_sum(data['binary32'])
        CERTIFICATE.write_bytes(raw)
        ROOT.joinpath('data', 'prime-sum.txt').write_bytes(full)
        SUMS.write_bytes(manifest())
    elif SUMS.read_bytes() != manifest():
        raise ValueError('regenerated SHA256SUMS differs')
    print(f'{action} passed, certificate SHA-256 {sha256(raw).hexdigest()}')


if __name__ == '__main__':
    main()
