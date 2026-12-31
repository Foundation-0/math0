"""Rebuild the library, audit all explicit declarations and replay each module."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from collections import Counter
import json
import os
import re
import sys

os.chdir(Path(__file__).resolve().parent)
lib = 'ShtukaExtVisibility'
audit = Path('AxiomAudit.lean')
sources = sorted(Path(lib).glob('*.lean')) + [Path(lib + '.lean')]
receipts = Path('receipts')
receipts.mkdir(exist_ok=True)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, explanation):
    if not ok:
        raise SystemExit(explanation)


def command(args, output):
    result = run(args, stdout=PIPE, stderr=STDOUT, text=True)
    (receipts / output).write_text(result.stdout)
    print(' '.join(args).replace(str(Path.home()), '$HOME'), 'RC=' + str(result.returncode), flush=True)
    require(result.returncode == 0, result.stdout)
    require('warning:' not in result.stdout.lower(), result.stdout)
    return result.stdout


def declarations(source):
    namespaces = []
    for line in source.read_text().splitlines():
        if line.startswith('namespace '):
            namespaces.append(line.split()[1])
        if line.startswith('end '):
            require(namespaces.pop() == line.split()[1], 'Unbalanced namespace')
        m = re.match(r'^(theorem|def|structure|inductive|abbrev) (\S+)', line)
        if m:
            yield m[1], '.'.join(namespaces + [m[2]])
    require(not namespaces, 'Unclosed namespace')


decls = {src: list(declarations(src)) for src in sources}
names = [name for group in decls.values() for _, name in group]
require(len(set(names)) == len(names), 'Duplicate declaration')
expected = 'import ' + lib + '\n\n'
expected += ''.join('#print axioms ' + name + '\n' for name in names)
if sys.argv[1:] == ['--write-audit']:
    audit.write_text(expected)
    sys.exit(0)
require(not sys.argv[1:], 'Run without arguments or with --write-audit')
require(audit.read_text() == expected, 'Audit inventory differs. Regenerate with --write-audit.')
modules = [str(src.with_suffix('')).replace('/', '.') for src in sources + [audit]]
for src in sources + [audit]:
    contents = src.read_text()
    banned = (r'\b(sorry\w*|admit|axiom|axioms?\s*:=|unsafe|native_decide|extern|partial|'
              r'Mathlib|Std)\b|\b(Door[ -]*\d+\w*|(?:LPI|SOP|CS)-[\w-]+)\b|'
              r'/(home|Users|root|mnt|tmp|opt|var|usr|private|data|workspace)/|[A-Z]:\\')
    require(not re.search(banned, contents, re.I), 'Forbidden token or path in ' + str(src))
    for imp in re.findall(r'^import (.+)$', contents, re.M):
        require(imp in modules[:-1] + ['Init'], 'Unexpected import ' + imp)

version = command(['lake','env','lean','--version'], 'toolchain.txt')
require('version 4.37.1,' in version, version)
require(not json.loads(Path('lake-manifest.json').read_text())['packages'], 'Unexpected package')
build = command(['lake','build'], 'build.txt')
for source in sources:
    setup = Path('.lake/build/ir') / source.with_suffix('.setup.json')
    require(json.loads(setup.read_text())['options'].get('warningAsError') is True, str(setup))

output = command(['lake','env','lean','-DwarningAsError=true','-o',
                  '.lake/build/lib/lean/AxiomAudit.olean',str(audit)], 'axioms.txt')
seen = {}
for line in output.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    require(m is not None, 'Unexpected audit line ' + line)
    dependencies = set(m[2].split(', ')) if m[2] else set()
    require(dependencies <= allowed, 'Unexpected dependency ' + line)
    require(m[1] not in seen, 'Duplicate audit entry ' + line)
    seen[m[1]] = dependencies
require(set(names) == set(seen), 'Incomplete audit')
summary = ['module\ttheorems\tall_explicit_declarations']
for source, group in decls.items():
    summary.append(f"{source.stem}\t{sum(k == 'theorem' for k, _ in group)}\t{len(group)}")
all_kinds = Counter(k for group in decls.values() for k, _ in group)
summary.append(f"total\t{all_kinds['theorem']}\t{len(names)}")
summary.extend(['', 'All Lean files passed the import, forbidden-token, ID and host-path checks.',
                'No external packages. All library modules have warningAsError enabled.',
                'Declaration kinds ' + json.dumps(dict(all_kinds), sort_keys=True),
                'Allowed dependencies ' + ', '.join(sorted(allowed))])
for deps, count in sorted(Counter(', '.join(sorted(ds)) or 'none' for ds in seen.values()).items()):
    summary.append(f'{count} declarations with dependencies {deps}')
summary_text = '\n'.join(summary) + '\n'
(receipts / 'inventory.txt').write_text(summary_text)
print(summary_text, flush=True)


def replay(module):
    args = ['lake','env',os.environ.get('LEANCHECKER', 'leanchecker'),'--fresh',module]
    proc = run(args, stdout=PIPE, stderr=STDOUT, text=True)
    line = f'{module}\t{proc.returncode}'
    print(line, proc.stdout, flush=True)
    return proc.returncode, line, proc.stdout


with ThreadPoolExecutor(max_workers=2) as pool:
    results = list(pool.map(replay, modules))
(receipts / 'leanchecker.tsv').write_text('module\tRC\n' + ''.join(
    line + '\n' + stdout for _, line, stdout in results))
require(all(rc == 0 for rc, _, _ in results), 'Kernel replay failed')
print('All checks passed.')
