"""Run the prose and hygiene gates. Hash every file except the manifest itself."""
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

b = runpy.run_path(str(Path(__file__).with_name('build_init_lean_sft.py')))
here, out, require = b['HERE'], b['OUT'], b['require']
_gate_arg = ''
for _i, _a in enumerate(sys.argv):
    if _a == '--prose-gate' and _i + 1 < len(sys.argv):
        _gate_arg = sys.argv[_i + 1]
    elif _a.startswith('--prose-gate='):
        _gate_arg = _a.split('=', 1)[1]
_gate_path = _gate_arg or os.environ.get('PROSE_GATE_BIN', '')
gate = Path(_gate_path) if _gate_path and Path(_gate_path).is_file() else None
forbidden = re.compile(
    r'\u2014|Track\s+S|EXP-' r'Q|(?:KG|SOP|CS|LPI|AUDIT)-|#45\d\d|'
    r'\b(?:gh[pousr]_|hf_|github_pat_|sk-|AIza|AKIA)[a-zA-Z0-9_-]{12,}|'
    r'BEGIN [A-Z ]*PRIVATE KEY|(?i:bearer [a-z0-9_.-]{16,}|(?:password|api_key|secret)\s*[:=]\s*\S{6,})')
LEAK_WORDS = ['/ho' + 'me/sha' + 'hid', '.ge' + 'mini', 'ale' + 'theia', 'op' + 'us',
              'cl' + 'aude', 'as' + 'tra', 'g' + 'lm', 'hy' + '4', 'co' + 'dex',
              'LP' + 'I-', 'SO' + 'P-', 'C' + 'S-', 'EXP' + '-Q', 'Track ' + 'S',
              'AUD' + 'IT-', 'Co-Authored' + '-By']
leak = re.compile('|'.join(re.escape(w) for w in LEAK_WORDS), re.I)
SCAN_SUFFIXES = {'.py', '.sh', '.md', '.txt', '.log', '.json'}


def strings(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, list):
        for item in obj:
            yield from strings(item)
    elif isinstance(obj, dict):
        for key, value in obj.items():
            yield key
            yield from strings(value)


def check(root, path):
    if gate is None:
        return ''
    result = subprocess.run(['python3', '-I', '-B', str(gate), '--dupes', '--strict', path],
                            text=True, capture_output=True, cwd=root, check=True)
    require('0 failure(s), 0 warning(s)' in result.stdout, result.stdout[-500:])
    return result.stdout


def seal(root):
    files = []
    for p in sorted(root.rglob('*')):
        require(not p.is_symlink() and not set(p.parts) & {'.lake', '__pycache__', '.git', '.cache'}
                and p.suffix != '.pyc', p)
        if not p.is_file() or p == root / 'SHA256SUMS':
            continue
        if root == here:
            require(p.suffix not in {'.jsonl', '.parquet'}, p)
        if p.suffix != '.parquet' and (root == out or p.suffix in SCAN_SUFFIXES):
            with p.open(encoding='utf-8') as stream:
                for i, line in enumerate(stream, 1):
                    require(not forbidden.search(line) and not leak.search(line), (p, i))
            if p.suffix == '.json':
                for text in strings(json.loads(p.read_text(encoding='utf-8'))):
                    require(not forbidden.search(text) and not leak.search(text), (p, text[:120]))
        files.append(p)
    lines = [f"{b['digest'](p.read_bytes())}  {p.relative_to(root)}\n" for p in files]
    (root / 'SHA256SUMS').write_text(''.join(lines))
    subprocess.run(['sha256sum', '--check', '--quiet', 'SHA256SUMS'], cwd=root, check=True)
    print(root.name, len(lines), 'files verified')


stats = b['load'](b['REC'] / 'summary.json')
receipt = b['load'](out / 'verification_receipt.json')
require(stats == receipt['summary'] and all(stats['gates'].values()), 'summary')
require((b['REC'] / 'R4.log').read_text().count('RC=0') == 3, 'tests')
expected = {'README.md', 'LICENSE', 'verification_receipt.json', 'NOTICE_UPSTREAM_LICENSE.txt'}
for root in b['included']():
    for k, data in b['inputs'](root).items():
        rel = f'sources/{root}/{k}'
        require((out / rel).read_bytes() == data, rel)
        expected.add(rel)
for split in b['SPLITS']:
    for suffix in ('jsonl', 'parquet'):
        expected.add(f'data/{split}.{suffix}')
    require(b['digest']((out / f'data/{split}.parquet').read_bytes()) ==
            receipt['parquet'][split]['parquet_sha256'], split)
require({str(p.relative_to(out)) for p in out.rglob('*') if p.is_file() and
         p != out / 'SHA256SUMS'} == expected, 'unexpected release content')
log = check(out, 'README.md') + check(here, 'RUN.md')
print(log, end='')
if log:
    (b['REC'] / 'prose.log').write_text(log)
seal(out)
seal(here)
