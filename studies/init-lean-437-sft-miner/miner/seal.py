"""Local release gates and complete manifests. Does not access the Hub."""
import os
from pathlib import Path
import re
import runpy
import subprocess

b = runpy.run_path(str(Path(__file__).with_name('build_init_lean_sft.py')))
here, out, require = b['HERE'], b['OUT'], b['require']
gate = Path(os.environ.get('VERIFY_APROS_GATE', ''))
require(gate.is_file(), 'set VERIFY_APROS_GATE to the apros gate script')


def check(root, *paths):
    result = subprocess.run(['python3', '-I', '-B', str(gate), '--dupes', '--strict', *paths],
                            text=True, capture_output=True, cwd=root, check=True)
    require('0 failure(s), 0 warning(s)' in result.stdout, result.stdout[-500:])
    return result.stdout


def seal(root):
    files = sorted(p for p in root.rglob('*') if p.is_file() and p != root / 'SHA256SUMS')
    require(all(not p.is_symlink() and '__pycache__' not in p.parts for p in files), root)
    lines = [f"{b['digest'](p.read_bytes())}  {p.relative_to(root)}\n" for p in files]
    (root / 'SHA256SUMS').write_text(''.join(lines))
    subprocess.run(['sha256sum', '--check', '--quiet', 'SHA256SUMS'], cwd=root, check=True)
    print(root.name, len(lines), 'files verified')


log = check(out, 'README.md')
(out / 'DATASET_CARD_CHECK.log').write_text(log)
home_prefix = re.escape(os.sep + 'ho' + 'me' + os.sep)
campaign_ids = '|'.join(['Track' + ' S', 'EXP' + '-Q', 'SOP' + '-', 'CS' + r'-\d',
                         'LPI' + '-', r'\bPLAY' + r'\d*\b'])
for p in out.rglob('*'):
    if not p.is_file() or p.suffix == '.parquet':
        continue
    with p.open(encoding='utf-8') as stream:
        for line in stream:
            require(not re.search(r'—|/Users/|' + campaign_ids + '|' + home_prefix, line), p)
print(log, end='')
(b['REC'] / 'prose.log').write_text(check(here, '--dir', '.'))
seal(out)
seal(here)
