"""Create offline Parquet mirrors and include the exact imports required for replay."""
import json
import os
from pathlib import Path
import runpy
import shutil
import pyarrow as pa
import pyarrow.parquet as pq
from huggingface_hub import DatasetCard

b = runpy.run_path(str(Path(__file__).with_name('build_init_lean_sft.py')))
out, rec, require = b['OUT'], b['REC'], b['require']
require(os.environ.get('HF_HUB_OFFLINE') == '1', 'offline only')
b['emit'](True)
src, tables, ax = b['check_sources']()
modules = {}
for m, text in src.items():
    dest = out / 'sources' / b['path_of'](m)
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(text.encode())
    modules[m] = dict(sha256=b['digest'](dest.read_bytes()), imports=b['deps'](text),
                      lines=len(text.splitlines()), theorems=len(tables[m]))
(out / 'sources/lean-toolchain').write_text(b['PIN']+'\n')
shutil.copyfile(b['HERE'] / 'LICENSE', out / 'LICENSE')
stats = b['load'](rec / 'summary.json')
b['save'](out / 'verification_receipt.json', dict(summary=stats, modules=modules,
          lean=b['load'](rec / 'build.json')['version'], replay=sorted(b['STUDIES']),
          pyarrow=pa.__version__, energy_power_status='UNCONTROLLED_LAPTOP_NOT_CLAIMED',
          source_manifest_sha256=b['PINS']))
for split in b['SPLITS']:
    base = out / 'data' / split
    with base.with_suffix('.jsonl').open('rb') as f:
        rows = [json.loads(line) for line in f]
    schema = pa.schema([(k, pa.list_(pa.string()) if isinstance(v, list) else
                         pa.int64() if isinstance(v, int) else pa.string())
                        for k, v in rows[0].items()])
    dest = base.with_suffix('.parquet')
    pq.write_table(pa.Table.from_pylist(rows, schema=schema), dest, compression='zstd',
                   compression_level=6, row_group_size=128)
    require(pq.read_table(dest).to_pylist() == rows, split)
    print(split, len(rows), 'JSONL and Parquet agree')
table = []
for split in (*b['SPLITS'], 'Total'):
    counts = stats['types'] if split == 'Total' else stats['counts'][split]
    n = stats['distinct_theorems'] if split == 'Total' else stats['by_split'][split]
    fields = [split, n, *(counts[k] for k in b['TYPES']), sum(counts.values())]
    table.append('| ' + ' | '.join(map(str, fields)) + ' |')
template = Path(__file__).with_name('card.md.in').read_text()
(out / 'README.md').write_text(template.replace('ROWS', '\n'.join(table)))
shutil.copyfile(Path(__file__).with_name('notice.in'), out / 'NOTICE_UPSTREAM_LICENSE.txt')
card = DatasetCard.load(str(out / 'README.md'))
require(card.data.license == 'apache-2.0', 'license')
files = card.data.configs[0]['data_files']
require(files == [dict(split=s, path=f'data/{s}.parquet') for s in b['SPLITS']], files)
print('DatasetCard YAML and split paths OK')
