"""Generate and independently read the CPU-only Parquet splits offline."""
import json
import os
from pathlib import Path
import runpy
import shutil
import sys

if os.environ.get('HF_HUB_OFFLINE') != '1' or os.environ.get('CUDA_VISIBLE_DEVICES') != '':
    raise RuntimeError('Set offline and CPU environment first')
os.environ['USE_TORCH'] = '0'
os.environ['HF_DATASETS_OFFLINE'] = '1'
import datasets
import yaml
import pyarrow as pa
import pyarrow.parquet as pq
from huggingface_hub import DatasetCard

b = runpy.run_path(str(Path(__file__).with_name('build_init_lean_sft.py')))
out, rec, require = b['OUT'], b['REC'], b['require']
b['emit'](True)
src, tables, ax = b['check_sources']()
stats = b['load'](rec / 'summary.json')
build = b['load'](rec / 'build.json')
samples = b['load'](rec / 'cli_samples.json')
roots = b['included']()
restored = b['load'](rec / 'restored.json')
modules = {}
for root in roots:
    for k, data in b['inputs'](root).items():
        dest = out / 'sources' / root / k
        require(dest.resolve() == dest, dest)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        require(b['digest'](dest.read_bytes()) == build[root]['source_hashes'][k], dest)
for m, text in src.items():
    modules[m] = dict(sha256=b['digest'](text), imports=b['deps'](text),
                      lines=len(text.splitlines()), written=len(tables[m]), split=b['split'](m),
                      restored_rc=restored[m]['rc'], rows=restored[m]['rows'],
                      rejected_mutations=len(restored[m]['names']))
shutil.copyfile(b['HERE'] / 'LICENSE', out / 'LICENSE')

types = {'axioms': pa.list_(pa.string()), 'hints': pa.list_(pa.string()), 'in_v1': pa.bool_(),
         'prefix_lines': pa.int64(), 'proof_lines': pa.int64()}
schema = None
checks = {}
for split in b['SPLITS']:
    base = out / 'data' / split
    with base.with_suffix('.jsonl').open('rb') as f:
        rows = [json.loads(line) for line in f]
    if schema is None:
        schema = pa.schema([(k, types.get(k, pa.string())) for k in rows[0]])
    require(all(list(r) == schema.names and r['split'] == split for r in rows), split)
    dest = base.with_suffix('.parquet')
    pq.write_table(pa.Table.from_pylist(rows, schema=schema), dest, compression='zstd',
                   compression_level=6, row_group_size=128)
    table = pq.read_table(dest)
    table.validate(full=True)
    require(table.schema == schema and table.num_rows == len(rows) ==
            sum(stats['counts'][split].values()), split)
    require(not any(c.null_count for c in table.columns), split)
    ds = datasets.Dataset(table, split=split)
    require(ds.features.arrow_schema == schema and len(ds) == len(rows), split)
    for start in range(0, len(rows), 128):
        batch = rows[start:start+128]
        require(table.slice(start, 128).to_pylist() == batch, split)
        require(ds[start:start+128] == {k: [r[k] for r in batch] for k in schema.names}, split)
    checks[split] = dict(jsonl=len(rows), parquet=len(table), datasets=len(ds), nulls=0,
                         parquet_sha256=b['digest'](dest.read_bytes()),
                         parquet_bytes=dest.stat().st_size, arrow_bytes=table.nbytes)
    print(split, len(rows), 'JSONL, PyArrow and datasets agree, zero nulls')
    del table, ds, rows

evidence = {name: b['digest']((rec / name).read_bytes()) for name in
            ('build.json', 'axioms.json', 'syntax.json', 'repairs.json', 'restored.json', 'cli_samples.json')}
receipt = dict(summary=stats, evidence_sha256=evidence, candidates=build, modules=modules, cli_trials=samples,
               lean=build[roots[0]]['version'], allowed_axioms=sorted(b['ALLOW']),
               pyarrow=pa.__version__, datasets=datasets.__version__, parquet=checks,
               columns={field.name: str(field.type) for field in schema},
               checks=['lake build --wfail', 'lake env leanchecker --fresh <Root>',
                       'lean Audit.lean', 'Probe.lean', 'restored lake build --wfail',
                       'lean CLI negative and positive replay'])
b['save'](out / 'verification_receipt.json', receipt)
require(b['load'](out / 'verification_receipt.json') == receipt, 'receipt mismatch')
table = []
for split in (*b['SPLITS'], 'Total'):
    counts = stats['types'] if split == 'Total' else stats['counts'][split]
    n = stats['distinct_theorems'] if split == 'Total' else stats['by_split'][split]
    fields = [split, n, *(counts[k] for k in b['TYPES']), sum(counts.values())]
    table.append('| ' + ' | '.join(map(str, fields)) + ' |')
template = Path(__file__).with_name('card.md.in').read_text()
info = dict(features=datasets.Features.from_arrow_schema(schema)._to_yaml_list(),
            splits=[dict(name=s, num_bytes=c['arrow_bytes'], num_examples=c['parquet'])
                    for s, c in checks.items()],
            download_size=sum(c['parquet_bytes'] for c in checks.values()),
            dataset_size=sum(c['arrow_bytes'] for c in checks.values()))
metadata = yaml.safe_dump({'dataset_info': info}, sort_keys=False).rstrip()
# Separate field definitions and split totals into short YAML blocks.
metadata = metadata.replace('  - name:', '\n  - name:').replace('  splits:', '\n  splits:')
card_text = template.replace('METADATA', metadata).replace('ROWS', '\n'.join(table))
for k, v in dict(TOTAL=stats['rows'], TARGETS=stats['distinct_theorems'],
                 MODULES=len(src), REPAIRS=stats['verified_repairs'], TRIALS=len(samples),
                 WRITTEN=sum(map(len, tables.values())), ALLFIVE=stats['all_five'],
                 FILTERED=sum(c['filtered'] for c in stats['census'].values())).items():
    card_text = card_text.replace(k, f'{v:,}')
(out / 'README.md').write_text(card_text)
notice = Path(__file__).with_name('notice.in').read_text()
origins = []
for root in roots:
    o = build[root]['provenance']
    origins.extend([f"{root} | {o['repo']} PR #{o['pr']} | {o['ref']}", o['path']])
(out / 'NOTICE_UPSTREAM_LICENSE.txt').write_text(notice.replace('ORIGINS', '\n'.join(origins)))
card = DatasetCard.load(str(out / 'README.md'))
require(card.data.license == 'apache-2.0', 'license')
require(card.data.dataset_info == info, 'card statistics')
decoded = datasets.DatasetInfo._from_yaml_dict(card.data.dataset_info)
require(decoded.features.arrow_schema == schema and
        {s: x.num_examples for s, x in decoded.splits.items()} ==
        {s: c['parquet'] for s, c in checks.items()}, 'card schema')
files = card.data.configs[0]['data_files']
require(files == [dict(split=s, path=f'data/{s}.parquet') for s in b['SPLITS']], files)
require('torch' not in sys.modules, 'unexpected backend')
print('DatasetCard YAML and split paths OK')
