"""Export the challenge records with unused filenames, preserving all file bytes."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import csv
import sys

with Path('data/board.csv').open() as f:
    taken={entry['slug'] for entry in csv.DictReader(f)}
files=sorted(Path('data/codes').glob('*.json'))
mapping={}
for path in files:
    label=path.stem
    if label in taken:
        label=next(label+'-'+c for c in 'bcdefghijklmnopqrstuvwxyz' if label+'-'+c not in taken)
    taken.add(label)
    mapping['codes/'+label+'.json']=path
with ZipFile(sys.argv[1],'w') as out:
    for dest,src in mapping.items():
        rec=ZipInfo(dest,(2026,12,27,0,0,0))
        rec.external_attr=0o100644 << 16
        out.writestr(rec,src.read_bytes(),compress_type=ZIP_DEFLATED)
with ZipFile(sys.argv[1]) as out:
    if set(out.namelist())!=set(mapping) or len(mapping)!=len(files):
        raise ValueError('record count')
    for dest,src in mapping.items():
        if out.read(dest)!=src.read_bytes():
            raise ValueError(dest)
        print(src.name,dest)
