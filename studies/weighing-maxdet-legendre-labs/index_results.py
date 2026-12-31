"""Generate the CSV once after an audited change to the corpus. Never run by verification."""
import csv
import hashlib
from pathlib import Path
import runpy

v=runpy.run_path(str(Path(__file__).with_name('verify_orthogonal_designs_exact.py')))
out=v['RESULTS']
items=[]
for path in out.rglob('*.json'):
    raw=path.read_bytes()
    d=v['decode'](raw)
    folder=path.parent.name
    name=v['check_doc'](d,folder)
    v['need'](name==path.name,'filename')
    items.append(v['summarize'](folder,d,raw,name))
items.sort(key=lambda r:(['maxdet','legendre','W','BH','labs'].index(r[0]),int(r[1]),int(r[2] or 0)))
with (out/'summary.csv').open('w',encoding='utf8',newline='') as f:
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(v['HEADER'])
    writer.writerows(items)
print(hashlib.sha256((out/'summary.csv').read_bytes()).hexdigest())
