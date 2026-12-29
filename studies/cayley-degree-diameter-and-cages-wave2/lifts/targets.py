import json
from pathlib import Path

rows = json.loads(Path('sources/tables.json').read_text())['General_Graphs']['tables'][0]
for d in range(3, 15):
    row = next(r for r in rows if r[0] == str(d))
    print(*(int(v.replace(" ", "")) for v in row[1:10]))
