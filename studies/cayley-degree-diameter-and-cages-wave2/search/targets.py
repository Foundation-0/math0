from pathlib import Path
import json
tables=json.loads(Path('sources/tables.json').read_text())
for kind,key in [('DV','Vertex_Symmetric_Digraphs'),('UC','Cayley_Graphs'),('UG','General_Graphs'),('DG','General_Digraphs')]:
    for r in tables[key]['tables'][0][1:]:
        d=int(r[0])
        if d>(10 if kind[0]=='D' else 14):break
        for D,z in enumerate(r[1:10],2):
            n=int(z.replace(' ',''))
            if kind=='DV':n=max(n,{(3,4):72,(3,6):360,(4,3):72}.get((d,D),0))
            print(kind,d,D,n)
