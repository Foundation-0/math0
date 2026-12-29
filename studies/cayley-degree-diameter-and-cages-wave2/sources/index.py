"""One row per strict table comparison, including shared witnesses."""
from pathlib import Path
import csv,json
root=Path(__file__).resolve().parents[1]
results=root/'results'
src=json.loads((root/'sources/tables.json').read_text())
rows=[]
for f in sorted((results/'interconnects').glob('*.json')):
    w=json.loads(f.read_bytes())
    d,D,n=w['d'],w['D'],w['n']
    keys=['Vertex_Symmetric_Digraphs']
    if w['undirected']:
        keys=['General_Graphs']
        if 'S' in w:keys.append('Cayley_Graphs')
    for key in keys:
        page=src[key]
        mat=page['tables'][0]
        row=next(r for r in mat[1:] if int(r[0])==d)
        before=int(row[mat[0].index(str(D))].replace(' ',''))
        if n>before:
            rows.append(['N1',key,d,D,before,n,n-before,str(f.relative_to(results)),page['utc'],page['url']])
cages=json.loads((results/'cages/table.json').read_bytes())
q=json.loads((results/'cages/quality_20_7.json').read_bytes())
v=cages['rows'][str(q['d'])][cages['girths'].index(q['g'])]['order']
rows.append(['N1','Cages',q['d'],q['g'],v,q['n'],v-q['n'],'cages/regular_20_7.json',cages['table']['retrieved'],cages['page']['url']])
with (results/'comparisons.csv').open('w',newline='') as output:
    w=csv.writer(output,lineterminator='\n')
    w.writerow('tag,table,degree,diameter_or_girth,baseline,order,gain,witness,retrieved_utc,url'.split(','))
    w.writerows(rows)
print(len(rows),'comparisons')
