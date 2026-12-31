"""Extract Aalto's numerical status cells from the live table."""
import re,html,csv
from urllib.request import urlopen
from pathlib import Path
qs=(3,4,5,6,7,8,9,10,12)
with urlopen('https://wiki.aalto.fi/spaces/Butson/pages/120482304/Matrices%2Bup%2Bto%2Bmonomial%2Bequivalence',timeout=30) as response:
    page=response.read().decode('utf-8')
rows=[]
for row in re.findall('<tr[^>]*>(.*?)</tr>',page,re.S):
    vals=[html.unescape(re.sub('<[^>]*>','',s)).strip() for s in re.findall('<td.*?>(.*?)</td>',row,re.S)]
    if vals and vals[0].isdecimal():
        print(vals[0],*vals[1:])
        rows.append([int(vals[0])]+[vals[q-1] for q in qs])
if [r[0] for r in rows]!=list(range(2,22)): raise ValueError('review changed table')
with open('aalto.csv','w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['n',*qs])
    w.writerows(rows)
