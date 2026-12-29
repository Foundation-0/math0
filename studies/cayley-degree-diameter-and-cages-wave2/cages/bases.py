"""Retrieve the graphs selected for the lift and excision experiments."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

folder=Path(__file__).resolve().parent.parent/'results'/'cages'
table=json.loads((folder/'table.json').read_text())
tests=[(4,9),(4,10),(4,11),(5,9)]
tests += [(k,7) for k in range(4,10)]
tests += [(k,5) for k in range(8,21)]
tests += [(k,6) for k in range(4,10)] + [(k,6) for k in (11,13,15,16,19)] + [(4,8)]
def fetch(pair):
    k,g=pair
    item=table['rows'][str(k)][g-5]
    url=item['url']
    with urlopen(url,timeout=60) as response:
        data=response.read()
        stamp=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    lines=data.decode('ascii').splitlines()
    lines=[s.removeprefix('>>graph6<<') for s in lines if s and s!='>>graph6<<']
    graph=lines[0]
    n=item['order']
    prefix=4 if n>62 else 1
    if len(graph) != prefix+(n*(n-1)+11)//12:
        raise ValueError('Bad graph6 size '+str(pair))
    return dict(k=k,g=g,order=n,url=url,retrieved=stamp,sha256=sha256(data).hexdigest(),
                count=len(lines),first=graph)
with ThreadPoolExecutor(max_workers=4) as pool:
    output=list(pool.map(fetch,tests))
print(json.dumps(output,separators=(',',':')))
