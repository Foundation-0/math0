"""Fetch House of Graphs table data and print a compact JSON snapshot."""
from datetime import datetime, timezone
from hashlib import sha256
import json
import re
from urllib.request import urlopen
from urllib.parse import urljoin

def fetch(url):
    with urlopen(url, timeout=65) as response:
        raw = response.read()
        info = dict(url=url, final=response.url, sha256=sha256(raw).hexdigest(),
                    retrieved=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        return raw.decode('utf8'), info

def split(text):
    depth = 0
    pos = 0
    for i, char in enumerate(text):
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif depth == 0 and char == ',':
            yield text[pos:i]
            pos = i + 1
    if depth:
        raise ValueError('Unbalanced value')
    yield text[pos:]

url = 'https://houseofgraphs.org/meta-directory/cages'
page, meta = fetch(url)
source, data = fetch(urljoin(url, re.search(r'src="(/assets/index-[^"]+\.js)"', page)[1]))
table = source.split('History of n(')[1].split('rows:[')[1]
table = re.split(r'\]\}\]\},[A-Za-z_$][A-Za-z0-9_$]*=',table,maxsplit=1)[0] + ']}'
rows = {}
for raw in split(table):
    k, items = re.fullmatch(r'\{rowHeader:`(\d+)`,cells:\[(.*)\]\}',raw).groups()
    values = list(split(items))
    if len(values) != 16:
        raise ValueError('Expected 16 girths')
    row = []
    for g, cell in enumerate(values[:8], 5):
        if cell == 'null':
            row.append(None)
            continue
        n = int(re.match(r'\{value:(\d+)',cell)[1])
        current = cell.split(',history:')[0]
        link = re.search(r'href:`(/data/cages/[^`]+)`', current)
        if link and not re.search(fr'/(k{k}_g{g}_n{n}|cagesk{k}g{g:02d})\.',link[1]):
            raise ValueError(cell)
        row.append(dict(order=n, minimum='bold:!0' in current,
                        url=urljoin(url,link[1]) if link else None))
    rows[k]=row
if set(map(int,rows)) != set(range(3,21)):
    raise ValueError('Unexpected degree range')
print(json.dumps(dict(page=meta,table=data,girths=list(range(5,13)),rows=rows), separators=(',',':')))
