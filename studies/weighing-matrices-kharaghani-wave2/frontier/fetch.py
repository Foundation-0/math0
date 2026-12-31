"""Optional online comparison. Read-only retrieval, with the 2026-12-29 UTC pins."""
import csv
import hashlib
import io
import re
from collections import defaultdict
from pathlib import Path
from urllib.request import urlopen

base = 'https://raw.githubusercontent.com/'
p = base+'mik-tf/weighing-matrices-160/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/data/'
url = {
    'gs': p+'gs-witnesses-frontier-164-196.txt',
    'gs2': p+'gs-witnesses-148-176.txt',
    'c1': base+'cgaravitoq/weighing-matrices-swarm/d7cc25df7b7867a0bfd763926e13b434b6616fa8/results/112-200/coverage.csv',
    'atlas':'https://cargo.wlu.ca/AWM/LengthByWeight.html',
    'counts':'https://mind37.com/computational-worlds/results/weighing.json',
    '180':base+'waydelyle/weighing-matrices-order-180/499e173c62e99017129baccd0a43702bf91bc7e0/README.md',
    '196':base+'nakanoh/weighing-matrix-196/2dc21fa5594733cb9567514b307171510196a387/README.md',
    '200':base+'nakanoh/weighing-matrix-200/e67fecd16c13613e62ac5ff55c922ad751d3c6ba/README.md'
}
pin = {
    'gs':'b2c304d92948e3d15c8ce2c70fbac8167f9a11fbaab07e018d420e3fac5b3fa8',
    'gs2':'5c3a2d6d458dfaaf7d1a1c36bdb8a859555bbd71f51be98ffab56c3943dcbba2',
    'c1':'0d626b41833a8111828aeeaca3137df970a3948a1acb903084b9781e19f01411',
    'atlas':'7a7706d106628acd9d27d5d4fe3013fe55ca8fc8232a1870ef75dc1b770ac769',
    'counts':'29bc8818767baf3dbd2117f72dcc83018ce2e923c69a306108f8e7b8705b8f53',
    '180':'8912184925264081d1a86d5c775e5725102163b555f6efbdeec2bbaf38158a3a',
    '196':'c2af87ce14b17f331d5ed66ba99b96ac0e0a575a2a117f90e59ed3a004edfda2',
    '200':'204f105bb411c3151201b70f25fcc19ba77dd5e69148f7011adf6568e1a1eaa2'
}
projection = defaultdict(set)
for key,address in url.items():
    with urlopen(address,timeout=45) as f:
        raw = f.read()
    if hashlib.sha256(raw).hexdigest()!=pin[key]:
        raise ValueError('source changed '+address)
    s = raw.decode()
    if key.startswith('gs'):
        for m,w in re.findall(r'^gs (\d+) (\d+)',s,re.M):
            if int(m)>=41:
                projection['gs',4*int(m)].add(int(w))
    if key=='c1':
        for r in csv.DictReader(io.StringIO(s)):
            if r['verified']=='True' and int(r['n'])>=164:
                projection[key,int(r['n'])].add(int(r['k']))
    if key=='atlas':
        for n,k in re.findall(r'green">W\((\d+),(\d+)\)',s):
            if int(n)>=164 and not int(n)%4:
                projection[key,int(n)].add(int(k))
    print(key,'matched')
data = ''.join(f'{key} {n} '+' '.join(map(str,sorted(d)))+'\n' for (key,n),d in sorted(projection.items()))
if data != Path(__file__).with_name('public.txt').read_text():
    raise ValueError('projection changed')
print('public.txt matched')
