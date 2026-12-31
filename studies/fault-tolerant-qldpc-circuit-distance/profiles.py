"""Record all input degrees. Optionally compare with a directory of original candidates."""
from pathlib import Path
from hashlib import sha256
import json,sys
profiles={}
for f in sorted(Path('results/codes').glob('*.json')):
    c=json.loads(f.read_bytes())
    X,Z=c['hx'],c['hz']
    def columns(h):
        return [sum(i in row for row in h) for i in range(c['n'])]
    if len(sys.argv)>1 and 'source_sha256' in c:
        path,=Path(sys.argv[1]).glob(f.stem+'*/codes/*.json')
        data=path.read_bytes()
        s=json.loads(data)
        if (s['checks']!={'X':X,'Z':Z} or sha256(data).hexdigest()!=c['source_sha256']
            or c['n']!=s['n'] or c['k']!=s['k']):raise ValueError(f.stem)
    profiles[f.stem]=dict(rows_X=list(map(len,X)),rows_Z=list(map(len,Z)),columns_X=columns(X),
                           columns_Z=columns(Z),columns=columns(X+Z),sha256=sha256(f.read_bytes()).hexdigest())
Path('results/profiles.json').write_text(json.dumps(profiles,separators=(',',':'))+'\n')
