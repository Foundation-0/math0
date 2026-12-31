"""Regenerate the selected SAT solutions in work/ and compare with the published ticks.
With --write, populate results/schedules. The separate input script creates the control.
"""
import json
from pathlib import Path
import sys
from schedule_edits import generate
from schedule import search

# Zero-based model indices after blocking the preceding tick assignments.
indices={78:13,90:13,120:9,128:19,132:9,140:11,160:9}
def main():
    Path('work').mkdir(exist_ok=True)
    for f in sorted(Path('results/codes').glob('*.json')):
        slug=f.stem
        if slug=='144-12-12':continue
        n=int(slug.split('-')[0])
        if n in (63,113,118,136):
            generate(slug)
            out=Path('work/'+slug+'.opt').read_bytes()
        else:
            seed=1 if n==144 else 71
            index=indices.get(n,0)
            series=list(search(slug,0,index+1,seed=seed,limit=12000 if n==144 else 200000))
            out=(json.dumps(series[index],separators=(',',':'))+'\n').encode()
        target=Path('results/schedules')/f.name
        if '--write' in sys.argv:target.write_bytes(out)
        if target.read_bytes()!=out:raise ValueError('tick mismatch '+slug)
        print(slug,'reproduced',flush=True)
if __name__=='__main__':main()
