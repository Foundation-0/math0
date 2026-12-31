"""Evaluate the readout feasibility of compressed low-weight fault sets."""
import sys
from lift import evaluate
from pathlib import Path
def screen(slug,d,files):
    for f in files:
        v=[]
        for side in 'XZ':
            h,b=evaluate(slug,str(f),side,d,False)
            v.append((len(b) if b else d+1,h))
        print(f,*v,flush=True)
if __name__=='__main__':
    n,cap=sys.argv[1:3]
    f=next(Path('results/codes').glob(n+'-*.json')) if n!='144' else Path('144-18-10.json')
    screen(f.stem,int(cap),sys.argv[3:])
