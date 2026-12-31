"""Pass the challenge matrices verbatim to the binary verifier. Reconcile its output."""
from pathlib import Path
import json
import subprocess
import sys


def encode(obj,p,w,find=False):
    d=obj['distance']
    parts=[[obj['n'],obj['k'],w,p,d['d']]]
    for side in 'XZ':
        rows=obj['checks'][side]
        parts.append([len(rows)])
        parts.extend([len(r),*r] for r in rows)
    if not find:
        for side in 'XZ':
            word=d[side]['witness']
            parts.append([len(word),*word])
    return ''.join(' '.join(map(str,x))+'\n' for x in parts)


def main(executable,mode='check'):
    catalogue=json.loads(Path('data/points.json').read_bytes())
    find=mode=='find'
    if mode not in ('check','find','roots'):
        raise ValueError(mode)
    print('n,k,w,p,d,rx,rz,dx,dz,x_nodes,x_cycles,z_nodes,z_cycles')
    for label,entry in sorted(catalogue.items()):
        obj=json.loads(Path('data/codes',label+'.json').read_bytes())
        cmd=[executable]+(['find'] if find else [])
        text=encode(obj,1 if mode=='roots' else entry['period'],entry['w'],find)
        lines=subprocess.check_output(cmd,input=text,text=True).splitlines()
        head=list(map(int,lines[0].split()))
        if len(head)!=7 or head[:5]!=list(map(int,text.splitlines()[0].split())):
            raise ValueError('parameters')
        stats=[]
        sector=[]
        for side,line in zip('XZ',lines[1:],strict=True):
            name,d,nodes,zeros,*word=line.split()
            record=obj['distance'][side]
            if name!=side or int(d)!=record['value'] or list(map(int,word))!=record['witness']:
                raise ValueError('witness')
            stats.extend([nodes,zeros])
            sector.append(d)
        print(*head,*sector,*stats,sep=',',flush=True)


if __name__=='__main__':
    main(*sys.argv[1:])
