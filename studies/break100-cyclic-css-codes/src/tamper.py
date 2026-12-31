"""Invalid matrices, misleading parameters and nonminimal logical representatives."""
from pathlib import Path
import json
import runpy
import subprocess
import sys
from copy import deepcopy

verify=runpy.run_path('src/oracle.py')['verify']
encode=runpy.run_path('src/replay.py')['encode']


def corruptions(a):
    b=deepcopy(a)
    b['k']+=1
    yield 'dimension',b
    b=deepcopy(a)
    b['distance']['d']+=1
    yield 'overclaim',b
    b=deepcopy(a)
    b['n']=1001
    yield 'qubit-cap',b
    # A single transposition on all supports preserves the abstract code
    # but breaks the proposed cyclic action on its labelled matrices.
    b=deepcopy(a)
    for t in 'XZ':
        for r in b['checks'][t]+[b['distance'][t]['witness']]:
            r[:]=sorted(1-q if q<2 else q for q in r)
    yield 'orbit',b
    for t in 'XZ':
        b=deepcopy(a)
        b['checks'][t].pop()
        yield 'lost-row-'+t,b
        b=deepcopy(a)
        row=b['checks'][t][0]
        row.append(next(j for j in range(a['n']) if j not in row))
        row.sort()
        yield 'row-cap-'+t,b
        b=deepcopy(a)
        word=b['distance'][t]['witness']
        word[0]=word[1]
        yield 'repeated-witness-'+t,b
        b=deepcopy(a)
        word=b['distance'][t]['witness']
        word[0]=next(j for j in range(a['n']) if j not in word)
        word.sort()
        yield 'wrong-syndrome-'+t,b
        b=deepcopy(a)
        b['distance'][t]['witness']=list(a['checks'][t][0])
        b['distance'][t]['value']=len(a['checks'][t][0])
        b['distance']['d']=len(a['checks'][t][0])
        yield 'stabiliser-'+t,b
        b=deepcopy(a)
        r=b['checks'][t][0]
        r.pop()
        yield 'commutation-'+t,b
        b=deepcopy(a)
        r=b['checks'][t][0]
        r[0]=r[1]
        yield 'duplicate-'+t,b
        b=deepcopy(a)
        b['distance'][t]['witness'][-1]=b['n']
        yield 'range-'+t,b
        b=deepcopy(a)
        b['distance'][t]['witness'].pop()
        yield 'length-'+t,b
    b=deepcopy(a)
    # Keep the correct dimensions and valid logical witnesses but overstate d.
    for t in 'XZ':
        item=b['distance'][t]
        word=set(item['witness'])
        heavier=min((sorted(word ^ set(r)) for r in a['checks'][t]
                     if len(word ^ set(r))>len(word)),key=len)
        item['witness']=heavier
        item['value']=len(heavier)
    b['distance']['d']=min(b['distance'][t]['value'] for t in 'XZ')
    yield 'nonminimum',b


print('code,case,cpp,python')
for name,info in sorted(json.loads(Path('data/points.json').read_bytes()).items()):
    obj=json.loads(Path('data/codes',name+'.json').read_bytes())
    p,w=info['period'],info['w']
    for case,bad in corruptions(obj):
        if case=='nonminimum' and w!=5:
            continue
        check=subprocess.run([sys.argv[1]],input=encode(bad,p,w),capture_output=True,text=True)
        if check.returncode!=1 or not check.stderr.startswith('Rejected: '):
            raise ValueError((name,case,check))
        why=check.stderr.strip().removeprefix('Rejected: ')
        try:
            verify(bad,p,w)
        except ValueError as e:
            py=str(e)
        else:
            raise ValueError((name,case,'accepted'))
        if case=='nonminimum' and (why,py)!=('shorter logical','shorter logical'):
            raise ValueError((name,case,why,py))
        print(name,case,why,py,sep=',')
