"""Adversarial tests of the two finite-certificate interfaces. No verifier imports."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def cases():
    w=json.loads((HERE/'witnesses.json').read_bytes())
    q=json.loads((HERE/'survey.json').read_bytes())
    yield 'original',[w,q]
    for target,(host,masks) in q['hits'].items():
        for label in ('tie','incompatible','repeat'):
            other=deepcopy(q)
            if label=='tie':
                new=masks[:2**((len(host)-len(target))//2)]
            elif label=='incompatible':
                # In the four-edge matching test every member contains H.
                # Other hosts use the empty graph.
                new=masks[:-1]+[(1<<(len(host)//2))-1]
                if target=='0123':new=[0,1,2,3,4]
            else:new=masks[:-1]+[masks[-2]]
            other['hits'][target][1]=new
            yield label+'-'+target,[w,other]
    for pos in range(3):
        z=deepcopy(w)
        z['diamond_test'][pos]+=1
        yield 'spectrum-'+str(pos),[z,q]
    for key in sorted(w['long']):
        z=deepcopy(w)
        z['long'][key][2][0]+=1
        yield 'extended-'+key,[z,q]
    for term in ('base','square'):
        for key in w[term]:
            z=deepcopy(w)
            z[term][key]+=1
            yield term+'-'+key,[z,q]
    for key in w['degree_cases']:
        z=deepcopy(w)
        z['degree_cases'][key].append(1)
        yield 'degree-'+key,[z,q]
    for k in ('01','0123','03121323','021425343545','0102132434','010212343545'):
        for j in (0,1):
            z=deepcopy(w)
            z['groups'][k][j]^=1
            yield 'aut-'+k+'-'+str(j),[z,q]
    for k in sorted(w['panels']):
        z=deepcopy(w)
        z['panels'][k]['ratios'][1][0]='0'
        yield 'biased-'+k,[z,q]
    for i in range(4):
        z=deepcopy(w)
        z['controls'][i]-=1
        yield 'K4-'+str(i),[z,q]
    for title,key,value in [('oversized',2,[0,1,2,3,128]),('negative',2,[-1,0,1,2,3]),
                             ('loop',1,'000412233456'),('repeated-edge',1,'010112233456'),
                             ('seven-conflict',2,[0,1,2,3,4,5,6,7,8,9,10,11,12,16,17,18,20])]:
        z=deepcopy(w)
        z['extras']['seven'][key]=value
        yield title,[z,q]
    z=deepcopy(w)
    z['extras']['seven']=['0123','01234567',[0,1,2,4,8]]
    yield 'seven-eight-vertex',[z,q]
    z=deepcopy(w)
    z['panels']['C4']=deepcopy(z['panels']['C5'])
    yield 'panel-C4-as-C5',[z,q]
    z=deepcopy(w)
    z['long']['AAA'],z['long']['EEEEE']=z['long']['EEEEE'],z['long']['AAA']
    yield 'long-AAA-EEEEE-swap',[z,q]
    z=deepcopy(w)
    z['base']['m']=True
    yield 'boolean',[z,q]
    z=deepcopy(w)
    del z['extras']['seven']
    yield 'missing',[z,q]
    z=deepcopy(q)
    del z['hits']['0123']
    yield 'lost-hit',[w,z]

def main():
    trials=list(cases())
    names=[t for t,_ in trials]
    if len(set(names))!=len(names):raise RuntimeError('duplicate mutant')
    payload=''.join(json.dumps(record,separators=(',',':'))+'\n' for _,record in trials)
    opts=['-I','-B']+['-O']*sys.flags.optimize
    for opt in sys.warnoptions:opts.extend(['-W',opt])
    errors=[]
    survivors=[]
    for script in ('verify_fh3644.py','independent_recheck.py'):
        result=subprocess.run([sys.executable,*opts,str(HERE/script),'--batch'],input=payload,
                              text=True,capture_output=True,cwd=HERE,check=False)
        responses=result.stdout.splitlines()
        if result.returncode or result.stderr or len(responses)!=len(trials) or responses[0]!='ACCEPT':
            errors.append((script,result.returncode,result.stderr[-300:]))
            continue
        for tag,line in zip(names[1:],responses[1:]):
            if line=='ACCEPT':survivors.append((script,tag))
            elif line!='REJECT':errors.append((script,tag,line))
    if survivors or errors:raise RuntimeError((survivors,errors))
    print('MUTATION PASS |',len(trials)-1,'mutants x 2 checkers | controls accepted | 100% killed | 0 survivors | 0 crashes')

if __name__=='__main__':main()
