from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

checks=[runpy.run_path(f+'.py')['verify'] for f in ('tree','fibres')]
for run in checks:
    run('rows.txt')
original=Path('rows.txt').read_text().splitlines()
with TemporaryDirectory(dir='.') as td:
    f=Path(td)/'mutant.txt'
    result={}
    for i in (1,4,12,32,57,80,94,112,119,125):
        q,a=map(int,original[i].split())
        c=q+1
        while c%3!=1:
            c+=1
        for label,mut in [('drop',[]),('composite',[f'{c} {a}']),
                          ('repeat',[original[0]]),('shift',[f'{q} {(a+1)%q}'])]:
            f.write_text('\n'.join(original[:i]+mut+original[i+1:])+'\n')
            for run in checks:
                try:
                    run(f)
                except ValueError as exc:
                    if label in ('drop','shift') and not str(exc).startswith('hole '):
                        raise
                else:
                    raise RuntimeError((i,label,'accepted'))
            result[label]=result.get(label,0)+1
    print('rejected by each verifier',result)
