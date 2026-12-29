"""Supply original witnesses for offline comparison at each improved rank."""
from generate import emit,load,Path,ProcessPoolExecutor
from oblique import baseline
import csv

def originals():
    with Path('results/improvements.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            if row['metric']!='naive':continue
            p=row['format']
            code=row['scheme']
            if code.startswith('dyadic_'):
                t=baseline()
            else:t=load('.work/'+('rational' if row['field']=='Q' else 'sparse')+p+'.json')
            yield 'prior_'+code,'mm',list(map(int,p.split('x'))),t,None,None,'public support comparator'
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=4) as ex:list(ex.map(emit,originals()))
