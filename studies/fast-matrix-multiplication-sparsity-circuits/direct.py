"""A separated direct sum used for the two-block exponent check."""
from generate import emit
from pathlib import Path
import json
def terms(name):
    return json.loads(Path('results/schemes/sparse_'+name+'.json').read_text())['terms']
def joint():
    a,b=terms('3x3x5'),terms('2x4x5')
    append=[[[*x,*([0]*len(y))] for x,y in zip(r,b[0])] for r in a]
    prepend=[[[*([0]*len(y)),*x] for x,y in zip(r,a[0])] for r in b]
    return append+prepend
if __name__=='__main__':emit(('sum_335_245','sum',[3,3,5,2,4,5],joint(),None,None,'two sparse blocks'))
