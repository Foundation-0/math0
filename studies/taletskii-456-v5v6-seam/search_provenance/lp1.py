import sys,json,math;sys.path.insert(0,'/tmp/talet')
from rows import *
import numpy as np,highspy,time
from scipy.sparse import csr_matrix
from fractions import Fraction as Q
cert=json.load(open('../prior_45_seal/cert_mixed_45.json'))
names=cert['names'];den=cert['scale']
old=set(names)
allrows=[]
for g in (ordinary,diamonds,fans,cliques,ports):
    allrows+=list(set(g()))
six=sixes()
L=math.log(2)/4
def setup(i,t):
    mu=(i+t)/16;w=cert['weights'][i]
    val={n:((1-t)*a+t*b)/den for n,a,b in zip(names,*w)}
    ds=m.bin_data(i,16)[3]
    H=max(w[0][names.index('W%d'%h)]+w[1][names.index('W%d'%h)] for h in range(5))/2/den
    return mu,val,ds,H
if __name__=="__main__":
    print([n for n in names if n[0] in 'U'][:60])
    # old categories with capacity-2 sharing
    for i in (0,4,8,12,15):
        mu,val,ds,H=setup(i,.5);worst=1e9
        for cat,row in allrows:
            if cat[0]!='U': continue
            v=0
            sp=cat.replace('Uo3_3','Uq11')
            for n,d,c in row:
                n2=n.replace('Uo3_3','Uq11').replace('PUo','PUo')
                if n2.startswith('P'): 
                    key='P'+cat+n2[-1]
                    if 'Uo3_3' in key: continue
                    x=val[key]
                elif n2=='target': x=1
                else: x=val[n2]
                v+=c*x*mu**d
            if v<worst: worst=v;w=(cat,row)
        print(i,mu,'worst old-with-cap2',worst,w[0])
