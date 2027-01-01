import numpy as np
from math import comb
from stab import group_elements
from terw import Iset, gamma
from sdp2 import canon, structure, block_maps
def typ(a,b):
    i=sum(x!=0 for x in a); j=sum(x!=0 for x in b); t=sum(x!=0 and y!=0 for x,y in zip(a,b)); p=sum(x!=0 and x==y for x,y in zip(a,b)); return (i,j,t,p)
def gtilde_stab(gens_labels_signed, n):
    """Gamma-tilde averaged values for a stabilizer code: Gamma_{E,F}=1 iff E,F (labels) in S. returns dict canon->value"""
    S=[l for l,ph in gens_labels_signed]
    cnt={}
    for a in S:
        for b in S:
            v=typ(a,b); cnt[v]=cnt.get(v,0)+1
    Is,BMc,keys,kid=structure(n)
    z=np.zeros(len(keys))
    for v,c in cnt.items():
        z[kid[canon(v)]]=c/gamma(n,*v)
    return z
def check(z,n,K):
    res={}
    for which in ('G1','G2','G3','G4'):
        mn=9
        for lab,sz,Mlin,c0,s in block_maps(n,K,which):
            X=(Mlin@z+c0).reshape(sz,sz); mn=min(mn,np.linalg.eigvalsh((X+X.T)/2).min())
        res[which]=mn
    return res
