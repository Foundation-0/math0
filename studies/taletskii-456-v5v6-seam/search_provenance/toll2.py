import sys;sys.path.insert(0,'/tmp/talet')
from rows import m
import json
from fractions import Fraction as Q
cert=json.load(open('../prior_45_seal/cert_mixed_45.json'));names=cert['names']
def path_toll():
    out={}
    for s in range(1,6):
        tot=Q(0)
        for i in range(16):
            mu=Q(i+1,16);L,R=(dict(zip(names,x)) for x in cert['weights'][i])
            qh=max(L[n]+R[n] for n in names if n.startswith('PUq') and len(n)==5);J=Q(0)
            for k in range(3):
                for j in range(3-k):
                    old=m.deletion_factor(mu,j)
                    for a in range(1,min(s,3-j)+1):
                        new=1+mu+(1-mu)*Q(16,17)**(3-j-a)*Q(32,33)**a
                        J=max(J,m.boost(mu,k)*(1-old/new))
            tot+=qh*J*Q(9,8)*Q(9,5)**3/10/(2*cert['scale']*16)
        out[s]=tot
    return out
if __name__=='__main__': print({s:round(float(x),6) for s,x in path_toll().items()})
