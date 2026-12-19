"""Finite cross-checks around the transition points. Emit a post-run manifest."""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
SOURCES = ['certificate.json','ideas/dual.json','neighbor317/witness.json','nonproduct/runs.json',
           'baseline/certificate.json']
files = {name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}

def test(ok,description):
    if not ok:
        raise ValueError(description)

def threshold():
    out = []
    for p in [5,7,11,13,17,23,29,37,41,53]:
        for n in sorted({p-1,p,p+1,2*p-1,2*p,2*p+1,3*p-1,3*p,3*p+1,p*p-1,p*p,p*p+1}):
            L = lcm(*range(1,n+1))
            prime_power = p*p if n>=p*p else p
            live = [a for a in range(1,n+1) if L//a % p]
            expected = list(range(prime_power,n+1,prime_power)) if n>=p else list(range(1,n+1))
            test(live==expected,'prime power switch')
            # At n<p, L is a unit and no pole test is applied.
            mod = {0}
            if n>=p:
                for a in live:
                    mod |= {(z+L//a)%p for z in mod}
            out.append([p,n,prime_power if n>=p else 0,len(live),len(mod) if n>=p else None])
    return out

def costs():
    ans = {}
    for n in (2,3,4):
        L=lcm(*range(1,n+1))
        S={0}
        for k in range(1,n+1):
            S |= {a+L//k for a in S}
        visits=[0]*6
        for x,y,z in product(S,repeat=3):
            for i,a in enumerate([x,x-y,x-z,x-y-z,x+z-y,x+y-z]):
                visits[i]+=int(a==0)
        ans[str(n)]=[len(S)**3,visits]
    return ans

def missing_signs():
    # Independent enumeration of signed and unsigned spectra at a small cutoff.
    s={Q(0)}
    for n in range(1,10):
        s |= {x+Q(1,n) for x in s}
    signed={x-y for x in s for y in s}
    bycoeff={Q(0)}
    for n in range(1,10):
        bycoeff={x+Q(i,n) for x in bycoeff for i in (-1,0,1)}
    test(bycoeff==signed,'signed difference')
    u=min(abs(x-1) for x in s if x!=1)
    v=min(x for x in signed if x>0)
    test(v==Q(1,630) and u==Q(1,252),'target obstruction')
    return [len(s),len(signed),str(u),str(v)]

def grid():
    slopes=[]
    for q in [Q(43,40),Q(269,250),Q(1076085075281249685,10**18),Q(1077,1000)]:
        cuts=sorted({1/q,Q(1)}|{q**i/h for i in range(17) for h in [2,3] if 1/q<q**i/h<1})
        events=[]
        for x,y in zip(cuts,cuts[1:]):
            i,j=(next(k for k in range(17) if q**k>=y*h) for h in (2,3))
            events.append((i,j,(y-x)/(1-1/q)))
        test(all(sum(m/q**e[t] for *e,m in events)==Q(1,t+2) for t in range(2)),'phase moments')
        slopes.append([str(q),[[i,j,str(m)] for i,j,m in events]])
    return slopes

def main():
    trials=json.loads((ROOT/'nonproduct/runs.json').read_bytes())
    old=json.loads((ROOT/'baseline/certificate.json').read_bytes())
    hits=[]
    for n,greedy,reserve,restricted,best in trials:
        units=[abs(Q(*v[:2])) for v in (greedy,reserve,restricted,best)]
        test(units[2]>units[3] and units[0]>units[3],'restricted or greedy tie')
        if units[1]==units[3]:
            hits.append(n)
        if n<=32:
            test(units[-1]==Q(*old['gaps'][n-1]),'old gap')
    test(hits==[28],'slack anomaly')
    obj={'sha256':files,'threshold fields':['p','N','max power or zero','live weights','number of residues'],
         'thresholds':threshold(),'phase weights':grid(),'total triples and zero counts':costs(),
         'slack ties':hits,'unsigned count, signed count, delta, M':missing_signs(),
         'falsified':['greedy always optimal','upper-half primes can always be omitted',
                      'signed minimum transfers to fixed target one','every geometric trial has the same phases']}
    print(json.dumps(obj,indent=1))
if __name__=='__main__':
    main()
