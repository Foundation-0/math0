import sys, time, json
from fractions import Fraction as Fr
from sdp3 import solve_dual, exactify, ldl_psd
def run(n,K,d,use):
    t=time.time(); info,sol=solve_dual(n,K,d,use,True)
    if info['c'] is None or info['c']>=0: return None, f"c*={info['c']}"
    cert=exactify(n,K,sol)
    ok=all(ldl_psd(Y)[0] for lab,sz,Y in cert['Y']) and all(q>=0 for k,nm,q in cert['nu'] if k=='ge') and cert['c']<0
    return (cert if ok else None), f"c*={info['c']:.3e} t={info.get('t')} exact_c={float(cert['c']):.3e} ok={ok} [{time.time()-t:.0f}s]"
if __name__=='__main__':
    n,K,d=map(int,sys.argv[1:4])
    for use in (('G1',),('G1','G2'),('G1','G3'),('G1','G2','G3','G4')):
        cert,msg=run(n,K,d,use); print(n,K,d,use,msg,flush=True)
        if cert:
            S=lambda x: f"{x.numerator}/{x.denominator}"
            out={'blocks':[{'which':lab[0],'a':lab[1],'k':lab[2],'Y':[[S(x) for x in row] for row in Y]} for lab,sz,Y in cert['Y'] if any(x!=0 for row in Y for x in row)],
                 'nu':{nm:S(q) for k,nm,q in cert['nu'] if q!=0},'c':S(cert['c']),'blocks_used':list(use)}
            json.dump(out,open(f'sdpraw_{n}_{K}_{d}.json','w')); break
