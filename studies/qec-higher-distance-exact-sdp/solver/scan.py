import sys, time, json, pickle
from sdp3 import *
from lpcore import lp_feasible
def try_cert(n,K,d,use,sh):
    try:
        info,sol=solve_dual(n,K,d,use,sh)
    except Exception as e:
        return False, 'solve-err '+str(e)[:60], None
    if info['c'] is None or info['c']>=0: return False, f"c*={info['c']}", None
    try:
        cert=exactify(n,K,sol)
    except Exception as e:
        return False, 'exact-err '+str(e)[:60], None
    ok=all(ldl_psd(Yr)[0] for lab,sz,Yr in cert['Y']) and all(q>=0 for kind,name,q in cert['nu'] if kind=='ge') and cert['c']<0
    return ok, f"c*={float(info['c']):.3e} t={info.get('t')} exact_c={float(cert['c']):.3e}", cert if ok else None
if __name__=='__main__':
    n,d,Klo,Khi=map(int,sys.argv[1:5])
    use=tuple(sys.argv[5].split(',')) if len(sys.argv)>5 else ('G1','G2','G3','G4')
    # find smallest K in [Klo,Khi] refuted (binary search assuming monotone, verify)
    lo,hi=Klo,Khi   # invariant: hi refuted? check
    res={}
    def test(K):
        t=time.time(); ok,msg,cert=try_cert(n,K,d,use,True); res[K]=(ok,msg)
        print(f'n={n} d={d} K={K} refuted={ok} {msg} [{time.time()-t:.0f}s]',flush=True)
        if ok: pickle.dump(cert,open(f'cert_{n}_{K}_{d}.pkl','wb'))
        return ok
    if not test(hi): print('hi not refuted'); sys.exit()
    while hi-lo>1:
        mid=(lo+hi)//2
        if test(mid): hi=mid
        else: lo=mid
    print(f'RESULT n={n} d={d}: smallest refuted K={hi}  => K_max <= {hi-1}',flush=True)
