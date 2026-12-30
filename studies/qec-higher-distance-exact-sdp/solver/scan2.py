import sys, time, pickle
from sdp3 import solve_dual, exactify, ldl_psd
jobs=[tuple(map(int,a.split(','))) for a in sys.argv[1:]]
for n,K,d in jobs:
    t=time.time()
    try:
        info,sol=solve_dual(n,K,d,('G1','G2','G3','G4'),True)
        msg=f"c*={info['c']} t={info.get('t')}"
        ok=False
        if info['c'] is not None and info['c']<-1e-6:
            cert=exactify(n,K,sol)
            ok=all(ldl_psd(Y)[0] for lab,sz,Y in cert['Y']) and all(q>=0 for k,nm,q in cert['nu'] if k=='ge') and cert['c']<0
            msg+=f" exact_c={float(cert['c']):.3e} exactOK={ok}"
            if ok: pickle.dump(cert,open(f'cert_{n}_{K}_{d}.pkl','wb'))
    except Exception as e:
        msg='ERR '+repr(e)[:200]
    print(f'n={n} K={K} d={d} {msg} [{time.time()-t:.0f}s]',flush=True)
