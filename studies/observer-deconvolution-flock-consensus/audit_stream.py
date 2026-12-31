"""Reconstruct the registered trajectories and evaluate complex fits via real normal equations."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SEAL = "5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0"
plan = (ROOT / "PREREGISTRATION.json").read_bytes()
if hashlib.sha256(plan).hexdigest() != SEAL:
    raise ValueError("preregistration changed")
spec = json.loads(plan)["stream"]

import csv
import numpy as np
from scipy.fft import dct
from scipy.special import softmax, rel_entr

def require(cond, what):
    if not cond:
        raise ValueError(what)

def same(got, expected):
    require(np.allclose(got,expected,rtol=2e-12,atol=2e-13), "replay mismatch")

def norm(x):
    return x / np.sqrt(np.mean(x*x,axis=1)[:,None]+1e-5)

def lowbit(x,b):
    scale=np.max(abs(x),axis=1)[:,None]/{4:7,8:127}[b]
    return np.rint(x/scale).astype(np.int16)*scale  # map both signed zeros to integer 0

def apply(y,a,b):
    z = np.empty_like(y)
    z[:,::2]=a*y[:,::2]-b*y[:,1::2]
    z[:,1::2]=a*y[:,1::2]+b*y[:,::2]
    return z

def outputs(x,y,theta):
    i,j = x[:,::2],x[:,1::2]
    u,v = y[:,::2],y[:,1::2]
    ss = (u*u+v*v).sum(0)
    c,s = np.cos(theta), -np.sin(theta)
    # Least squares with one parameter on the known phase line.
    t = apply(y,c,s)
    a = ((i*t[:,::2]+j*t[:,1::2]).sum(0))/ss
    p,q = ((i*u+j*v).sum(0))/ss, ((j*u-i*v).sum(0))/ss
    return a*c,a*s,p,q,(x*y).sum(0)/(y*y).sum(0)

def evaluate(x,y):
    def cosine(a,b):
        xnorm = np.linalg.norm(a,axis=-1)
        ynorm = np.linalg.norm(b,axis=-1)
        den = xnorm*ynorm
        return np.mean(np.divide(np.sum(a*b,axis=-1), den, out=np.zeros_like(den), where=den>0))
    return (20*np.log10(np.linalg.norm(x)/np.linalg.norm(x-y)),cosine(x,y),
            cosine(x.reshape(-1,2),y.reshape(-1,2)))

def replay(scores,prefits):
    specs=np.load(ROOT/"spectra.npy",allow_pickle=False)
    count=0
    for kind in ("iid","smol"):
        for d in (256,512,1024):
            C=dct(np.eye(d),axis=0,norm="ortho")
            for seed in range(6201,6206):
                rng=np.random.default_rng([seed,d])
                rw=np.random.default_rng([seed,d,1])
                x=rng.standard_normal((192,d))
                states={4:x,8:x}
                theta=rng.uniform(.012,.028,d//2)*rng.choice([-1,1],d//2)
                channel=rng.uniform(.98,1.02,d//2)*np.exp(1j*theta)
                head=rng.standard_normal((d,128))/np.sqrt(d)
                for layer in range(1,33):
                    if kind=="iid":
                        W=rw.standard_normal((d,d))
                    else:
                        z=np.interp(np.linspace(0,959,d),np.arange(960),specs[layer-1])
                        perm=rw.permutation(d)
                        signed=z*rw.choice([-1,1],d)
                        W=dct(signed[:,None]*C[perm],axis=0,norm="ortho")
                        W=W[rw.permutation(d)][:,rw.permutation(d)]
                        W*=rw.choice([-1,1],(d,1))*rw.choice([-1,1],(1,d))
                        if seed==6201 and layer in (1,32):
                            same(np.linalg.svd(W,compute_uv=False),z)
                    W=np.ascontiguousarray(W*(np.sqrt(d)/np.linalg.norm(W)))
                    x=norm(x+.12*(x@W.T))
                    for b in (4,8):
                        y=states[b]
                        y=norm(y+.12*(y@lowbit(W,b).T))
                        # Keep the same complex ufunc for exact prefit state matching.
                        y=states[b]=lowbit((y.view(np.complex128)*channel).view(np.float64),b)
                        r=next(prefits)
                        for part,key in ((slice(None),"state"),(slice(64),"cal"),(slice(64,None),"test")):
                            h=hashlib.sha256(x[part].tobytes()+y[part].tobytes()).hexdigest()
                            require(h==r[key+"_sha256"],"trajectory "+str((kind,d,seed,layer,b,key)))
                        a,f,p,q,diag=outputs(x[:64],y[:64],theta*layer)
                        u,v=x[64:],y[64:]
                        for label,est in (("raw",v),("rms",norm(v)),("observer",apply(v,a,f)),
                            ("shuffle",apply(v,np.roll(a,1),np.roll(f,1))),
                            ("blind_pair",apply(v,p,q)),("blind_diag",v*diag)):
                            rec=next(scores)
                            require((rec["weights"],int(rec["bits"]),int(rec["d"]),int(rec["seed"]),
                                     int(rec["layer"]),rec["method"])==(kind,b,d,seed,layer,label),"score index")
                            same(evaluate(u,est),[float(rec[k]) for k in ("snr","cosine","phase")])
                            if layer==32:
                                truth=softmax(u@head,axis=1)
                                pred=softmax(est@head,axis=1)
                                same(rel_entr(truth,pred).sum()/128,float(rec["kl"]))
                                same(np.mean(truth.argmax(1)==pred.argmax(1)),float(rec["top1"]))
                            count+=1
    require(next(scores,None) is None and next(prefits,None) is None,"extra records")
    print("Stream audit PASS | 1920 state/calibration/test hashes each |",count,
          "scores | 360 final KL and top-1 pairs | 6 SVD cross-checks")

if __name__=="__main__":
    with (ROOT/"evidence/stream.csv").open() as f, (ROOT/"evidence/prefit.csv").open() as p:
        replay(csv.DictReader(f),csv.DictReader(p))
