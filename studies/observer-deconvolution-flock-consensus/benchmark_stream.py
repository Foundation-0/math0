"""Held-out causal readouts of the same quantized trajectory, with no feedback."""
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
from datetime import datetime, timezone
from itertools import product
import numpy as np
from scipy.fft import dct
from scipy.special import log_softmax

def digest(*arrays):
    h = hashlib.sha256()
    for a in arrays:
        h.update(a.tobytes())
    return h.hexdigest()

def rms(x):
    return x / np.sqrt(np.mean(x*x, axis=1, keepdims=True) + 1e-5)

def quant(x, bits):
    # Signed INT codes. Floating point emulation after dequantization.
    high = (1 << (bits-1)) - 1
    scale = np.max(np.abs(x), axis=1, keepdims=True) / high
    scale[scale == 0] = 1
    codes = np.rint(x / scale).clip(-high, high).astype(np.int8)
    return codes * scale

def pairs(x):
    return np.ascontiguousarray(x).view(np.complex128)

def real(z):
    return np.ascontiguousarray(z).view(np.float64)

def weights(rng, d, spectrum):
    if spectrum is None:
        w = rng.standard_normal((d, d))
    else:
        scales = np.interp(np.linspace(0, 959, d), np.arange(960), spectrum)
        # D S P C where D and C are orthogonal DCT bases, S signed diagonal.
        # Also permute and sign both external coordinate systems.
        c = dct(np.eye(d), norm='ortho', axis=0, workers=1)
        temp = c[rng.permutation(d)] * (scales * rng.choice([-1, 1], d))[:, None]
        w = dct(temp, norm='ortho', axis=0, workers=1)
        w = w[rng.permutation(d)][:, rng.permutation(d)]
        w *= rng.choice([-1, 1], (d, 1)) * rng.choice([-1, 1], (1, d))
    return np.ascontiguousarray(w * (np.sqrt(d) / np.linalg.norm(w)))

def measure(x, y, logits):
    signal, error = np.sum(x*x), np.sum((x-y)**2)
    cosine = np.mean(np.sum(x*y, axis=1)/(np.linalg.norm(x,axis=1)*np.linalg.norm(y,axis=1)))
    z, t = pairs(x), pairs(y)
    mag = np.abs(z)*np.abs(t)
    phase = np.mean(np.divide((z*t.conj()).real, mag, where=mag>0, out=np.zeros_like(mag)))
    out = [10*np.log10(signal/error), cosine, phase]
    if logits is not None:
        head, truth = logits
        estimate = log_softmax(y @ head, axis=1)
        kl = np.sum(np.exp(truth)*(truth-estimate))/x.shape[0]
        hits = int(np.count_nonzero(truth.argmax(1)==estimate.argmax(1)))
        out.extend([kl, hits/x.shape[0]])
    if not np.isfinite(out).all():
        raise ArithmeticError("non-finite metric")
    return [format(v, '.17g') for v in out] + (['',''] if logits is None else [])

def fit(x, y, drift):
    z, t = pairs(x), pairs(y)
    u = t * drift
    p = (np.abs(z)**2).mean(0)
    h = (z.conj()*u).real.mean(0) / p
    q = (np.abs(u-h*z)**2).mean(0)
    observer = drift * (h*p / (h*h*p+q))
    blind_pair = (z*t.conj()).sum(0) / (np.abs(t)**2).sum(0)
    blind_diag = (x*y).sum(0)/(y*y).sum(0)
    if not np.allclose(observer, drift*(blind_pair*drift.conj()).real,
                       rtol=1e-12, atol=1e-14):
        raise ArithmeticError("projection mismatch")
    return observer, blind_pair, blind_diag

def run(source, d, seed, spectra, scores, latch, coeff):
    cal = spec["calibration"]
    rng = np.random.default_rng([seed, d])
    wrng = np.random.default_rng([seed, d, 1])
    x = rng.standard_normal((cal + spec["test"], d))
    y = {bits:x.copy() for bits in spec["bits"]}
    phi = rng.uniform(.012, .028, d//2) * rng.choice([-1, 1], d//2)
    channel = rng.uniform(.98, 1.02, d//2)*np.exp(1j*phi)
    head = rng.standard_normal((d,spec["logits"]))/np.sqrt(d)
    for layer in range(1, spec["layers"]+1):
        w = weights(wrng, d, None if source=="iid" else spectra[layer-1])
        x = rms(x + .12*(x @ w.T))
        logits = (head, log_softmax(x[cal:] @ head, axis=1)) if layer==32 else None
        for bits in spec["bits"]:
            key = [source, bits, d, seed, layer]
            a = rms(y[bits]+.12*(y[bits] @ quant(w, bits).T))
            b = y[bits] = quant(real(pairs(a)*channel), bits)
            target, observed = x[cal:], b[cal:]
            raw = measure(target, observed, logits)
            latch.writerow(key + [digest(x,b), digest(x[:cal],b[:cal]),
                                    digest(target,observed)] + raw)
            drift = np.exp(-1j*layer*phi)
            gain, pair, diag = fit(x[:cal], b[:cal], drift)
            null = np.roll(gain, 1)
            if layer==32:
                for j in range(d//2):
                    coeff.writerow(key+[j] + [format(v, '.17g') for c in
                        (drift[j],gain[j],null[j],pair[j]) for v in (c.real,c.imag)])
            # RMS: d squares, d-1 adds, division, epsilon, sqrt, d divisions.
            outputs = [
                ("raw", observed, 0, "identity"),
                ("rms", rms(observed), 3*d+2, "rms"),
                ("observer", real(pairs(observed)*gain), 3*d, digest(gain)),
                ("shuffle", real(pairs(observed)*null), 3*d, digest(null)),
                ("blind_pair", real(pairs(observed)*pair), 3*d, digest(pair)),
                ("blind_diag", observed*diag, d, digest(diag))]
            for name, estimate, cost, model in outputs:
                result = raw if name=="raw" else measure(target,estimate,logits)
                scores.writerow(key+[name]+result+[cost,0,model,digest(estimate)])

def main(directory):
    print(datetime.now(timezone.utc).isoformat(), "seal", SEAL, flush=True)
    directory.mkdir(parents=True,exist_ok=True)
    path = ROOT / "spectra.npy"
    if hashlib.sha256(path.read_bytes()).hexdigest() != "14da2f968cfae6fa9b18b36545ba5332f239e02072b2ba3c7bb6dd8bc509d161":
        raise ValueError("fixture mismatch")
    spectra = np.load(path, allow_pickle=False)
    if spectra.shape != (32,960) or not np.all(np.diff(spectra,axis=1)<=0) or spectra.min()<0:
        raise ValueError("spectrum")
    with (directory/"stream.csv").open("x",newline="") as f, \
         (directory/"prefit.csv").open("x",newline="") as p, \
         (directory/"coefficients.csv").open("x",newline="") as c:
        scores,latch,coeff = [csv.writer(a,lineterminator="\n") for a in (f,p,c)]
        key = ["weights","bits","d","seed","layer"]
        metrics = ["snr","cosine","phase","kl","top1"]
        scores.writerow(key+["method"]+metrics+["extra_flops","extra_dense","coeff_sha256","estimate_sha256"])
        latch.writerow(key+["state_sha256","cal_sha256","test_sha256"]+metrics)
        coeff.writerow(key+["pair","dr","di","wr","wi","nr","ni","br","bi"])
        for source,d,seed in product(spec["weights"],spec["widths"],spec["seeds"]):
            run(source,d,seed,spectra,scores,latch,coeff)
            print(source, d, seed, "both bit depths", flush=True)
    print(datetime.now(timezone.utc).isoformat(),"complete")

if __name__=="__main__":
    main(Path(sys.argv[1]))
