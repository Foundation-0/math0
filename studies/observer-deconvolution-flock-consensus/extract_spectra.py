"""Rebuild the portable measured-spectrum fixture from a local BF16 checkpoint."""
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

import numpy as np

def extract(checkpoint, output):
    with checkpoint.open('rb') as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != spec["source_sha256"]:
            raise ValueError("wrong model")
        f.seek(0)
        length = int.from_bytes(f.read(8), "little")
        header = json.loads(f.read(length))
        spectra = []
        for layer in range(spec["layers"]):
            key = f"model.layers.{layer}.self_attn.o_proj.weight"
            record = header[key]
            i, j = record["data_offsets"]
            if (record["dtype"], record["shape"], j-i) != ("BF16", [960, 960], 960*960*2):
                raise ValueError(key)
            f.seek(8+length+i)
            words = np.frombuffer(f.read(j-i), dtype="<u2").astype("<u4")
            w = (words << 16).view("<f4").astype(np.float64).reshape(960, 960)
            s = np.linalg.svd(w, compute_uv=False)
            if not np.isclose(s @ s, np.sum(w*w), rtol=1e-12, atol=0):
                raise ArithmeticError("spectral energy")
            spectra.append(s)
    with output.open("xb") as out:
        np.save(out, np.array(spectra, dtype="<f8"), allow_pickle=False)
    print("checkpoint", spec["source_sha256"])
    print("32 x 960 singular values", hashlib.sha256(output.read_bytes()).hexdigest())

if __name__ == "__main__":
    extract(*map(Path, sys.argv[1:]))
