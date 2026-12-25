"""Shared plumbing: single-threaded BLAS, package path, process pool, stable JSON."""

import os
import sys

for _name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"
_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(_HERE)
for _path in (_HERE, ROOT):
    if _path not in sys.path:
        sys.path.insert(0, _path)

import json  # noqa: E402
import multiprocessing  # noqa: E402

import numpy as np  # noqa: E402


def pmap(fn, jobs, workers):
    """Ordered parallel map. Results do not depend on the number of workers."""
    jobs = list(jobs)
    if workers <= 1:
        return [fn(j) for j in jobs]
    with multiprocessing.get_context("spawn").Pool(workers) as pool:
        return pool.map(fn, jobs, chunksize=1)


def rounded(obj, digits=6):
    if isinstance(obj, dict):
        return {str(k): rounded(v, digits) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [rounded(v, digits) for v in obj]
    if isinstance(obj, (float, np.floating)):
        return round(float(obj), digits) + 0.0
    if isinstance(obj, np.integer):
        return int(obj)
    return obj


def dump(obj, path):
    text = json.dumps(rounded(obj), indent=1, sort_keys=True) + "\n"
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)


def mean_se(values):
    v = np.asarray(values, dtype=float)
    return [float(v.mean()), float(v.std(ddof=1) / np.sqrt(v.size))]


def paired(a, b):
    """Mean paired difference a - b, its 95% normal interval, and the share of replicates with a > b."""
    d = np.asarray(a, dtype=float) - np.asarray(b, dtype=float)
    se = d.std(ddof=1) / np.sqrt(d.size)
    return {"diff": float(d.mean()), "lo": float(d.mean() - 1.96 * se), "hi": float(d.mean() + 1.96 * se),
            "wins": float(np.mean(d > 0))}
