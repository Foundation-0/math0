"""Matched fixed budgets and a separate ideal mean-rate scalar comparison."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="2",
                  OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
                  BLIS_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1")
import csv
import math
from pathlib import Path
import sys
import numpy as np

CALIBRATION = 8192
TEST = 32768
BATCH = 512
SEED = 20261227


def sparse(n, law, bits):
    # P(nonzero)=p. Its sign costs one additional bit when present.
    left, right = 0.0, 0.5
    for _ in range(65):
        p = (left + right) / 2
        h = -p * math.log2(p/2) - (1-p) * math.log2(1-p)
        if h*n < bits:
            left = p
        else:
            right = p
    if law == "gaussian":
        lo, hi = 0.0, 12.0
        for _ in range(65):
            t = (lo + hi) / 2
            if math.erfc(t / math.sqrt(2)) > p:
                lo = t
            else:
                hi = t
        centroid = math.sqrt(2/math.pi)*math.exp(-t*t/2)/p
    else:
        t = -math.log(p)/math.sqrt(2)
        centroid = t + 1/math.sqrt(2)
    return p, t, centroid


def compare(n, law, out):
    f = Path(__file__).resolve().parents[1] / "data" / f"code{n}.txt"
    a = np.array([[int(c) for c in row] for row in f.read_text().splitlines()],
                 dtype=np.float64)
    m = len(a)
    directions = (a - 7/n)/math.sqrt(7*(1-7/n))
    if not np.allclose((directions**2).sum(axis=1), 1, atol=1e-14, rtol=0):
        raise ArithmeticError("nonunit directions")
    bits = (m-1).bit_length()
    sub = 2**(bits-1)
    rng = np.random.default_rng([SEED, n, int(law == "laplace")])
    order = rng.permutation(m)
    directions = np.ascontiguousarray(directions[order].T)
    sign_level = math.sqrt(2/math.pi) if law == "gaussian" else 1/math.sqrt(2)
    p, threshold, level = sparse(n, law, bits)
    losses = []
    for size in [CALIBRATION, TEST]:
        x = (rng.standard_normal((size, n)) if law == "gaussian" else
             rng.laplace(0.0, 1/math.sqrt(2), (size, n)))
        maxima = np.empty((2, size))
        for start in range(0, size, BATCH):
            window = slice(start, start+BATCH)
            dots = x[window] @ directions
            maxima[0, window] = dots.max(axis=1)
            maxima[1, window] = dots[:, :sub].max(axis=1)
        if size == CALIBRATION:
            # Unit directions make the optimal common radius the mean projection.
            radii = maxima.mean(axis=1)
            continue
        energy = (x*x).sum(axis=1)
        vq = (energy + radii[:, None]**2 - 2*radii[:, None]*maxima)/n
        for index, count in enumerate((bits, bits-1)):
            scalar = (energy + count*sign_level**2
                      - 2*sign_level*np.abs(x[:, :count]).sum(axis=1))/n
            losses.append(("fixed", count, index, scalar, float(count)))
        nz = np.abs(x) > threshold
        sparse_x = np.where(nz, np.sign(x)*level, 0.0)
        err = ((x - sparse_x)**2).mean(axis=1)
        cost = -n*(nz.mean()*math.log2(p/2) + (1-nz.mean())*math.log2(1-p))
        losses.append(("mean", bits, 0, err, cost))
    for kind, rate, i, scalar, actual in losses:
        delta = scalar - vq[i]
        se = delta.std(ddof=1)/math.sqrt(TEST)
        numbers = [actual, radii[i], vq[i].mean(), scalar.mean(),
                   delta.mean(), se, (delta > 0).mean()]
        if not np.isfinite(numbers).all():
            raise ArithmeticError("nonfinite result")
        out.writerow([n, law, kind, rate, m if i == 0 else sub,
                      *(f"{v:.8f}" for v in numbers)])


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("n law scalar bits words scalar_bits radius vector_mse scalar_mse "
                    "scalar_minus_vector paired_se fraction_vector_better".split())
    for width in (37, 38, 39, 40, 41, 42, 43):
        for source in ("gaussian", "laplace"):
            compare(width, source, writer)
