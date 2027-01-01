"""Compare the 41-coordinate seed with the repaired code on identical samples."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="2",
                  OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", BLIS_NUM_THREADS="1")
from pathlib import Path
import csv
import sys
import numpy as np

DATA = Path(__file__).resolve().parents[1]/"data"


def columns(lines):
    a = np.array([[float(c) for c in row] for row in lines])
    a -= 7/41
    return np.ascontiguousarray(a.T/np.sqrt(7*(1-7/41)))


def run():
    old = (DATA/"seeds"/"a41.8.7.1851H").read_text().splitlines()[1:]
    seed = columns([format(int(x, 16), "041b") for x in old])
    repaired = columns((DATA/"code41.txt").read_text().splitlines())
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["law", "seed_mse", "new_mse", "seed_minus_new", "paired_se"])
    for i, name in enumerate(["gaussian", "laplace"]):
        rng = np.random.default_rng([20261227, 41, i])
        # Consume the subset permutation used in the main experiment.
        rng.permutation(1861)
        scores = []
        for length in (8192, 32768):
            x = (rng.laplace(0, 1/np.sqrt(2), size=(length, 41)) if i else
                 rng.standard_normal((length, 41)))
            values = np.array([np.concatenate([(block @ dirs).max(axis=1)
                              for block in np.split(x, length//512)])
                              for dirs in (seed, repaired)])
            scores.append(values)
        gain = scores[0].mean(axis=1, keepdims=True)
        errors = ((x*x).sum(axis=1) + gain**2 - 2*gain*scores[1])/41
        diff = errors[0] - errors[1]
        stats = [*errors.mean(axis=1), diff.mean(), diff.std(ddof=1)/np.sqrt(len(diff))]
        writer.writerow([name, *(f"{value:.8f}" for value in stats)])


if __name__ == "__main__":
    run()
