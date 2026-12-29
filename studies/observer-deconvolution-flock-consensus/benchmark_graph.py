"""Observer-flock CPU graph benchmark. Run with a fresh output directory."""
import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
THREAD_VARS = ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
               "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS")
for name in THREAD_VARS:
    os.environ[name] = "1"

import argparse
import csv
import hashlib
import json
import math
import platform
import random
import statistics
from contextlib import ExitStack
from pathlib import Path
from time import perf_counter_ns

import networkx as nx
import numpy as np
import scipy
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh


SEAL = "5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0"
EPS = 1 / 10000
CAP = 100000
TIMINGS = "median_ns ns1 ns2 ns3 ns4 ns5"
SCHEMAS = {
    "graph": ("graph n method m M h g gamma alpha first_hit settled steps converged "
              "prev_error settled_error final_error energy energy_limit max_energy_rise "
              "max_mean_drift flops_per_step flops " + TIMINGS + " edges_sha256"),
    "trace": "graph n method step error energy mean_drift",
    "stress": "graph n method sweeps mean_drift relative_error edges_sha256",
    "mean": "n relative_error flops " + TIMINGS,
}


def make_graph(kind, n, axes, out):
    """Return Laplacian action, adjacency/attention, spectral extrema and evidence."""
    if kind == "dense":
        P = np.full((n, n), 1.0 / n, dtype=np.float64)
        return (lambda x: n * (x - P @ x)), P, float(n), float(n), [], "", {}

    if kind == "grid":
        labels = np.arange(n).reshape(axes)
        edges = [tuple(sorted((int(u), int(v)))) for axis in range(len(axes))
                 for u, v in zip(labels.flat, np.roll(labels, -1, axis=axis).flat)]
        # All sides even. Each 1D Laplacian contributes up to 4.
        m = 4 * math.sin(math.pi / max(axes)) ** 2
        M = 4.0 * len(axes)
    elif kind == "regular":
        G = nx.random_regular_graph(6, n, seed=62000 + n)
        edges = [tuple(sorted((u, v))) for u, v in G.edges]
    else:
        raise ValueError(kind)
    edges.sort()
    if len(edges) != 3 * n or len(set(edges)) != len(edges) or any(u >= v for u, v in edges):
        raise ValueError("Expected a simple undirected graph of degree six")
    raw = "".join(f"{u} {v}\n" for u, v in edges).encode("ascii")
    with (out / f"edges_{kind}_{n}.txt").open("xb") as handle:
        handle.write(raw)
    edge_hash = hashlib.sha256(raw).hexdigest()
    u, v = np.array(edges).T
    A = csr_matrix((np.ones(6 * n), (np.r_[u, v], np.r_[v, u])), shape=(n, n))
    A.sort_indices()
    if (A - A.T).nnz or not np.all(A @ np.ones(n) == 6.0):
        raise ValueError("Invalid sparse adjacency")
    spectral = {}
    if kind == "regular":
        start = np.random.default_rng(64000 + n).standard_normal(n)
        top, hi = eigsh(A, k=2, which="LA", v0=start, tol=0.0)
        bottom, lo = eigsh(A, k=1, which="SA", v0=start, tol=0.0)
        vals = np.r_[bottom, top]
        vecs = np.column_stack((lo, hi))
        residuals = np.linalg.norm(A @ vecs - vecs * vals, axis=0)
        if abs(top[-1] - 6) > 1e-10 or residuals.max() > 1e-10:
            raise ArithmeticError("Insufficient accuracy of the spectral calculation")
        m, M = float(6 - top[0]), float(6 - bottom[0])
        spectral = {"adjacency_eigenvalues_min_second_largest_max": vals.tolist(),
                    "eigenpair_residual_norms": residuals.tolist()}
    if not 0 < m <= M:
        raise ArithmeticError("Nonpositive Laplacian gap")
    return (lambda x: 6.0 * x - A @ x), A, m, M, edges, edge_hash, spectral


def recurrence(n, kind, method, lap, matrix, m, M):
    """One arithmetic schedule per method for both monitoring and timed replay."""
    k = n if kind == "dense" else 6
    if method == "diffusion":
        alpha = 2.0 / (m + M)
        if kind == "dense":
            # m = M = n, so I - alpha L = P exactly.
            step = lambda x, prev: matrix @ x
            cost = n * (2 * n - 1)
        else:
            step = lambda x, prev: x - alpha * lap(x)
            cost = n * (2 * k + 1 + 2)
        return step, cost, ("", "", "", alpha)
    factor = {"critical": 1.0, "under": 0.5, "over": 2.0}[method]
    gamma = factor * 2.0 * math.sqrt(m)
    h = 1.0 / math.sqrt(M)
    g = gamma * h / 2.0
    h2, b, c = h * h, 1.0 - g, 1.0 + g

    def step(x, prev):
        # After the Laplacian, 3 multiplies, 2 subtractions and 1 division per vertex.
        return (2.0 * x - h2 * lap(x) - b * prev) / c

    return step, n * (2 * k + 1 + 6), (h, g, gamma, "")


def monitor(x0, target, scale, key, step, lap, m, M, sink):
    """Keep first hit separate from settling, including all intermediate rebounds."""
    inertial = key[-1] != "diffusion"
    x = prev = x0
    limit = m * EPS**2 * (1.0 - target) / 2.0 if inertial else ""
    energy = prior_energy = rise = ""
    if inertial:
        rise = 0.0
    first, last_miss = None, -1
    errors, drift_max = [], 0.0
    success = False
    for r in range(CAP + 1):
        dx = x - target
        err = float(np.linalg.norm(dx) / scale)
        drift = float(x.mean() - target)
        drift_max = max(drift_max, abs(drift))
        if not math.isfinite(err) or not math.isfinite(drift):
            raise ArithmeticError("Nonfinite graph state")
        errors.append(err)
        if err > EPS:
            last_miss = r
        elif first is None:
            first = r
        if inertial:
            delta = x - prev
            energy = float(M * (delta @ delta) + dx @ lap(prev - target))
            if not math.isfinite(energy):
                raise ArithmeticError("Nonfinite energy")
            if r:
                rise = max(rise, energy - prior_energy)
            prior_energy = energy
        sink.writerow((*key, r, err, energy, drift))
        # Exact energy argument is for mean-preserving states. Record actual
        # drift and require the full state (including the mean) to hit tolerance.
        if err <= EPS and (not inertial or 0 <= energy <= limit):
            success = True
            break
        if r < CAP:
            prev, x = x, step(x, prev)
    settled = last_miss + 1 if success else None
    summary = [first, settled, r, int(success),
               errors[settled - 1] if success else None,
               errors[settled] if success else None,
               errors[-1], energy, limit, rise, drift_max]
    return summary, settled, errors[settled] if success else None


def timed(step, x0, rounds):
    """Exclude all setup and checking, retain temporary allocations in the loop."""
    timings = []
    for run in range(6):
        prev = x = x0
        start = perf_counter_ns()
        for _ in range(rounds):
            prev, x = x, step(x, prev)
        elapsed = perf_counter_ns() - start
        if run:
            timings.append(elapsed)
    return x, [statistics.median(timings), *timings]


def stress_test(kind, n, edges, edge_hash, x0, target, scale, writer):
    # One order for both methods, fresh permutation of the canonical edges
    # per sweep. Each edge sees the immediate results of every earlier edge.
    rng = random.Random(63000 + n)
    x, q = x0.tolist(), x0.tolist()
    for _ in range(256):
        order = edges.copy()
        rng.shuffle(order)
        for i, j in order:
            half = (x[i] - x[j]) / 2.0
            x[i] -= half
            x[j] += half
            half_q = round((q[i] - q[j]) * 127.0) / 254.0
            q[i] -= half_q
            q[j] += half_q
    for method, state in (("float", x), ("quantized", q)):
        final = np.array(state)
        writer.writerow([kind, n, method, 256, final.mean() - target,
                         np.linalg.norm(final - target) / scale, edge_hash])


def run(out):
    raw = Path(__file__).with_name("PREREGISTRATION.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != SEAL:
        raise ValueError("Preregistration digest mismatch")
    spec = json.loads(raw)["graph"]
    out.mkdir(exist_ok=True, parents=True)
    env = {"preregistration_sha256": SEAL, "python": platform.python_version(),
           "numpy": np.__version__, "scipy": scipy.__version__, "networkx": nx.__version__,
           "platform": platform.platform(), "CUDA_VISIBLE_DEVICES": os.environ["CUDA_VISIBLE_DEVICES"],
           "threads": {name: os.environ[name] for name in THREAD_VARS},
           "regular_spectra": {}}
    with ExitStack() as stack:
        writers = {}
        for name, header in SCHEMAS.items():
            handle = stack.enter_context((out / (name + ".csv")).open("x", newline="", encoding="ascii"))
            writers[name] = csv.writer(handle, lineterminator="\n")
            writers[name].writerow(header.split())
        for n, axes in zip(spec["sizes"], spec["grid_axes"], strict=True):
            target, scale = 1.0 / n, math.sqrt(1.0 - 1.0 / n)
            x0 = np.zeros(n, dtype=np.float64)
            x0[0] = 1.0
            for kind in spec["graphs"]:
                lap, matrix, m, M, edges, digest, spectral = make_graph(kind, n, axes, out)
                if spectral:
                    env["regular_spectra"][str(n)] = spectral
                for method in spec["methods"]:
                    key = (kind, n, method)
                    step, flops, params = recurrence(n, kind, method, lap, matrix, m, M)
                    summary, rounds, expected = monitor(x0, target, scale, key, step, lap,
                                                        m, M, writers["trace"])
                    if rounds is None:
                        timing, total = [None] * 6, None
                    else:
                        x, timing = timed(step, x0, rounds)
                        if float(np.linalg.norm(x - target) / scale) != expected:
                            raise ArithmeticError("Monitored and timed states disagree")
                        total = flops * rounds
                    writers["graph"].writerow([*key, m, M, *params, *summary, flops, total,
                                                *timing, digest])
                if edges:
                    stress_test(kind, n, edges, digest, x0, target, scale, writers["stress"])
                print(f"{kind} N={n} complete", flush=True)
            # N-1 additions and one division, with a local broadcast to all N entries.
            mean, timing = timed(lambda x, prev: np.full_like(x, x.mean()), x0, 1)
            writers["mean"].writerow([n, np.linalg.norm(mean - target) / scale, n, *timing])
    with (out / "graph_environment.json").open("x", encoding="utf-8") as handle:
        json.dump(env, handle, sort_keys=True, indent=2)
        handle.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_directory", type=Path)
    run(parser.parse_args().output_directory)
