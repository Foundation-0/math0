"""Numerical replay of the observer-flock graph evidence, without executing timed kernels."""
import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[variable] = "1"

import csv
import hashlib
import json
import math
import random
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "evidence"
SEAL = "5ef28b859d1ba04667acef810cd59871b23cbcd31cec6207e81519dee0a489b0"
EPS = 0.0001


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def near(observed, expected, field, atol=2e-13, rtol=2e-10):
    values = float(observed), float(expected)
    require(all(map(math.isfinite, values)) and
            math.isclose(*values, abs_tol=atol, rel_tol=rtol),
            f"{field} recorded/replay {values}")


def rows(table):
    with (DATA / f"{table}.csv").open(encoding="ascii", newline="") as handle:
        yield from csv.DictReader(handle)


def timing_summary(row):
    # Internal arithmetic check only. No inference about performance repeatability.
    times = sorted(int(row[f"ns{i}"]) for i in range(1, 6))
    require(times[0] > 0 and times[2] == int(row["median_ns"]), "timing median")


def sparse_graph(kind, n, axes, spectra):
    if kind == "grid":
        # NetworkX's Cartesian graph has coordinate tuples, here mapped in C order.
        G = nx.grid_graph(dim=axes[::-1], periodic=True)
        labels = {node: int(np.ravel_multi_index(node, axes)) for node in G}
        G = nx.relabel_nodes(G, labels)
    else:
        G = nx.random_regular_graph(6, n, seed=62000 + n)
    require(len(G) == n and nx.is_connected(G) and all(d == 6 for _, d in G.degree),
            "connected degree-six graph")
    edges = sorted((min(i, j), max(i, j)) for i, j in G.edges)
    blob = (DATA / f"edges_{kind}_{n}.txt").read_bytes()
    require(blob == "".join(f"{i} {j}\n" for i, j in edges).encode(), "edge list")
    digest = hashlib.sha256(blob).hexdigest()
    # Reconstruct L from an oriented incidence matrix. Solve at both ends of L
    # from an independent initial vector, including the zero mode.
    values = np.tile([1., -1.], len(edges))
    B = csr_matrix((values, np.ravel(edges), np.arange(0, len(values)+1, 2)),
                   shape=(len(edges), n))
    L = (B.T @ B).tocsr()
    start = np.random.default_rng(n + 71000).normal(size=n)
    vals, V = eigsh(L, k=4, which="BE", v0=start, tol=1e-13, ncv=40)
    require(np.linalg.norm(L @ V - V * vals) < 1e-10, "Laplacian residual")
    null, m, _, M = sorted(vals)
    near(null, 0, "constant mode")
    require(0 < m <= M, "spectral range")
    if kind == "regular":
        entry = spectra.pop(str(n))
        for a, b in zip(entry["adjacency_eigenvalues_min_second_largest_max"],
                        (6-M, 6-m, 6), strict=True):
            near(a, b, "adjacency", rtol=2e-12)
        residuals = entry["eigenpair_residual_norms"]
        require(len(residuals) == 3 and all(0 <= r < 1e-10 for r in residuals),
                "recorded residual bound")
    else:
        near(m, 2 - 2 * math.cos(math.tau/max(axes)), "grid gap", rtol=2e-12)
        near(M, 12, "grid maximum", rtol=2e-12)
    return lambda x: L @ x, float(m), float(M), edges, digest


def stress(kind, n, edges, digest, table):
    # Permute indices into canonical edges. Preserve binary64 operations at ties.
    rng = random.Random(n + 63000)
    u = [1.] + [0.] * (n - 1)
    v = u.copy()
    for _ in range(256):
        indices = list(range(len(edges)))
        rng.shuffle(indices)
        for idx in indices:
            i, j = edges[idx]
            a = (u[i] - u[j]) * 0.5
            b = round(127.0 * (v[i] - v[j])) / 254.0
            u[i], u[j] = u[i] - a, u[j] + a
            v[i], v[j] = v[i] - b, v[j] + b
    for method, state in (("float", u), ("quantized", v)):
        row = next(table)
        require((row["graph"], int(row["n"]), row["method"], row["edges_sha256"],
                 int(row["sweeps"])) == (kind, n, method, digest, 256), "stress key")
        err = math.sqrt(math.fsum((z - 1/n)**2 for z in state)/(1 - 1/n))
        near(row["relative_error"], err, method, atol=1e-18, rtol=1e-13)
        near(row["mean_drift"], math.fsum(state)/n - 1/n, "stress drift", atol=1e-17)
        if method == "quantized":
            r = 254 % n
            require(err**2 + 1e-15 >= r*(n-r)/(254**2*(n-1)), "lattice floor")


def replay(key, lap, m, M, digest, row, trace):
    kind, n, method = key
    require((row["graph"], int(row["n"]), row["method"]) == key and
            row["edges_sha256"] == digest, f"result key {key}")
    near(row["m"], m, "gap", rtol=2e-12)
    near(row["M"], M, "maximum", rtol=2e-12)
    wave = method != "diffusion"
    out = {}
    if wave:
        g = {"critical": 1, "under": 0.5, "over": 2}[method] * math.sqrt(m/M)
        alpha, beta = 1/((1+g)*M), (1-g)/(1+g)
        limit = m*EPS**2*(1-1/n)/2
        out.update(g=g, h=M**-0.5, gamma=2*g*math.sqrt(M), energy_limit=limit)
        require(not row["alpha"], "unexpected diffusion step")
    else:
        alpha, beta = 2/(m+M), 0
        out.update(alpha=alpha)
        require(all(not row[f] for f in ("g", "h", "gamma", "energy", "energy_limit",
                                         "max_energy_rise")), "unexpected wave parameters")

    # Work in disagreement coordinates with a momentum state, avoiding the
    # benchmark's two-position update. Energy uses the positive midpoint form.
    x = np.full(n, -1/n)
    x[0] += 1.
    delta = np.zeros(n)
    errors, energies, drifts = [], [], []
    for t in range(100001):
        sample = next(trace)
        require((sample["graph"], int(sample["n"]), sample["method"]) == key and
                int(sample["step"]) == t, f"trace key {key} {t}")
        error = math.sqrt(float(x @ x)/(1 - 1/n))
        drift = float(x.mean())
        errors.append(error)
        drifts.append(abs(drift))
        near(sample["error"], error, f"{key} error {t}")
        near(sample["mean_drift"], drift, "mean drift", atol=5e-15)
        if wave:
            midpoint = x - delta/2
            energy = delta @ (M*delta - lap(delta)/4) + midpoint @ lap(midpoint)
            near(sample["energy"], energy, f"{key} energy {t}", atol=5e-17)
            energies.append(energy)
        else:
            require(not sample["energy"], "unexpected diffusion energy")
        if error <= EPS and (not wave or 0 <= energy <= limit):
            break
        delta = beta*delta - alpha*lap(x)
        x = x + delta
    else:
        raise ArithmeticError("no settling certificate")
    settled = 1 + max(i for i, e in enumerate(errors) if e > EPS)
    first = next(i for i, e in enumerate(errors) if e <= EPS)
    cost = n * ((2*n+7 if wave else 2*n-1) if kind == "dense" else (19 if wave else 15))
    for field, expected in dict(steps=t, first_hit=first, settled=settled, converged=1,
                                flops_per_step=cost, flops=cost*settled).items():
        require(int(row[field]) == expected, f"{key} {field}")
    out.update(prev_error=errors[settled-1], settled_error=errors[settled],
               final_error=errors[-1], max_mean_drift=max(drifts))
    if wave:
        rise = max(0., max(np.diff(energies)))
        require(rise < 1e-11, "energy monotonicity")
        out.update(energy=energies[-1], max_energy_rise=rise)
    for field, value in out.items():
        near(row[field], value, f"{key} {field}", atol=5e-15)
    timing_summary(row)
    return t + 1


def main():
    spec = (ROOT / "PREREGISTRATION.json").read_bytes()
    env = json.loads((DATA / "graph_environment.json").read_text())
    require(hashlib.sha256(spec).hexdigest() == env["preregistration_sha256"] == SEAL,
            "graph specification digest")
    params = json.loads(spec)["graph"]
    spectra = env["regular_spectra"]
    results, trace, stress_rows, mean = tables = [rows(name) for name in
                                                 ("graph", "trace", "stress", "mean")]
    count = 0
    for n, axes in zip(params["sizes"], params["grid_axes"], strict=True):
        for kind in params["graphs"]:
            if kind == "dense":
                def lap(x):
                    return n*x - x.sum()
                m = M = n
                digest = ""
            else:
                lap, m, M, edges, digest = sparse_graph(kind, n, axes, spectra)
                stress(kind, n, edges, digest, stress_rows)
            for method in params["methods"]:
                count += replay((kind, n, method), lap, m, M, digest, next(results), trace)
        row = next(mean)
        require(int(row["n"]) == int(row["flops"]) == n and float(row["relative_error"]) == 0,
                "mean reduction")
        timing_summary(row)
    require(not spectra and all(next(stream, None) is None for stream in tables), "extra rows")
    print(f"Graph audit PASS | 8 sparse spectra | 48 runs | {count} trace rows | "
          "16 stress rows | timing medians checked only")


if __name__ == "__main__":
    main()
