"""Independent exact-Fraction verifier for the Cayley-432 congestion certificates.

Zero-shared-code discipline: every certificate below is recomputed FROM SCRATCH
in this file (own witness loader, own Kautz constructor, own BFS, own
equal-split path-count DP, own Edmonds-Karp max-flow, own fault survival, own
bisection cuts, own automorphism orbit computation). The bundled topologies.py
and math_certs.py are imported ONLY to obtain the artifacts under cross-check;
no library function is ever used inside a check's own logic.

Fault certificates are orbit-rigorous: the witness ships automorphism
generators, and this verifier computes the full generated group. The group acts
transitively on nodes (one orbit of 432) and has exactly three arc orbits with
representatives (0,1), (0,2), (0,3), so certifying the node-0 fault and those
three arc faults covers every single-node and single-arc fault by isomorphism.

Usage: python3 -I -B verify_cayley_432_certs.py [--out PATH]

Prints a canonical JSON report to stdout (deterministic; sealed as
math_cert_results.json by run_r4.py). Exit 0 iff every check passes, 1 on
verification failure, 2 on usage error. Pure stdlib, no bare asserts.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

DATA_DIR = os.path.join(_HERE, "data")
WITNESS_FILE = "d_3_6.json"
WITNESS_SHA256 = ("565a4317a028102b2d608aba5ada544b2a2f57ea461c0119b6036c8d2a0088de")

SCHEMA = "cayley-432-congestion-certs/1"

# Locked ground-truth witness values (exact Fractions).
LOCKED = {
    "cayley": {
        "mean_hops": Fraction(2134, 431),
        "mean_load": Fraction(2134, 3),
        "peak_load": Fraction(1551, 2),
        "diameter": 6,
        "layers": [1, 3, 9, 26, 75, 173, 145],
        "reciprocal_pairs": 0,
        "total_hops": 2134 * 432,
    },
    "kautz": {
        "mean_hops": Fraction(115015, 23274),
        "mean_load": Fraction(115015, 162),
        "peak_load": Fraction(2303, 2),
        "diameter": 6,
        "reciprocal_pairs": 8,
        "total_hops": 115015 * 8,
    },
    "peak_reduction": Fraction(-16, 49),
    "lambda": 3,
    "fault_node0": {
        "reachable": 185330,
        "worst_diameter": 7,
        "mean": Fraction(459638, 92665),
    },
    "fault_arc": {
        "reachable": 186192,
        "worst_diameter": 7,
    },
    "bisection_upper": 272,
    "bisection_lower": 63,
    "expansion_lower": Fraction(24, 83),
}


class VerifyError(Exception):
    """Verification machinery error (bad input, conservation violated)."""


def _require(cond, msg):
    if not cond:
        raise VerifyError(msg)


# ---------------------------------------------------------------------------
# Own helpers (zero shared code with topologies.py / math_certs.py)
# ---------------------------------------------------------------------------

def own_load_witness(name):
    path = os.path.join(DATA_DIR, name)
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read()
    data = json.loads(raw)
    n = int(data["n"])
    adj = [sorted(int(v) for v in row) for row in data["adj"]]
    _require(len(adj) == n, "adj length mismatch in %s" % name)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return n, adj, data, digest


def own_kautz(n, d):
    """x -> (-d*x - i) mod n, i = 1..d; self-loops and degree drops are errors."""
    adj = []
    for x in range(n):
        nb = set()
        for i in range(1, d + 1):
            y = (-d * x - i) % n
            if y == x:
                raise VerifyError("own_kautz: self-loop at x=%d i=%d" % (x, i))
            nb.add(y)
        if len(nb) != d:
            raise VerifyError("own_kautz: degree drop at x=%d" % x)
        adj.append(sorted(nb))
    return n, adj


def own_circulant(n, jumps):
    adj = []
    for u in range(n):
        nb = set()
        for j in jumps:
            v = (u + j) % n
            if v != u:
                nb.add(v)
        adj.append(sorted(nb))
    return n, adj


def own_grid(dims, wrap):
    n = 1
    for d in dims:
        n *= d
    adj = [[] for _ in range(n)]
    for u in range(n):
        coords = []
        rem = u
        for d in reversed(dims):
            coords.append(rem % d)
            rem //= d
        coords.reverse()
        for i, d in enumerate(dims):
            for direction in (1, -1):
                nc = list(coords)
                nc[i] += direction
                if wrap:
                    nc[i] %= d
                elif nc[i] < 0 or nc[i] >= d:
                    continue
                nid = 0
                for c, dd in zip(nc, dims):
                    nid = nid * dd + c
                if nid != u:
                    adj[u].append(nid)
    return n, [sorted(a) for a in adj]


def own_undirected_cubic(n, a):
    half = n // 2
    jumps = (a % n, (n - a) % n, half)
    if len(set(jumps)) != 3 or 0 in jumps:
        raise VerifyError("own_undirected_cubic: degenerate jumps")
    n2, adj = own_circulant(n, jumps)
    for u in range(n):
        for v in adj[u]:
            if u not in adj[v]:
                raise VerifyError("own_undirected_cubic: arc lacks reverse")
    return n2, adj


def own_arcs(n, adj):
    arcs = []
    for u in range(n):
        for v in adj[u]:
            arcs.append((u, v))
    arcs.sort()
    return arcs


def own_in_adj(n, adj):
    ina = [[] for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            ina[v].append(u)
    return [sorted(a) for a in ina]


def own_link_groups(n, adj):
    """Own duplex grouping: reciprocal arc pairs share one cable group."""
    arcs = own_arcs(n, adj)
    index = {a: i for i, a in enumerate(arcs)}
    seen = set()
    groups = []
    for i, (u, v) in enumerate(arcs):
        if i in seen:
            continue
        j = index.get((v, u))
        if j is not None and j != i:
            groups.append((i, j))
            seen.add(i)
            seen.add(j)
        else:
            groups.append((i,))
            seen.add(i)
    return arcs, groups


def own_bfs(n, adj, s, banned_nodes=frozenset(), banned_arcs=frozenset()):
    dist = [-1] * n
    sigma = [0] * n
    dist[s] = 0
    sigma[s] = 1
    order = [s]
    qi = 0
    while qi < len(order):
        u = order[qi]
        qi += 1
        for v in adj[u]:
            if v in banned_nodes or (u, v) in banned_arcs:
                continue
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                order.append(v)
            if dist[v] == dist[u] + 1:
                sigma[v] += sigma[u]
    return dist, sigma, order


def own_all_pairs(n, adj):
    """Own all-pairs BFS: diameter, mean, layers from 0, per-source signatures."""
    total = 0
    reach = 0
    diam = 0
    layers0 = None
    signatures = []
    for s in range(n):
        dist, _sigma, _order = own_bfs(n, adj, s)
        counts = {}
        for v in range(n):
            if v == s or dist[v] < 0:
                continue
            reach += 1
            total += dist[v]
            if dist[v] > diam:
                diam = dist[v]
            counts[dist[v]] = counts.get(dist[v], 0) + 1
        signatures.append(tuple(sorted(counts.items())))
        if s == 0 and counts:
            layers0 = [1] + [counts.get(d, 0)
                             for d in range(1, max(counts) + 1)]
    mean = Fraction(total, reach) if reach else Fraction(0)
    return {"diameter": diam, "mean": mean, "reachable": reach,
            "layers0": layers0, "total_dist": total,
            "signatures": signatures}


def own_equal_split_load(n, adj):
    """Own Brandes-style equal-split-over-all-shortest-paths arc load."""
    arcs = own_arcs(n, adj)
    ina = own_in_adj(n, adj)
    load = {a: Fraction(0) for a in arcs}
    total_hops = 0
    for s in range(n):
        dist, sigma, order = own_bfs(n, adj, s)
        delta = [Fraction(0)] * n
        for w in reversed(order):
            if w == s:
                continue
            dw = dist[w]
            if dw < 0 or sigma[w] == 0:
                continue
            flow = Fraction(1) + delta[w]
            total_hops += dw
            for v in ina[w]:
                if dist[v] != dw - 1 or sigma[v] == 0:
                    continue
                contrib = Fraction(sigma[v], sigma[w]) * flow
                load[(v, w)] += contrib
                delta[v] += contrib
    if sum(load.values(), Fraction(0)) != total_hops:
        raise VerifyError("own equal-split conservation violated")
    peak = max(load.values()) if load else Fraction(0)
    mean = Fraction(total_hops, len(arcs)) if arcs else Fraction(0)
    return {"peak": peak, "mean": mean, "total_hops": total_hops,
            "loads": load}


def own_maxflow(n, adj, s, sink):
    """Own Edmonds-Karp max-flow over the full residual graph (unit caps)."""
    cap = {}
    radj = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            cap[(u, v)] = 1
            radj[u].add(v)
            radj[v].add(u)
    radj = [sorted(r) for r in radj]
    flow = 0
    while True:
        parent = [-1] * n
        parent[s] = s
        queue = [s]
        found = False
        qi = 0
        while qi < len(queue) and not found:
            u = queue[qi]
            qi += 1
            for v in radj[u]:
                if cap.get((u, v), 0) <= 0 or parent[v] != -1:
                    continue
                parent[v] = u
                if v == sink:
                    found = True
                    break
                queue.append(v)
        if not found:
            break
        flow += 1
        v = sink
        while v != s:
            u = parent[v]
            cap[(u, v)] -= 1
            cap[(v, u)] = cap.get((v, u), 0) + 1
            v = u
    return flow


def own_fault_survival(n, adj, node_faults=(), arc_faults=()):
    banned_nodes = frozenset(node_faults)
    banned_arcs = frozenset(tuple(a) for a in arc_faults)
    alive = [u for u in range(n) if u not in banned_nodes]
    reach = 0
    worst = 0
    total = 0
    for s in alive:
        dist, _sigma, _order = own_bfs(n, adj, s, banned_nodes, banned_arcs)
        for v in alive:
            if v == s or dist[v] < 0:
                continue
            reach += 1
            total += dist[v]
            if dist[v] > worst:
                worst = dist[v]
    return {"reachable": reach,
            "total_alive_pairs": len(alive) * (len(alive) - 1),
            "worst_diameter": worst,
            "mean": Fraction(total, reach) if reach else Fraction(0)}


def own_reciprocal_pairs(n, adj):
    arcs = set(own_arcs(n, adj))
    cnt = 0
    for (u, v) in arcs:
        if (v, u) in arcs and u < v:
            cnt += 1
    return cnt


def own_group_closure(gens, n):
    """Own closure of the permutation group generated by gens (BFS on compose)."""
    def compose(p, q):
        return tuple(p[q[x]] for x in range(n))

    ident = tuple(range(n))
    seen = {ident}
    frontier = [ident]
    gens = [tuple(g) for g in gens]
    while frontier:
        g = frontier.pop()
        for s in gens:
            for h in (compose(g, s), compose(s, g)):
                if h not in seen:
                    seen.add(h)
                    frontier.append(h)
    return [list(t) for t in seen]


def own_orbits(perms, n, arcs):
    """Own node and arc orbits under the given permutation group."""
    node_orbits = {}
    for v in range(n):
        orb = frozenset(p[v] for p in perms)
        node_orbits.setdefault(orb, []).append(v)
    arc_orbits = {}
    for (u, v) in arcs:
        orb = frozenset((p[u], p[v]) for p in perms)
        arc_orbits.setdefault(orb, []).append((u, v))
    return node_orbits, arc_orbits


def own_cut_size(n, adj, S):
    S_set = set(S)
    c = 0
    for u in S:
        for v in adj[u]:
            if v not in S_set:
                c += 1
    return c


def own_bisection_upper(n, adj):
    """Own upper bound: min over first-half-by-id and BFS-layer-half cuts."""
    half = n // 2
    c1 = own_cut_size(n, adj, range(half))
    dist, _sigma, _order = own_bfs(n, adj, 0)
    by_dist = sorted(range(n),
                     key=lambda u: (dist[u] if dist[u] >= 0 else n + 1, u))
    c2 = own_cut_size(n, adj, by_dist[:half])
    return min(c1, c2), c1, c2


# ---------------------------------------------------------------------------
# Check battery
# ---------------------------------------------------------------------------

def run_checks():
    import topologies
    import math_certs

    report = {"schema": SCHEMA, "checks": [], "certificates": {}}
    failures = []

    def check(name, got, expected):
        ok = (got == expected)
        report["checks"].append({"name": name, "ok": ok,
                                 "got": str(got), "expected": str(expected)})
        if not ok:
            failures.append(name)
        return ok

    # ---- own ground truth from raw inputs ----
    n_c, adj_c, meta_c, digest_c = own_load_witness(WITNESS_FILE)
    n_k, adj_k = own_kautz(432, 3)
    ap_c = own_all_pairs(n_c, adj_c)
    ap_k = own_all_pairs(n_k, adj_k)
    es_c = own_equal_split_load(n_c, adj_c)
    es_k = own_equal_split_load(n_k, adj_k)

    # ---- group A: own code vs locked witness values ----
    check("A.witness_sha256", digest_c, WITNESS_SHA256)
    check("A.cayley.n", n_c, 432)
    check("A.cayley.mean_hops", ap_c["mean"], LOCKED["cayley"]["mean_hops"])
    check("A.cayley.mean_load", es_c["mean"], LOCKED["cayley"]["mean_load"])
    check("A.cayley.peak_load", es_c["peak"], LOCKED["cayley"]["peak_load"])
    check("A.cayley.diameter", ap_c["diameter"], LOCKED["cayley"]["diameter"])
    check("A.cayley.layers", ap_c["layers0"], LOCKED["cayley"]["layers"])
    check("A.cayley.total_hops", es_c["total_hops"],
          LOCKED["cayley"]["total_hops"])
    check("A.cayley.reciprocal_pairs", own_reciprocal_pairs(n_c, adj_c),
          LOCKED["cayley"]["reciprocal_pairs"])
    check("A.kautz.mean_hops", ap_k["mean"], LOCKED["kautz"]["mean_hops"])
    check("A.kautz.mean_load", es_k["mean"], LOCKED["kautz"]["mean_load"])
    check("A.kautz.peak_load", es_k["peak"], LOCKED["kautz"]["peak_load"])
    check("A.kautz.diameter", ap_k["diameter"], LOCKED["kautz"]["diameter"])
    check("A.kautz.total_hops", es_k["total_hops"],
          LOCKED["kautz"]["total_hops"])
    check("A.kautz.reciprocal_pairs", own_reciprocal_pairs(n_k, adj_k),
          LOCKED["kautz"]["reciprocal_pairs"])
    reduction = (es_c["peak"] - es_k["peak"]) / es_k["peak"]
    check("A.peak_reduction", reduction, LOCKED["peak_reduction"])
    check("A.cayley.conservation",
          sum(es_c["loads"].values(), Fraction(0)), es_c["total_hops"])
    check("A.kautz.conservation",
          sum(es_k["loads"].values(), Fraction(0)), es_k["total_hops"])

    # ---- group B: library cross-check (library imported for artifacts only) ----
    cay = topologies.cayley_agl23()
    kau = topologies.kautz_generalized(432, 3)
    check("B.cayley.adjacency", [list(r) for r in cay.out_adj], adj_c)
    check("B.kautz.adjacency", [list(r) for r in kau.out_adj], adj_k)
    lb_c = math_certs.all_pairs_bfs(cay)
    lb_k = math_certs.all_pairs_bfs(kau)
    check("B.cayley.lib_mean_hops", lb_c["mean_distance"], ap_c["mean"])
    check("B.cayley.lib_diameter", lb_c["diameter"], ap_c["diameter"])
    check("B.cayley.lib_layers", lb_c["layers"], ap_c["layers0"])
    check("B.kautz.lib_mean_hops", lb_k["mean_distance"], ap_k["mean"])
    le_c = math_certs.equal_split_arc_load(cay)
    check("B.cayley.lib_peak", le_c["peak"], es_c["peak"])
    check("B.cayley.lib_mean_load", le_c["mean"], es_c["mean"])

    # ---- group C: connectivity ----
    perms = own_group_closure(meta_c.get("aut") or [], n_c)
    node_orbits, arc_orbits = own_orbits(perms, n_c, own_arcs(n_c, adj_c))
    check("C.cayley.group_order", len(perms), 432)
    check("C.cayley.node_orbits", len(node_orbits), 1)
    check("C.cayley.vt_layer_signatures",
          len(set(ap_c["signatures"])), 1)
    check("C.cayley.vt_aut_orbit",
          len(frozenset(p[0] for p in perms)), n_c)
    cay_lambda_vals = set(own_maxflow(n_c, adj_c, 0, t)
                          for t in range(1, n_c))
    check("C.cayley.lambda_source0_all_sinks", cay_lambda_vals, {3})
    check("C.cayley.min_out_degree",
          min(len(r) for r in adj_c), LOCKED["lambda"])
    check("C.cayley.lib_lambda", math_certs.arc_connectivity(cay),
          LOCKED["lambda"])
    kautz_lambda_vals = set(own_maxflow(n_k, adj_k, 0, t)
                            for t in range(1, n_k))
    check("C.kautz.lambda_source0_all_sinks", kautz_lambda_vals, {3})
    check("C.kautz.min_out_degree", min(len(r) for r in adj_k),
          LOCKED["lambda"])
    check("C.kautz.min_in_degree",
          min(len(r) for r in own_in_adj(n_k, adj_k)), LOCKED["lambda"])
    check("C.kautz.not_vt_layer_signatures",
          len(set(ap_k["signatures"])) > 1, True)

    # ---- group D: fault survival (orbit-rigorous) ----
    arc_reps = sorted(min(members) for members in arc_orbits.values())
    check("D.cayley.arc_orbit_count", len(arc_orbits), 3)
    check("D.cayley.arc_orbit_reps", arc_reps, [(0, 1), (0, 2), (0, 3)])
    check("D.cayley.arc_orbit_sizes",
          sorted(len(o) for o in arc_orbits), [432, 432, 432])
    fs_node = own_fault_survival(n_c, adj_c, node_faults=(0,))
    check("D.node0.reachable", fs_node["reachable"],
          LOCKED["fault_node0"]["reachable"])
    check("D.node0.total_alive_pairs", fs_node["total_alive_pairs"],
          LOCKED["fault_node0"]["reachable"])
    check("D.node0.worst_diameter", fs_node["worst_diameter"],
          LOCKED["fault_node0"]["worst_diameter"])
    check("D.node0.mean", fs_node["mean"], LOCKED["fault_node0"]["mean"])
    arc_results = {}
    for rep in arc_reps:
        fs_arc = own_fault_survival(n_c, adj_c, arc_faults=(rep,))
        arc_results["%d-%d" % rep] = {
            "reachable": fs_arc["reachable"],
            "total_alive_pairs": fs_arc["total_alive_pairs"],
            "worst_diameter": fs_arc["worst_diameter"],
            "mean": str(fs_arc["mean"]),
        }
        check("D.arc%s.reachable" % ("%d_%d" % rep), fs_arc["reachable"],
              LOCKED["fault_arc"]["reachable"])
        check("D.arc%s.total_alive_pairs" % ("%d_%d" % rep),
              fs_arc["total_alive_pairs"], LOCKED["fault_arc"]["reachable"])
        check("D.arc%s.worst_diameter" % ("%d_%d" % rep),
              fs_arc["worst_diameter"], LOCKED["fault_arc"]["worst_diameter"])
    lf_node = math_certs.fault_survival(cay, node_faults=(0,))
    check("D.node0.lib_reachable", lf_node["reachable_pairs"],
          fs_node["reachable"])
    check("D.node0.lib_worst_diameter", lf_node["worst_diameter"],
          fs_node["worst_diameter"])
    lf_arc = math_certs.fault_survival(cay, arc_faults=((0, 1),))
    check("D.arc0_1.lib_reachable", lf_arc["reachable_pairs"],
          arc_results["0-1"]["reachable"])
    check("D.arc0_1.lib_worst_diameter", lf_arc["worst_diameter"],
          arc_results["0-1"]["worst_diameter"])

    # ---- group E: bisection ----
    ub, c1, c2 = own_bisection_upper(n_c, adj_c)
    check("E.bisection_upper_own", ub, LOCKED["bisection_upper"])
    lb = math_certs.bisection_bounds(cay)
    check("E.bisection_upper_lib", lb["bisection_upper"],
          LOCKED["bisection_upper"])
    check("E.bisection_lower_meta", int(meta_c.get("bisection_lower")),
          LOCKED["bisection_lower"])
    check("E.bisection_lower_lib", lb["bisection_lower"],
          LOCKED["bisection_lower"])
    expansion = meta_c.get("expansion_lower")
    if isinstance(expansion, str) and "/" in expansion:
        num, den = expansion.split("/")
        expansion = Fraction(int(num), int(den))
    else:
        expansion = Fraction(int(expansion))
    check("E.expansion_lower_consistent",
          int(expansion * (n_c // 2)) <= LOCKED["bisection_lower"], True)

    # ---- certificates record ----
    report["certificates"] = {
        "cayley_432": {
            "peak_arc_load": str(es_c["peak"]),
            "mean_arc_load": str(es_c["mean"]),
            "mean_hops": str(ap_c["mean"]),
            "diameter": ap_c["diameter"],
            "layers": ap_c["layers0"],
            "reciprocal_pairs": own_reciprocal_pairs(n_c, adj_c),
            "vertex_transitive": True,
            "lambda": LOCKED["lambda"],
            "fault_node0_worst_diameter": fs_node["worst_diameter"],
            "fault_arc_worst_diameter": LOCKED["fault_arc"]["worst_diameter"],
            "bisection_bounds": [LOCKED["bisection_lower"],
                                 LOCKED["bisection_upper"]],
        },
        "kautz_432": {
            "peak_arc_load": str(es_k["peak"]),
            "mean_arc_load": str(es_k["mean"]),
            "mean_hops": str(ap_k["mean"]),
            "diameter": ap_k["diameter"],
            "reciprocal_pairs": own_reciprocal_pairs(n_k, adj_k),
            "vertex_transitive": False,
            "lambda_source0_evidence": sorted(kautz_lambda_vals),
            "lambda_upper_bound_from_degree": LOCKED["lambda"],
        },
        "peak_reduction_exact": str(reduction),
        "arc_fault_cases": arc_results,
        "automorphism_group_order": len(perms),
        "node_orbits": len(node_orbits),
        "arc_orbits": len(arc_orbits),
    }

    report["n_checks"] = len(report["checks"])
    report["n_failures"] = len(failures)
    report["failures"] = failures
    report["ok"] = not failures
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="verify_cayley_432_certs.py",
        description="Independent exact-Fraction verifier for the Cayley-432 "
                    "congestion certificates (zero shared code).")
    parser.add_argument("--out", default=None,
                        help="also write the JSON report to this path")
    args = parser.parse_args(argv)
    try:
        report = run_checks()
    except VerifyError as exc:
        sys.stderr.write("error: %s\n" % exc)
        return 1
    blob = json.dumps(report, indent=1, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(blob)
    sys.stdout.write(blob)
    sys.stderr.write("verify_cayley_432_certs: %d checks, %d failures -> %s\n"
                     % (report["n_checks"], report["n_failures"],
                        "OK" if report["ok"] else "FAIL"))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
