"""In-memory mutation testing suite for the Cayley-432 congestion certificates.

Discipline: 0 temp files, 0 source mutation on disk, every mutant applied to
the source TEXT in memory, compiled and exec'd into a throwaway module
registered under a synthetic name in sys.modules. Real sibling modules are
imported normally, so each mutant isolates exactly one file's behavior.

Kill logic: each mutant declares the test ids intended to kill it. The full
applicable test battery runs against (a) the REAL module once (baseline sanity:
every test must pass there, otherwise the verifier itself is buggy) and (b)
each mutant module. A mutant is killed when at least one applicable test
failures against it; it is misattributed when killed only by tests it did not
declare. The suite passes only with 0 survivors, 0 misattributed, 0 errors.

All kill tests compare the (possibly mutated) library against the independent
zero-shared-code helpers in verify_cayley_432_certs.py, at small graph scales
so the suite stays fast.

Usage: python3 -I -B mutate_cayley_432_certs.py [--min-mutants N] [-v]
Exit 0 iff the suite passes, 1 on failure, 2 on usage error. Pure stdlib,
no bare asserts.
"""
from __future__ import annotations

import argparse
import os
import sys
import types
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify_cayley_432_certs as V

SCHEMA = "cayley-432-congestion-mutate/1"


class MutantError(Exception):
    """Mutation machinery error (bad target string, load failure)."""


class TestFailure(Exception):
    """A kill test detected the mutant (or a baseline misbehavior)."""


def expect(cond, msg):
    if not cond:
        raise TestFailure(msg)


# ---------------------------------------------------------------------------
# In-memory mutant loading (0 temp files, 0 source mutation)
# ---------------------------------------------------------------------------

def load_mutant(idx, filename, old, new):
    path = os.path.join(_HERE, filename)
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    count = src.count(old)
    if count != 1:
        raise MutantError("mutant %d: target string occurs %d times in %s"
                          % (idx, count, filename))
    mutated = src.replace(old, new)
    if mutated == src:
        raise MutantError("mutant %d: replacement is a no-op" % idx)
    name = "_mut_%03d" % idx
    mod = types.ModuleType(name)
    mod.__file__ = path
    sys.modules[name] = mod
    try:
        code = compile(mutated, path, "exec")
        exec(code, mod.__dict__)
    except Exception:
        del sys.modules[name]
        raise
    return mod, name


def unload_mutant(name):
    sys.modules.pop(name, None)


def _real_module(fname):
    return __import__(fname[:-3])


# ---------------------------------------------------------------------------
# Context: real modules (oracles)
# ---------------------------------------------------------------------------

class Ctx:
    def __init__(self):
        import topologies
        import math_certs
        self.topologies = topologies
        self.math_certs = math_certs


CTX = None


def ctx():
    global CTX
    if CTX is None:
        CTX = Ctx()
    return CTX


# ---------------------------------------------------------------------------
# Test registry
# ---------------------------------------------------------------------------

TESTS = []


def test(test_id, *files):
    def deco(fn):
        TESTS.append({"id": test_id, "files": set(files), "fn": fn})
        return fn
    return deco


# ===========================================================================
# topologies.py tests
# ===========================================================================

@test("T_topo_kautz_adj", "topologies.py")
def _t_topo_kautz_adj(mod, c):
    for n in (64, 168):
        on, oadj = V.own_kautz(n, 3)
        t = mod.kautz_generalized(n, 3)
        expect([list(r) for r in t.out_adj] == oadj,
               "kautz(%d) adjacency differs from own formula" % n)


@test("T_topo_kautz30_raises", "topologies.py")
def _t_topo_kautz30(mod, c):
    try:
        mod.kautz_generalized(30, 3)
    except ValueError:
        return
    raise TestFailure("kautz_generalized(30,3) did not raise on self-loop")


@test("T_topo_kautz_groups", "topologies.py")
def _t_topo_kautz_groups(mod, c):
    t = mod.kautz_generalized(432, 3)
    on, oadj = V.own_kautz(432, 3)
    oarcs, ogroups = V.own_link_groups(on, oadj)
    expect([tuple(g) for g in t.link_groups] == ogroups,
           "kautz-432 link groups differ from own duplex computation")
    expect(len(t.link_groups) == 1288, "groups=%d want 1288"
           % len(t.link_groups))
    t2 = mod.circulant(432, (1, 7, 63))
    on2, oadj2 = V.own_circulant(432, (1, 7, 63))
    _a2, og2 = V.own_link_groups(on2, oadj2)
    expect([tuple(g) for g in t2.link_groups] == og2,
           "circulant link groups differ from own computation")


@test("T_topo_torus_duplex", "topologies.py")
def _t_topo_torus(mod, c):
    on, oadj = V.own_grid((4, 4), True)
    t = mod.torus((4, 4))
    expect([list(r) for r in t.out_adj] == oadj, "torus adjacency mismatch")
    oarcs, ogroups = V.own_link_groups(on, oadj)
    expect([tuple(g) for g in t.link_groups] == ogroups,
           "torus link groups differ from own duplex computation")
    expect(all(len(g) == 2 for g in t.link_groups),
           "torus groups not all duplex")
    expect(t.meta.get("wire_pairs") == 8, "torus(4,4) wire_pairs=%r want 8"
           % (t.meta.get("wire_pairs"),))


@test("T_topo_cubic", "topologies.py")
def _t_topo_cubic(mod, c):
    on, oadj = V.own_undirected_cubic(432, 1)
    t = mod.undirected_cubic(432, a=1)
    expect([list(r) for r in t.out_adj] == oadj, "cubic adjacency mismatch")
    oarcs, ogroups = V.own_link_groups(on, oadj)
    expect([tuple(g) for g in t.link_groups] == ogroups,
           "cubic link groups differ from own computation")
    expect(len(t.link_groups) == 648, "cubic groups=%d want 648"
           % len(t.link_groups))
    try:
        mod.undirected_cubic(432, a=3)
    except ValueError:
        return
    raise TestFailure("undirected_cubic(432,a=3) did not raise (gcd=3)")


@test("T_topo_rr_degree", "topologies.py")
def _t_topo_rr(mod, c):
    t = mod.random_regular(32, 3, 5)
    expect(all(len(t.out_adj[u]) == 3 for u in range(32)),
           "random_regular out-degree not 3")
    expect(all(len(t.in_adj[u]) == 3 for u in range(32)),
           "random_regular in-degree not 3")
    t2 = mod.random_regular(32, 3, 5)
    expect([list(r) for r in t.out_adj] == [list(r) for r in t2.out_adj],
           "random_regular not deterministic")


@test("T_topo_budget", "topologies.py")
def _t_topo_budget(mod, c):
    cay = mod.cayley_agl23()
    expect((cay.meta.get("tx_lanes"), cay.meta.get("rx_lanes"),
            cay.meta.get("wire_pairs"), cay.meta.get("cable_groups"))
           == (3, 3, 6, 6), "cayley budget meta %r"
           % ([cay.meta.get(k) for k in
               ("tx_lanes", "rx_lanes", "wire_pairs", "cable_groups")],))
    cub = mod.undirected_cubic(432, a=1)
    expect((cub.meta.get("tx_lanes"), cub.meta.get("rx_lanes"),
            cub.meta.get("wire_pairs"), cub.meta.get("cable_groups"))
           == (3, 3, 6, 3), "cubic budget meta wrong")
    tor = mod.torus((6, 8, 9))
    expect((tor.meta.get("tx_lanes"), tor.meta.get("rx_lanes"),
            tor.meta.get("wire_pairs")) == (6, 6, 12),
           "torus3d budget meta wrong")


@test("T_topo_suite", "topologies.py")
def _t_topo_suite(mod, c):
    suite = mod.baseline_suite(64)
    for name, t in suite.items():
        m = t.meta
        if m.get("budget_matched"):
            for k in ("tx_lanes", "rx_lanes", "wire_pairs"):
                v = m.get(k)
                expect(not isinstance(v, list),
                       "%s.%s is a list (irregular) but marked matched"
                       % (name, k))
            expect((m.get("tx_lanes"), m.get("rx_lanes"),
                    m.get("wire_pairs")) == (3, 3, 6),
                   "%s matched budget != (3,3,6)" % name)
        if "torus" in name or "mesh" in name:
            expect(m.get("reference_unmatched") is True
                   and not m.get("budget_matched"),
                   "%s not marked reference_unmatched" % name)


@test("T_topo_json_directed", "topologies.py")
def _t_topo_json_directed(mod, c):
    path = os.path.join(V.DATA_DIR, V.WITNESS_FILE)
    on, oadj, _data, _digest = V.own_load_witness(V.WITNESS_FILE)
    t = mod.load_interconnect(path)
    expect(t.directed is True, "directed witness loaded as undirected")
    expect(t.meta.get("undirected") is not True,
           "meta undirected flag wrong on directed witness")
    expect([list(r) for r in t.out_adj] == oadj,
           "witness adjacency differs from own loader")
    expect(t.n == on, "witness n mismatch")


@test("T_topo_oracle", "topologies.py")
def _t_topo_oracle(mod, c):
    real = c.topologies
    for make in (lambda m: m.kautz_generalized(64, 3),
                 lambda m: m.circulant(64, (1, 7, 63)),
                 lambda m: m.torus((4, 4)),
                 lambda m: m.mesh((4, 4)),
                 lambda m: m.undirected_cubic(64, a=1),
                 lambda m: m.random_regular(32, 3, 5),
                 lambda m: m.undirected_cubic_random(32, 7)):
        a, b = make(mod), make(real)
        expect([list(r) for r in a.out_adj] == [list(r) for r in b.out_adj]
               and [tuple(g) for g in a.link_groups]
               == [tuple(g) for g in b.link_groups],
               "constructor output differs from real module")


# ===========================================================================
# math_certs.py tests
# ===========================================================================

def _rr(c, n, d, seed):
    return c.topologies.random_regular(n, d, seed)


@test("T_mc_maxflow_own", "math_certs.py")
def _t_mc_maxflow(mod, c):
    for t in (_rr(c, 10, 2, 11), _rr(c, 8, 2, 7),
              c.topologies.circulant(12, (1, 5))):
        n, adj = t.n, [list(r) for r in t.out_adj]
        for s in range(n):
            for d in range(n):
                if s == d:
                    continue
                own = V.own_maxflow(n, adj, s, d)
                got = mod._max_flow_unit(t, s, d)
                expect(got == own, "maxflow(%d,%d) on %s: got=%d own=%d"
                       % (s, d, t.name, got, own))


@test("T_mc_arcconn_sources", "math_certs.py")
def _t_mc_arcconn_sources(mod, c):
    # A degree-regular graph WITHOUT an explicit vertex_transitive flag must
    # NOT take the source-0-only shortcut.
    t = _rr(c, 10, 2, 11)
    t.meta.pop("vertex_transitive", None)
    calls = []
    orig = mod._max_flow_unit

    def spy(t_, s, sink, banned_arcs=frozenset()):
        calls.append(s)
        return orig(t_, s, sink, banned_arcs)

    mod._max_flow_unit = spy
    try:
        mod.arc_connectivity(t)
    finally:
        mod._max_flow_unit = orig
    expect(len(set(calls)) > 1,
           "arc_connectivity used only source(s) %s on a regular graph "
           "without explicit VT flag" % sorted(set(calls)))


@test("T_mc_equal_split_own", "math_certs.py")
def _t_mc_equal_split(mod, c):
    for t in (c.topologies.circulant(12, (1, 5)),
              c.topologies.mesh((2, 3))):
        n, adj = t.n, [list(r) for r in t.out_adj]
        own = V.own_equal_split_load(n, adj)
        got = mod.equal_split_arc_load(t)
        expect(got["peak"] == own["peak"], "%s peak got=%s own=%s"
               % (t.name, got["peak"], own["peak"]))
        expect(got["mean"] == own["mean"], "%s mean got=%s own=%s"
               % (t.name, got["mean"], own["mean"]))
        expect(got["total_hops"] == own["total_hops"],
               "%s total_hops got=%s own=%s"
               % (t.name, got["total_hops"], own["total_hops"]))
        expect(all(got["arc_loads"][a] == own["loads"][a]
                   for a in own["loads"]), "%s per-arc loads differ" % t.name)
        vals = sorted(own["loads"].values())
        k = len(vals)
        total = sum(vals, Fraction(0))
        abs_sum = Fraction(0)
        for i in range(k):
            for j in range(k):
                d = vals[i] - vals[j]
                abs_sum += d if d >= 0 else -d
        own_gini = abs_sum / (2 * k * total) if total > 0 else Fraction(0)
        expect(got["gini"] == own_gini, "%s gini got=%s own=%s"
               % (t.name, got["gini"], own_gini))


@test("T_mc_bfs_own", "math_certs.py")
def _t_mc_bfs(mod, c):
    for t in (c.topologies.circulant(12, (1, 5)),
              c.topologies.mesh((2, 3))):
        n, adj = t.n, [list(r) for r in t.out_adj]
        own = V.own_all_pairs(n, adj)
        got = mod.all_pairs_bfs(t)
        expect(got["mean_distance"] == own["mean"],
               "%s mean got=%s own=%s" % (t.name, got["mean_distance"],
                                          own["mean"]))
        expect(got["diameter"] == own["diameter"], "%s diameter" % t.name)
        expect(got["layers"] == own["layers0"], "%s layers got=%s own=%s"
               % (t.name, got["layers"], own["layers0"]))


@test("T_mc_fault_own", "math_certs.py")
def _t_mc_fault(mod, c):
    t = c.topologies.circulant(12, (1, 5))
    n, adj = t.n, [list(r) for r in t.out_adj]
    for kwargs in ({"node_faults": (3,)}, {"arc_faults": ((0, 1),)},
                   {"node_faults": (0,), "arc_faults": ((1, 2),)}):
        own = V.own_fault_survival(n, adj, **kwargs)
        got = mod.fault_survival(t, **kwargs)
        expect(got["reachable_pairs"] == own["reachable"],
               "fault %r reachable got=%d own=%d"
               % (kwargs, got["reachable_pairs"], own["reachable"]))
        expect(got["worst_diameter"] == own["worst_diameter"],
               "fault %r worst diameter" % (kwargs,))


@test("T_mc_witness_constants", "math_certs.py")
def _t_mc_witness_const(mod, c):
    expect(mod.WITNESS_CAYLEY["peak_arc_load"] == Fraction(1551, 2),
           "WITNESS_CAYLEY peak tampered: %r"
           % (mod.WITNESS_CAYLEY["peak_arc_load"],))
    expect(mod.WITNESS_CAYLEY["mean_hops"] == Fraction(2134, 431),
           "WITNESS_CAYLEY mean_hops tampered")
    expect(mod.WITNESS_KAUTZ["peak_arc_load"] == Fraction(2303, 2),
           "WITNESS_KAUTZ peak tampered")
    expect(mod.WITNESS_KAUTZ["mean_hops"] == Fraction(115015, 23274),
           "WITNESS_KAUTZ mean_hops tampered")


# ---------------------------------------------------------------------------
# Mutant table (target strings verified to occur exactly once per file)
# ---------------------------------------------------------------------------

MUTANTS = [
    ('topo_kautz_sign', 'topologies.py',
     'y = (-d * x - i) % n',
     'y = (d * x - i) % n',
     ['T_topo_kautz_adj', 'T_topo_oracle']),
    ('topo_kautz_no_selfloop_guard', 'topologies.py',
     '            if y == x:\n                raise ValueError(',
     '            if False:\n                raise ValueError(',
     ['T_topo_kautz30_raises']),
    ('topo_kautz_degree_drop', 'topologies.py',
     '                "(duplicate neighbors); parameters invalid" % (n, d, x, len(nbrs), d))\n        out_adj.append(sorted(nbrs))',
     '                "(duplicate neighbors); parameters invalid" % (n, d, x, len(nbrs), d))\n        out_adj.append(sorted(nbrs)[:-1])',
     ['T_topo_kautz_adj', 'T_topo_oracle']),
    ('topo_auto_groups_no_pairing', 'topologies.py',
     'Wire pairs unchanged at 1 per arc.\n    """\n    arcs = []\n    for u in range(n):\n        for v in sorted(out_adj[u]):\n            arcs.append((u, v))\n    arcs.sort()\n    arc_index = {a: i for i, a in enumerate(arcs)}\n    seen = set()\n    groups = []\n    for i, (u, v) in enumerate(arcs):\n        if i in seen:\n            continue\n        j = arc_index.get((v, u))',
     'Wire pairs unchanged at 1 per arc.\n    """\n    arcs = []\n    for u in range(n):\n        for v in sorted(out_adj[u]):\n            arcs.append((u, v))\n    arcs.sort()\n    arc_index = {a: i for i, a in enumerate(arcs)}\n    seen = set()\n    groups = []\n    for i, (u, v) in enumerate(arcs):\n        if i in seen:\n            continue\n        j = None',
     ['T_topo_kautz_groups']),
    ('topo_duplex_groups_no_pairing', 'topologies.py',
     'Arcs without a reverse (should not happen for torus/mesh) become singletons.\n    """\n    arcs = []\n    for u in range(n):\n        for v in sorted(out_adj[u]):\n            arcs.append((u, v))\n    arcs.sort()\n    arc_index = {a: i for i, a in enumerate(arcs)}\n    seen = set()\n    groups = []\n    for i, (u, v) in enumerate(arcs):\n        if i in seen:\n            continue\n        j = arc_index.get((v, u))',
     'Arcs without a reverse (should not happen for torus/mesh) become singletons.\n    """\n    arcs = []\n    for u in range(n):\n        for v in sorted(out_adj[u]):\n            arcs.append((u, v))\n    arcs.sort()\n    arc_index = {a: i for i, a in enumerate(arcs)}\n    seen = set()\n    groups = []\n    for i, (u, v) in enumerate(arcs):\n        if i in seen:\n            continue\n        j = None',
     ['T_topo_torus_duplex', 'T_topo_cubic']),
    ('topo_cubic_half_off', 'topologies.py',
     '    half = n // 2',
     '    half = n // 2 + 1',
     ['T_topo_cubic']),
    ('topo_rr_no_indeg_cap', 'topologies.py',
     '                if in_deg[v] >= d:',
     '                if False:',
     ['T_topo_rr_degree']),
    ('topo_torus_no_wrap', 'topologies.py',
     'for nid, _dim, _dir in _grid_neighbors(u, dims, wrap=True):',
     'for nid, _dim, _dir in _grid_neighbors(u, dims, wrap=False):',
     ['T_topo_torus_duplex', 'T_topo_oracle']),
    ('topo_wp_len1', 'topologies.py',
     'wp = len(g)',
     'wp = 1',
     ['T_topo_budget']),
    ('topo_torus3d_marked_matched', 'topologies.py',
     '        t.meta["reference_unmatched"] = True\n        suite["torus3d"] = t',
     '        t.meta["reference_unmatched"] = False\n        suite["torus3d"] = t',
     ['T_topo_suite']),
    ('topo_json_undirected_flag', 'topologies.py',
     'undirected = bool(data.get("undirected", False))',
     'undirected = True',
     ['T_topo_json_directed']),
    ('mc_maxflow_real_arcs_only', 'math_certs.py',
     'for v in residual_adj[u]:',
     'for v in t.out_adj[u]:',
     ['T_mc_maxflow_own']),
    ('mc_flow_increment_double', 'math_certs.py',
     '        flow += 1',
     '        flow += 2',
     ['T_mc_maxflow_own']),
    ('mc_arcconn_vt_from_degree', 'math_certs.py',
     '    vt = t.meta.get("vertex_transitive")\n    if vt is True:\n        sources = [0]',
     '    vt = t.meta.get("vertex_transitive")\n    if vt is True or (len(set(len(t.out_adj[u]) for u in range(n))) == 1\n                      and len(set(len(t.in_adj[u]) for u in range(n))) == 1):\n        sources = [0]',
     ['T_mc_arcconn_sources']),
    ('mc_equal_split_frac_inverted', 'math_certs.py',
     'frac = Fraction(sigma[v], sigma_w)',
     'frac = Fraction(sigma_w, sigma[v])',
     ['T_mc_equal_split_own']),
    ('mc_equal_split_no_unit', 'math_certs.py',
     'flow_into_w = Fraction(1) + delta[w]',
     'flow_into_w = delta[w]',
     ['T_mc_equal_split_own']),
    ('mc_total_hops_one', 'math_certs.py',
     'total_hops += dw',
     'total_hops += 1',
     ['T_mc_equal_split_own']),
    ('mc_layers_offbyone', 'math_certs.py',
     'layers0 = [1] + [layer_counts.get(d, 0) for d in range(1, max_d + 1)]',
     'layers0 = [layer_counts.get(d, 0) for d in range(1, max_d + 1)]',
     ['T_mc_bfs_own']),
    ('mc_fault_ignores_nodes', 'math_certs.py',
     'if v in banned_nodes:',
     'if False:',
     ['T_mc_fault_own']),
    ('mc_witness_peak_tamper', 'math_certs.py',
     '"peak_arc_load": Fraction(1551, 2),',
     '"peak_arc_load": Fraction(1551, 3),',
     ['T_mc_witness_constants']),
    ('mc_gini_denominator', 'math_certs.py',
     'gini = abs_sum / (2 * k * load_sum)',
     'gini = abs_sum / (k * load_sum)',
     ['T_mc_equal_split_own']),
]


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_suite(min_mutants=20, verbose=False):
    c = ctx()
    files = sorted({f for (_n, f, _o, _w, _i) in MUTANTS})
    real = {f: _real_module(f) for f in files}

    baseline_failures = []
    for t in TESTS:
        for f in t["files"]:
            try:
                t["fn"](real[f], c)
            except Exception as exc:  # noqa: BLE001
                baseline_failures.append("%s on %s: %r"
                                         % (t["id"], f, exc))
    if baseline_failures:
        return {
            "schema": SCHEMA,
            "ok": False,
            "error": "baseline test failures (verifier bug, not mutants)",
            "baseline_failures": baseline_failures,
        }

    results = []
    for idx, (name, fname, old, new, intended) in enumerate(MUTANTS):
        entry = {"idx": idx, "name": name, "file": fname,
                 "intended": list(intended)}
        try:
            mod, modname = load_mutant(idx, fname, old, new)
        except Exception as exc:  # noqa: BLE001
            entry["error"] = "load failed: %r" % (exc,)
            results.append(entry)
            continue
        kills = []
        try:
            for t in TESTS:
                if fname not in t["files"]:
                    continue
                try:
                    t["fn"](mod, c)
                except Exception:  # noqa: BLE001
                    kills.append(t["id"])
        finally:
            unload_mutant(modname)
        entry["killed"] = bool(kills)
        entry["killed_by"] = kills
        entry["misattributed"] = bool(kills) and not (
            set(kills) & set(intended))
        results.append(entry)
        if verbose:
            sys.stdout.write("mutant %-36s killed=%s by=%s%s\n"
                             % (name, entry["killed"], kills,
                                " MISATTRIBUTED" if entry["misattributed"]
                                else ""))

    survivors = [r for r in results if r.get("killed") is False
                 and "error" not in r]
    errors = [r for r in results if "error" in r]
    misattributed = [r for r in results if r.get("misattributed")]
    ok = (len(MUTANTS) >= min_mutants and not survivors and not errors
          and not misattributed)
    return {
        "schema": SCHEMA,
        "ok": ok,
        "n_mutants": len(MUTANTS),
        "n_tests": len(TESTS),
        "n_killed": sum(1 for r in results if r.get("killed")),
        "n_survivors": len(survivors),
        "n_misattributed": len(misattributed),
        "n_errors": len(errors),
        "survivors": [r["name"] for r in survivors],
        "misattributed": [r["name"] for r in misattributed],
        "errors": [{"name": r["name"], "error": r["error"]}
                   for r in errors],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="mutate_cayley_432_certs.py",
        description="In-memory mutation suite for the Cayley-432 congestion "
                    "certificate library.")
    parser.add_argument("--min-mutants", type=int, default=20)
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args(argv)
    report = run_suite(min_mutants=args.min_mutants, verbose=args.verbose)
    if not report.get("ok"):
        sys.stderr.write("mutate_cayley_432_certs: FAIL %r\n"
                         % ({k: report[k] for k in
                             ("n_mutants", "n_killed", "n_survivors",
                              "n_misattributed", "n_errors") if k in report},))
        for key in ("survivors", "misattributed", "errors", "baseline_failures"):
            if report.get(key):
                sys.stderr.write("%s: %r\n" % (key, report[key]))
        return 1
    sys.stderr.write("mutate_cayley_432_certs: %d mutants, %d killed, "
                     "%d survivors, %d misattributed, %d errors -> OK\n"
                     % (report["n_mutants"], report["n_killed"],
                        report["n_survivors"], report["n_misattributed"],
                        report["n_errors"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
