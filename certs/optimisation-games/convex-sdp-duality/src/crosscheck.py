"""Translate rational witnesses into ordinary minimization SDPs for C11."""

import ctypes as ct
from fractions import Fraction as F
from math import lcm
from pathlib import Path

if __name__ == "__main__" and not __package__:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import graphs, native, sdp
from src.exact import check, decode

LIB = Path(__file__).resolve().parents[1] / "build" / "libpair.so"


def _flatten(value):
    if isinstance(value, (tuple, list)):
        for sub in value:
            yield from _flatten(sub)
    else:
        check(type(value) in (str, F, int), "expected rational entry")
        yield decode(value) if type(value) is str else F(value)


def frame(pair):
    numbers = list(_flatten(pair))
    scale = lcm(*(v.denominator for v in numbers))
    check(scale <= 10**7, "native denominator bound")
    entries = [int(v * scale) for v in numbers]
    check(all(abs(v) <= 10**7 for v in entries), "native numerator bound")
    a, _, c = pair[:3]
    return len(c), len(a), scale, entries


def checker():
    lib = native.shared_library(LIB)
    verify = lib.verify_pair
    verify.argtypes = (ct.c_size_t, ct.c_size_t, ct.c_int64, ct.c_int,
                       ct.POINTER(ct.c_int64), ct.c_size_t)
    verify.restype = ct.c_int

    def run(n, m, scale, entries, optimal=True):
        if (type(optimal) is not bool or any(type(v) is not int or not 0 <= v <= 2**31-1
                                            for v in (n, m, scale))
                or any(type(x) is not int or not -2**63 <= x < 2**63 for x in entries)):
            return False
        buf = (ct.c_int64 * len(entries))(*entries)
        return verify(n, m, scale, optimal, buf, len(entries)) == 1

    return run


def _graph(r):
    problem, name = r["id"].split("-")
    adj = graphs._adjacency(name)
    n = len(adj)

    def mat(f):
        return sdp.matrix(n, f)

    if problem == "gw":
        c = mat(lambda i, j: F(-sum(adj[i]) if i == j else adj[i][j], 4))
        a = [mat(lambda i, j: int(i == j == k)) for k in range(n)]
        b = [1] * n
        y = [-decode(t) for t in r["y"]]
    else:
        c = mat(lambda i, j: -1)
        edges = [(i, j) for i in range(n) for j in range(i) if adj[i][j]]
        a = [mat(lambda i, j: int(i == j))]
        for h, k in edges:
            a.append(mat(lambda i, j: int((i, j) in ((h, k), (k, h)))))
        b = [1] + [0] * len(edges)
        y = [-decode(r["value"])] + [-decode(r["y"])] * len(edges)
    v = -decode(r["value"])
    return a, b, c, r["x"], y, sdp.factor(r["x_ldl"]), sdp.factor(r["s_ldl"]), v, v


def _gram(r):
    # Coefficient matching is a feasibility SDP with cost and dual equal to zero.
    basis = r["basis"]
    n = len(basis)
    powers = sdp.matrix(n, lambda i, j: tuple(x+y for x, y in zip(basis[i], basis[j])))
    terms = {tuple(e): decode(c) for e, c in r["polynomial"]}
    if "multiplier" in r:
        product = {}
        for e, c in r["multiplier"]:
            for f, d in terms.items():
                key = tuple(x+y for x, y in zip(e, f))
                product[key] = product.get(key, 0) + decode(c)*d
        terms = product
    keys = sorted(set(terms).union(*powers))
    a = [sdp.matrix(n, lambda i, j: int(powers[i][j] == key)) for key in keys]
    b = [terms.get(key, 0) for key in keys]
    eye = sdp.matrix(n, lambda i, j: int(i == j))
    zero = sdp.matrix(n, lambda i, j: 0)
    return a, b, zero, r["Q"], [0]*len(b), (r["L"], r["d"]), (eye, [0]*n), 0, 0


def _moments(r):
    # The polynomial has even exponents, so its moment pairing is a
    # diagonal objective on the full degree-three moment matrix.
    powers = [(d-j, j) for d in range(7) for j in range(d+1)]
    moments = dict(zip(powers, r["moments"], strict=True))
    terms = {tuple(e): t for e, t in r["polynomial"]}
    n = 10
    x = sdp.matrix(n, lambda i, j: moments[tuple(u+v for u, v in zip(powers[i], powers[j]))])
    y = [terms.get((2*i, 2*j), 0) for i, j in powers[:n]]
    a = [sdp.matrix(n, lambda i, j: int(i == j == k)) for k in range(n)]
    b = [x[k][k] for k in range(n)]
    c = sdp.matrix(n, lambda i, j: y[i] if i == j else 0)
    eye = sdp.matrix(n, lambda i, j: int(i == j))
    return a, b, c, x, y, sdp.factor(r["separator"]), (eye, [0]*n), r["pairing"], r["pairing"]


def _ordinary(r):
    a, b, c = r["a"], r["b"], r["c"]
    if r["id"] == "reduced-face":
        indices = r["support"]
        a = [sdp.restrict(t, indices) for t in a]
        c = sdp.restrict(c, indices)
    if r["id"] == "unattained":
        x = r["interior"]
        return (a, b, c, x, r["y"], sdp.factor(r["interior_ldl"]),
                sdp.factor(r["s_ldl"]), x[0][0], r["infimum"])
    return (a, b, c, r["x"], r["y"], sdp.factor(r["x_ldl"]), sdp.factor(r["s_ldl"]),
            r["primal"], r["dual"])


def rational_pairs(records):
    for r in records:
        name = r["id"]
        if r["kind"] == "sdp":
            yield name, _ordinary(r), name not in ("finite-gap", "unattained")
        if r["kind"] == "graph" and type(r["value"]) is str:
            yield name, _graph(r), True
        if r["kind"] == "sos":
            yield name, _gram(r) if "Q" in r else _moments(r), True


def verify(records):
    run = checker()
    count = 0
    for name, pair, optimal in rational_pairs(records):
        check(run(*frame(pair), optimal), "C11 pair rejected " + name)
        count += 1
    return count
