#!/usr/bin/env python3
"""Mutation suite: every mutant of the verifier or of the data must be rejected.

A kill requires exit code 1 AND a printed 'RESULT: FAIL' (a crash or timeout is not a kill).
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WORKERS = min(10, os.cpu_count() or 1)
V = "verify_multipartite_rigidity.py"

# (old text, new text, sections, dmax)
CODE = [
    ("Q1 = 2305843009213693951", "Q1 = 2305843009213693953", "S0", 8),
    ("Q2 = 2147483647", "Q2 = 2147483649", "S0", 8),
    ("Q2 = 2147483647", "Q2 = 1000003", "S0", 8),
    ("import ast\n", "import ast\nassert True\n", "S0", 8),
    ("QDMAX = 13 ", "QDMAX = 13.0 ", "S0", 8),
    ("return (delta + 2) * (delta + 1) // 2 if delta >= 0 else 0", "return (delta + 3) * (delta + 2) // 2 if delta >= 0 else 0", "S6", 8),
    ("return (delta + 2) * (delta + 1) // 2 if delta >= 0 else 0", "return (delta + 1) * delta // 2 if delta >= 0 else 0", "S2", 9),
    ("// 2 if delta >= 0 else 0", "// 2 if delta >= 1 else 0", "S2", 13),
    ("return edges - d * n + d * (d + 1) // 2", "return edges - d * n + d * (d - 1) // 2", "S5", 9),
    ("return edges - d * n + d * (d + 1) // 2", "return edges - d * n + d * (d + 1) // 2 + 1", "S1", 7),
    ("                if e > 0:\n                    w += e", "                if e > 1:\n                    w += e", "S2", 12),
    ("        if best is None or w - a > best:\n            best = w - a", "        if best is None or w - a > best:\n            best = w - a + 1", "S2", 9),
    ("            if j != i:\n                e = pos_binom", "            if j < i:\n                e = pos_binom", "S2", 12),
    ("                    w += e\n", "                    w = max(w, e)\n", "S2", 9),
    ("- pos_binom(s - 2 * (n - d - 1) - 1) - s", "- s", "S2", 8),
    ("- pos_binom(s - 2 * (n - d - 1) - 1) - s", "- pos_binom(s - 2 * (n - d - 1) - 1) - s - 1", "S2", 13),
    ("- pos_binom(s - 2 * (n - d - 1) - 1) - s", "- pos_binom(s - 2 * (n - d - 1) - 1) - s + 1", "S2", 13),
    ("return max(0, star(d, t), triangle(d, t))", "return max(0, star(d, t))+1", "S5", 9),
    ("maxwell(d, t) >= 0 and star(d, t) <= 0 and triangle(d, t) <= 0", "maxwell(d, t) >= 0 and triangle(d, t) <= 0", "S3", 11),
    ("maxwell(d, t) >= 0 and star(d, t) <= 0 and triangle(d, t) <= 0", "maxwell(d, t) >= 0 and star(d, t) <= 0", "S3", 13),
    ("maxwell(d, t) >= 0 and star(d, t) <= 0 and triangle(d, t) <= 0", "maxwell(d, t) >= 1 and star(d, t) <= 0 and triangle(d, t) <= 0", "S3", 9),
    ("            d, t = d - 1, t[:-1]\n", "            d, t = d, t[:-1]\n", "S3", 9),
    ("            r = len(t) > 1\n", "            r = False\n", "S1", 4),
    ("if e >= 2 and (min(a, b)", "if e >= 6 and (min(a, b)", "S2", 9),
    ("a + b < pos_binom(e)):", "a + b <= pos_binom(e)):", "S2", 10),
    ("a + b < pos_binom(e)):", "a + b < pos_binom(e) - 1):", "S2", 9),
    ("tot += tri_n(a[s]) - g", "tot += tri_n(a[s])", "S5", 8),
    ("for size in (1, 2, 3):", "for size in (1, 2):", "S5", 8),
    ("f = max(0, a - d - 1) * max(0, n - a - d - 1)", "f = max(0, a - d) * max(0, n - a - d)", "S5", 9),
    ("f = max(0, a - d - 1) * max(0, n - a - d - 1)", "f = max(0, a - d - 2) * max(0, n - a - d - 1)", "S5", 9),
    ("for mask in range(1, 1 << (k - 1)):", "for mask in range(2, 1 << (k - 1)):", "S5", 9),
    ("        for x in range(low, min(cap, rem // 2) + 1):", "        for x in range(low, min(cap, rem // 2)):", "S2", 9),
    ("        for x in range(low, min(cap, rem // 2) + 1):", "        for x in range(low + 1, min(cap, rem // 2) + 1):", "S2", 9),
    ("    for rho in range(0, d + 1):", "    for rho in range(1, d + 1):", "S2", 5),
    ("    for rho in range(0, d + 1):", "    for rho in range(0, d - 4):", "S2", 9),
    ("        b = max(2, top)", "        b = max(d + 1, top)", "S2", 9),
    ("if sum(t) >= d + 2 and maxwell(d, t) >= 0 and (star", "if maxwell(d, t) >= 0 and (star", "S1", 7),
    ("if sum(t) >= d + 2 and maxwell(d, t) >= 0 and (star", "if sum(t) >= d + 2 and maxwell(d, t) >= 1 and (star", "S1", 7),
    ("    for j in range(2, h):\n        sh", "    for j in range(3, h):\n        sh", "S1", 6),
    ("        lim = (n - d) * (n - d - 1) // 2", "        lim = (n - d) * (n - d - 1) // 2 - 1", "S1", 6),
    ("    for n in range(d + 2, h):\n        lim", "    for n in range(d + 2, h - 1):\n        lim", "S1", 6),
    ("min(t[-1], h - 1 - n) + 1", "min(t[-1], h - 1 - n)", "S1", 6),
    ("c2 > (n - d) * (n - d - 1)", "c2 >= (n - d) * (n - d - 1)", "S1", 6),
    ("                    row[v * d + a] = -x", "                    row[v * d + a] = x", "S4", 9),
    ("            if lab[u] != lab[v]:\n                row = {}", "            if lab[u] == lab[v]:\n                row = {}", "S4", 9),
    ("                    tail[len(vec)] = [x * inv % q for x in vec]", "                    tail[len(vec)] = [x % q for x in vec]", "S4", 9),
    ("                piv[c] = {k: x * inv % q for k, x in row.items()}", "                piv[c] = {k: x for k, x in row.items()}", "S4", 9),
    ("                vec = [(x - f * y) % q for x, y in zip(vec, p)]", "                vec = [(x + f * y) % q for x, y in zip(vec, p)]", "S5", 9),
    ("            row = {k: x // g for k, x in new.items()} if g > 1 else new", "            row = {}", "S5", 9),
    ("    return len(piv)\n\n\ndef target", "    return len(piv) + 1\n\n\ndef target", "S5", 8),
    ("return d * sum(t) - d * (d + 1) // 2", "return d * sum(t) - d * (d - 1) // 2", "S4", 9),
    ("x = det * (l[u] * mu[v] - mu[u] * l[v])", "x = det * (l[u] * mu[v] + mu[u] * l[v])", "S7", 10),
    ("det = ws[lab[u]][0] * ws[lab[v]][1] - ws", "det = ws[lab[u]][0] * ws[lab[v]][1] + ws", "S7", 10),
    ("                v[c] = -p[free]", "                v[c] = p[free]", "S7", 10),
    ("hat = [p + [1] for p in pts]", "hat = [p + [0] for p in pts]", "S7", 10),
    ("        if lab[u] == lab[v]:\n            return False", "        if lab[u] != lab[v]:\n            return False", "S7", 10),
    ("W3 = [(1, 0), (0, 1), (-1, -1)]", "W3 = [(1, 0), (0, 1), (0, 1)]", "S7", 10),
    ("x == sum(t) - 2 * d - 2 for x in dl", "x == sum(t) - 2 * d - 1 for x in dl", "S7", 10),
    ("WINDOW = {8: 74255", "WINDOW = {8: 74254", "S1", 8),
    ("7: 87, 8: 191", "7: 87, 8: 190", "S2", 8),
    ("NEXC = {8: 1, 9: 4", "NEXC = {8: 1, 9: 5", "S2", 9),
    ("MINDIM_K = {3: 8, 4: 11", "MINDIM_K = {3: 8, 4: 10", "S8", 11),
    ("SPLITPASS10 = [(11, 7, 6), (13, 8, 5)]", "SPLITPASS10 = [(13, 8, 5)]", "S5", 10),
    ("MINDIM_S = {3: [8, 10, 9, 10, 9, 10, 10, 10, 11,", "MINDIM_S = {3: [8, 10, 9, 10, 9, 10, 10, 10, 10,", "S8", 11),
    ("for x in t[1:]) - t[0])", "for x in t[1:]) - t[0] + 1)", "S6", 8),
    ("pos_binom(d - q + x) - x) for x in t[1:]", "pos_binom(d - q + x + 1) - x) for x in t[1:]", "S6", 8),
    ("pos_binom(d - q + x) - x) for x in t[1:]", "pos_binom(d - q + x)) for x in t[1:]", "S6", 8),
    ("max(0, a + b - comb(d + 2, 2))", "max(0, a + b - comb(d + 2, 2) - 1)", "S6", 8),
    ("put(d, (a, b), a * b - x * y -", "put(d, (a, b), a * b -", "S6", 8),
    ("nxt[u][1] == s - 1 and", "nxt[u][1] == s and", "S8", 12),
    ("sum(t[i] - 1 for i in ids) <= n - d - 1", "sum(t[i] - 1 for i in ids) < n - d - 1", "S4", 9),
    ("and good(d + 1 - g, r)", "and good(d + 2 - g, r)", "S4", 9),
    ("(y > 0) == (inner < comb(d + 2, 2))", "(y > 0) == (inner <= comb(d + 2, 2))", "S5", 11),
    ("16: (\"463f", "16: (\"563f", "S9", 16),
    # incomplete wedge spans (four-part case with one direction assignment, the same one twice, two directions only)
    ("(17, 8, 6, 5), W4[:2], 2, 0)", "(17, 8, 6, 5), W4[:1], 2, 0)", "S7", 16),
    ("(17, 8, 6, 5), W4[:2], 2, 0)", "(17, 8, 6, 5), [W4[0], W4[0]], 2, 0)", "S7", 16),
    ("(17, 8, 6, 5), W4[:2], 2, 0)", "(17, 8, 6, 5), W4[:1], 1, 0)", "S7", 16),
    ("(17, 7, 4, 4), W4[:2], 3, 3)", "(17, 7, 4, 4), [[(1, 0), (0, 1), (1, 0), (1, 0)]] * 2, 3, 3)", "S7", 13),
    ("(17, 7, 4, 4), W4[:2], 3, 3)", "(17, 7, 4, 4), W4[:2], 2, 3)", "S7", 13),
    ("(11, 7, 6), [W3], 1, 0)", "(11, 7, 6), [], 1, 0)", "S7", 10),
    ("(13, 8, 5), [W3], 5, 4)", "(13, 8, 5), [W3], 5, 5)", "S7", 10),
    ("[(1, 0) if mask >> i & 1 else (0, 1) for", "[(1, 0) if mask >> i & 1 else (1, 1 - i) for", "S7", 10),
    ("pts = points(d, t, \"W\", 4)", "pts = [[(v % 3) ** (a + 1) for a in range(d)] for v in range(sum(t))]", "S7", 10),
    # index validation of reduction certificates
    ("all(0 <= i for i in ids)", "all(-k <= i for i in ids)", "S4", 5),
    ("all(i < k for i in ids)", "all(i <= k for i in ids)", "S4", 5),
    ("any(type(i) is not int for i in ids)", "any(not isinstance(i, int) for i in ids)", "S4", 5),
    ("and len(set(ids)) == len(ids)", "and len(ids) > 0", "S4", 5),
    ("if type(ids) is not list or", "if type(ids) not in (list, tuple) or", "S4", 5),
    ("    if kind == \"merge\" and g != 2 or g < 2:\n        return False", "    if kind == \"merge\" and g != 2 or g < 1:\n        return False", "S4", 9),
    # regression pins that used to be absent or tautological
    ("14: [(17, 6, 5, 5)", "14: [(17, 6, 5, 4)", "S5c", 14),
    ("12: 10, 13: 25", "12: 11, 13: 25", "S5c", 12),
    ("o == (triangle_literal(d, t) > 0)", "o == (triangle_literal(d, t) > 1)", "S5c", 11),
    ("6: 15, 7: 17}", "6: 15, 7: 12}", "S8", 12),
    ("            4: [12, 11, 12, 11, 12,", "            4: [12, 11, 12, 11, 11,", "S8", 12),
    ("14: 1653652276", "14: 1653652277", "S1", 14),
    ("4: 78, 5: 503", "4: 78, 5: 504", "S1", 5),
    ("14: [(15, 6, 5, 4, 1), ", "14: [", "S11", 14),
    # bases: loops, pruning, minimality
    ("    for n in range(d + 3, 4 * d + 5):", "    for n in range(d + 3, 2 * d + 2):", "S3", 9),
    ("                if c >= lo and len(acc) > 1:", "                if c >= hi and len(acc) > 1:", "S3", 9),
    ("if not any(good(d, shrink(t, i)) for i in range(len(t)))}, len(ok)", "}, len(ok)", "S3", 9),
    ("    cands = near_critical(d)\n", "    cands = set()\n", "S3", 9),
    ("                if b > d and b >= pair_mass(d, (b, b) + rest):", "                if b >= d - 2:", "S2", 9),
    ("while a <= d or a < pair_mass(d, (a, b) + rest):", "while a <= d:", "S2", 9),
    ("while a <= d or a < pair_mass(d, (a, b) + rest):", "while a <= d or 2 * a < pair_mass(d, (a, b) + rest):", "S2", 9),
    # Theorem 1 with the untruncated binomial; small q
    ("pos_binom(d - q + x) - x) for x in t[1:]", "(d - q + x + 2) * (d - q + x + 1) // 2 - x) for x in t[1:]", "S6", 8),
    ("put(d, t, maxwell(d, t) + target(d, t))", "put(d, t, maxwell(d, t) + target(d, t) - (q == d))", "S6", 8),
    # Split-Q gap identity: truncation correction, coefficient, sign term, domains
    (" - sum(pos_binom(p - x - 2) for x in rest)", "", "S10", 4),
    (" - sum(pos_binom(p - x - 2) for x in rest)", " - sum(pos_binom(p - x - 1) for x in rest)", "S10", 4),
    ("gap = (k - 2) * (p * (p - 1) // 2)", "gap = (k - 1) * (p * (p - 1) // 2)", "S10", 4),
    ("gap = (k - 2) * (p * (p - 1) // 2)", "gap = (k - 2) * pos_binom(p - 2)", "S10", 4),
    ("gap + c * p - max(0, c) * max(0, p)", "gap", "S10", 4),
    ("(len(t) == 2 or p <= 1)", "(len(t) == 2 or p <= 2)", "S10", 4),
    ("if e >= 1 and (y > g", "if e >= -99 and (y > g", "S10", 4),
    ("0) == (-1, -12, 11)", "0) == (-1, -12, 12)", "S10", 4),
    # scope: necessity of STAR and TRI only for parts of size <= m
    ("for i in range(len(t)) if t[i] <= m]", "for i in range(len(t))]", "S11", 8),
    ("full - max([0] + need)", "full - max([0] + need) - 1", "S11", 8),
    # families with arbitrarily many parts
    ("x * x - 5 * x - 1) for x", "x * x - 5 * x) for x", "S8", 11),
    ("k * k - 4) for k", "k * k - 3) for k", "S8", 11),
    ("(2,) * (k - 3), k", "(2,) * (k - 2), k", "S8", 11),
    # Regression guards: coverage pins, fail-closed input validation, CLI, diagnostics
    ("    (13, (17, 7, 4, 4), W4[:2], 3, 3),\n    (16, (17, 8, 6, 5), W4[:2], 2, 0)]",
     "    (13, (17, 7, 4, 4), W4[:2], 3, 3)]", "S7", 16),
    ("    (16, (17, 8, 6, 5), W4[:2], 2, 0)]",
     "    (13, (17, 7, 4, 4), W4[:2], 3, 3)]", "S7", 16),
    ("        return (rank_rational(edge_rows(d, t[::-1], pts)), primal_mod(d, t, Q1, \"A\"), primal_mod(d, t, Q2, \"B\"))",
     "        return (None, None, primal_mod(d, t, Q2, \"B\"))", "S5", 9),
    ("QDMAX = 13 ", "QDMAX = 26 / 2 ", "S0", 8),
    ("                corr += any(p - t[j] >= 2 for j in range(len(t)) if j != i)",
     "                corr += any(p - x >= 2 for x in t)", "S10", 4),
    ("(36, 10, 4, 2), (37, 11, 6), (43, 12, 5),",
     "(36, 10, 4, 2), (37, 11, 6), (43, 12, 4),", "S5c", 14),
]


def dims(data, d):
    return data["dims"][str(d)]


def m_exc(d, i, j, delta):
    def f(data):
        dims(data, d)["exceptions"][i][j] += delta
    return f


def m_exc_del(d, i):
    def f(data):
        del dims(data, d)["exceptions"][i]
    return f


def m_exc_add(d, item):
    def f(data):
        dims(data, d)["exceptions"].append(item)
    return f


def m_part(d, i, j, delta):
    def f(data):
        dims(data, d)["exceptions"][i][0][j] += delta
    return f


def m_base_del(d, i):
    def f(data):
        del dims(data, d)["bases"][i]
    return f


def m_base_dup(d, i):
    def f(data):
        dims(data, d)["bases"].append(dims(data, d)["bases"][i])
    return f


def m_base_new(d, item):
    def f(data):
        dims(data, d)["bases"].append(item)
    return f


def m_first(d, kind, ids):
    """replace the reduction ids of the first base of a given kind."""
    def f(data):
        b = next(x for x in dims(data, d)["bases"] if x[1] == kind)
        b[2] = ids
    return f


def m_count(d, delta):
    def f(data):
        dims(data, d)["violators"] += delta
    return f


def m_tri(data):
    x = dims(data, 13)
    x["exceptions"] = [e for e in x["exceptions"] if e[0] != [11, 10, 9]]


def m_cert(d, t, kind, ids):
    """replace the whole certificate of the listed base t."""
    def f(data):
        b = next(x for x in dims(data, d)["bases"] if x[0] == t)
        b[1], b[2] = kind, ids
    return f


def m_base_extra(d, i, extra):
    """append an extra field to a base record (record-arity attack)."""
    def f(data):
        dims(data, d)["bases"][i].append(extra)
    return f


def m_exc_pair(d, i, pair):
    """replace an exception surplus/deficit pair (type attack: == may still hold)."""
    def f(data):
        e = dims(data, d)["exceptions"][i]
        e[1], e[2] = pair
    return f


def m_violators(d, value):
    """replace a violators count (type attack: == may still hold)."""
    def f(data):
        dims(data, d)["violators"] = value
    return f


def m_meta(key, value):
    """replace a top-level metadata field."""
    def f(data):
        data[key] = value
    return f


DATA = [
    ("deficit +1", m_exc(8, 0, 2, 1), "S5", 8),
    ("surplus +1", m_exc(9, 0, 1, 1), "S5", 9),
    ("deficit -1", m_exc(9, 0, 2, -1), "S5", 9),
    ("exception dropped", m_exc_del(9, 2), "S2", 9),
    ("rigid tuple listed as exception", m_exc_add(9, [[16, 7, 4], 6, 1]), "S5", 9),
    ("exception part changed", m_part(9, 1, 0, 1), "S5", 9),
    ("base dropped", m_base_del(9, 4), "S3", 9),
    ("base dropped d=8", m_base_del(8, 0), "S1", 8),
    ("base duplicated", m_base_dup(9, 0), "S3", 9),
    ("flexible tuple as witness base", m_base_new(8, [[10, 6, 4], "witness", []]), "S4", 8),
    ("flexible tuple as residual base", m_base_new(9, [[9, 9, 4], "witness", []]), "S3", 9),
    ("merge ids corrupted", m_first(8, "merge", [0, 0]), "S4", 8),
    ("merge ids swapped to a bad pair", m_first(8, "merge", [0, 1]), "S4", 8),
    ("contraction ids truncated", m_first(9, "contract", [0]), "S4", 9),
    ("contraction ids repeated", m_first(9, "contract", [0, 0]), "S4", 9),
    ("violator count", m_count(7, 1), "S2", 7),
    ("triangle exception K_11,10,9 dropped", m_tri, "S2", 13),
    ("negative index: merge [-1,0] for K_5,5,2", m_cert(5, [5, 5, 2], "merge", [-1, 0]), "S1,S2,S3,S4", 5),
    ("negative index: contract [-1,0] for K_5,5,2", m_cert(5, [5, 5, 2], "contract", [-1, 0]), "S1,S2,S3,S4", 5),
    ("negative index in the genuine merge", m_first(8, "merge", [-2, -1]), "S4", 8),
    ("negative index in a genuine contraction", m_first(9, "contract", [0, -1]), "S4", 9),
    ("index out of range, merge", m_first(8, "merge", [1, 9]), "S4", 8),
    ("index out of range, contract", m_first(9, "contract", [0, 9]), "S4", 9),
    ("boolean index", m_first(8, "merge", [True, 2]), "S4", 8),
    ("floating-point index", m_first(9, "contract", json.loads("[0, 1.0]")), "S4", 9),
    ("string index", m_first(9, "contract", ["0", 1]), "S4", 9),
    ("three-part merge", m_first(8, "merge", [0, 1, 2]), "S4", 8),
    ("unknown certificate kind", m_cert(5, [5, 5, 2], "trust", []), "S4", 5),
    ("witness with indices", m_cert(5, [5, 5, 2], "witness", [0, 1]), "S4", 5),
    ("rigid non-minimal tuple listed as base", m_base_new(9, [[9, 9, 9], "witness", []]), "S3", 9),
    ("deficit changed, digest only, d<=8", m_exc(8, 0, 2, 1), "S9", 8),
    ("certificate changed, digest only, d<=5", m_cert(5, [5, 5, 2], "merge", [0, 1]), "S9", 5),
    # Regression guards: fail-closed record arity, genuine int types, sealed metadata
    ("extra 4th certificate field with negative indices", m_base_extra(8, 0, ["merge", [-1, 0]]), "S4", 8),
    ("boolean surplus/deficit [false,true] for [0,1]", m_exc_pair(8, 0, json.loads("[false, true]")), "S5", 8),
    ("float violator count 715.0 for 715", m_violators(10, json.loads("715.0")), "S2", 10),
    ("altered sealed_dmax 15 for 16", m_meta("sealed_dmax", 15), "S2", 8),
]
AUX = ("classify_multipartite_rigidity.py", "mutate_multipartite_rigidity.py", "run_r4.py")      # read by the AST scan of section S0
# raw command lines that must be rejected with a clean FAIL (fail-closed CLI)
CLI = [
    (["--only", "S4x", "--dmax", "8"], "unknown --only section S4x"),
    (["--only", "S5", "--bogus", "1"], "unknown CLI flag --bogus"),
    (["--dmax", "1"], "--dmax below the sealed range"),
    (["--dmax", "17"], "--dmax above the sealed range"),
    (["--dmax", "x"], "non-integer --dmax"),
    (["--only", "S5,S5", "--dmax", "9"], "repeated --only section"),
    (["--only", "S5", "--dmax", "7"], "run with zero executed checks"),
]


def run(src, data, sections, dmax, argv=None):
    with tempfile.TemporaryDirectory(prefix="mut_mpr_") as tmp:
        with open(os.path.join(tmp, V), "w") as fh:
            fh.write(src)
        with open(os.path.join(tmp, "multipartite_rigidity_data.json"), "w") as fh:
            fh.write(data)
        if "S0" in sections.split(","):
            for f in AUX:
                shutil.copy(os.path.join(HERE, f), tmp)
        if argv is None:
            argv = ["--only", sections, "--dmax", str(dmax)]
        cmd = [sys.executable, "-I", "-B", os.path.join(tmp, V)] + argv
        try:
            p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120, cwd=tmp)
        except subprocess.TimeoutExpired:
            return "TIMEOUT"
    out = p.stdout.decode()
    if p.returncode == 0 and "RESULT: PASS" in out and not p.stderr:
        return "PASS"
    if p.returncode == 1 and "RESULT: FAIL" in out and "FAIL:" in out:
        return "FAIL"
    return "CRASH"


def main():
    with open(os.path.join(HERE, V)) as fh:
        base = fh.read()
    with open(os.path.join(HERE, "multipartite_rigidity_data.json")) as fh:
        raw = fh.read()
    single = [x for x in base.splitlines() if x.startswith("PROCS = ")]
    if len(single) != 1:
        print("harness error: PROCS line")
        return 1
    serial = base.replace(single[0], "PROCS = 1")      # one process per child; the harness runs children in parallel
    jobs, names = [], []
    seen = set()
    code = CODE
    for sec, dm in sorted({(m[2], m[3]) for m in code} | {(m[2], m[3]) for m in DATA}):
        jobs.append((serial, raw, sec, dm))
        names.append(("B", "baseline %s dmax=%d" % (sec, dm)))
    bad = 0
    for n, (old, new, sec, dm) in enumerate(code, 1):
        if serial.count(old) < 1 or (old, new) in seen:
            print("harness error: mutant C%02d target count %d" % (n, serial.count(old)))
            bad += 1
            continue
        seen.add((old, new))
        jobs.append((serial.replace(old, new, 1), raw, sec, dm))
        names.append(("M", "C%02d [%s,d<=%d] %s" % (n, sec, dm, " ".join(new.split())[:80])))
    for n, (label, fn, sec, dm) in enumerate(DATA, 1):
        data = json.loads(raw)
        fn(data)
        text = json.dumps(data)
        if text == json.dumps(json.loads(raw)):
            print("harness error: vacuous data mutant D%02d" % n)
            bad += 1
            continue
        jobs.append((serial, text, sec, dm))
        names.append(("M", "D%02d [%s,d<=%d] data: %s" % (n, sec, dm, label)))
    for n, (argv, label) in enumerate(CLI, 1):
        jobs.append((serial, raw, "", 0, argv))
        names.append(("M", "X%02d [cli] %s" % (n, label)))
    with ThreadPoolExecutor(WORKERS) as ex:
        res = list(ex.map(lambda j: run(*j), jobs))
    killed = surv = other = 0
    for (kind, name), r in zip(names, res):
        if kind == "B":
            bad += r != "PASS"
            print("%-8s %s" % ("ok" if r == "PASS" else "BAD:" + r, name))
        else:
            killed += r == "FAIL"
            surv += r == "PASS"
            other += r not in ("FAIL", "PASS")
            print("%-8s %s" % ({"FAIL": "killed", "PASS": "SURVIVED"}.get(r, r), name))
    good = not (bad or surv or other) and killed == len(CODE) + len(DATA) + len(CLI)
    print("mutants: %d killed: %d survived: %d crashed/other: %d harness errors: %d" % (killed + surv + other, killed, surv, other, bad))
    print("MUTATION: %s" % ("PASS (100% kill)" if good else "FAIL"))
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
