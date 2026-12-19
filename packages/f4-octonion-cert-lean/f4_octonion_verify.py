#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Clean-room exact-Q algebra, Molien invariants, and Pure-Init Lean 4 verifier for F4OctonionCert."""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
import itertools
import json
import math
import os
from pathlib import Path
import random
import re
import resource
import shutil
import subprocess
import sys
import tempfile


def require(condition, code, detail):
    if not condition:
        raise ValueError(f"{code}: {detail}")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def mm(a, b):
    cols = tuple(zip(*b))
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def mv(g, x):
    return tuple(dot(row, x) for row in g)


def generators():
    eye = identity(4)
    swaps = [tuple(eye[k + (k == i) - (k == i + 1)] for k in range(4))
             for i in range(3)]
    flip = eye[:3] + ((0, 0, 0, -1),)
    half = tuple(tuple(Q(x, 2) for x in row) for row in
                 ((1, 1, 1, 1), (1, 1, -1, -1),
                  (1, -1, 1, -1), (1, -1, -1, 1)))
    return {"F4": (swaps[1], swaps[2], flip, half),
            "B4": (*swaps, flip),
            "S3": (((0, 1), (1, 0)), ((1, 0), (-1, -1)))}


def group_closure(gens):
    """BFS; the F4 dyadic numerator representation is closed at denominator 2."""
    den = math.lcm(*(Q(x).denominator for g in gens for r in g for x in r))
    actions = [tuple(tuple((i, int(x * den)) for i, x in enumerate(row) if x)
                     for row in g) for g in gens]
    n = len(gens[0])
    unit = tuple(tuple(den * x for x in r) for r in identity(n))
    table, known = [unit], {unit}
    for g in table:
        for action in actions:
            z = tuple(tuple(sum(c * g[i][j] for i, c in row) for j in range(n))
                      for row in action)
            require(all(x % den == 0 for r in z for x in r),
                    "F4_GROUP_LATTICE", "nonintegral dyadic numerator")
            h = tuple(tuple(x // den for x in r) for r in z)
            if h not in known:
                table.append(h)
                known.add(h)
    return tuple(tuple(tuple(Q(x, den) for x in r) for r in g) for g in table)


def verify_table(table, reference):
    require(len(table) == len(reference) and set(table) == set(reference),
            "F4_GROUP_CLOSURE_INCOMPLETE", "table differs from generator closure")


def molien(table, maxdeg=8):
    """Newton identities for det(I-tg), then coefficients of its reciprocal."""
    total = [0] * (maxdeg + 1)
    cache = {}
    for g in table:
        den = math.lcm(*(v.denominator for r in g for v in r))
        a = tuple(tuple(int(v * den) for v in r) for r in g)
        n = len(a)
        p, power = [], a
        for k in range(1, n + 1):
            p.append(Q(sum(power[i][i] for i in range(n)), den ** k))
            if k != n:
                power = mm(power, a)
        key = tuple(p)
        if key not in cache:
            det = [Q(1)]
            for k in range(1, n + 1):
                det.append(-sum(det[k - j] * p[j - 1] for j in range(1, k + 1)) / k)
            h = [Q(1)]
            for k in range(1, maxdeg + 1):
                h.append(-sum(det[j] * h[k - j] for j in range(1, min(n, k) + 1)))
            cache[key] = h
        total = [x + y for x, y in zip(total, cache[key])]
    dims = [x / len(table) for x in total[1:]]
    require(all(x.denominator == 1 for x in dims), "F4_MOLIEN", "fractional dimension")
    return list(map(int, dims))


def echelon(rows, n):
    """Streaming exact elimination. Extra columns can hold right-hand sides."""
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for j in range(n):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x / v[j] for x in v]
                break
            c, p = v[j], pivots[j]
            for k in range(j, len(v)):
                v[k] -= c * p[k]
    return pivots


def solve(a, b):
    n = len(b)
    rows = echelon(([*r, t] for r, t in zip(a, b, strict=True)), n)
    require(len(rows) == n, "F4_SINGULAR", "singular normal equations")
    x = [Q(0)] * n
    for i in reversed(range(n)):
        x[i] = rows[i][-1] - dot(rows[i][i + 1:n], x[i + 1:])
    return tuple(x)


def fano_table():
    table = {(0, i): (1, i) for i in range(8)}
    for i in range(1, 8):
        table[i, 0], table[i, i] = (1, i), (-1, 0)
    for a, b, c in ((1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7),
                    (1, 7, 6), (2, 5, 7), (3, 6, 5)):
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            table[i, j], table[j, i] = (1, k), (-1, k)
    return table


FANO = fano_table()
E = identity(8)
ZERO = (0,) * 8


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def scale(k, a):
    return tuple(k * x for x in a)


def conj(a):
    return (a[0],) + scale(-1, a[1:])


def mul(a, b):
    r = [0] * 8
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    sign, k = FANO[i, j]
                    r[k] += (x if sign == 1 else -x) * y
    return tuple(r)


def bracket(a, b):
    return add(mul(a, b), scale(-1, mul(b, a)))


def jacobi(a, b, c):
    return add(add(bracket(bracket(a, b), c), bracket(bracket(b, c), a)),
               bracket(bracket(c, a), b))


def commutant_rank(n):
    def constraints():
        for a, b in itertools.product(range(n), repeat=2):
            s, j = FANO[a, b]
            block = [[0] * (n * n) for _ in range(n)]
            for i in range(n):
                block[i][i * n + j] += s
                t, k = FANO[a, i]
                block[k][i * n + b] -= t
            yield from block
    return len(echelon(constraints(), n * n))


def hermitian(n, upper):
    return tuple(tuple(upper.get((i, j), ZERO) if i <= j
                       else conj(upper.get((j, i), ZERO)) for j in range(n))
                 for i in range(n))


def omm(a, b):
    n = len(a)
    return tuple(tuple(tuple(map(sum, zip(*(mul(a[i][k], b[k][j])
                                           for k in range(n)))))
                       for j in range(n)) for i in range(n))


def matrix_combine(a, b, left, right):
    return tuple(tuple(add(scale(left, x), scale(right, y)) for x, y in zip(r, s))
                 for r, s in zip(a, b))


def jordan(a, b):
    return matrix_combine(omm(a, b), omm(b, a), Q(1, 2), Q(1, 2))


def jordanator(x, y):
    xx = omm(x, x)
    return matrix_combine(jordan(jordan(xx, y), x), jordan(xx, jordan(y, x)), 1, -1)


def witness4():
    return hermitian(4, {(0, 1): E[1], (1, 2): E[2]}), hermitian(4, {(2, 3): E[4]})


def random_oct(rng):
    return tuple(Q(rng.randrange(-3, 4), rng.randrange(1, 5)) for _ in range(8))


def random_hermitian3(rng):
    upper = {(i, i): scale(Q(rng.randint(-7, 7), rng.randint(1, 5)), E[0])
             for i in range(3)}
    upper.update({ij: random_oct(rng) for ij in itertools.combinations(range(3), 2)})
    return hermitian(3, upper)


def verify_associative(a, b, c):
    require(mul(mul(a, b), c) == mul(a, mul(b, c)), "F4_OCT_NON_ASSOC", "nonzero associator")


def verify_jordan(x, y):
    require(all(v == ZERO for r in jordanator(x, y) for v in r),
            "F4_J4_NON_JORDAN", "nonzero Hermitian Jordanator")


def algebra_oracle():
    rng = random.Random(4003)
    for _ in range(30):
        a, b = random_oct(rng), random_oct(rng)
        ab = mul(a, b)
        require(mul(mul(a, a), b) == mul(a, ab) and mul(ab, b) == mul(a, mul(b, b)),
                "F4_ALTERNATIVE", "alternative law failed")
        require(dot(ab, ab) == dot(a, a) * dot(b, b), "F4_NORM", "composition failed")
        verify_jordan(random_hermitian3(rng), random_hermitian3(rng))
    for i, j, k in itertools.product(range(4), repeat=3):
        verify_associative(E[i], E[j], E[k])
    defect = jacobi(E[2], E[1], E[4])
    require(defect == scale(-12, E[7]) and jacobi(E[1], E[2], E[4]) == scale(12, E[7]),
            "F4_JACOBI", "unexpected bracket orientation")
    r4, r8 = commutant_rank(4), commutant_rank(8)
    require((r4, r8) == (12, 63), "F4_COMMUTANT", "unexpected constraint rank")
    defect4 = jordanator(*witness4())
    require(defect4 == hermitian(4, {(1, 3): scale(Q(-1, 2), E[6])}),
            "F4_J4_WITNESS", "incorrect support, sign or scaling")
    return {"J3_rational_pairs": 30, "J4_upper_e6": str(defect4[1][3][6]),
            "J4_lower_e6": str(defect4[3][1][6]), "jacobi_214_e7": defect[7],
            "commutant_ranks": [r4, r8], "commutant_dimensions": [16 - r4, 64 - r8]}


def psum(*terms):
    out = {}
    for factor, poly in terms:
        for e, c in poly.items():
            out[e] = out.get(e, 0) + factor * c
    return {e: c for e, c in out.items() if c}


def pmul(a, b):
    out = {}
    for e, c in a.items():
        for f, h in b.items():
            k = add(e, f)
            out[k] = out.get(k, 0) + c * h
    return {k: v for k, v in out.items() if v}


def diff(p, i):
    return {tuple(v - (i == j) for j, v in enumerate(e)): c * e[i]
            for e, c in p.items() if e[i]}


def value(p, x):
    return sum(c * math.prod(v ** k for v, k in zip(x, e)) for e, c in p.items())


def power_sum(k):
    return {scale(k, e): 1 for e in identity(4)}


P2, P4 = power_sum(2), power_sum(4)
J6 = {e: -1 for e in set(itertools.permutations((4, 2, 0, 0)))}
J6.update({e: 3 for e in set(itertools.permutations((2, 2, 2, 0)))})
ONE = {(0, 0, 0, 0): 1}


def radial_certificate(p, degree):
    """Check grad and intrinsic Hessian on spanning tangent fields x_i e_j-x_j e_i."""
    xs = [{e: 1} for e in identity(4)]
    dirs = [{j: xs[i], i: psum((-1, xs[j]))} for i, j in itertools.combinations(range(4), 2)]
    grad = [diff(p, i) for i in range(4)]
    for v in dirs:
        if psum(*[(1, pmul(t, grad[i])) for i, t in v.items()]):
            return False
        for w in dirs:
            h = psum(*[(1, pmul(pmul(s, t), diff(grad[i], j)))
                       for i, s in v.items() for j, t in w.items()])
            gram = psum(*[(1, pmul(v[i], w[i])) for i in v.keys() & w.keys()])
            if psum((1, pmul(P2, h)), (-degree, pmul(p, gram))):
                return False
    return True


def spherical_jet(p, d, x):
    """Covector (up to positive scale), unit-sphere Hessian form and tangent metric."""
    q = dot(x, x)
    require(q > 0 and d % 2 == 0 and d >= 2, "F4_JET_DOMAIN", "expected even form and nonzero ray")
    k = next(i for i, t in enumerate(x) if t)
    basis = [tuple((i == j) * x[k] - (i == k) * x[j] for i in range(4))
             for j in range(4) if j != k]
    grad = [value(diff(p, i), x) for i in range(4)]
    shift = Q(d * value(p, x), q)
    h = [[(value(diff(diff(p, i), j), x) - (i == j) * shift) / q ** (d // 2 - 1)
          for j in range(4)] for i in range(4)]
    return (mv(basis, grad), mm(mm(basis, h), tuple(zip(*basis))),
            mm(basis, tuple(zip(*basis))))


def nondegenerate(p, degree, x):
    _, h, _ = spherical_jet(p, degree, x)
    require(len(echelon(h, 3)) == 3, "F4_HESSIAN_ZERO_MODE", "singular intrinsic Hessian")


def geometry_oracle():
    for p, d in ((ONE, 0), (P2, 2), (pmul(P2, P2), 4)):
        require(radial_certificate(p, d), "F4_RADIAL", "nonzero restricted derivative")
    eig = {}
    for name, x in (("short", (1, 0, 0, 0)), ("long", (1, 1, 0, 0))):
        grad, h, g = spherical_jet(J6, 6, x)
        lam = h[0][0] / g[0][0]
        require(not any(grad) and lam and all(h[i][j] == lam * g[i][j]
                for i, j in itertools.product(range(3), repeat=2)),
                "F4_ROOT_JET", "not a nondegenerate scalar Hessian")
        eig[name] = [str(lam)] * 3
    x = (1, 2, 3, 5)
    grad, h, _ = spherical_jet(J6, 6, x)
    nondegenerate(J6, 6, x)
    require(any(grad), "F4_GENERIC_GRAD", "unexpected critical point")
    return {"radial_basis_degrees": [0, 2, 4], "radial_rank": 0, "radial_zero_modes": 3,
            "root_unit_sphere_eigenvalues": eig, "generic_ray": list(x),
            "generic_gradient_pairings_before_normalization": list(grad),
            "generic_rank": len(echelon(h, 3))}


def exponents(n, d):
    if n == 1:
        yield (d,)
    else:
        for i in range(d + 1):
            for tail in exponents(n - 1, d - i):
                yield (i, *tail)


def linear_power(row, d):
    poly = {}
    for e in exponents(len(row), d):
        v = math.prod(x ** k for x, k in zip(row, e))
        if v:
            poly[e] = v * (math.factorial(d) // math.prod(map(math.factorial, e)))
    return poly


def substitute(p, g):
    powers = {}
    terms = []
    for e, c in p.items():
        term = {(0,) * len(g): 1}
        for i, k in enumerate(e):
            if k:
                if (i, k) not in powers:
                    powers[i, k] = linear_power(g[i], k)
                term = pmul(term, powers[i, k])
        terms.append((c, term))
    return psum(*terms)


def verify_invariant(p, gens, code):
    require(all(substitute(p, g) == p for g in gens), code,
            "coefficient mismatch under a generating reflection")


def reynolds_moments(table):
    """Average coordinate powers over the whole group, compressing equal rows."""
    counts = {}
    for g in table:
        counts[g[0]] = counts.get(g[0], 0) + 1
    return tuple(psum(*[(Q(m, len(table)), linear_power(row, d))
                        for row, m in counts.items()]) for d in range(7))


def group_oracle():
    gens = generators()
    groups = {g: group_closure(s) for g, s in gens.items()}
    groups["S3_even"] = groups["S3"] + tuple(tuple(scale(-1, r) for r in g)
                                             for g in groups["S3"])
    orders = {s: len(g) for s, g in groups.items()}
    require(orders == {"F4": 1152, "B4": 384, "S3": 6, "S3_even": 12},
            "F4_GROUP_CLOSURE_INCOMPLETE", "unexpected group order")
    dims = {name: molien(g) for name, g in groups.items()}
    expected = {"F4": [0, 1, 0, 1, 0, 2, 0, 3], "B4": [0, 1, 0, 2, 0, 3, 0, 5],
                "S3": [0, 1, 1, 1, 1, 2, 1, 2], "S3_even": [0, 1, 0, 1, 0, 2, 0, 2]}
    require(dims == expected, "F4_MOLIEN", "computed dimensions differ from Hilbert series")
    moments = {s: reynolds_moments(g) for s, g in groups.items()}
    gens["S3_even"] = gens["S3"] + (((-1, 0), (0, -1)),)
    for s in moments:
        for p in moments[s]:
            verify_invariant(p, gens[s], "F4_PROJECTOR")
    verify_invariant(P4, gens["B4"], "F4_B4_QUARTIC")
    verify_invariant(J6, gens["F4"], "F4_SEXTIC")
    p2cubed = pmul(P2, pmul(P2, P2))
    require(not psum((96, moments["F4"][6]), (-9, p2cubed), (-12, J6)),
            "F4_SHORT_ROOT_MOMENT", "sixth moment identity failed")
    return groups, moments, {"orders": orders, "dimensions_1_to_8": dims}


def verify_cubic_claim(dims, claimed):
    require(claimed == dims[2], "F4_REP_CONFLATION",
            "degree-three multiplicity is representation-dependent")


def controls(groups, dims):
    cases = {
        "F4_J4_NON_JORDAN": (verify_jordan, witness4()),
        "F4_OCT_NON_ASSOC": (verify_associative, (E[1], E[2], E[4])),
        "F4_WF4_DEG4_NONINVARIANT": (verify_invariant, (P4, generators()["F4"],
                                                        "F4_WF4_DEG4_NONINVARIANT")),
        "F4_HESSIAN_ZERO_MODE": (nondegenerate, (pmul(P2, P2), 4, (1, 2, 3, 5))),
        "F4_GROUP_CLOSURE_INCOMPLETE": (verify_table, (groups["F4"][:-1], groups["F4"])),
        "F4_REP_CONFLATION": (verify_cubic_claim, (dims["S3"], 0))}
    for code, (fn, args) in cases.items():
        try:
            fn(*args)
        except ValueError as err:
            if str(err).partition(":")[0] != code:
                raise
        else:
            raise ValueError(f"F4_CONTROL_OPEN: {code} was not rejected")
    return sorted(cases)


def triple_ray(t):
    """A rational parametrization of trace zero, trace-square six."""
    a = Q(3 - t * t, 3 + t * t)
    b = Q(6 * t, 3 + t * t)
    return 2 * a, -a + b


def feature_row(polys, x, sphere):
    if sphere:
        q = dot(x, x)
        return tuple(Q(value(p, x), q ** (k // 2)) if p else Q(0)
                     for k, p in enumerate(polys))
    a, b = x
    require(a * a + b * b + (a + b) ** 2 == 6, "F4_TR2", "triple left the trace sphere")
    return tuple(value(p, x) for p in polys)


BASE = {"F4": ((1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0)),
        "B4": ((1, 0, 0, 0), (1, 1, 1, 1))}


def make_split(task, rng, groups, moments):
    sphere = task in BASE
    classes = len(BASE[task]) if sphere else 2
    splits = [], []
    seen = set()
    null_changes, null_trials = 0, 0
    for part, rows in enumerate(splits):
        for j in range(3):
            base = part == 0 and j == 0
            t = Q(0) if base else Q(rng.randint(1, 10000), 10000000)
            for label in range(classes):
                if sphere:
                    x = tuple(100000 * v + (0 if base else rng.randrange(-199, 200))
                              for v in BASE[task][label])
                elif task == "S3":
                    x = scale(1 - 2 * label, triple_ray(t))
                else:
                    x = triple_ray(t + Q(label, 2))
                rotated = mv(rng.choice(groups[task]), x)
                f = feature_row(moments[task], rotated, sphere)
                require(f == feature_row(moments[task], x, sphere), "F4_EQUIVARIANCE",
                        "readout depends on choice of orbit representative")
                require(f not in seen, "F4_SPLIT_LEAKAGE", "same signature appears twice")
                seen.add(f)
                null = None
                if task == "F4":
                    null = Q(value(P4, rotated), dot(rotated, rotated) ** 2)
                    if part:
                        for _ in range(8):
                            other = mv(rng.choice(groups[task]), rotated)
                            null_changes += null != Q(value(P4, other), dot(other, other) ** 2)
                            null_trials += 1
                rows.append((label, f, null))
    return splits[0], splits[1], classes, (null_changes, null_trials)


def ridge_scores(train, test, d, classes):
    models = []
    for a, b in itertools.combinations(range(classes), 2):
        rows = [(f, 1 if y == a else -1) for y, f, _ in train if y in (a, b)]
        keep = [j for j in range(1, d + 1) if any(f[j] != rows[0][0][j] for f, _ in rows)]
        design = [(1, *(f[j] for j in keep)) for f, _ in rows]
        cols = tuple(zip(*design))
        gram = [[dot(u, v) + (Q(1, 10 ** 12) if i == j and i else 0)
                 for j, v in enumerate(cols)] for i, u in enumerate(cols)]
        y = [s for _, s in rows]
        models.append((a, b, keep, solve(gram, [dot(col, y) for col in cols])))
    hits = 0
    for y, f, _ in test:
        votes = [0] * classes
        for a, b, keep, w in models:
            score = w[0] + dot(w[1:], tuple(f[j] for j in keep))
            votes[a if score >= 0 else b] += 1
        hits += max(range(classes), key=votes.__getitem__) == y
    return hits


def feature_variance(test, d):
    n = len(test)
    var = Q(0)
    for j in range(1, d + 1):
        col = [f[j] for _, f, _ in test]
        mean = Q(sum(col), n)
        var += sum((x - mean) ** 2 for x in col) / n
    return var


def benchmark(groups, moments):
    sizes = {s: [len({mv(g, x) for g in groups[s]}) for x in base] for s, base in BASE.items()}
    require(sizes == {"F4": [24, 24, 96], "B4": [8, 16]}, "F4_ORBITS", "wrong orbit sizes")
    tasks = {}
    first = {"F4": 6, "B4": 4, "S3": 3, "S3_even": 6}
    for task, cutoff in first.items():
        records = []
        for seed in range(8):
            train, test, classes, null = make_split(task, random.Random(seed), groups, moments)
            hits, var_exact = [], []
            for d in range(1, 7):
                h = ridge_scores(train, test, d, classes)
                v = feature_variance(test, d)
                require((v == 0) == (d < cutoff), "F4_FEATURE_TRANSITION", f"{task} degree {d}")
                require(h == (len(test) // classes if d < cutoff else len(test)),
                        "F4_ACCURACY_TRANSITION", f"{task} degree {d}: {h}/{len(test)}")
                hits.append(h)
                var_exact.append(str(v))
            record = {"seed": seed, "test_orbits": len(test), "train_orbits": len(train),
                      "hits_1_to_6": hits, "feature_var_exact_1_to_6": var_exact}
            if task == "F4":
                require(null[0] > 0, "F4_NULL", "quartic null unexpectedly invariant")
                raw_train, raw_test = ([(y, (1, p4), None) for y, _, p4 in rows]
                                       for rows in (train, test))
                record.update(null_changed=null[0], null_trials=null[1],
                              null_hits=ridge_scores(raw_train, raw_test, 1, classes))
            records.append(record)
        total = sum(r["test_orbits"] for r in records)
        tasks[task] = {"seeds": records, "accuracy_1_to_6":
                       [str(Q(sum(r["hits_1_to_6"][j] for r in records), total)) for j in range(6)]}
    return {"base_orbit_sizes": sizes, "tasks": tasks,
            "feature_var_definition": "exact rational sum of column population variances on balanced held-out orbits"}


def _find_leanchecker():
    candidates = [
        shutil.which("leanchecker"),
        str(Path.home() / ".elan" / "bin" / "leanchecker"),
        str(Path.home() / ".local" / "bin" / "leanchecker"),
    ]
    for cand in candidates:
        if cand and Path(cand).is_file() and os.access(cand, os.X_OK):
            return cand
    require(False, "F4_LEANCHECKER_MISSING", "leanchecker binary not found")
    return ""


def verify_live_lean(pkg_dir: Path):
    src = (pkg_dir / "F4OctonionCert.lean").read_text(encoding="utf-8")
    va_src = (pkg_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    thms = re.findall(r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_.']+)", src, re.M)
    privs = re.findall(r"^\s*private\s+theorem\s+([A-Za-z0-9_.']+)", src, re.M)
    require(not privs, "F4_LEAN_PRIVATE", f"unexpected private theorems: {privs}")
    require(len(thms) == 168, "F4_LEAN_COUNT", f"expected 168 theorems, got {len(thms)}")
    printed = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", va_src, re.M)
    require(printed == thms, "F4_VERIFY_AXIOMS_MISMATCH", "VerifyAxioms.lean theorem list mismatch")

    leanchecker = _find_leanchecker()
    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    env["OMP_NUM_THREADS"] = "1"
    env["LEAN_NUM_THREADS"] = "1"

    req = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "F4OctonionCert.lean", "VerifyAxioms.lean")
    with tempfile.TemporaryDirectory(prefix="f4_live_") as td:
        work = Path(td)
        for rel in req:
            shutil.copy2(pkg_dir / rel, work / rel)
        build = subprocess.run(["lake", "build"], cwd=work, env=env, capture_output=True, text=True, check=False)
        require(build.returncode == 0, "F4_LAKE_BUILD", build.stderr or build.stdout)
        require("warning:" not in (build.stdout + "\n" + build.stderr).lower(),
                "F4_LAKE_WARN", f"warnings in lake build:\n{build.stdout}\n{build.stderr}")

        ax = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=work, env=env, capture_output=True, text=True, check=False)
        require(ax.returncode == 0 and not ax.stderr.strip(), "F4_VERIFY_AXIOMS", ax.stderr or ax.stdout)
        lines = [ln.strip() for ln in ax.stdout.splitlines() if ln.strip()]
        require(len(lines) == 168, "F4_AXIOM_LINES", f"expected 168 lines, got {len(lines)}")
        for thm, line in zip(thms, lines):
            require(line == f"'{thm}' does not depend on any axioms", "F4_NONEMPTY_AXIOM", line)

        for mod in ("F4OctonionCert", "VerifyAxioms"):
            chk = subprocess.run(["lake", "env", leanchecker, "--fresh", mod], cwd=work, env=env, capture_output=True, text=True, check=False)
            require(chk.returncode == 0, "F4_LEANCHECKER", f"{mod}: {chk.stderr or chk.stdout}")

    return {"lake_build_rc": 0, "lake_build_warnings": 0, "literal_empty_axioms": 168, "leanchecker_fresh_rc": 0}


def run():
    groups, moments, series = group_oracle()
    return {"algebra": algebra_oracle(), "invariants": series, "sphere": geometry_oracle(),
            "benchmark": benchmark(groups, moments),
            "rejected_controls": controls(groups, series["dimensions_1_to_8"])}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Run exact rational verification (default)")
    parser.add_argument("--live-lean", action="store_true", help="Also run lake build + VerifyAxioms + leanchecker --fresh")
    parser.add_argument("--out", default=None, help="Optional file path to write JSON report")
    args = parser.parse_args(argv)
    data = run()
    if args.live_lean:
        data["live_lean"] = verify_live_lean(Path(__file__).resolve().parent)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    require(rss < 200 * 1024, "F4_RSS", "Python peak exceeded 200 MiB on Linux")
    payload = json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.out is not None:
        Path(args.out).write_text(payload, encoding="ascii")
    sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
