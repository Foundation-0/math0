"""Schedule phase gadgets by their exact availability across H boundaries."""

import random
from collections import Counter

from core import (
    Independent,
    metrics,
    phase,
)
from gadgets import cube

ANGLE = {"T": 1, "T*": -1, "S": 2, "S*": -2, "Z": 4}


def simplify(ops):
    # Cancel involutions through gates with disjoint support.
    slots = {}
    result = []
    for g in ops:
        indices = g[1:]
        prev = slots.get(indices[0])
        if (
            g[0] in ("CNOT", "H", "X", "Z")
            and prev is not None
            and all(slots.get(j) == prev for j in indices)
            and result[prev] == g
        ):
            result[prev] = None
            for j in indices:
                slots.pop(j)
        else:
            for j in indices:
                slots[j] = len(result)
            result.append(g)
    return [g for g in result if g]


def reorder(ops, reverse=False):
    # Open odd H on fresh targets as early as possible, close even H late.
    if reverse:
        return reorder(ops[::-1])[::-1]
    seen = Counter()
    result = []
    end = {}
    for g in ops:
        if g[0] == "H":
            seen[g[1]] += 1
            if seen[g[1]] % 2:
                k = end.get(g[1], 0)
                while k < len(result) and result[k][0] == "H":
                    k += 1
                result.insert(k, g)
                for w in end:
                    if end[w] > k:
                        end[w] += 1
                end[g[1]] = k + 1
                continue
        result.append(g)
        for w in g[1:]:
            end[w] = len(result)
    return result


def extract(n, ops):
    """The row span between two H gates is constant, modulo complements.
    Introduce path variables but never physical wires."""
    x = [1 << i for i in range(n)]
    neg = 0
    frames = [(x[:], neg)]
    runs = [[]]
    coeff = Counter()
    for g, t, *q in ops:
        if g in ANGLE:
            coeff[x[t]] += ANGLE[g] * (-1 if neg >> t & 1 else 1)
        elif g == "CCZ":
            # All inputs here have no explicit complements on the three legs.
            if any(neg >> i & 1 for i in [t] + q):
                raise ValueError("complemented CCZ")
            cube(coeff, x[t], x[q[0]], x[q[1]])
        elif g == "H":
            x[t] = 1 << (n + len(frames) - 1)
            neg &= ~(1 << t)
            runs[-1].append((g, t))
            frames.append((x[:], neg))
            runs.append([])
        elif g == "CNOT":
            x[q[0]] ^= x[t]
            neg ^= ((neg >> t) & 1) << q[0]
            runs[-1].append((g, t, *q))
        elif g == "X":
            neg ^= 1 << t
            runs[-1].append((g, t))
        else:
            raise ValueError(g)
    coeff = {k: w % 8 for k, w in coeff.items() if k and w % 8}
    sites = {p: [] for p in coeff}
    for time, (frame, neg) in enumerate(frames):
        b = Independent(frame)
        for p, w in coeff.items():
            if p.bit_length() > n + time:
                continue
            r, u = b.reduce(p)
            if not r:
                sites[p].append((time, u, -w if (neg & u).bit_count() % 2 else w))
    for j, run in enumerate(runs):
        affine = run[:-1] if j + 1 < len(runs) else run
        if affine:
            val = [1 << i for i in range(n)]
            for g, i, *q in affine:
                if g == "X":
                    val[i] ^= 1 << n
                else:
                    val[q[0]] ^= val[i]
            if val == [1 << i for i in range(n)]:
                runs[j] = run[len(affine) :]
    return runs, sites


def schedule(n, data, trial, steps):
    runs, sites = data
    chosen = [Counter() for _ in runs]
    rand = random.Random(trial)
    # Start at tight intervals. Place flexible terms to keep a single
    # independent set where possible. Exact partition fixes overflow.
    occupied = [Independent() for _ in runs]
    for p in sorted(sites, key=lambda p: (len(sites[p]), p)):
        options = sites[p]
        if not options:
            raise ValueError("no legal site")
        if trial % 5 == 0:
            pos = options[0]
        elif trial % 5 == 1:
            pos = options[-1]
        elif trial % 5 == 2:
            pos = min(options, key=lambda x: (x[1].bit_count(), x[0]))
        else:

            def priority(x):
                t, u, w = x
                b = occupied[t]
                if not w % 2:
                    return 0, u.bit_count()
                return (int(not b.reduce(u)[0]), rand.random() + 0.10 * u.bit_count())

            pos = min(options, key=priority)
        j, v, val = pos
        if val % 2:
            b = occupied[j]
            z, m = b.reduce(v)
            if z:
                b.push(v, z, m)
        chosen[j][v] += val
    result = []
    for run, terms in zip(runs, chosen):
        if terms:
            result.extend(phase(n, terms, steps, trial + 11))
        result.extend(run)
    return simplify(result)


def refine(n, ops, tries=10):
    candidates = [] if any(g[0] == "CCZ" for g in ops) else [ops]
    early = reorder(ops)
    for raw in [ops, reorder(early, True), early, reorder(reorder(ops, True))]:
        data = extract(n, raw)
        for trial in range(tries):
            candidates.append(schedule(n, data, trial, 256 if trial < 3 else 0))
    return min(candidates, key=lambda v: metrics(n, v))
