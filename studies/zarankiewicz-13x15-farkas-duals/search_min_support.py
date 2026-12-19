#!/usr/bin/env python3
"""Search engine (not the verifier): exact minimum-support Farkas certificates.

For each degree pair with no empty type class, find a Farkas certificate y of
minimum support together with primal feasibility witnesses whose dropped-row
sets have transversal number equal to |supp y|.  All arithmetic is Python int
(fraction-free simplex).  Output: JSON lines, one per case.
Usage: search_min_support.py DATA OUT.jsonl [START STOP]
"""
from collections import Counter
from math import gcd
import json
import sys

W = (0, 14, 28, 30, 36, 44, 50, 56, 62, 70, 77, 84, 91, 98)


def bounded(caps, total):
    if not caps:
        if total == 0:
            yield ()
        return
    rest = sum(caps[1:])
    for v in range(max(0, total - rest), min(caps[0], total) + 1):
        for t in bounded(caps[1:], total - v):
            yield (v,) + t


def row_types(cdeg, ccnt, d):
    cost = [(e - 1) * (e - 2) // 2 for e in cdeg]
    return [t for t in bounded(ccnt, d) if sum(a * b for a, b in zip(t, cost)) <= 198]


def col_types(rdeg, rcnt, e):
    out = []
    for t in bounded(rcnt, e):
        ws = sorted((d - 1 for d, k in zip(rdeg, t) for _ in range(k)), reverse=True)
        s, ok = 0, True
        for k, w in enumerate(ws, 1):
            s += w
            if s > W[k]:
                ok = False
                break
        if ok:
            out.append(t)
    return out


class Case:
    def __init__(self, rows, cols):
        rc = sorted(Counter(rows).items())
        cc = sorted(Counter(cols).items())
        self.rdeg = [d for d, _ in rc]
        self.rcnt = [k for _, k in rc]
        self.cdeg = [d for d, _ in cc]
        self.ccnt = [k for _, k in cc]
        p, q = len(rc), len(cc)
        self.p, self.q, self.m = p, q, p + q + p * q
        self.b = self.rcnt + self.ccnt + [0] * (p * q)
        self.cols = []   # sparse columns: dict row->coef
        self.keys = []   # (side, class index, hist)
        for i, d in enumerate(self.rdeg):
            for h in row_types(self.cdeg, self.ccnt, d):
                col = {i: 1}
                for j, v in enumerate(h):
                    if v:
                        col[p + q + i * q + j] = v
                self.cols.append(col)
                self.keys.append((0, i, h))
        for j, e in enumerate(self.cdeg):
            for g in col_types(self.rdeg, self.rcnt, e):
                col = {p + j: 1}
                for i, v in enumerate(g):
                    if v:
                        col[p + q + i * q + j] = -v
                self.cols.append(col)
                self.keys.append((1, j, g))
        self.empty = any(not any(k[0] == 0 and k[1] == i for k in self.keys) for i in range(p)) or \
            any(not any(k[0] == 1 and k[1] == j for k in self.keys) for j in range(q))

    def phase1(self, H):
        """Exact phase 1 on rows H. Returns ('feasible', x dict col->(num,den)) or ('infeasible', y list)."""
        H = sorted(H)
        pos = {r: k for k, r in enumerate(H)}
        usable = [c for c, col in enumerate(self.cols) if any(r in pos for r in col)]
        nr, ns = len(H), len(usable)
        ncol = ns + nr + 1
        T = []
        for r in H:
            row = [0] * ncol
            for k, c in enumerate(usable):
                row[k] = self.cols[c].get(r, 0)
            row[ns + pos[r]] = 1
            row[-1] = self.b[r]
            T.append(row)
        obj = [0] * ncol
        for row in T:
            for k in range(ns):
                obj[k] -= row[k]
            obj[-1] -= row[-1]
        basis = [ns + k for k in range(nr)]
        D = 1
        bland = False
        degenerate = 0
        while True:
            if bland:
                enter = next((k for k in range(ns + nr) if obj[k] < 0), None)
            else:
                best = 0
                enter = None
                for k in range(ns + nr):
                    if obj[k] < best:
                        best, enter = obj[k], k
            if enter is None:
                break
            leave = None
            for i in range(nr):
                a = T[i][enter]
                if a > 0:
                    if leave is None:
                        leave = i
                    else:
                        lhs = T[i][-1] * T[leave][enter]
                        rhs = T[leave][-1] * a
                        if lhs < rhs or (lhs == rhs and basis[i] < basis[leave]):
                            leave = i
            if leave is None:
                raise RuntimeError('unbounded phase 1')
            if T[leave][-1] == 0:
                degenerate += 1
                if degenerate > 30:
                    bland = True
            else:
                degenerate = 0
            piv = T[leave][enter]
            prow = T[leave]
            for i in range(nr):
                if i != leave:
                    f = T[i][enter]
                    T[i] = [(a * piv - f * b) // D for a, b in zip(T[i], prow)]
            f = obj[enter]
            obj = [(a * piv - f * b) // D for a, b in zip(obj, prow)]
            D = piv
            basis[leave] = enter
        if obj[-1] < 0:
            y = [0] * self.m
            for k, r in enumerate(H):
                y[r] = obj[ns + k] - D
            g = 0
            for v in y:
                g = gcd(g, v)
            y = [v // g for v in y]
            return 'infeasible', y
        x = {}
        for i, bv in enumerate(basis):
            if bv < ns and T[i][-1] != 0:
                x[usable[bv]] = (T[i][-1], D)
        return 'feasible', x

    def is_farkas(self, y):
        if sum(a * b for a, b in zip(y, self.b)) >= 0:
            return False
        return all(sum(y[r] * v for r, v in col.items()) >= 0 for col in self.cols)

    def satisfied(self, x):
        lhs = [0] * self.m   # common denominator
        den = 1
        for _, (n, d) in x.items():
            den = den * d // gcd(den, d)
        for c, (n, d) in x.items():
            val = n * (den // d)
            for r, v in self.cols[c].items():
                lhs[r] += v * val
        return {r for r in range(self.m) if lhs[r] == self.b[r] * den}


def min_hitting_set(sets, m, lo):
    """Minimum transversal of a family of frozensets over range(m); size >= lo."""
    sets = sorted(set(sets), key=len)

    def search(chosen, k):
        unhit = None
        for s in sets:
            if not (s & chosen):
                if unhit is None or len(s) < len(unhit):
                    unhit = s
                    if len(s) == 1:
                        break
        if unhit is None:
            return chosen
        if k == 0:
            return None
        for e in sorted(unhit):
            r = search(chosen | {e}, k - 1)
            if r is not None:
                return r
        return None

    k = lo
    while True:
        r = search(frozenset(), k)
        if r is not None:
            return r
        k += 1


def solve(case):
    full = range(case.m)
    D_list = []   # (dropped frozenset, x)
    lo = 0
    while True:
        H = min_hitting_set([d for d, _ in D_list], case.m, lo) if D_list else frozenset()
        lo = len(H)
        status, res = case.phase1(H)
        if status == 'infeasible':
            if not case.is_farkas(res):
                raise RuntimeError('bad certificate')
            supp = frozenset(r for r, v in enumerate(res) if v)
            if len(supp) != len(H):
                raise RuntimeError('support mismatch')
            return res, D_list
        x = res
        T = case.satisfied(x)
        for r in full:
            if r in T:
                continue
            st, x2 = case.phase1(T | {r})
            if st == 'feasible':
                x = x2
                T = case.satisfied(x)
        D_list.append((frozenset(full) - T, x))


def prune(D_list, target, m):
    keep = list(D_list)
    i = 0
    while i < len(keep):
        trial = keep[:i] + keep[i + 1:]
        if trial and len(min_hitting_set([d for d, _ in trial], m, 0)) >= target:
            keep = trial
        else:
            i += 1
    return keep


def main():
    data, out = sys.argv[1], sys.argv[2]
    cases = json.load(open(data))
    start, stop = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, len(cases))
    with open(out, 'w') as fh:
        for idx in range(start, stop):
            rec = cases[idx]
            case = Case(rec['rows'], rec['columns'])
            if case.empty:
                continue
            y, D_list = solve(case)
            D_list = prune(D_list, sum(1 for v in y if v), case.m)
            wit = []
            for d, x in D_list:
                den = 1
                for n, dd in x.values():
                    den = den * dd // gcd(den, dd)
                ent = sorted([case.keys[c][0], case.keys[c][1], list(case.keys[c][2]), n * (den // dd)]
                             for c, (n, dd) in x.items())
                g = den
                for e in ent:
                    g = gcd(g, e[3])
                for e in ent:
                    e[3] //= g
                wit.append({'drop': sorted(d), 'den': den // g, 'x': ent})
            fh.write(json.dumps({'case': idx + 1, 'y': y, 'witnesses': wit}, separators=(',', ':')) + '\n')
            fh.flush()


if __name__ == '__main__':
    main()
