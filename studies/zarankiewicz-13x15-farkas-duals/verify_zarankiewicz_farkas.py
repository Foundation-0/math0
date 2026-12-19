#!/usr/bin/env python3
"""Exact verifier for minimum-support Farkas certificates of the 13x15 type system.

Reads three adjacent files: dual_certificates.json (upstream, CC BY 4.0),
CERT.json and MIN_SUPPORT_WITNESSES.json.  Standard library only, Python
integers only, no imports from any other project file.

For a degree pair (r, c) the type system has one nonnegative variable per
admissible row type and per admissible column type and three families of
equalities: row-class counts, column-class counts and class-to-class edge
balance.  A Farkas certificate is y = (alpha, beta, gamma) with
y^T a >= 0 for every type column a and y^T b < 0.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
PREFIX = (0, 14, 28, 30, 36, 44, 50, 56, 62, 70, 77, 84, 91, 98)
UPSTREAM_SHA = "7c5d0b49bce7cfd35e2c672b280f977dae8279fe2c91ff59c97e3134c6a38413"


class Reject(Exception):
    pass


def need(cond, tag):
    if not cond:
        raise Reject(tag)


# ----- degree profiles -------------------------------------------------------

def nonincreasing(length, total, top, cost, budget):
    """Nonincreasing tuples of given length and sum, entries <= top, cost sum <= budget."""
    if length == 0:
        if total == 0:
            yield ()
        return
    if total > length * top:
        return
    low = -(-total // length)
    for first in range(min(top, total), low - 1, -1):
        rest = budget - cost(first)
        if rest < 0:
            continue
        for tail in nonincreasing(length - 1, total - first, first, cost, rest):
            yield (first,) + tail


def all_pairs():
    c3 = lambda d: d * (d - 1) * (d - 2) // 6
    cols = [tuple(sorted(t)) for t in nonincreasing(15, 115, 13, c3, 858)
            if sum(PREFIX[d] for d in t) >= 904]
    need(len(cols) == 750, 'column profiles')
    pairs = set()
    for c in cols:
        cap = sum(PREFIX[d] for d in c)
        for r in nonincreasing(13, 115, 15, lambda d: d * (d - 1), cap):
            pairs.add((tuple(sorted(r)), c))
    need(len(pairs) == 6019, 'degree pairs')
    return pairs


# ----- admissible types ------------------------------------------------------

TYPE_CACHE = {}


def admissible(side, own, other_deg, other_cnt):
    """Histograms h over the other side's classes with sum(h) = own."""
    key = (side, own, other_deg, other_cnt)
    if key in TYPE_CACHE:
        return TYPE_CACHE[key]
    found = []
    for h in product(*[range(k + 1) for k in other_cnt]):
        if sum(h) != own:
            continue
        if side == 'R':
            pair_load = 0
            for v, e in zip(h, other_deg):
                pair_load += v * (e - 1) * (e - 2) // 2
            good = pair_load <= 198
        else:
            weights = []
            for v, e in zip(h, other_deg):
                weights += [e - 1] * v
            weights.sort(reverse=True)
            acc, good = 0, True
            for k, w in enumerate(weights):
                acc += w
                if acc > PREFIX[k + 1]:
                    good = False
                    break
        if good:
            found.append(h)
    TYPE_CACHE[key] = found
    return found


class System:
    """Explicit sparse matrix A and right side b of one degree pair."""

    def __init__(self, rows, cols):
        rcount = sorted(Counter(rows).items())
        ccount = sorted(Counter(cols).items())
        self.rdeg = tuple(d for d, _ in rcount)
        self.rcnt = tuple(k for _, k in rcount)
        self.cdeg = tuple(d for d, _ in ccount)
        self.ccnt = tuple(k for _, k in ccount)
        p, q = len(self.rdeg), len(self.cdeg)
        self.p, self.q, self.dim = p, q, p + q + p * q
        self.b = list(self.rcnt) + list(self.ccnt) + [0] * (p * q)
        self.columns = {}
        self.empty = []
        for i, d in enumerate(self.rdeg):
            hs = admissible('R', d, self.cdeg, self.ccnt)
            if not hs:
                self.empty.append(i)
            for h in hs:
                vec = [(i, 1)] + [(p + q + i * q + j, v) for j, v in enumerate(h) if v]
                self.columns[('R', d, h)] = vec
        for j, e in enumerate(self.cdeg):
            gs = admissible('C', e, self.rdeg, self.rcnt)
            if not gs:
                self.empty.append(p + j)
            for g in gs:
                vec = [(p + j, 1)] + [(p + q + i * q + j, -v) for i, v in enumerate(g) if v]
                self.columns[('C', e, g)] = vec

    def farkas(self, y):
        """Canonical free-variable Farkas test: y^T A >= 0 and y^T b < 0."""
        need(len(y) == self.dim and all(type(v) is int for v in y), 'shape')
        need(sum(u * v for u, v in zip(y, self.b)) < 0, 'margin')
        for vec in self.columns.values():
            need(sum(y[k] * v for k, v in vec) >= 0, 'type inequality')
        return -sum(u * v for u, v in zip(y, self.b))

    def direct(self, alpha, beta, gamma):
        """Upstream reading: alpha + gamma.h >= 0, beta - gamma^T g >= 0, alpha.R + beta.C < 0."""
        need(sum(a * k for a, k in zip(alpha, self.rcnt)) +
             sum(b * k for b, k in zip(beta, self.ccnt)) < 0, 'direct margin')
        for i, d in enumerate(self.rdeg):
            for h in admissible('R', d, self.cdeg, self.ccnt):
                need(alpha[i] + sum(g * v for g, v in zip(gamma[i], h)) >= 0, 'direct row')
        for j, e in enumerate(self.cdeg):
            for g in admissible('C', e, self.rdeg, self.rcnt):
                need(beta[j] - sum(gamma[i][j] * v for i, v in enumerate(g)) >= 0, 'direct column')
        return True

    def witness(self, drop, den, entries):
        """x >= 0 on admissible types, A_T x = b_T on T = complement of drop."""
        need(type(den) is int and den > 0, 'denominator')
        need(sorted(set(drop)) == list(drop) and all(0 <= k < self.dim for k in drop), 'drop set')
        lhs = [0] * self.dim
        seen = set()
        for side, deg, hist, num in entries:
            key = (side, deg, tuple(hist))
            need(key in self.columns, 'inadmissible type')
            need(key not in seen, 'repeated type')
            seen.add(key)
            need(type(num) is int and num > 0, 'nonnegativity')
            for k, v in self.columns[key]:
                lhs[k] += v * num
        dropped = set(drop)
        for k in range(self.dim):
            if k not in dropped:
                need(lhs[k] == self.b[k] * den, 'equality')
        return True


def flatten(rec):
    return rec['alpha'] + rec['beta'] + [v for row in rec['gamma'] for v in row]


def transversal_at_least(family, k):
    """True iff every hitting set of the family has at least k elements."""
    family = [frozenset(s) for s in family]
    need(all(family), 'empty drop set')

    def hit(chosen, budget):
        best = None
        for s in family:
            if not s & chosen and (best is None or len(s) < len(best)):
                best = s
        if best is None:
            return True
        if budget == 0:
            return False
        return any(hit(chosen | {e}, budget - 1) for e in sorted(best))

    return not hit(frozenset(), k - 1)


def sparse_to_dense(pairs, dim):
    y = [0] * dim
    for k, v in pairs:
        need(type(k) is int and 0 <= k < dim and type(v) is int and v != 0 and y[k] == 0, 'sparse')
        y[k] = v
    return y


def run(upstream_bytes, cert, wit_bytes):
    need(sha256(upstream_bytes).hexdigest() == UPSTREAM_SHA, 'upstream digest')
    need(sha256(wit_bytes).hexdigest() == cert['witness_sha256'], 'witness digest')
    records = json.loads(upstream_bytes)
    witnesses = {w['case']: w['witnesses'] for w in json.loads(wit_bytes)}
    keys = [(tuple(r['rows']), tuple(r['columns'])) for r in records]
    need(len(set(keys)) == len(keys), 'duplicate')
    need(set(keys) == all_pairs(), 'coverage')
    minimum = {e['case']: e for e in cert['minimum_support']}
    stats = Counter()
    hist_new, hist_old = Counter(), Counter()
    for n, rec in enumerate(records, 1):
        sys_ = System(rec['rows'], rec['columns'])
        y_old = flatten(rec)
        m_old = sys_.farkas(y_old)
        need(sys_.direct(rec['alpha'], rec['beta'], rec['gamma']) is True, 'acceptance drift')
        old_s = sum(1 for v in y_old if v)
        old_l1 = sum(abs(v) for v in y_old)
        stats['translated'] += 1
        stats['margin_one'] += int(m_old == 1)
        if sys_.empty:
            need(n not in minimum, 'listed empty case')
            y_new = [0] * sys_.dim
            y_new[sys_.empty[0]] = -1
            sys_.farkas(y_new)
            new_s, new_l1 = 1, 1
            stats['empty_type'] += 1
        elif n not in minimum:
            y_new = y_old
            new_s, new_l1 = old_s, old_l1
            stats['nontrivial_upstream_kept'] += 1
        else:
            e = minimum[n]
            y_new = sparse_to_dense(e['y'], sys_.dim)
            sys_.farkas(y_new)
            new_s = sum(1 for v in y_new if v)
            new_l1 = sum(abs(v) for v in y_new)
            need(new_s >= 2, 'lemma support two')
            fam = witnesses[n]
            for w in fam:
                sys_.witness(w['drop'], w['den'], w['x'])
            if new_s > 2:
                need(transversal_at_least([w['drop'] for w in fam], new_s), 'lower bound')
            stats['minimum_proved'] += 1
            stats['lb_witnesses'] += len(fam)
        need(new_s <= old_s, 'support increase')
        if new_s < old_s:
            stats['compressed'] += 1
            stats['nonzeros_saved'] += old_s - new_s
            stats['l1_saved'] += old_l1 - new_l1
        stats['support_old'] += old_s
        stats['support_new'] += new_s
        stats['l1_old'] += old_l1
        stats['l1_new'] += new_l1
        hist_old[old_s] += 1
        hist_new[new_s] += 1
    need(len(minimum) == stats['minimum_proved'], 'listed cases')
    out = dict(stats)
    out['support_histogram_upstream'] = {str(k): hist_old[k] for k in sorted(hist_old)}
    out['support_histogram_minimum'] = {str(k): hist_new[k] for k in sorted(hist_new)}
    return out


def mutations(upstream_bytes, cert, wit_bytes):
    """Each altered input must be rejected by the stated exact gate."""
    records = json.loads(upstream_bytes)
    fams = {w['case']: w['witnesses'] for w in json.loads(wit_bytes)}
    entry = max(cert['minimum_support'], key=lambda e: (len(e['y']), -e['case']))
    n = entry['case']
    rec = records[n - 1]
    sys_ = System(rec['rows'], rec['columns'])
    y = sparse_to_dense(entry['y'], sys_.dim)
    fam = fams[n]
    killed = []

    def expect(tag, fn):
        try:
            fn()
        except Reject as err:
            need(str(err) == tag, ('wrong gate', tag, str(err)))
            killed.append(tag)
            return
        raise Reject(('mutation accepted', tag))

    def flip_sign():
        for k, v in enumerate(y):
            if v:
                z = list(y)
                z[k] = -v
                try:
                    sys_.farkas(z)
                except Reject as err:
                    raise Reject('type inequality' if str(err) in ('margin', 'type inequality') else str(err))
        raise Reject('no rejecting flip')
    expect('type inequality', flip_sign)

    def delete_each():
        for k, v in enumerate(y):
            if v:
                z = list(y)
                z[k] = 0
                try:
                    sys_.farkas(z)
                except Reject:
                    continue
                raise Reject('deletion accepted')
        raise Reject('support row mandatory')
    expect('support row mandatory', delete_each)
    expect('margin', lambda: sys_.farkas([0] * sys_.dim))
    neg = [list(t) for t in fam[0]['x']]
    neg[0][3] = -neg[0][3]
    expect('nonnegativity', lambda: sys_.witness(fam[0]['drop'], fam[0]['den'], neg))
    expect('equality', lambda: sys_.witness([], fam[0]['den'], fam[0]['x']))
    bumped = System(rec['rows'], rec['columns'])
    keep = [k for k in range(bumped.dim) if k not in set(fam[0]['drop']) and bumped.b[k]]
    bumped.b[keep[0]] += 1
    expect('equality', lambda: bumped.witness(fam[0]['drop'], fam[0]['den'], fam[0]['x']))
    bad = [list(t) for t in fam[0]['x']]
    bad[0][2] = [v + 1 for v in bad[0][2]]
    expect('inadmissible type', lambda: sys_.witness(fam[0]['drop'], fam[0]['den'], bad))
    expect('lower bound', lambda: need(transversal_at_least([w['drop'] for w in fam[1:]],
                                                            len(entry['y'])), 'lower bound'))
    expect('lower bound', lambda: need(transversal_at_least([w['drop'] for w in fam],
                                                            len(entry['y']) + 1), 'lower bound'))
    gt = [list(reversed(row)) for row in rec['gamma']]
    expect('type inequality', lambda: sys_.farkas(rec['alpha'] + rec['beta'] + [v for r in gt for v in r]))
    sym = records[1]
    s2 = System(sym['rows'], sym['columns'])
    expect('direct row', lambda: s2.direct([v - 100000 for v in sym['alpha']], sym['beta'], sym['gamma']))
    expect('coverage', lambda: need({(tuple(r['rows']), tuple(r['columns'])) for r in records[1:]}
                                    == all_pairs(), 'coverage'))
    return killed


def main():
    upstream = (HERE / 'dual_certificates.json').read_bytes()
    cert = json.loads((HERE / 'CERT.json').read_bytes())
    wit = (HERE / 'MIN_SUPPORT_WITNESSES.json').read_bytes()
    summary = run(upstream, cert, wit)
    need(summary == cert['summary'], ('summary mismatch', summary))
    killed = mutations(upstream, cert, wit)
    need(len(killed) >= 8, 'mutation count')
    report = {'verdict': 'PASS', 'summary': summary, 'mutation_kills': len(killed), 'gates': killed}
    sys.stdout.write(json.dumps(report, sort_keys=True) + '\n')
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except Reject as err:
        sys.stdout.write(json.dumps({'verdict': 'FAIL', 'gate': str(err)}) + '\n')
        raise SystemExit(1)
