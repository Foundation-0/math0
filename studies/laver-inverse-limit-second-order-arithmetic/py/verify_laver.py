#!/usr/bin/env python3
"""Exact checks on the Laver tables A_1..A_8 (standard library only).

Elements are 0..2^m-1 with 0 standing for 2^m.  Every check raises on failure.
"""
import json
import sys


class CheckFailed(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailed(msg)


def comp_rows(m):
    """Rows of a∘b = a*(b+1)-1, one period each, by the defining recursion."""
    n = 1 << m
    rows = [None] * n
    rows[0] = list(range(n))
    for a in range(n - 1, 0, -1):
        row = [a]
        while row[-1] != n - 1:
            nxt = rows[row[-1] + 1]
            row.append(nxt[a % len(nxt)])
        rows[a] = row
    return rows


class Table:
    def __init__(self, m):
        self.m, self.n = m, 1 << m
        self.rows = comp_rows(m)

    def comp(self, a, b):
        r = self.rows[a]
        return r[b % len(r)]

    def mul(self, a, b):
        return (self.comp(a, (b - 1) % self.n) + 1) % self.n

    def period(self, a):
        return len(self.rows[a])


def pop(x):
    return bin(x).count("1")


def deposit(mask, m, b):
    """Place the bits of b into the zero positions of mask."""
    out, k = mask, 0
    for i in range(m):
        if not mask >> i & 1:
            if b >> k & 1:
                out |= 1 << i
            k += 1
    return out


def automorphisms(t):
    """All automorphisms, by backtracking on the image of the generator 1."""
    found = []
    for g in range(t.n):
        img, x, y = {}, 1 % t.n, g
        # left powers 1, 1*1, (1*1)*1, ... enumerate the whole table
        ok = True
        for _ in range(t.n):
            if img.setdefault(x, y) != y:
                ok = False
                break
            x, y = t.mul(x, 1 % t.n), t.mul(y, g)
        if not ok or len(img) != t.n or len(set(img.values())) != t.n:
            continue
        if all(img[t.mul(a, b)] == t.mul(img[a], img[b]) for a in range(t.n) for b in range(t.n)):
            found.append(img)
    return found


def canonical_pair(i, j):
    """Complementary zero-sets (Z, W) of sizes i, j >= 1 built from aligned blocks."""
    z, w = 2, 1
    a = 0
    ri, rj = i - 1, j - 1
    while ri >> a or rj >> a:
        size = 1 << a
        full = (1 << size) - 1
        if ri >> a & 1:
            z, w = z << size | full, w << size
        if rj >> a & 1:
            z, w = z << size, w << size | full
        a += 1
    return z, w


def main():
    out = {}
    tables = {m: Table(m) for m in range(1, 13)}
    for m in range(1, 9):
        t = tables[m]
        n = t.n
        rec = {}
        require(all(t.mul(a, 1 % n) == (a + 1) % n for a in range(n)), "a*1")
        if m <= 6:
            require(all(t.mul(a, t.mul(b, c)) == t.mul(t.mul(a, b), t.mul(a, c))
                        for a in range(n) for b in range(n) for c in range(n)), "LD")
            rec["left_distributive_triples"] = n ** 3
            require(all(t.mul(t.comp(a, b), c) == t.mul(a, t.mul(b, c))
                        for a in range(n) for b in range(n) for c in range(n)), "comp")
        if m <= 5:
            auts = automorphisms(t)
            require(len(auts) == 1, "Aut")
            rec["automorphisms"] = len(auts)
        require([e for e in range(n) if all(t.mul(e, y) == y for y in range(n))] == [0], "identity")
        idem = [a for a in range(n) if t.comp(a, a) == a]
        require(sorted(idem) == sorted([0] + [n - (1 << k) for k in range(m)]), "idempotents")
        rec["composition_idempotents"] = len(idem)
        code = [(n - (1 << k)) % n for k in range(m + 1)]
        for k in range(m):
            for x in range(n):
                require(t.comp(code[k], x) == (x | code[k]), "truncation")
                require((t.comp(code[k], x) == t.comp(code[k + 1], x)) == bool(x >> k & 1), "mem")
        require(all((t.comp(code[j], code[k]) == code[j]) == (j <= k)
                    for j in range(m) for k in range(m)), "order")
        if m > 1:
            s = tables[m - 1]
            require(all(t.mul(a, b) % s.n == s.mul(a % s.n, b % s.n)
                        for a in range(n) for b in range(n)), "projection")
        # Fix and right-stabiliser sets
        rec["period_exponent_of_1"] = t.period(1 % n).bit_length() - 1
        rec["period_histogram"] = {str(p): sum(1 for a in range(n) if t.period(a) == p)
                                   for p in sorted({t.period(a) for a in range(n)})}
        maximal = [a for a in range(n)
                   if set(t.rows[a]) == {c for c in range(n) if c & a == a}]
        require(maximal == [a for a in range(n) if t.period(a) == 1 << (m - pop(a))], "period=max")
        require(all(t.comp(a, b) == deposit(a, m, b % t.period(a))
                    for a in maximal for b in range(t.period(a))), "deposit")
        rec["maximal_masks"] = len(maximal)
        out["A_%d" % m] = rec
    # the partition lemma: existence at every width, both by search and by formula
    part = {}
    for m in range(1, 13):
        t, n = tables[m], 1 << m
        mx = {a for a in range(n) if t.period(a) == 1 << (m - pop(a))}
        counts = [0] * (m + 1)
        for a in mx:
            if n - 1 - a in mx:
                counts[m - pop(a)] += 1
        require(all(counts), "partition existence")
        for i in range(1, m):
            z, w = canonical_pair(i, m - i)
            require(z + w == n - 1 and pop(z) == i and pop(w) == m - i, "canonical shape")
            require(w in mx and z in mx, "canonical maximal")
        part[str(m)] = counts
    out["partition_pairs_by_zero_count"] = part
    # the naive interval mask fails, so a partition really has to be chosen
    require(tables[4].period(1) == 4, "1 in A_4")
    out["naive_mask_2^i-1_fails_at"] = "A_4, i=1: 3 zeros, period 4 instead of 8"
    text = json.dumps(out, indent=1, sort_keys=True)
    print(text)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        print("FAILED: %s" % exc)
        sys.exit(1)
