#!/usr/bin/env python3
"""Exact verifier for REPORT_POSDIFF.md. Standard library, int and Fraction only.

Any failed check raises RuntimeError. Reads certs/tree{2..6}.txt next to this file.
"""
import os
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))


def need(cond, msg):
    if not cond:
        raise RuntimeError("FAILED: " + msg)


def dplus(S):
    return {tuple(a - b if a > b else 0 for a, b in zip(x, y)) for x in S for y in S}


def diffs(S):
    return {tuple(a - b for a, b in zip(x, y)) for x in S for y in S}


# ---------------------------------------------------------------- small n
def rays(k):
    """All primitive g in Z^k with g > 0 spanning the solution line of k-1 independent
    equations sum(g[a:b]) == sum(g[c:d]) with disjoint nonempty blocks."""
    rows = [tuple((a <= i < b) - (c <= i < d) for i in range(k))
            for a in range(k) for b in range(a + 1, k + 1)
            for c in range(b, k) for d in range(c + 1, k + 1)]

    def extend(basis, r):
        r = list(r)
        for p, b in basis:
            if r[p]:
                f = r[p]
                r = [x - f * y for x, y in zip(r, b)]
        for p, x in enumerate(r):
            if x:
                r = tuple(Fraction(y) / x for y in r)
                nb = [(q, tuple(u - b[p] * v for u, v in zip(b, r)) if b[p] else b)
                      for q, b in basis]
                nb.append((p, r))
                return tuple(sorted(nb))
        return None

    level = {()}
    for _ in range(k - 1):
        level = {t for b in level for r in rows for t in (extend(b, r),) if t is not None}
    out = set()
    for basis in level:
        pivots = {p for p, _ in basis}
        free = [i for i in range(k) if i not in pivots]
        need(len(free) == 1, "flat is not a line")
        g = [Fraction(0)] * k
        g[free[0]] = Fraction(1)
        for p, r in basis:
            g[p] = -r[free[0]]
        if all(x > 0 for x in g):
            l = 1
            for x in g:
                l = l * x.denominator // gcd(l, x.denominator)
            v = [int(x * l) for x in g]
            d = 0
            for x in v:
                d = gcd(d, x)
            out.add(tuple(x // d for x in v))
    return sorted(out)


class Checker:
    """Checks decision trees against the complete list of extreme coordinate vectors."""

    def __init__(self, n, raylists):
        self.n = n
        pts = []
        for k in range(1, n):
            levels = []
            for g in raylists[k]:
                s = [0]
                for x in g:
                    s.append(s[-1] + x)
                levels.append(s)
            for f in product(range(k + 1), repeat=n):
                if len(set(f)) == k + 1:
                    pts.extend([tuple(s[i] for i in f) for s in levels])
        need(max(map(max, pts)) < 128, "coordinate too large for byte lanes")
        self.npts = len(pts)
        self.hi = int.from_bytes(b"\x80" * self.npts, "little")
        self.lo = int.from_bytes(b"\x7f" * self.npts, "little")
        cols = list(zip(*pts))
        self.col = {}
        for j in range(n):
            for i in range(n):
                self.col[j, i] = int.from_bytes(
                    bytes([a - b if a > b else 0 for a, b in zip(cols[j], cols[i])]), "little")
        self.cache = {}

    def differ(self, w, r):
        """Lane mask (bit 7 of each byte) of the vectors on which entries w and r differ."""
        key = (w, r) if w < r else (r, w)
        if key not in self.cache:
            self.cache[key] = ((self.col[w] ^ self.col[r]) + self.lo) & self.hi
        return self.cache[key]

    def check(self, text):
        self.toks = text.replace("(", " ( ").replace(")", " ) ").replace(
            "[", " [ ").replace("]", " ] ").split()
        self.pos = 0
        self.closed = 0
        self.done = 0
        self.node(self.hi, ((0, 0),))
        need(self.pos == len(self.toks), "trailing tokens in tree")
        return self.closed, self.done

    def eat(self, t=None):
        x = self.toks[self.pos]
        self.pos += 1
        need(t is None or x == t, "tree syntax")
        return x

    def entry(self):
        t = self.eat()
        need(len(t) == 3 and t[0] == "w", "entry syntax")
        j, i = int(t[1]), int(t[2])
        need(j < self.n and i < self.n, "entry range")
        return (0, 0) if j == i else (j, i)

    def contradiction(self, live, reps):
        for j in range(self.n):
            for i in range(j):
                if not live & self.differ((j, i), (0, 0)):
                    return True
        return any(not live & self.differ(a, b) for a, b in combinations(reps, 2))

    def node(self, live, reps):
        t = self.eat()
        if t == "D":
            need(len(reps) >= self.n, "leaf D with too few distinct values")
            self.done += 1
            return
        need(t == "(", "tree syntax")
        w = self.entry()
        todo = set(reps)
        if w[0] > w[1]:
            todo.discard((0, 0))
        plus = False
        while self.toks[self.pos] == "[":
            self.eat("[")
            if self.toks[self.pos] == "+":
                self.eat("+")
                self.node(live, reps + (w,))
                plus = True
            else:
                r = self.entry()
                need(r in reps, "branch on a non representative")
                sub = live & ~self.differ(w, r)
                if self.toks[self.pos] == "X":
                    self.eat("X")
                    need(self.contradiction(sub, reps), "leaf X is not contradictory")
                    self.closed += 1
                else:
                    self.node(sub, reps)
                todo.discard(r)
            self.eat("]")
        self.eat(")")
        need(plus and not todo, "missing branch")


def small_n():
    rl = {k: rays(k) for k in range(1, 6)}
    print("extreme gap vectors by support:", [len(rl[k]) for k in range(1, 6)],
          "max span:", max(sum(g) for g in rl[5]))
    for n in range(2, 7):
        c = Checker(n, rl)
        with open(os.path.join(HERE, "certs", "tree%d.txt" % n), encoding="ascii") as fh:
            lines = fh.read().splitlines()
        x, d = c.check(lines[2])
        print("h(%d) >= %d: %d extreme vectors, %d contradiction leaves, %d count leaves"
              % (n, n, c.npts, x, d))
        need(len(dplus([(i,) for i in range(n)])) == n, "chain")
    S7 = [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2)]
    need(len(set(S7)) == 7 and len(dplus(S7)) == 6, "hexagon")
    print("h(n) = n for n <= 6 and h(7) = 6")


# ---------------------------------------------------------------- exponent 1/2
def tower(m, k):
    if k == 0:
        return [(i,) for i in range(m)]
    A = tower(m, k - 1)
    N = m ** k
    return [tuple(t + z * N for t in a) + tuple(t + (m - 1 - z) * N for t in b)
            for z in range(m) for a in A for b in A]


def exponent():
    for m, k in [(1, 1), (2, 1), (3, 1), (5, 1), (8, 1), (12, 1), (2, 2), (3, 2), (1, 3)]:
        S = tower(m, k)
        q = 2 ** k
        need(len(set(S)) == len(S) == m ** (2 * q - 1), "tower size")
        D = dplus(S)
        need(len(D) <= (3 ** q - 2 ** q) * m ** q, "tower bound")
        need(len(S) <= len(D) ** 2, "square root lower bound")
        if k == 1:
            need(len(D) == 3 * m * m - 2 * m, "planar tower formula")
        if (m, k) == (3, 2):
            need(len(D) == 877 and len(S) == 2187, "S_{3,2} sizes")
            # log 877 / log 2187 < log 6 / log 7, certified by a rational between them
            need(877 ** 10 < 2187 ** 9 and 6 ** 10 > 7 ** 9, "beats the earlier exponent")
            print("m=3, k=2 (d=4): |S| = 2187, |D_+| = 877, exponent < 9/10 < log 6/log 7")
            T = S
    # tensor square rule on small factors
    A, B = tower(2, 1), [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2)]
    need(len(dplus([a + b for a in A for b in B])) == len(dplus(A)) * len(dplus(B)), "product rule")
    # recurrence C_{k+1} = C_k^2 + 4^q stays below 3^q - 2^q
    C = 1
    for k in range(0, 11):
        q = 2 ** k
        need(C <= 3 ** q - 2 ** q, "constant recurrence")
        C = C * C + 4 ** q
    # certified explicit exponents: |D_+|^b <= |S|^a with bound (3m)^q, |S| = m^(2q-1)
    for k, m, a, b in [(3, 3 ** 40, 11, 20), (6, 3 ** 100, 513, 1000), (10, 3 ** 1000, 501, 1000)]:
        q = 2 ** k
        # m = 3^s, so compare exponents of 3
        s = 0
        t = m
        while t > 1:
            need(t % 3 == 0, "m is a power of 3")
            t //= 3
            s += 1
        need(q * (s + 1) * b <= (2 * q - 1) * s * a, "explicit exponent")
        print("d = %d, m = 3^%d: exponent <= %s" % (q, s, Fraction(q * (s + 1), (2 * q - 1) * s)))
    # exponent recursion for general d
    e = {1: Fraction(1)}
    for d in range(2, 33):
        s = min(e[a] + e[d - a] for a in range(1, d // 2 + 1))
        e[d] = s / (1 + s)
        need(Fraction(1, 2) < e[d] < e[d - 1], "e_d decreasing above 1/2")
    for k in range(6):
        need(e[2 ** k] == Fraction(2 ** k, 2 ** (k + 1) - 1), "e at powers of two")
    print("e_d for d = 1..8:", ", ".join(str(e[d]) for d in range(1, 9)))


# ---------------------------------------------------------------- plane
def ceil_sqrt(M):
    r = isqrt(M)
    return r if r * r == M else r + 1


def plane():
    for w in range(1, 6):
        L = 2 * w * w
        S = [(a, b) for a in range(L + 1) for b in range(L + 1) if abs(a + b - L) <= w]
        need(len(S) == 4 * w ** 3 + w * w + w + 1, "band size")
        M = len(dplus(S))
        need(M == 6 * w * w - w + 1, "band D_+")
        print("band w=%d: |S| = %d, |D_+| = %d" % (w, len(S), M))
        r = ceil_sqrt(M)
        need(len(S) <= (2 * r - 1) * (r * r + M - 1), "planar lower bound")
    grid = list(product(range(3), repeat=2))
    tested = 0
    for n in range(1, 10):
        for S in combinations(grid, n):
            D = dplus(S)
            r = ceil_sqrt(len(D))
            need(n <= (2 * r - 1) * (r * r + len(D) - 1), "planar lower bound")
            need(len(D) ** 2 >= len(diffs(S)) >= 2 * n - 1, "difference lower bound")
            tested += 1
    print("lower bounds tested on all %d nonempty subsets of [0,2]^2" % tested)


def main():
    small_n()
    exponent()
    plane()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
