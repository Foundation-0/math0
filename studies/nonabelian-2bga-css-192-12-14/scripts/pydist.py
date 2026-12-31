#!/usr/bin/env python3
"""Independent pure-Python (stdlib, zero-float) exact CSS distance lower-bound engine.

Second implementation (written separately from trackA/qdist_core.h) of the irreducible-
codeword cluster enumeration:  a minimum-weight logical x (H x = 0, x not in rowspace(S))
cannot split as x1 + x2 with disjoint supports in ker(H); hence starting from r = min(x)
and repeatedly branching over the qubits q > r of ONE unsatisfied check reaches x.
We use the FIRST unsatisfied check in a fixed order (lowest index), a different selection
rule from the C engine (min-candidate check), so the two searches explore different trees.

Bitsets are Python ints.  `search(r)` returns the list of logicals of weight <= L that
contain r as minimum element (stops at first if first_only).
"""


def require(c, msg):
    if not c:
        raise RuntimeError("REQUIRE FAILED: " + msg)


class Engine:
    def __init__(self, n, H_rows, S_rows):
        """H_rows: list of supports (lists) of checks whose kernel we search.
        S_rows: list of supports spanning the stabilizer space (other type)."""
        self.n = n
        self.nc = len(H_rows)
        self.chk = [sorted(r) for r in H_rows]
        colmask = [0] * n
        for c, r in enumerate(H_rows):
            for q in r:
                colmask[q] ^= 1 << c
        self.colmask = colmask
        self.maxcol = max(bin(m).count("1") for m in colmask)
        # RREF of stabilizer rows (pivot = lowest bit)
        piv = {}
        for r in S_rows:
            v = 0
            for q in r:
                v ^= 1 << q
            # full reduction by every pivot row (RREF invariant: each pivot column has a
            # single 1 among the rows), then the lowest remaining bit is a NEW pivot.
            for p, row in piv.items():
                if (v >> p) & 1:
                    v ^= row
            if v:
                p = (v & -v).bit_length() - 1
                for pp in list(piv):
                    if (piv[pp] >> p) & 1:
                        piv[pp] ^= v
                piv[p] = v
        # RREF self-check
        for p, row in piv.items():
            require((row >> p) & 1 == 1, "pivot bit")
            for pp in piv:
                if pp != p:
                    require((row >> pp) & 1 == 0, "RREF violated")
        self.piv = piv
        self.rank = len(piv)

    def in_span(self, v):
        for p, row in self.piv.items():
            if (v >> p) & 1:
                v ^= row
        return v == 0

    def search(self, r, L, first_only=True):
        """All irreducible ker-vectors with min element r, weight <= L, that are NOT in
        span(S).  Returns (found_list, nodes)."""
        chk = self.chk
        colmask = self.colmask
        maxcol = self.maxcol
        found = []
        nodes = 0
        # iterative DFS stack: (x_bits, synd, wt)
        stack = [(1 << r, colmask[r], 1)]
        while stack:
            x, s, w = stack.pop()
            nodes += 1
            if s == 0:
                if not self.in_span(x):
                    found.append(x)
                    if first_only:
                        return found, nodes
                continue
            u = s.bit_count()
            if w + (u + maxcol - 1) // maxcol > L:
                continue
            c = (s & -s).bit_length() - 1          # first unsatisfied check
            for q in chk[c]:
                if q > r and not (x >> q) & 1:
                    stack.append((x | (1 << q), s ^ colmask[q], w + 1))
        return found, nodes


def css_lower_bound_job(args):
    """Worker: (n, H_rows, S_rows, r_list, L) -> (list of found logicals as ints, nodes)."""
    n, H_rows, S_rows, r_list, L = args
    E = Engine(n, H_rows, S_rows)
    tot = 0
    allf = []
    for r in r_list:
        f, nodes = E.search(r, L, first_only=True)
        tot += nodes
        allf.extend(f)
        if f:
            break
    return allf, tot
