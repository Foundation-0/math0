#!/usr/bin/env python3
"""Verifier B (primal side), independent of verify_gale.py.

It shares no code, no modulus, no random generator and no matrix with
verifier A.  It builds the rigidity matrix of K_{n_1,...,n_k} itself at a
random integer placement in F_q^d and compares its rank with the closed form

    rank = |E|                               if N <= d+1 or max n_i > N-d-1,
    rank = d N - C(d+1,2) - max(0, mu, sigma, theta)      otherwise.

Blocks:
  P1  every partition of N for 2 <= N <= N1 and every dimension 1 <= d <= N+2;
  P2  anchors: ranks published in the earlier studies (#518, #520, #541);
  P3  a fixed list from the regime that was open before this study
      (d >= 17, every part in [2, d], at least four parts);
  P4  Theorem Q by a different route from verifier A: quadrics are found from
      their values at random points of each subspace.

Verifier A evaluates the deficiency over all centres and all triples; this
file uses the reduced form of Corollary C (one star, one triangle).

The rank of an integer matrix modulo a prime never exceeds its rank over Q,
which never exceeds the generic rank.  The upper bound for the generic rank
is the easy half of the theorem.  Equality settles that one graph.

Usage:  python3 -I -B verify_primal.py [--deep]
"""

import hashlib
import sys

Q = (1 << 61) - 1            # Mersenne prime 2^61 - 1


class Failure(Exception):
    pass


def require(ok, text):
    if not ok:
        raise Failure(text)


# ------------------------------------------------------------ closed form

def tnum(x):
    if x <= 0:
        return 0
    return (x * x + x) // 2


def pairs(x):
    return (x * x - x) // 2


def closed_deficiency(parts, m):
    """max(0, mu, sigma_1, theta_123) in the reduced form of Corollary C:
    one star, centred at a largest part, and the triangle of the three
    largest parts.  All parts are assumed to be at most m."""
    ordered = sorted(parts)
    ordered.reverse()
    maxwell = -tnum(m)
    for n in ordered:
        maxwell += pairs(n)
    star = -ordered[0]
    for n in ordered[1:]:
        gain = tnum(ordered[0] + n - m) - n
        if gain > 0:
            star += gain
    best = max(0, maxwell, star)
    if len(ordered) >= 3:
        x, y, z = ordered[0], ordered[1], ordered[2]
        triangle = (tnum(x + y - m) + tnum(x + z - m) + tnum(y + z - m)
                    - tnum(x + y + z - 2 * m) - x - y - z)
        if triangle > best:
            best = triangle
    return best


def edge_count(parts):
    n = sum(parts)
    return pairs(n) - sum(pairs(x) for x in parts)


def closed_rank(parts, d):
    n = sum(parts)
    if n <= d + 1:
        return edge_count(parts)
    m = n - d - 1
    if max(parts) > m:
        return edge_count(parts)
    return d * n - pairs(d + 1) - closed_deficiency(parts, m)


def closed_kernel(dims, m):
    """Theorem Q in the form max(0, Mx, St, Tr) with the largest as centre."""
    a = sorted(dims)
    a.reverse()
    if not a:
        return 0
    values = [0, sum(tnum(x) for x in a) - tnum(m)]
    values.append(sum(tnum(a[0] + a[i] - m) for i in range(1, len(a))))
    if len(a) > 2:
        values.append(tnum(a[0] + a[1] - m) + tnum(a[0] + a[2] - m) + tnum(a[1] + a[2] - m)
                      - tnum(a[0] + a[1] + a[2] - 2 * m))
    return max(values)


# ------------------------------------------------------------ random source

class XorShift:
    """xorshift64* with a fixed multiplier; independent of Python's random."""

    def __init__(self, seed):
        self.x = (seed * 2654435761 + 88172645463325252) % (1 << 64)
        if self.x == 0:
            self.x = 88172645463325252

    def draw(self):
        x = self.x
        x ^= (x >> 12)
        x ^= (x << 25) % (1 << 64)
        x ^= (x >> 27)
        self.x = x
        return (x * 2685821657736338717) % (1 << 64)

    def residue(self):
        return self.draw() % Q


# ------------------------------------------------------------ linear algebra

def rank_of(matrix, width):
    """Rank over F_q by plain row reduction on lists of residues."""
    rows = [row[:] for row in matrix if any(row)]
    rank = 0
    column = 0
    while rows and column < width:
        chosen = None
        for position, row in enumerate(rows):
            if row[column]:
                chosen = position
                break
        if chosen is None:
            column += 1
            continue
        pivot = rows.pop(chosen)
        scale = pow(pivot[column], Q - 2, Q)
        pivot = [value * scale % Q for value in pivot]
        reduced = []
        for row in rows:
            factor = row[column]
            if factor:
                row = [(value - factor * pv) % Q for value, pv in zip(row, pivot)]
                if not any(row):
                    continue
            reduced.append(row)
        rows = reduced
        rank += 1
        column += 1
    return rank


def rigidity_rank(parts, d, source):
    """Rank of the rigidity matrix of K_parts at a random placement in F_q^d."""
    n = sum(parts)
    colour = []
    for index, size in enumerate(parts):
        colour.extend([index] * size)
    place = [[source.residue() for _ in range(d)] for _ in range(n)]
    matrix = []
    for u in range(n):
        for v in range(u + 1, n):
            if colour[u] == colour[v]:
                continue
            row = [0] * (d * n)
            for t in range(d):
                diff = (place[u][t] - place[v][t]) % Q
                row[d * u + t] = diff
                row[d * v + t] = (Q - diff) % Q
            matrix.append(row)
    require(len(matrix) == edge_count(parts), "edge count")
    return rank_of(matrix, d * n)


def quadric_count(dims, m, source):
    """dim of the quadrics through random subspaces, from point evaluations.

    A quadric vanishes on L iff it vanishes at T(dim L) + 2 random points of L
    (for almost every choice; an unlucky choice can only raise the count).
    """
    monomials = [(i, j) for i in range(m) for j in range(i, m)]
    conditions = []
    for a in dims:
        basis = [[source.residue() for _ in range(m)] for _ in range(a)]
        for _ in range(tnum(a) + 2):
            weights = [source.residue() for _ in range(a)]
            point = [sum(w * b[t] for w, b in zip(weights, basis)) % Q for t in range(m)]
            conditions.append([point[i] * point[j] % Q for (i, j) in monomials])
    return len(monomials) - rank_of(conditions, len(monomials))


# ------------------------------------------------------------------ blocks

def partitions(total, largest=None):
    if largest is None or largest > total:
        largest = total
    if total == 0:
        yield []
        return
    for first in range(largest, 0, -1):
        for rest in partitions(total - first, first):
            yield [first] + rest


class Block:
    def __init__(self, title):
        self.title = title
        self.count = 0
        self.wrong = 0
        self.example = ""
        self.hash = hashlib.sha256()
        self.kinds = {}

    def add(self, tag, got, want, kind=None):
        self.count += 1
        self.hash.update(("%s:%d:%d;" % (tag, got, want)).encode())
        if kind:
            self.kinds[kind] = self.kinds.get(kind, 0) + 1
        if got != want:
            self.wrong += 1
            if not self.example:
                self.example = " first mismatch %s got %d want %d" % (tag, got, want)

    def report(self):
        extra = "".join(" %s=%d" % (k, self.kinds[k]) for k in sorted(self.kinds))
        return "%s: graphs %d mismatches %d digest %s%s%s" % (
            self.title, self.count, self.wrong, self.hash.hexdigest()[:16], extra, self.example)


def kind_of(parts, d):
    n = sum(parts)
    if n <= d + 1:
        return "small"
    m = n - d - 1
    if max(parts) > m:
        return "bigpart"
    target = d * n - pairs(d + 1)
    return "rigid" if closed_rank(parts, d) == target else "flexible"


def block_exhaustive(n_max, seed, rank_formula=None, oracle=None):
    rank_formula = rank_formula or closed_rank
    oracle = oracle or rigidity_rank
    source = XorShift(seed)
    block = Block("P1")
    for n in range(2, n_max + 1):
        for parts in partitions(n):
            for d in range(1, n + 3):
                got = oracle(parts, d, source)
                block.add("d%d%s" % (d, parts), got, rank_formula(parts, d), kind_of(parts, d))
    return block


# (dimension, parts, rank, target) as printed in the earlier studies.
ANCHORS = (
    (10, (11, 7, 6), 184, 185),
    (15, (17, 7, 4, 4, 2), 389, 390),
    (16, (17, 8, 6, 5), 439, 440),
    (16, (20, 9, 5, 5), 487, 488),
)

# Regime open before this study: d >= 17, parts in [2, d], at least 4 parts.
# (dimension, parts, expected deficiency).  Chosen by the closed form; the
# rank itself is computed here from the rigidity matrix.
OPEN_CASES = (
    (17, (9, 8, 8, 8), 0),
    (17, (10, 10, 9, 5), 0),
    (17, (11, 10, 7, 6), 0),
    (17, (7, 7, 6, 6, 4), 0),
    (17, (9, 7, 7, 5, 3), 0),
    (17, (13, 12, 7, 4), 3),
    (17, (14, 11, 6, 5), 3),
    (17, (12, 11, 4, 4, 3), 5),
    (17, (13, 11, 6, 3, 2), 4),
    (17, (16, 9, 8, 4), 3),
    (17, (15, 10, 9, 3), 2),
    (17, (15, 7, 7, 3, 3), 1),
    (17, (14, 9, 7, 3, 2), 1),
    (17, (13, 12, 10, 2), 2),
    (17, (13, 11, 11, 2), 1),
    (17, (13, 10, 8, 2, 2), 1),
    (18, (9, 9, 9, 8), 0),
    (18, (8, 7, 7, 6, 4), 0),
    (18, (13, 13, 8, 4), 2),
    (18, (13, 11, 9, 2, 2), 1),
)

DEEP_OPEN_CASES = (
    (19, (10, 6, 6, 6, 6), 0),
    (19, (13, 12, 7, 3, 3), 3),
    (19, (16, 9, 8, 3, 3), 3),
    (19, (13, 11, 11, 2, 2), 1),
    (20, (7, 7, 7, 7, 7), 0),
    (20, (13, 12, 6, 4, 4), 3),
    (20, (16, 11, 8, 4, 2), 3),
    (20, (15, 11, 10, 3, 2), 1),
    (21, (9, 7, 7, 7, 7), 0),
    (21, (15, 11, 5, 5, 5), 2),
    (21, (16, 10, 9, 4, 3), 1),
    (21, (14, 14, 10, 3, 2), 2),
)


def block_anchors(seed, rank_formula=None, oracle=None):
    rank_formula = rank_formula or closed_rank
    oracle = oracle or rigidity_rank
    source = XorShift(seed)
    block = Block("P2")
    for d, parts, rank, target in ANCHORS:
        parts = list(parts)
        n = sum(parts)
        require(target == d * n - pairs(d + 1), "anchor target")
        block.add("oracle d%d%s" % (d, parts), oracle(parts, d, source), rank)
        block.add("closed d%d%s" % (d, parts), rank_formula(parts, d), rank)
    return block


def block_open(cases, seed, rank_formula=None, oracle=None):
    rank_formula = rank_formula or closed_rank
    oracle = oracle or rigidity_rank
    source = XorShift(seed)
    block = Block("P3")
    for d, parts, gap in cases:
        parts = list(parts)
        n = sum(parts)
        m = n - d - 1
        require(d >= 17 and len(parts) >= 4 and min(parts) >= 2 and max(parts) <= d,
                "case is not in the open regime")
        require(max(parts) <= m, "case has a part above m")
        require(closed_deficiency(parts, m) == gap, "listed deficiency is not the closed form")
        got = oracle(parts, d, source)
        block.add("d%d%s" % (d, parts), got, rank_formula(parts, d),
                  "rigid" if gap == 0 else "flexible")
    return block


def block_quadrics(m_max, length, seed, kernel_formula=None, oracle=None):
    kernel_formula = kernel_formula or closed_kernel
    oracle = oracle or quadric_count
    source = XorShift(seed)
    block = Block("P4")
    for m in range(1, m_max + 1):
        def grow(prefix):
            if prefix:
                yield prefix
            if len(prefix) < length:
                top = prefix[-1] if prefix else m
                for a in range(top, 0, -1):
                    for item in grow(prefix + [a]):
                        yield item
        for dims in grow([]):
            q = oracle(dims, m, source)
            kernel = q + sum(tnum(a) for a in dims) - tnum(m)
            block.add("m%d%s" % (m, dims), kernel, kernel_formula(dims, m))
    return block


def is_probable_prime(n):
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if n % b == 0:
            return n == b
    odd, twos = n - 1, 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for b in bases:
        x = pow(b, odd, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(twos - 1):
            x = x * x % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def run(arguments):
    require(all(a == "--deep" for a in arguments), "unknown argument")
    deep = "--deep" in arguments
    require(is_probable_prime(Q), "modulus")
    n_max = 14 if deep else 12
    print("verify_primal: modulus 2^61-1, mode %s" % ("deep" if deep else "default"))
    blocks = []
    blocks.append(block_exhaustive(n_max, 1729))
    print("P1 every partition of N, 2 <= N <= %d, every dimension 1 <= d <= N+2" % n_max)
    print("  " + blocks[-1].report())
    blocks.append(block_anchors(4104))
    print("P2 ranks printed in the earlier studies")
    print("  " + blocks[-1].report())
    cases = OPEN_CASES + (DEEP_OPEN_CASES if deep else ())
    blocks.append(block_open(cases, 13832))
    print("P3 regime open before this study (d >= 17, parts in [2, d], k >= 4)")
    print("  " + blocks[-1].report())
    m_max, length = (8, 5) if deep else (7, 4)
    blocks.append(block_quadrics(m_max, length, 20683))
    print("P4 Theorem Q from point evaluations, m <= %d, at most %d subspaces" % (m_max, length))
    print("  " + blocks[-1].report())
    total = sum(b.count for b in blocks)
    wrong = sum(b.wrong for b in blocks)
    print("verify_primal: checks %d failures %d" % (total, wrong))
    print("VERIFY_PRIMAL: %s" % ("PASS" if wrong == 0 else "FAIL"))
    return 0 if wrong == 0 else 1


if __name__ == "__main__":
    try:
        sys.exit(run(sys.argv[1:]))
    except Failure as problem:
        print("VERIFY_PRIMAL: FAIL (%s)" % problem)
        sys.exit(1)
