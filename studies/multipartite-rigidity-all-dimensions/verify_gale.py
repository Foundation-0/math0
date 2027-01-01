#!/usr/bin/env python3
"""Verifier A (Gale side) for the all-dimension multipartite rigidity theorem.

Pure standard library, exact modular integer arithmetic, deterministic output.

What it checks (finite controls only; the theorem is proved in MANUSCRIPT.md):

  Q  Theorem Q.  For subspaces L_1..L_s of F_p^m with random bases, the kernel
     of (+) Sym^2 L_i -> Sym^2 V has dimension max(0, Mx, St, Tr).
  D  Theorem D.  For random vectors grouped in parts of sizes n_i <= m, the
     space Dep of relations among the off-diagonal same-part products has
     dimension max(0, mu, sigma, theta).
  O  The same comparison on a deterministic sample from the regime that was
     open before this study: d >= 17, every part in [2, d], at least 4 parts.
  R  The rank normal form used in the parameter count of Section 6.

A computed value is a rank over F_p at one integer point.  Such a rank never
exceeds the generic rank, so a computed kernel dimension is an upper bound for
the generic one.  The lower bound is the easy half of each theorem.  Equality
of the computed value with the closed form therefore settles that one tuple.

Usage:  python3 -I -B verify_gale.py [--deep]
"""

import hashlib
import sys

P = 2147483629                 # prime below 2^31 (checked at start-up)
LIMB_BITS = 96                 # one packed coordinate per 96-bit limb
LIMB_BYTES = LIMB_BITS // 8
LIMB_MASK = (1 << LIMB_BITS) - 1
MASK64 = (1 << 64) - 1


class CheckFailure(Exception):
    pass


def need(condition, message):
    if not condition:
        raise CheckFailure(message)


# ----------------------------------------------------------------- arithmetic

def tri(x):
    """Truncated triangular number T(x) = x(x+1)/2 for x > 0, else 0."""
    return x * (x + 1) // 2 if x > 0 else 0


def choose2(x):
    return x * (x - 1) // 2


def kernel_formula(m, dims):
    """Theorem Q: generic dim ker((+) Sym^2 L_i -> Sym^2 V), dim L_i = dims[i]."""
    a = sorted(dims, reverse=True)
    if not a:
        return 0
    maxwell = sum(tri(x) for x in a) - tri(m)
    star = sum(tri(a[0] + x - m) for x in a[1:])
    best = max(0, maxwell, star)
    if len(a) >= 3:
        triangle = (tri(a[0] + a[1] - m) + tri(a[0] + a[2] - m)
                    + tri(a[1] + a[2] - m) - tri(a[0] + a[1] + a[2] - 2 * m))
        best = max(best, triangle)
    return best


def deficiency_terms(m, parts):
    """(mu, max sigma_c, max theta_abc) of the Main Theorem; None if absent."""
    k = len(parts)
    mu = sum(choose2(x) for x in parts) - tri(m)
    sigma = None
    for c in range(k):
        value = -parts[c]
        for j in range(k):
            if j != c:
                extra = tri(parts[c] + parts[j] - m) - parts[j]
                if extra > 0:
                    value += extra
        if sigma is None or value > sigma:
            sigma = value
    theta = None
    for a in range(k):
        for b in range(a + 1, k):
            zab = tri(parts[a] + parts[b] - m)
            for c in range(b + 1, k):
                value = (zab + tri(parts[a] + parts[c] - m)
                         + tri(parts[b] + parts[c] - m)
                         - tri(parts[a] + parts[b] + parts[c] - 2 * m)
                         - parts[a] - parts[b] - parts[c])
                if theta is None or value > theta:
                    theta = value
    return mu, sigma, theta


def deficiency(m, parts):
    """Main Theorem: generic dim Dep = max(0, mu, sigma, theta)."""
    best = 0
    for value in deficiency_terms(m, parts):
        if value is not None and value > best:
            best = value
    return best


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for base in small:                     # deterministic below 3.3 * 10^24
        x = pow(base, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ------------------------------------------------------------ random numbers

class SplitMix:
    """splitmix64; fixed algorithm, so the sample does not depend on Python."""

    def __init__(self, seed):
        self.state = seed & MASK64

    def word(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, n):
        return self.word() % n

    def vector(self, m):
        return [self.word() % P for _ in range(m)]


# --------------------------------------------------------------- rank oracle

def pack(vector):
    """Pack reduced coordinates into one integer, LIMB_BITS per coordinate."""
    return int.from_bytes(b"".join(v.to_bytes(LIMB_BYTES, "little") for v in vector),
                          "little")


def rank_mod_p(rows, ncols):
    """Rank over F_p of packed rows.

    A limb starts below P and gains less than P^2 < 2^62 per elimination step,
    so it stays below 2^96 for fewer than 2^33 steps and limbs never carry.
    """
    need(len(rows) < (1 << 32), "too many rows for the limb width")
    active = list(rows)
    rank = 0
    for _ in range(ncols):
        if not active:
            break
        pivot = -1
        for index, row in enumerate(active):
            if (row & LIMB_MASK) % P:
                pivot = index
                break
        if pivot >= 0:
            row = active.pop(pivot)
            limbs = (row.bit_length() + LIMB_BITS - 1) // LIMB_BITS
            raw = row.to_bytes(limbs * LIMB_BYTES, "little")
            lead = int.from_bytes(raw[:LIMB_BYTES], "little") % P
            inverse = pow(lead, P - 2, P)
            row = int.from_bytes(
                b"".join((int.from_bytes(raw[k:k + LIMB_BYTES], "little") % P * inverse % P)
                         .to_bytes(LIMB_BYTES, "little")
                         for k in range(0, len(raw), LIMB_BYTES)), "little")
            for index in range(len(active)):
                lead = (active[index] & LIMB_MASK) % P
                if lead:
                    active[index] += (P - lead) * row
            rank += 1
        active = [row >> LIMB_BITS for row in active]
    return rank


def sym_product(x, y, m):
    """Coordinates of the symmetric product x.y in the basis e_i e_j, i <= j."""
    out = []
    for i in range(m):
        xi, yi = x[i], y[i]
        out.append(xi * yi % P)
        for j in range(i + 1, m):
            out.append((xi * y[j] + x[j] * yi) % P)
    return out


def kernel_dim(m, dims, rng):
    """dim ker((+) Sym^2 L_i -> Sym^2 V) for random L_i: all products u <= v."""
    rows = []
    for a in dims:
        basis = [rng.vector(m) for _ in range(a)]
        for u in range(a):
            for v in range(u, a):
                rows.append(pack(sym_product(basis[u], basis[v], m)))
    return len(rows) - rank_mod_p(rows, tri(m))


def dep_dim(m, parts, rng):
    """dim Dep for random vectors: relations among products u < v in a part."""
    rows = []
    for n in parts:
        block = [rng.vector(m) for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                rows.append(pack(sym_product(block[u], block[v], m)))
    return len(rows) - rank_mod_p(rows, tri(m))


# ------------------------------------------------------------------- checks

class Tally:
    def __init__(self, name):
        self.name = name
        self.cases = 0
        self.bad = 0
        self.first_bad = None
        self.digest = hashlib.sha256()
        self.classes = {}

    def record(self, key, computed, expected, label=None):
        self.cases += 1
        self.digest.update(("%s|%d|%d\n" % (key, computed, expected)).encode())
        if label is not None:
            self.classes[label] = self.classes.get(label, 0) + 1
        if computed != expected:
            self.bad += 1
            if self.first_bad is None:
                self.first_bad = "%s computed %d expected %d" % (key, computed, expected)

    def line(self):
        text = "%s: cases %d mismatches %d digest %s" % (
            self.name, self.cases, self.bad, self.digest.hexdigest()[:16])
        if self.classes:
            text += " classes " + " ".join(
                "%s=%d" % (k, self.classes[k]) for k in sorted(self.classes))
        if self.first_bad is not None:
            text += " FIRST " + self.first_bad
        return text


def check_theorem_q(m_max, seed, formula=None, oracle=None):
    """Every non-increasing tuple in [1, m] whose proper prefix does not fill.

    If a prefix already spans Sym^2 V, so does every extension, and then the
    kernel dimension is Sum T(a_i) - T(m) by counting.  For those extensions
    only the closed form is compared with that count (one step deep).
    """
    formula = formula or kernel_formula
    oracle = oracle or kernel_dim
    rng = SplitMix(seed)
    rank_tally = Tally("Q rank")
    fill_tally = Tally("Q filled extension")
    for m in range(1, m_max + 1):
        stack = [[]]
        while stack:
            prefix = stack.pop()
            top = prefix[-1] if prefix else m
            for a in range(1, top + 1):
                dims = prefix + [a]
                # Each further subspace raises the rank until Sym^2 V is full,
                # so a tuple with a non-filling proper prefix has <= T(m) terms.
                need(len(dims) <= tri(m), "rank did not grow along a chain of subspaces")
                computed = oracle(m, dims, rng)
                key = "m=%d dims=%s" % (m, dims)
                rank_tally.record(key, computed, formula(m, dims))
                total = sum(tri(x) for x in dims)
                if total - computed < tri(m):
                    stack.append(dims)
                else:
                    for extra in range(1, a + 1):
                        more = dims + [extra]
                        fill_tally.record("m=%d dims=%s" % (m, more),
                                          total + tri(extra) - tri(m), formula(m, more))
    return rank_tally, fill_tally


def part_tuples(m, slack, max_singletons):
    """Non-increasing tuples, parts in [1, m], Maxwell excess <= slack."""
    budget = tri(m) + slack
    out = []
    stack = [([], 0)]
    while stack:
        prefix, used = stack.pop()
        if prefix:
            out.append(prefix)
        top = prefix[-1] if prefix else m
        ones = sum(1 for x in prefix if x == 1)
        for n in range(1, top + 1):
            if n == 1 and ones >= max_singletons:
                continue
            cost = used + choose2(n)
            if cost <= budget:
                stack.append((prefix + [n], cost))
    out.sort()
    return out


def classify(m, parts):
    mu, sigma, theta = deficiency_terms(m, parts)
    best = deficiency(m, parts)
    if best == 0:
        return "rigid" if sum(parts) >= m + 2 else "zero"
    label = ""
    if mu == best:
        label += "M"
    if sigma == best:
        label += "S"
    if theta is not None and theta == best:
        label += "T"
    return label


def check_theorem_d(m_max, slack, seed, formula=None, oracle=None):
    formula = formula or deficiency
    oracle = oracle or dep_dim
    rng = SplitMix(seed)
    tally = Tally("D rank")
    for m in range(1, m_max + 1):
        for parts in part_tuples(m, slack, 2):
            computed = oracle(m, parts, rng)
            tally.record("m=%d parts=%s" % (m, parts), computed, formula(m, parts),
                         classify(m, parts))
    return tally


def open_regime_sample(count, d_lo, d_hi, seed, column_cap):
    """Deterministic near-critical tuples: d >= 17, parts in [2, d], k >= 4."""
    rng = SplitMix(seed)
    out = []
    seen = set()
    while len(out) < count:
        d = d_lo + rng.below(d_hi - d_lo + 1)
        k = 4 + rng.below(4)
        parts = sorted((2 + rng.below(d - 1) for _ in range(k)), reverse=True)
        m = sum(parts) - d - 1
        if m < 1 or parts[0] > m or tri(m) > column_cap:
            continue
        mu = sum(choose2(x) for x in parts) - tri(m)
        if mu > 1 or mu < -2 * m:
            continue
        if parts[0] + parts[1] <= m and rng.below(10) != 0:
            continue
        key = (d, tuple(parts))
        if key in seen:
            continue
        seen.add(key)
        out.append((d, parts, m))
    return out


def check_open_regime(count, d_lo, d_hi, seed, column_cap, formula=None, oracle=None):
    formula = formula or deficiency
    oracle = oracle or dep_dim
    rng = SplitMix(seed ^ 0x5DEECE66D)
    tally = Tally("O rank")
    for d, parts, m in open_regime_sample(count, d_lo, d_hi, seed, column_cap):
        need(d >= 17 and len(parts) >= 4 and min(parts) >= 2 and max(parts) <= d,
             "sample left the open regime")
        computed = oracle(m, parts, rng)
        tally.record("d=%d parts=%s" % (d, parts), computed, formula(m, parts),
                     classify(m, parts))
    return tally


# (dimension, parts, deficiency) as recorded in the earlier studies #520, #541.
ANCHORS = (
    (10, (11, 7, 6), 1),
    (10, (17, 6, 6), 1),
    (13, (11, 10, 9), 1),
    (13, (13, 6, 5, 2, 2), 1),
    (13, (13, 8, 5, 3), 1),
    (15, (17, 7, 4, 4, 2), 1),
    (16, (17, 8, 6, 5), 1),
    (16, (20, 9, 5, 5), 1),
    (16, (26, 6, 6, 6), 1),
)


def check_anchors(seed, formula=None, oracle=None):
    """Deficiencies printed in the earlier studies: oracle and closed form."""
    formula = formula or deficiency
    oracle = oracle or dep_dim
    rng = SplitMix(seed)
    tally = Tally("K anchors")
    for d, parts, printed in ANCHORS:
        parts = list(parts)
        m = sum(parts) - d - 1
        need(max(parts) <= m, "anchor outside the theorem")
        tally.record("oracle d=%d parts=%s" % (d, parts), oracle(m, parts, rng), printed)
        tally.record("closed d=%d parts=%s" % (d, parts), formula(m, parts), printed)
    return tally


def block_rank(top_rows, ncols):
    return rank_mod_p([pack(r) for r in top_rows], ncols)


def check_rank_normal_form(seed):
    """rank [[0, B], [B^T, C]] = 2 rank B + rank(C restricted to ker B).

    B is a x c of prescribed rank b, C symmetric c x c whose restriction to
    ker B has prescribed rank r.  The matrix is built so that both ranks are
    known by construction and then hidden by random invertible changes.
    """
    rng = SplitMix(seed)
    tally = Tally("R normal form")

    def random_invertible(n):
        while True:
            mat = [rng.vector(n) for _ in range(n)]
            if block_rank(mat, n) == n:
                return mat

    def mul(x, y):
        cols = list(zip(*y))
        return [[sum(p * q for p, q in zip(row, col)) % P for col in cols] for row in x]

    def transpose(x):
        return [list(r) for r in zip(*x)]

    for a in range(1, 5):
        for c in range(1, 6):
            for b in range(0, min(a, c) + 1):
                for r in range(0, c - b + 1):
                    # B0 = [I_b 0; 0 0];  C0 restricted to the last c-b
                    # coordinates (= ker B0) is diag(1^r, 0).
                    b0 = [[1 if (i == j and i < b) else 0 for j in range(c)] for i in range(a)]
                    c0 = [rng.vector(c) for _ in range(c)]
                    c0 = [[(c0[i][j] + c0[j][i]) % P for j in range(c)] for i in range(c)]
                    for i in range(b, c):
                        for j in range(b, c):
                            c0[i][j] = 1 if (i == j and i < b + r) else 0
                    g = random_invertible(a)
                    h = random_invertible(c)
                    bmat = mul(mul(g, b0), h)
                    cmat = mul(mul(transpose(h), c0), h)
                    size = a + c
                    full = []
                    for i in range(a):
                        full.append([0] * a + bmat[i])
                    bt = transpose(bmat)
                    for i in range(c):
                        full.append(bt[i] + cmat[i])
                    tally.record("a=%d c=%d b=%d r=%d" % (a, c, b, r),
                                 block_rank(full, size), 2 * b + r)
    return tally


# --------------------------------------------------------------------- main

def main(argv):
    deep = "--deep" in argv[1:]
    need(all(arg == "--deep" for arg in argv[1:]), "unknown argument")
    need(is_prime(P), "modulus is not prime")
    need(P * P < (1 << 62) and LIMB_BITS == 96, "limb bound")
    q_max, d_max, o_count, o_hi, o_cap = (9, 10, 160, 26, 900) if deep else (8, 9, 60, 22, 500)
    print("verify_gale: modulus %d, mode %s" % (P, "deep" if deep else "default"))
    tallies = []
    rank_tally, fill_tally = check_theorem_q(q_max, 20270101)
    tallies += [rank_tally, fill_tally]
    print("Theorem Q, 1 <= m <= %d, all tuples whose proper prefix does not fill" % q_max)
    print("  " + rank_tally.line())
    print("  " + fill_tally.line())
    d_tally = check_theorem_d(d_max, 2, 20270102)
    tallies.append(d_tally)
    print("Theorem D, 1 <= m <= %d, parts in [1, m], Maxwell excess <= 2, at most 2 singletons"
          % d_max)
    print("  " + d_tally.line())
    o_tally = check_open_regime(o_count, 17, o_hi, 20270103, o_cap)
    tallies.append(o_tally)
    print("Open regime before this study: 17 <= d <= %d, parts in [2, d], k >= 4" % o_hi)
    print("  " + o_tally.line())
    k_tally = check_anchors(20270105)
    tallies.append(k_tally)
    print("Deficiencies recorded in the earlier studies")
    print("  " + k_tally.line())
    r_tally = check_rank_normal_form(20270104)
    tallies.append(r_tally)
    print("Rank normal form of Section 6")
    print("  " + r_tally.line())
    total = sum(t.cases for t in tallies)
    bad = sum(t.bad for t in tallies)
    print("verify_gale: checks %d failures %d" % (total, bad))
    print("VERIFY_GALE: %s" % ("PASS" if bad == 0 else "FAIL"))
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except CheckFailure as exc:
        print("VERIFY_GALE: FAIL (%s)" % exc)
        sys.exit(1)
