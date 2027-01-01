#!/usr/bin/env python3
"""Verifier C: the integer arithmetic used in the proofs of MANUSCRIPT.md.

No linear algebra here.  Each block checks, over a stated finite range, one
inequality or identity that the written proof establishes for all values.
These are controls on the proof, not a substitute for it.

  C1  Inequality (INEQ) of Section 7 in the exact form the parameter count
      needs it, for every rank rho, on every minimal tuple.
  C2  Stratum dimensions of Section 6: the codimension identity, its lower
      bound gamma_h(a), and the emptiness criterion a > m - ceil(rho/2).
  C3  The case analysis of Section 8: the bound produced by each explicit
      configuration equals the uniform formula max(0, Mx, St, Tr), and both
      equal the case formula of Carlini-Catalisano-Geramita, Theorem 4.3.
  C4  Every star and triangle lower bound is at most the uniform formula.
  C5  Section 9: max over subsets J of (w(J) - a(J)) = max(0, mu, sigma, theta).
  C6  Agreement with Theorem 1 of study multipartite-d-rigidity (#520).
  C7  Adding a singleton part does not change the deficiency (coning).
  C8  The flexible family (9j-1, 6^j) in dimension 6j-2 of study
      jung_lew_rigidity_d16 (#541): deficiency exactly 1.
  C9  The dataset of study #520, dimensions 2..20 (read if present).
  C10 Corollary C: the star at a largest part and the triangle of the three
      largest parts already give the maximum.
  C11 Two parts: Corollary B against the classical bipartite theorem
      (Bolker-Roth, Whiteley, Raymond; Jung-Lew Theorem 1.3).

Usage:  python3 -I -B verify_arithmetic.py
"""

import hashlib
import json
import os
import sys


class Stop(Exception):
    pass


def T(x):
    """Truncated triangular number."""
    return x * (x + 1) // 2 if x > 0 else 0


def C2(x):
    return x * (x - 1) // 2


def pos(x):
    return x if x > 0 else 0


# ------------------------------------------------------------ closed forms

def uniform_kernel(m, a):
    """Theorem Q, a sorted non-increasing, entries in [1, m]."""
    if not a:
        return 0
    mx = sum(T(x) for x in a) - T(m)
    st = sum(T(a[0] + x - m) for x in a[1:])
    best = max(0, mx, st)
    if len(a) >= 3:
        best = max(best, T(a[0] + a[1] - m) + T(a[0] + a[2] - m) + T(a[1] + a[2] - m)
                   - T(a[0] + a[1] + a[2] - 2 * m))
    return best


def star_excess(m, parts, c):
    return sum(pos(T(parts[c] + parts[j] - m) - parts[j])
               for j in range(len(parts)) if j != c) - parts[c]


def triangle_excess(m, x, y, z):
    return (T(x + y - m) + T(x + z - m) + T(y + z - m) - T(x + y + z - 2 * m)
            - x - y - z)


def deficiency(m, parts):
    k = len(parts)
    best = max(0, sum(C2(x) for x in parts) - T(m))
    for c in range(k):
        best = max(best, star_excess(m, parts, c))
    for i in range(k):
        for j in range(i + 1, k):
            for l in range(j + 1, k):
                best = max(best, triangle_excess(m, parts[i], parts[j], parts[l]))
    return best


def ccg_quadrics(m, a):
    """dim (I_Lambda)_2 by the case list of CCG Theorem 4.3, vector notation.

    Ambient dimension m = n + 1 and a_i = m_i + 1 in the notation of the paper.
    """
    s = len(a)
    if s == 0:
        return T(m)
    if a[0] >= m:
        return 0
    if s == 1:
        return T(m) - T(a[0])
    if a[0] + a[1] <= m:
        return max(T(m) - sum(T(x) for x in a), 0)
    z1 = [a[0] + a[i] - m for i in range(1, s)]
    tau = 1 + sum(1 for z in z1 if z >= 1)
    v = sum(z for z in z1 if z >= 1)
    if v >= a[0]:
        return 0
    if v >= 2 * a[0] - m + 1:
        if tau >= 4:
            return 0
        if s >= 4 and sum(a[:4]) >= 2 * m:
            return 0
        zz = (a[0] + a[1] - m, a[0] + a[2] - m, a[1] + a[2] - m)
        return max(T(m) - sum(T(x) for x in a) + sum(T(z) for z in zz), 0)
    return max(T(m) - sum(T(x) for x in a) + sum(T(z) for z in z1 if z >= 1), 0)


def disjoint_quadrics(m, a):
    """Section 7: generic q when the two largest dimensions sum to at most m."""
    if len(a) >= 2 and a[0] + a[1] > m:
        raise Stop("disjoint theorem applied outside its hypothesis")
    if len(a) == 1 and a[0] > m:
        raise Stop("subspace larger than the ambient space")
    return max(0, T(m) - sum(T(x) for x in a))


def case_bound(m, a):
    """Upper bound for w from the explicit configuration of Section 8.

    Returns (case, bound).  The reduced configuration is rebuilt here from its
    definition and fed to the disjoint theorem, so the two identities of
    Section 8 are exercised rather than assumed.
    """
    s = len(a)
    mx = sum(T(x) for x in a) - T(m)
    if a[0] == m:
        return "full", mx
    if s == 1 or a[0] + a[1] <= m:
        return "disjoint", mx + disjoint_quadrics(m, a)
    b = m - a[0]
    z = [a[i] - b for i in range(1, s) if a[i] > b]
    tau = 1 + len(z)
    v = sum(z)
    if v >= a[0]:
        return "B1", mx
    h = a[0] - v
    if h >= b:
        reduced = [h] + [b] * (tau - 1) + a[tau:]
        if sorted(reduced, reverse=True) != reduced:
            raise Stop("B2 reduced tuple is not sorted")
        if h + v != a[0] or any(b + zi != a[i + 1] for i, zi in enumerate(z)):
            raise Stop("B2 dimension bookkeeping")
        return "B2", mx + disjoint_quadrics(h + b, reduced)
    if tau < 3:
        raise Stop("B3 with fewer than three overlapping subspaces")
    e = b - h
    if 2 * h + e + v != m:
        raise Stop("B3 ambient dimension")
    if tau >= 4 or (s >= 4 and a[3] >= h):
        return "B3a", mx
    if e != a[1] + a[2] - m or h != 2 * m - a[0] - a[1] - a[2] or e < 1:
        raise Stop("B3b bookkeeping")
    if a[0] != h + z[0] + z[1] or a[1] != h + e + z[0] or a[2] != h + e + z[1]:
        raise Stop("B3b dimensions")
    reduced = [h, h, h] + a[3:]
    if any(x >= h for x in a[3:]):
        raise Stop("B3b small subspaces")
    return "B3b", mx + disjoint_quadrics(2 * h, reduced)


# --------------------------------------------------------------- iterators

def sorted_tuples(m, max_len, low=1):
    """All non-increasing tuples with entries in [low, m], length 1..max_len."""
    stack = [[]]
    while stack:
        prefix = stack.pop()
        if prefix:
            yield prefix
        if len(prefix) < max_len:
            top = prefix[-1] if prefix else m
            for x in range(low, top + 1):
                stack.append(prefix + [x])


def minimal_disjoint_tuples(m):
    """Sorted tuples with a_1 + a_2 <= m and Sum T(a_i) >= T(m), such that the
    tuple without its last (smallest) entry has Sum T < T(m)."""
    stack = [([a1], T(a1)) for a1 in range(1, m)]
    while stack:
        prefix, total = stack.pop()
        top = prefix[-1]
        if len(prefix) == 1:
            top = min(top, m - prefix[0])
        for x in range(1, top + 1):
            value = total + T(x)
            if value >= T(m):
                yield prefix + [x]
            else:
                stack.append((prefix + [x], value))


# ------------------------------------------------------------------ blocks

class Block:
    def __init__(self, name):
        self.name = name
        self.n = 0
        self.bad = 0
        self.first = ""
        self.h = hashlib.sha256()
        self.fed = False
        self.notes = {}

    def ok(self, condition, what):
        self.n += 1
        if not condition:
            self.bad += 1
            if not self.first:
                self.first = " FIRST FAILURE " + what

    def feed(self, text):
        self.fed = True
        self.h.update(text.encode())

    def note(self, key, amount=1):
        self.notes[key] = self.notes.get(key, 0) + amount

    def line(self):
        notes = "".join(" %s=%d" % (k, self.notes[k]) for k in sorted(self.notes))
        digest = " digest %s" % self.h.hexdigest()[:16] if self.fed else ""
        return "%s: checks %d failures %d%s%s%s" % (
            self.name, self.n, self.bad, digest, notes, self.first)


def block_ineq(m_max):
    blk = Block("C1 INEQ")
    for m in range(2, m_max + 1):
        for a in minimal_disjoint_tuples(m):
            blk.note("tuples")
            blk.feed("%d%s;" % (m, a))
            for rho in range(1, m + 1):
                h = (rho + 1) // 2
                if a[0] > m - h:
                    continue                  # L_1 lies on no quadric of rank rho
                lhs = sum(T(x) - T(x - h) for x in a)
                blk.ok(lhs >= T(m) - T(m - rho), "m=%d a=%s rho=%d" % (m, a, rho))
    return blk


def block_strata(m_max):
    blk = Block("C2 strata")
    for m in range(1, m_max + 1):
        for a in range(1, m + 1):
            for rho in range(1, m + 1):
                h = (rho + 1) // 2
                lo = max(0, rho - (m - a))
                hi = min(a, m - a, rho // 2)
                blk.ok((lo > hi) == (a > m - h), "emptiness m=%d a=%d rho=%d" % (m, a, rho))
                for b in range(lo, hi + 1):
                    kappa = m - a - b               # dim ker B
                    c = rho - 2 * b                 # rank of C on ker B
                    dim_b = b * (m - b)             # a x (m-a) matrices of rank b
                    dim_c = (T(m - a) - T(kappa)) + (T(kappa) - T(kappa - c))
                    stratum = dim_b + dim_c
                    cod = (T(m) - T(m - rho)) - stratum
                    blk.ok(0 <= c <= kappa, "range m=%d a=%d rho=%d b=%d" % (m, a, rho, b))
                    blk.ok(cod == T(a) - T(a - b) + (a - b) * c,
                           "identity m=%d a=%d rho=%d b=%d" % (m, a, rho, b))
                    blk.ok(cod >= T(a) - T(a - h),
                           "gamma m=%d a=%d rho=%d b=%d" % (m, a, rho, b))
                    blk.feed("%d,%d,%d,%d,%d;" % (m, a, rho, b, cod))
    return blk


def block_cases(m_max, max_len):
    blk = Block("C3 cases")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            case, bound = case_bound(m, a)
            uni = uniform_kernel(m, a)
            mx = sum(T(x) for x in a) - T(m)
            blk.note(case)
            blk.ok(bound == uni, "case %s m=%d a=%s bound %d uniform %d" % (case, m, a, bound, uni))
            blk.ok(ccg_quadrics(m, a) + mx == uni, "CCG m=%d a=%s" % (m, a))
            blk.feed("%d%s%d;" % (m, a, uni))
    return blk


def block_lower_bounds(m_max, max_len):
    blk = Block("C4 lower bounds")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            uni = uniform_kernel(m, a)
            s = len(a)
            for c in range(s):
                star = sum(T(a[c] + a[j] - m) for j in range(s) if j != c)
                blk.ok(star <= uni, "star m=%d a=%s c=%d" % (m, a, c))
            for i in range(s):
                for j in range(i + 1, s):
                    for l in range(j + 1, s):
                        tr = (T(a[i] + a[j] - m) + T(a[i] + a[l] - m) + T(a[j] + a[l] - m)
                              - T(a[i] + a[j] + a[l] - 2 * m))
                        blk.ok(tr <= uni, "triangle m=%d a=%s" % (m, a))
    return blk


def block_subset_maximum(m_max, max_len):
    blk = Block("C5 subset maximum")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            s = len(a)
            best = 0
            for mask in range(1, 1 << s):
                sub = [a[i] for i in range(s) if (mask >> i) & 1]
                best = max(best, uniform_kernel(m, sub) - sum(sub))
            value = deficiency(m, a)
            blk.ok(best == value, "m=%d a=%s subsets %d closed %d" % (m, a, best, value))
            blk.feed("%d%s%d;" % (m, a, value))
            blk.note("positive" if value else "zero")
    return blk


def block_theorem_one(m_max, max_len):
    blk = Block("C6 Theorem 1 of #520")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            n = sum(a)
            d = n - m - 1
            if d < 1:
                continue
            value = deficiency(m, a)
            for c in range(len(a)):
                if a[c] >= d + 1:               # then n - a[c] >= d + 1 as a[c] <= m
                    p = m - a[c]
                    w = sum(pos(T(a[j] - p) - a[j]) for j in range(len(a)) if j != c)
                    blk.ok(pos(w - a[c]) == value, "m=%d a=%s centre %d" % (m, a, c))
                    blk.note("applications")
    return blk


def block_singleton(m_max, max_len):
    blk = Block("C7 singleton")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            blk.ok(deficiency(m, a + [1]) == deficiency(m, a), "m=%d a=%s" % (m, a))
    return blk


def block_family(j_max):
    blk = Block("C8 family of #541")
    for j in range(1, j_max + 1):
        parts = [9 * j - 1] + [6] * j
        d = 6 * j - 2
        m = sum(parts) - d - 1
        blk.ok(m == 9 * j and max(parts) <= m, "j=%d m" % j)
        blk.ok(deficiency(m, parts) == 1, "j=%d deficiency" % j)
        blk.ok(star_excess(m, parts, 0) == 1, "j=%d star" % j)
    return blk


def block_reduced_form(m_max, max_len):
    blk = Block("C10 reduced form")
    for m in range(1, m_max + 1):
        for a in sorted_tuples(m, max_len):
            k = len(a)
            full = deficiency(m, a)
            reduced = max(0, sum(C2(x) for x in a) - T(m), star_excess(m, a, 0))
            if k >= 3:
                reduced = max(reduced, triangle_excess(m, a[0], a[1], a[2]))
            blk.ok(reduced == full, "m=%d a=%s" % (m, a))
            # the two monotonicity steps used in the proof of Corollary C
            for c in range(1, k):
                contributes = any(T(a[c] + a[j] - m) > a[j] for j in range(k) if j != c)
                if contributes:
                    blk.ok(star_excess(m, a, 0) >= star_excess(m, a, c),
                           "star step m=%d a=%s c=%d" % (m, a, c))
            for i in range(k):
                for j in range(i + 1, k):
                    for l in range(j + 1, k):
                        if a[j] + a[l] - m >= 1:      # then all three overlaps are >= 1
                            blk.ok(triangle_excess(m, a[0], a[1], a[2])
                                   >= triangle_excess(m, a[i], a[j], a[l]),
                                   "triangle step m=%d a=%s" % (m, a))
                        else:
                            blk.ok(triangle_excess(m, a[i], a[j], a[l])
                                   <= max(star_excess(m, a, c) for c in (i, j, l)),
                                   "triangle below star m=%d a=%s" % (m, a))
    return blk


def corollary_b_rigid(parts, d):
    """d-rigidity by Corollary B (all three cases)."""
    n = sum(parts)
    if n <= d + 1:
        return all(x == 1 for x in parts)
    m = n - d - 1
    top = max(parts)
    if top > m:
        rest = sorted(parts)[:-1]
        return len(rest) == d and all(x == 1 for x in rest)
    return deficiency(m, parts) == 0


def block_bipartite(size_max, d_max):
    blk = Block("C11 bipartite")
    for d in range(1, d_max + 1):
        for n1 in range(2, size_max + 1):
            for n2 in range(2, n1 + 1):
                classical = (n1 >= d + 1 and n2 >= d + 1
                             and n1 + n2 >= (d + 2) * (d + 1) // 2)
                ours = corollary_b_rigid([n1, n2], d)
                blk.ok(classical == ours, "d=%d K_{%d,%d}" % (d, n1, n2))
                blk.note("rigid" if ours else "flexible")
    return blk


def block_dataset(path):
    blk = Block("C9 dataset of #520")
    if not os.path.isfile(path):
        blk.note("dataset_absent")
        return blk
    with open(path, "rb") as handle:
        raw = handle.read()
    blk.feed(hashlib.sha256(raw).hexdigest())
    data = json.loads(raw.decode("utf-8"))
    for key in sorted(data["dims"], key=int):
        d = int(key)
        entry = data["dims"][key]
        for parts, surplus, deficit in entry["exceptions"]:
            m = sum(parts) - d - 1
            blk.ok(max(parts) <= m, "d=%d %s part above m" % (d, parts))
            blk.ok(T(m) - sum(C2(x) for x in parts) == surplus, "d=%d %s surplus" % (d, parts))
            blk.ok(deficiency(m, parts) == deficit, "d=%d %s deficit" % (d, parts))
            blk.note("exceptions")
            if d >= 17 and len(parts) >= 4 and max(parts) <= d:
                blk.note("exceptions_in_open_regime")
        for item in entry["bases"]:
            parts = item[0]
            m = sum(parts) - d - 1
            blk.ok(max(parts) <= m and deficiency(m, parts) == 0, "d=%d base %s" % (d, parts))
            blk.note("bases")
    return blk


def main(argv):
    if argv:
        raise Stop("no arguments expected")
    here = os.path.dirname(os.path.abspath(__file__))
    dataset = os.path.join(here, os.pardir, "multipartite-d-rigidity",
                           "multipartite_rigidity_data.json")
    blocks = [
        ("Inequality (INEQ), 2 <= m <= 16, every minimal tuple, every rank", block_ineq(16)),
        ("Stratum codimensions, m <= 40", block_strata(40)),
        ("Case analysis vs uniform formula vs CCG Theorem 4.3, m <= 12, s <= 7",
         block_cases(12, 7)),
        ("Star and triangle lower bounds below the uniform formula, m <= 10, s <= 6",
         block_lower_bounds(10, 6)),
        ("Subset maximum equals closed form, m <= 9, k <= 7", block_subset_maximum(9, 7)),
        ("Theorem 1 of #520 where it applies, m <= 12, k <= 6", block_theorem_one(12, 6)),
        ("Singleton invariance, m <= 12, k <= 6", block_singleton(12, 6)),
        ("Family (9j-1, 6^j), d = 6j-2, 1 <= j <= 60", block_family(60)),
        ("Dataset of #520, d = 2..20", block_dataset(dataset)),
        ("Reduced form of Corollary C, m <= 12, k <= 6", block_reduced_form(12, 6)),
        ("Two parts against the classical bipartite theorem, sides 2..70, d <= 40",
         block_bipartite(70, 40)),
    ]
    print("verify_arithmetic: exact integer checks of the proof arithmetic")
    total = bad = 0
    for title, blk in blocks:
        print(title)
        print("  " + blk.line())
        total += blk.n
        bad += blk.bad
    print("verify_arithmetic: checks %d failures %d" % (total, bad))
    print("VERIFY_ARITHMETIC: %s" % ("PASS" if bad == 0 else "FAIL"))
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Stop as exc:
        print("VERIFY_ARITHMETIC: FAIL (%s)" % exc)
        sys.exit(1)
