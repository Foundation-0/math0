#!/usr/bin/env python3
r"""Exact zero-float independent verifier for the shared tenslot / Lamé-3-torsion /
shared-failure-bases study (math0-tenslot-allm-lame3torsion-lean4,
study tenslot-allm-lame3torsion-sharedbases).

This file imports no external study code. External antecedents and source
versions are unidentified in the package; no source reconstruction or
independence of derivation is claimed. All arithmetic is exact
stdlib `int` / `fractions.Fraction` /
`math.comb`: zero floats, zero `/` on ints, zero bare `assert` statements,
zero randomness (a hand-rolled splitmix64 is used where sampling is needed),
and fully deterministic output.

Checks implemented (finite exact computation only; NO universal analytic or
geometric result is claimed from any of them):

  1. Nonempty even-subset counts and the cumulative binomial filtration
     table sum_{j<=k} C(m,2j) for m = 3..10, cross-checked by direct
     enumeration and by the binomial identity sum_{k even} C(m,k) = 2^(m-1).
  2. Full exact-integer pair-collision matrix M_{A,B} = Psi_{I_A,J_A}(S_B)
     (pure Psi formula) at a_{2r} = a_{2r+1} = r+1 for m = 2..10:
     M_{A,B} = 0 whenever A is not a subset of B, all diagonal entries
     nonzero, all below-diagonal entries zero (size-then-lex order), hence
     det M = product of diagonal entries != 0 over Z.
  3. The Lagrange weighted inclusion identity
       sum_{{p,q} subset J0} w(p,q) Psi_{I0+{p,q}, J0-{p,q}}(S)
         == (-1)^(m-2k) * 2 * Psi_{I0,J0}(S)
     for every 2 <= k <= floor(m/2), m = 4..10 (16 cases), each run twice:
     (prime 1000003, I0 = first 2(k-1) slots) and (prime 1000033, I0 = last
     2(k-1) slots), at deterministic distinct modular points a_i = 3^(e0+i).
     S columns are exhaustive when C(2m, m-2) <= 2048 (m <= 7) and a
     deterministic 256-column sample otherwise; coverage is reported per case.
  4. Dyck height/jump arithmetic and Catalan rank-law values for m = 3..10
     (height-capped Dyck DP cross-checked against exhaustive enumeration of
     all noncrossing matchings with nesting-depth histogram), plus an
     independent exact modular recomputation of the defined mask-weight row
     filtration for m = 3..6 at two distinct primes (1000003, 1000033).
     ranks[h] is the rank of rows of weight <= h and qranks[h] is the rank
     of weight-exactly-h rows alone. For m = 7 the putative rank formula evaluates to
     [1,12,64,196,365,428,429,429] by exact Dyck arithmetic. These are
     predictions (428 at h=5, 429 at h=6, jump 63), not matrix ranks.
     Legacy m=7 check labels and output keys containing rank or codimension
     denote these arithmetic quantities only. The modular checks also cover term
     counts, mask/column collisions, and every Dyck jump. m = 7..10 are
     combinatorial-only (coverage limit, reported).
  5. Lamé / elliptic exact checks: Delta(y) = (2y-5)(4y-13)(4y-5)(6y-7)
     expansion, Delta*p == Delta'/2 (p numerator N = 2(192y^3-1176y^2+2254y-1345)
     equals Delta'/2 identically), cross-ratio lambda = 128/125, j-invariant,
     the cubic 3-torsion identity (6y-7)(12y-35)^2 - 200 == 27(2y-5)(4y-13)(4y-5),
     exact point doubling 2*P_+ = -P_+ on V^2 = U^3+3969U^2+1360800U+116640000
     (hence 3*P_+ = O), indicial roots {-1/4,-3/4} at infinity (derived from
     leading coefficients), finite-point exponents {0,1/2} (residue of p is
     exactly 1/2 at each simple root of Delta), symmetric-square exponent sums
     {-1/2,-1,-3/2} at infinity and {0,1/2,1} at finite points, and the exact
     moments E[g2] = 2, E[g2^2] = 17/4, E[g2^3] = 267/28 at n = 5 computed by an
     independent exact engine (Helmert-basis sphere moments + explicit pairing
     enumeration over P = I - J/n), validated at n = 3 against the Newton-identity
     constancy sum x_i^4 = p2^2/2 = 9/2 (so all n=3 moments are (3/2)^k) and
     against the closed form E[g2] = 3(n-1)/(n+1) for n = 3..10.
  6. Two finite shared-failure pair-scan comparison examples
     (below: f=1, vertex colors (0,1,1), edges (01,02,12) with endpoint-color
     supports, direct failure union {01,02,12} vs sole pair scan {01,02};
     above: f=1, colors (0,0,1,2,3), edges (03,31,04,41,01), direct union
     {03,31,04,41} vs pair scans additionally returning 01), with both
     pair-scan definitions (complement-colors-failed and induced-subgraph)
     cross-checked; a deterministic C = f+2 batch (724 small graphs) where the
     pair-scan equality holds in those cases; and a Kruskal partition-prefix lemma test
     (after every prefix, the maintained DSU partition equals the components
     of the initial edges plus the whole prefix) on 1884 deterministic small
     colored graphs (6996 prefix checks).

Mutation traps (each must make the corresponding check fail closed):
  altered Delta polynomial coefficient, a zeroed pair-matrix diagonal, a
  broken inclusion scalar (wrong sign), a wrong moment (perturbed sphere
  radius in the engine), and a changed counterexample edge.

Output: exactly one canonical JSON object on stdout (sort_keys, compact
separators, ASCII), byte-identical under `python3 -I -B`,
`python3 -I -O -B` and `python3 -I -B -W error`.  Any command-line argument
is refused with exit status 2.  On any check failure a canonical FAIL JSON
object is emitted and the exit status is 1.
"""

import json
import sys
from fractions import Fraction
from itertools import combinations, islice, permutations, product
from math import comb

# ---------------------------------------------------------------------------
# fail-closed check primitive (no bare asserts anywhere in this file)
# ---------------------------------------------------------------------------


class CheckFailure(Exception):
    """Raised by check() when a verification condition fails."""


def check(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def fs(x):
    """Exact string form of an int or Fraction (never a float)."""
    if isinstance(x, Fraction):
        return str(x.numerator) if x.denominator == 1 else str(x)
    return str(x)


# ---------------------------------------------------------------------------
# deterministic pseudo-randomness (hand-rolled splitmix64; no `random` module)
# ---------------------------------------------------------------------------

MASK64 = 0xFFFFFFFFFFFFFFFF


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64


def unrank_comb(n, k, idx):
    """Deterministic bijection idx -> k-subset of range(n) (combinadic/colex)."""
    check(0 <= idx < comb(n, k), "unrank_comb index out of range")
    res = []
    c = idx
    nn = n
    for i in range(k, 0, -1):
        v = nn - 1
        while v >= i and comb(v, i) > c:
            v -= 1
        res.append(v)
        if v >= i:
            c -= comb(v, i)
        nn = v
    res.sort()
    return tuple(res)


def validate_sampler():
    """Internal validation that unrank_comb is a bijection onto combinations."""
    for n, k in ((8, 3), (10, 4), (12, 5)):
        total = comb(n, k)
        got = set()
        for idx in range(total):
            got.add(unrank_comb(n, k, idx))
        check(got == set(combinations(range(n), k)),
              "unrank_comb is not a bijection for n=%d k=%d" % (n, k))
    return True


def select_columns(n, s_size, cap, sample_size, seed):
    """Exhaustive S columns when C(n, s_size) <= cap, else a deterministic
    sample: first sample_size//2 lexicographic columns plus splitmix64-driven
    combinadic-unranked columns.  Returns (columns, mode, total_available)."""
    total = comb(n, s_size)
    if total <= cap:
        return list(combinations(range(n), s_size)), "exhaustive", total
    half = sample_size // 2
    seen = set()
    cols = []
    for c in islice(combinations(range(n), s_size), half):
        seen.add(c)
        cols.append(c)
    rng = SplitMix64(seed)
    while len(cols) < sample_size:
        idx = rng.next() % total
        c = unrank_comb(n, s_size, idx)
        if c not in seen:
            seen.add(c)
            cols.append(c)
    cols.sort()
    return cols, "sampled", total


# ---------------------------------------------------------------------------
# Part 1: nonempty even-subset counts and cumulative binomial filtration
# ---------------------------------------------------------------------------


def part_even_subsets():
    per_m = []
    for m in range(3, 11):
        # direct enumeration of nonempty even subsets of [m]
        enum_by_size = []
        enum_total = 0
        for kk in range(1, m // 2 + 1):
            cnt = 0
            for _ in combinations(range(m), 2 * kk):
                cnt += 1
            enum_by_size.append(cnt)
            enum_total += cnt
        # binomial table
        sizes = [2 * kk for kk in range(1, m // 2 + 1)]
        counts = [comb(m, s) for s in sizes]
        cumulative = []
        run = 0
        for c in counts:
            run += c
            cumulative.append(run)
        expected_total = (1 << (m - 1)) - 1
        check(enum_total == expected_total,
              "enum even-subset count mismatch m=%d" % m)
        check(enum_by_size == counts, "enum per-size mismatch m=%d" % m)
        check(cumulative[-1] == expected_total,
              "cumulative filtration total mismatch m=%d" % m)
        # independent binomial identity: sum_{k even} C(m,k) = 2^(m-1)
        even_sum = 0
        for k in range(0, m + 1, 2):
            even_sum += comb(m, k)
        binom_identity = (pow(2, m) + (0 if m > 0 else 2)) // 2
        check(even_sum == binom_identity == (1 << (m - 1)),
              "binomial even-sum identity mismatch m=%d" % m)
        check(even_sum - 1 == expected_total,
              "even-sum minus empty set mismatch m=%d" % m)
        per_m.append({
            "m": m,
            "sizes": sizes,
            "counts": counts,
            "cumulative": cumulative,
            "enum_total": enum_total,
            "expected_total": expected_total,
            "binomial_even_sum_incl_empty": even_sum,
        })
    return {
        "m_range": [3, 10],
        "per_m": per_m,
        "all_counts_match": True,
        "note": "nonempty even subsets of [m] number 2^(m-1)-1; cumulative "
                "filtration sum_{j<=k} C(m,2j) verified by enumeration, by "
                "math.comb, and by the binomial even-sum identity",
    }


# ---------------------------------------------------------------------------
# Part 2: full exact-integer pair-collision matrix (pure Psi formula)
# ---------------------------------------------------------------------------


def build_pair_matrix(m):
    """M_{A,B} = Psi_{I_A,J_A}(S_B) at a_{2r}=a_{2r+1}=r+1, exact ints.

    A, B range over nonempty even subsets of [m] ordered by (size, lex).
    I_A = {2r : r in A};  S_B = {2r,2r+1 : r in first |B|/2-1 elements of B}
    union {2r+1 : r not in B}.  Pure Psi formula:
      Psi_{I,J}(S) = 1[|S cap I| = |I|/2 - 1] *
        prod_{u in S cap I, v in J\\S} (a_u - a_v) *
        prod_{u in S cap J, v in I\\S} (a_u - a_v).
    """
    n = 2 * m
    a = [r + 1 for r in range(m) for _ in range(2)]
    diff = [[a[u] - a[v] for v in range(n)] for u in range(n)]
    evens = []
    for kk in range(1, m // 2 + 1):
        for c in combinations(range(m), 2 * kk):
            evens.append(c)
    dim = len(evens)
    check(dim == (1 << (m - 1)) - 1, "dim mismatch m=%d" % m)
    full = (1 << n) - 1
    i_masks = []
    for A in evens:
        im = 0
        for r in A:
            im |= 1 << (2 * r)
        i_masks.append(im)
    s_masks = []
    for B in evens:
        l = len(B) // 2
        bset = set(B)
        sm = 0
        for r in B[:l - 1]:
            sm |= 1 << (2 * r)
            sm |= 1 << (2 * r + 1)
        for r in range(m):
            if r not in bset:
                sm |= 1 << (2 * r + 1)
        check(sm.bit_count() == m - 2, "|S_B| != m-2 at m=%d B=%s" % (m, B))
        s_masks.append(sm)
    rows = []
    for ia in range(dim):
        kA = len(evens[ia]) // 2
        im = i_masks[ia]
        jm = full ^ im
        row = []
        for ib in range(dim):
            sm = s_masks[ib]
            if (sm & im).bit_count() != kA - 1:
                row.append(0)
                continue
            val = 1
            x = sm & im
            y = jm & ~sm
            while x:
                lsb = x & -x
                du = diff[lsb.bit_length() - 1]
                yy = y
                while yy:
                    l2 = yy & -yy
                    val *= du[l2.bit_length() - 1]
                    yy ^= l2
                x ^= lsb
            x = sm & jm
            y = im & ~sm
            while x:
                lsb = x & -x
                du = diff[lsb.bit_length() - 1]
                yy = y
                while yy:
                    l2 = yy & -yy
                    val *= du[l2.bit_length() - 1]
                    yy ^= l2
                x ^= lsb
            row.append(val)
        rows.append(row)
    return evens, rows


def check_pair_matrix(m, evens, rows):
    """Triangularity + nonzero diagonals + nonzero determinant product."""
    dim = len(evens)
    check(len(rows) == dim, "matrix row count mismatch m=%d" % m)
    diag_nonzero = 0
    non_subset_nonzero = 0
    below_diag_nonzero = 0
    det = 1
    for ia in range(dim):
        check(len(rows[ia]) == dim, "matrix row length mismatch m=%d" % m)
        aset = set(evens[ia])
        for ib in range(dim):
            val = rows[ia][ib]
            if ia == ib:
                check(val != 0, "zero diagonal m=%d B=%s" % (m, evens[ib]))
                diag_nonzero += 1
                det *= val
            else:
                if not aset.issubset(set(evens[ib])) and val != 0:
                    non_subset_nonzero += 1
                if ia > ib and val != 0:
                    below_diag_nonzero += 1
    check(non_subset_nonzero == 0,
          "non-subset nonzero entries m=%d: %d" % (m, non_subset_nonzero))
    check(below_diag_nonzero == 0,
          "below-diagonal nonzero entries m=%d: %d" % (m, below_diag_nonzero))
    check(det != 0, "diagonal product (det) is zero m=%d" % m)
    return {
        "m": m,
        "dim": dim,
        "diag_nonzero": diag_nonzero,
        "non_subset_entries_nonzero": non_subset_nonzero,
        "below_diagonal_nonzero": below_diag_nonzero,
        "det_product_of_diagonal_bit_length": det.bit_length(),
    }


def part_pair_matrix():
    per_m = []
    for m in range(2, 11):
        evens, rows = build_pair_matrix(m)
        per_m.append(check_pair_matrix(m, evens, rows))
    return {
        "m_range": [2, 10],
        "formula": "pure Psi formula at a_{2r}=a_{2r+1}=r+1, exact integers",
        "full_matrix": True,
        "per_m": per_m,
        "all_triangular_with_nonzero_diagonal": True,
    }


# ---------------------------------------------------------------------------
# Part 3: Lagrange weighted inclusion identity (modular, pure Psi formula)
# ---------------------------------------------------------------------------


def psi_pure_mod(i_mask, j_list, s_mask, a, prime, k):
    """Pure Psi formula mod prime.  i_mask: bitmask of I over n slots;
    j_list: list of J slots; s_mask: bitmask of S; k = |I|//2."""
    if (s_mask & i_mask).bit_count() != k - 1:
        return 0
    val = 1
    x = s_mask & i_mask
    while x:
        lsb = x & -x
        u = lsb.bit_length() - 1
        au = a[u]
        for v in j_list:
            if not (s_mask >> v) & 1:
                val = (val * (au - a[v])) % prime
        x ^= lsb
    y = s_mask & ~i_mask
    while y:
        lsb = y & -y
        u = lsb.bit_length() - 1
        au = a[u]
        xx = i_mask & ~s_mask
        while xx:
            l2 = xx & -xx
            v = l2.bit_length() - 1
            val = (val * (au - a[v])) % prime
            xx ^= l2
        y ^= lsb
    return val


def inclusion_case(m, k, prime, i0_mode, scalar_override=None,
                   col_cap=2048, sample_size=256):
    """One (m, k) inclusion-identity verification at deterministic points.

    Identity: sum_{{p,q} subset J0} w(p,q) * Psi_{I0+{p,q}, J0-{p,q}}(S)
              == (-1)^(m-2k) * 2 * Psi_{I0,J0}(S)   for every S column,
    w(p,q) = (a_p a_q)^(m-2k) (a_p-a_q)^2
             * prod_{i in I0} (a_p-a_i)(a_q-a_i)
             / prod_{s in J0\\{p,q}} (a_p-a_s)(a_q-a_s).
    """
    n = 2 * m
    e0 = 1 + 7 * m + 3 * k
    a = [pow(3, e0 + i, prime) for i in range(n)]
    check(len(set(a)) == n,
          "modular points not distinct m=%d k=%d prime=%d" % (m, k, prime))
    diff = [[(a[u] - a[v]) % prime for v in range(n)] for u in range(n)]
    if i0_mode == "first":
        i0 = tuple(range(2 * (k - 1)))
    elif i0_mode == "last":
        i0 = tuple(range(n - 2 * (k - 1), n))
    else:
        raise CheckFailure("bad i0_mode %s" % i0_mode)
    i0_set = set(i0)
    j0 = [j for j in range(n) if j not in i0_set]
    i0_mask = 0
    for i in i0:
        i0_mask |= 1 << i
    cols, mode, total_cols = select_columns(
        n, m - 2, col_cap, sample_size, seed=(m * 1000 + k) ^ (prime % 100000))
    s_masks = []
    for S in cols:
        sm = 0
        for i in S:
            sm |= 1 << i
        s_masks.append(sm)
    deg = m - 2 * k
    if scalar_override is not None:
        expected = scalar_override % prime
    else:
        expected = 2 if deg % 2 == 0 else prime - 2
    tgt = [psi_pure_mod(i0_mask, j0, sm, a, prime, k - 1) for sm in s_masks]
    acc = [0] * len(s_masks)
    npairs = 0
    for q1, q2 in combinations(j0, 2):
        npairs += 1
        cr_j = 1
        for s in j0:
            if s != q1 and s != q2:
                cr_j = (cr_j * diff[q1][s] % prime) * diff[q2][s] % prime
        check(cr_j != 0, "zero denominator weight m=%d k=%d" % (m, k))
        cr_i = 1
        for s in i0:
            cr_i = (cr_i * diff[q1][s] % prime) * diff[q2][s] % prime
        d12 = diff[q1][q2]
        w = (pow((a[q1] * a[q2]) % prime, deg, prime) * d12 % prime) * d12 % prime
        w = (w * cr_i) % prime
        w = (w * pow(cr_j, prime - 2, prime)) % prime
        i_new = tuple(sorted(i0 + (q1, q2)))
        i_new_mask = 0
        for i in i_new:
            i_new_mask |= 1 << i
        i_new_set = set(i_new)
        j_new = [j for j in range(n) if j not in i_new_set]
        for ci in range(len(s_masks)):
            v = psi_pure_mod(i_new_mask, j_new, s_masks[ci], a, prime, k)
            if v:
                acc[ci] = (acc[ci] + w * v) % prime
    for ci in range(len(s_masks)):
        check(acc[ci] == (expected * tgt[ci]) % prime,
              "inclusion identity mismatch m=%d k=%d prime=%d i0=%s col=%d"
              % (m, k, prime, i0_mode, ci))
    return {
        "m": m,
        "k": k,
        "prime": prime,
        "i0": i0_mode,
        "deg": deg,
        "expected_scalar_mod_prime": expected,
        "weight_pairs_tested": npairs,
        "weight_pairs_total": comb(len(j0), 2),
        "columns_total": total_cols,
        "columns_checked": len(s_masks),
        "column_mode": mode,
        "all_columns_match": True,
    }


def part_inclusion():
    validate_sampler()
    cases = []
    for m in range(4, 11):
        for k in range(2, m // 2 + 1):
            cases.append(inclusion_case(m, k, 1000003, "first"))
            cases.append(inclusion_case(m, k, 1000033, "last"))
    n_exhaustive = sum(1 for c in cases if c["column_mode"] == "exhaustive")
    n_sampled = sum(1 for c in cases if c["column_mode"] == "sampled")
    return {
        "identity": "sum_{{p,q} subset J0} w(p,q) Psi_{I0+{p,q},J0-{p,q}}(S) "
                    "== (-1)^(m-2k)*2*Psi_{I0,J0}(S)",
        "m_range": [4, 10],
        "k_range": "2..floor(m/2)",
        "cases_run": len(cases),
        "exhaustive_column_cases": n_exhaustive,
        "sampled_column_cases": n_sampled,
        "column_cap_exhaustive": 2048,
        "sample_size": 256,
        "sampler_validated": True,
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# Part 4: DP path counts, predicted rank values, finite modular rank checks
# ---------------------------------------------------------------------------


def dyck_le_h(m, h):
    """Number of Dyck paths of semilength m with height <= h (jump DP:
    up-jump +1, down-jump -1, never negative, capped at h)."""
    if h < 0:
        return 0
    dp = [0] * (h + 1)
    dp[0] = 1
    for _ in range(2 * m):
        ndp = [0] * (h + 1)
        for ht in range(h + 1):
            if dp[ht]:
                if ht + 1 <= h:
                    ndp[ht + 1] += dp[ht]
                if ht - 1 >= 0:
                    ndp[ht - 1] += dp[ht]
        dp = ndp
    return dp[0]


def noncrossing_matchings(n):
    """All noncrossing perfect matchings on range(n) (n even), recursively."""
    if n == 0:
        return [[]]
    out = []
    for j in range(1, n, 2):
        for left in noncrossing_matchings(j - 1):
            for right in noncrossing_matchings(n - 1 - j):
                out.append(
                    [(0, j)]
                    + [(a + 1, b + 1) for a, b in left]
                    + [(a + j + 1, b + j + 1) for a, b in right]
                )
    return out


def matching_height(M):
    """Nesting depth (= Dyck path height) of a noncrossing matching."""
    events = []
    for a, b in M:
        events.append((a, 1))
        events.append((b, -1))
    events.sort()
    h = 0
    cur = 0
    for _, d in events:
        cur += d
        if cur > h:
            h = cur
    return h


def echelon_insert(pivs, v, q):
    """Reduce v against the pivot dict; add a new normalized pivot if the
    remainder is nonzero.  Rank = len(pivs)."""
    while v:
        c = min(v.keys())
        val = v[c]
        if c in pivs:
            pv = pivs[c]
            for cc, vv in pv.items():
                nv = (v.get(cc, 0) - val * vv) % q
                if nv:
                    v[cc] = nv
                elif cc in v:
                    del v[cc]
        else:
            inv = pow(val, -1, q)
            pivs[c] = {cc: (vv * inv) % q for cc, vv in v.items()}
            return


def part_dyck_tables():
    """Dyck height DP tables m=3..10 cross-checked by exhaustive enumeration."""
    per_m = []
    for m in range(3, 11):
        tab = [dyck_le_h(m, h) for h in range(0, m + 1)]
        catalan = comb(2 * m, m) // (m + 1)
        check(tab[m] == catalan, "Catalan mismatch m=%d" % m)
        check(tab[0] == 0 and tab[1] == 1, "height<=1 count mismatch m=%d" % m)
        check(tab[m - 1] == catalan - 1,
              "height<=m-1 count mismatch m=%d" % m)
        check(tab[2] == (1 << (m - 1)),
              "jump identity dyck_le_h(m,2) == 2^(m-1) failed m=%d" % m)
        for h in range(1, m + 1):
            check(tab[h] >= tab[h - 1], "monotonicity failed m=%d h=%d" % (m, h))
        targets = [tab[h] - tab[h - 1] for h in range(1, m + 1)]
        check(sum(targets) == catalan, "multipartition target sum mismatch m=%d" % m)
        # independent exhaustive enumeration of all noncrossing matchings
        nc = noncrossing_matchings(2 * m)
        check(len(nc) == catalan, "enumeration count mismatch m=%d" % m)
        hist = [0] * (m + 1)
        for M in nc:
            hist[matching_height(M)] += 1
        check(hist[0] == 0, "height-0 matching exists m=%d" % m)
        for h in range(1, m + 1):
            check(hist[h] == targets[h - 1],
                  "height histogram mismatch m=%d h=%d" % (m, h))
        cum = 0
        for h in range(1, m + 1):
            cum += hist[h]
            check(cum == tab[h], "cumulative histogram mismatch m=%d h=%d" % (m, h))
        per_m.append({
            "m": m,
            "catalan": catalan,
            "dyck_le_h_by_h": tab,
            "multipartition_targets_by_h": targets,
            "enumerated_matchings": len(nc),
            "height_histogram": hist,
            "histogram_matches_ranks": True,
        })
    return {
        "m_range": [3, 10],
        "method": "height-capped jump DP cross-checked against exhaustive "
                  "noncrossing-matching enumeration with nesting-depth histogram",
        "jump_identities": {
            "dyck_le_h_m_1_eq_1": True,
            "dyck_le_h_m_2_eq_2_pow_m_minus_1": True,
            "dyck_le_h_m_m_eq_catalan": True,
            "dyck_le_h_m_m_minus_1_eq_catalan_minus_1": True,
        },
        "per_m": per_m,
    }


def matching_terms(M, q):
    """All (mask, value, weight) terms of one matching vector.

    Weight is the number of mixed arcs, not the mask's bit count. Each arc
    contributes (b-a) in state (0,0), +1 in state (0,1), and -1 in state
    (1,0), matching the Taylor-jet Veronese evaluation.
    """
    terms = [(0, 1, 0)]
    for a, b in M:
        d00 = (b - a) % q
        ba = 1 << a
        bb = 1 << b
        nxt = []
        for msk, val, wt in terms:
            nxt.append((msk, val * d00 % q, wt))
            nxt.append((msk | bb, val, wt + 1))
            nxt.append((msk | ba, -val % q, wt + 1))
        terms = nxt
    return terms


def rank_law_modular(m, q):
    """Compute the defined mask-weight filtration over exact modular rows.

    rows[h] are indexed by masks of weight exactly h and by all C_m matching
    columns. ranks[h] is the cumulative rank through weight h. qranks[h]
    is the rank of weight-h rows alone. The checks include the Dyck rank
    law, qranks[h] == ranks[h], term counts, and mask/column collisions.
    """
    n = 2 * m
    nc = noncrossing_matchings(n)
    cm = len(nc)
    check(cm == comb(2 * m, m) // (m + 1), "Catalan mismatch m=%d" % m)
    rows = [dict() for _ in range(m + 1)]
    term_counts = [0] * (m + 1)
    collisions = 0
    for col, M in enumerate(nc):
        for msk, val, wt in matching_terms(M, q):
            term_counts[wt] += 1
            row = rows[wt].setdefault(msk, {})
            if col in row:
                collisions += 1
            row[col] = val
    check(collisions == 0, "mask/column collisions m=%d: %d" % (m, collisions))
    check(sum(term_counts) == cm * 3 ** m, "total term count mismatch m=%d" % m)
    for h in range(m + 1):
        check(term_counts[h] == cm * comb(m, h) * (1 << h),
              "level term count mismatch m=%d h=%d" % (m, h))

    cumulative = {}
    ranks = []
    qranks = []
    levels = []
    for h in range(m + 1):
        standalone = {}
        for msk in sorted(rows[h]):
            row = rows[h][msk]
            if len(cumulative) < cm:
                echelon_insert(cumulative, dict(row), q)
            if len(standalone) < cm:
                echelon_insert(standalone, dict(row), q)
        ranks.append(len(cumulative))
        qranks.append(len(standalone))
        expected = cm - dyck_le_h(m, m - h - 1)
        check(ranks[h] == expected,
              "cumulative rank law mismatch m=%d q=%d h=%d: %d != %d"
              % (m, q, h, ranks[h], expected))
        check(qranks[h] == ranks[h],
              "standalone/cumulative rank mismatch m=%d q=%d h=%d: %d != %d"
              % (m, q, h, qranks[h], ranks[h]))
        jump = ranks[h] - (ranks[h - 1] if h else 0)
        expected_jump = dyck_le_h(m, m - h) - dyck_le_h(m, m - h - 1)
        check(jump == expected_jump,
              "jump law mismatch m=%d q=%d h=%d: %d != %d"
              % (m, q, h, jump, expected_jump))
        levels.append({
            "h": h,
            "rows": len(rows[h]),
            "terms": term_counts[h],
            "cumulative_rank": ranks[h],
            "standalone_rank": qranks[h],
            "jump": jump,
        })
    return {
        "m": m,
        "prime": q,
        "catalan": cm,
        "matchings_processed": cm,
        "levels": levels,
        "ranks": ranks,
        "qranks": qranks,
        "rank_at_h5": ranks[5] if m >= 5 else None,
        "full_rank": ranks[-1],
        "level2_jump": levels[m - 2]["jump"] if m >= 2 else None,
    }


def part_rank_law():
    primes = [1000003, 1000033]
    per_run = []
    for q in primes:
        for m in range(3, 7):
            per_run.append(rank_law_modular(m, q))
    catalan7 = comb(14, 7) // 8
    tab7 = [dyck_le_h(7, h) for h in range(8)]
    ranks7 = [catalan7 - dyck_le_h(7, 7 - h - 1) for h in range(8)]
    expected_ranks = [1, 12, 64, 196, 365, 428, 429, 429]
    check(catalan7 == 429 and tab7[7] == 429 and tab7[1] == 1,
          "m=7 Catalan or height boundary mismatch")
    check(sum(tab7[h] - tab7[h - 1] for h in range(2, 8)) == 428,
          "m=7 codimension-one rank mismatch")
    check(ranks7 == expected_ranks,
          "m=7 combinatorial rank profile mismatch: %s" % ranks7)
    check(ranks7[5] == 428 and ranks7[6] == 429 and ranks7[7] == 429,
          "m=7 cumulative rank-law boundary mismatch")
    check(ranks7[5] - ranks7[4] == 63, "m=7 level-2 jump mismatch")
    return {
        "rank_law": "ranks[h] = rank of mask rows of weight <= h; "
                    "qranks[h] = rank of weight-exactly-h rows alone",
        "primes": primes,
        "m_range_modular": [3, 6],
        "runs": per_run,
        "m7_highlight": {
            "method": "exact Dyck DP cross-checked by exhaustive matching enumeration",
            "ranks": ranks7,
            "rank_at_h5": ranks7[5],
            "full_rank": ranks7[-1],
            "level2_jump_at_h5": ranks7[5] - ranks7[4],
            "codim_one_rank": sum(tab7[h] - tab7[h - 1] for h in range(2, 8)),
        },
        "coverage_limit": "modular mask-weight rank law recomputed for m=3..6; "
                          "m=7 uses exact Dyck DP and exhaustive enumeration; "
                          "m=8..10 are combinatorial only",
    }


# ---------------------------------------------------------------------------
# Part 5: Lamé Delta/p/lambda/j, 3-torsion, indicial roots, exact moments
# ---------------------------------------------------------------------------


def pmul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0))
            + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def pscale(a, c):
    return [x * c for x in a]


def pdiff(a):
    return [a[i] * i for i in range(1, len(a))]


def peval(a, x):
    tot = Fraction(0)
    for c in reversed(a):
        tot = tot * x + c
    return tot


CLAIMED_DELTA = [Fraction(2275), Fraction(-5380), Fraction(4508),
                 Fraction(-1568), Fraction(192)]


def delta_polynomial():
    """Delta(y) = (2y-5)(4y-13)(4y-5)(6y-7), low-first coefficients."""
    return pmul(pmul([Fraction(-5), Fraction(2)], [Fraction(-13), Fraction(4)]),
                pmul([Fraction(-5), Fraction(4)], [Fraction(-7), Fraction(6)]))


def check_delta_expansion(claimed):
    delta = delta_polynomial()
    check(delta == list(claimed), "Delta expansion mismatch")
    return delta


def gen_pairings(items):
    """All perfect matchings of the given position list, deterministically."""
    if not items:
        yield ()
        return
    first = items[0]
    for i in range(1, len(items)):
        second = items[i]
        rest = items[1:i] + items[i + 1:]
        for sub in gen_pairings(rest):
            yield ((first, second),) + sub


def moment_x(powers, n, P, radius2=None):
    """E[prod_i x_i^powers[i]] for x uniform on {sum x_i = 0, sum x_i^2 = n}.

    Independent engine: x_i = sum_k c_{ik} u_k with u uniform on the sphere
    S^{d-1}(R) in an orthonormal (Helmert) basis of the hyperplane, d = n-1,
    R^2 = n, C C^T = P = I - J/n.  Sphere moments give
      E[prod_s u_{k_s}] = R^{2m}/(d(d+2)...(d+2m-2)) * sum_{pairings M} prod delta,
    hence E[prod_s x_{i_s}] = R^{2m}/(d...) * sum_M prod_{(a,b) in M} P_{i_a i_b}.
    """
    slots = []
    for i, p in enumerate(powers):
        slots.extend([i] * p)
    total_slots = len(slots)
    check(total_slots % 2 == 0, "odd total degree in moment_x")
    m2 = total_slots // 2
    d = n - 1
    r2 = n if radius2 is None else radius2
    denom = 1
    for j in range(m2):
        denom *= (d + 2 * j)
    tot = Fraction(0)
    for pairing in gen_pairings(list(range(total_slots))):
        prod = Fraction(1)
        for a, b in pairing:
            prod *= P[slots[a]][slots[b]]
        tot += prod
    return tot * Fraction(r2 ** m2, denom)


def g2_moments(n, kmax, radius2=None):
    """E[g2^k], k = 1..kmax, for g2 = (1/n) sum_i x_i^4 on the constraint
    surface, via the pairing engine and permutation symmetry."""
    P = [[Fraction(1 if i == j else 0) - Fraction(1, n)
          for j in range(n)] for i in range(n)]
    out = []
    for k in range(1, kmax + 1):
        total = Fraction(0)
        seen = set()
        for assign in product(range(k), repeat=k):
            mapping = {}
            canon = []
            for v in assign:
                if v not in mapping:
                    mapping[v] = len(mapping)
                canon.append(mapping[v])
            t = tuple(canon)
            if t in seen:
                continue
            seen.add(t)
            ngroups = max(t) + 1
            mult = 1
            for g in range(ngroups):
                mult *= (n - g)
            powers = [0] * n
            for pos, g in enumerate(t):
                powers[g] += 4
            total += mult * moment_x(powers, n, P, radius2)
        out.append(total / Fraction(n ** k))
    return out


def compute_and_check_moments(n, claimed, radius2=None):
    ms = g2_moments(n, len(claimed), radius2)
    for i in range(len(claimed)):
        check(ms[i] == claimed[i],
              "moment m%d mismatch at n=%d: %s != %s"
              % (i + 1, n, fs(ms[i]), fs(claimed[i])))
    return ms


def part_lame_moments():
    # --- Delta expansion and roots
    delta = check_delta_expansion(CLAIMED_DELTA)
    roots = [Fraction(7, 6), Fraction(5, 4), Fraction(5, 2), Fraction(13, 4)]
    check(len(set(roots)) == 4, "Delta roots not distinct")
    for r in roots:
        check(peval(delta, r) == 0, "Delta root check failed at %s" % fs(r))
    # --- p numerator N = 2(192y^3-1176y^2+2254y-1345); Delta*p == Delta'/2
    N = pscale([Fraction(-1345), Fraction(2254), Fraction(-1176), Fraction(192)],
               Fraction(2))
    dhalf = pscale(pdiff(delta), Fraction(1, 2))
    check(N == dhalf, "Delta*p != Delta'/2 (N != Delta'/2)")
    Q = [Fraction(127), Fraction(-144), Fraction(36)]  # q numerator
    # --- cross-ratio lambda and j invariant
    r1, r2, r3, r4 = roots
    lam = ((r3 - r1) * (r4 - r2)) / ((r3 - r2) * (r4 - r1))
    check(lam == Fraction(128, 125), "lambda != 128/125: %s" % fs(lam))
    j_inv = (Fraction(256) * (lam ** 2 - lam + 1) ** 3
             / (lam ** 2 * (lam - 1) ** 2))
    j_claimed = Fraction((7 * 2287) ** 3, (2 ** 6) * (3 ** 2) * (5 ** 6))
    check(j_inv == j_claimed, "j invariant mismatch: %s" % fs(j_inv))
    # --- cubic 3-torsion polynomial identity
    lhs = padd(pmul([Fraction(-7), Fraction(6)],
                    pmul([Fraction(-35), Fraction(12)], [Fraction(-35), Fraction(12)])),
               [Fraction(-200)])
    rhs = pscale(pmul(pmul([Fraction(-5), Fraction(2)], [Fraction(-13), Fraction(4)]),
                      [Fraction(-5), Fraction(4)]), Fraction(27))
    check(lhs == rhs, "cubic 3-torsion identity failed")
    # --- exact point doubling on E^(3): V^2 = U^3 + 3969U^2 + 1360800U + 116640000
    a2, a4, a6 = Fraction(3969), Fraction(1360800), Fraction(116640000)
    P = (Fraction(0), Fraction(10800))
    check(P[1] ** 2 == P[0] ** 3 + a2 * P[0] ** 2 + a4 * P[0] + a6,
          "P_+ not on E^(3)")
    slope = (3 * P[0] ** 2 + 2 * a2 * P[0] + a4) / (2 * P[1])
    check(slope == Fraction(63), "doubling slope != 63: %s" % fs(slope))
    x2 = slope ** 2 - a2 - 2 * P[0]
    y2 = slope * (P[0] - x2) - P[1]
    check((x2, y2) == (Fraction(0), Fraction(-10800)),
          "2*P_+ != -P_+: (%s,%s)" % (fs(x2), fs(y2)))
    check(y2 ** 2 == x2 ** 3 + a2 * x2 ** 2 + a4 * x2 + a6,
          "-P_+ not on E^(3)")
    # --- indicial roots at infinity from leading coefficients
    c1 = N[-1] / delta[-1]      # p ~ c1 / y
    c2 = Q[-1] / delta[-1]      # q ~ c2 / y^2
    check(c1 == 2 and c2 == Fraction(3, 16),
          "leading-coefficient ratios wrong: %s %s" % (fs(c1), fs(c2)))
    inf_roots = [Fraction(-1, 4), Fraction(-3, 4)]
    for rho in inf_roots:
        check(rho * (rho - 1) + c1 * rho + c2 == 0,
              "indicial equation at infinity failed for %s" % fs(rho))
    check(inf_roots[0] + inf_roots[1] == -1
          and inf_roots[0] * inf_roots[1] == Fraction(3, 16),
          "indicial root sum/product wrong")
    check(inf_roots[0] - inf_roots[1] == Fraction(1, 2),
          "indicial root difference != 1/2 (non-integer)")
    # --- finite singular points: residue of p is exactly 1/2 at each root
    for r in roots:
        dprime = peval(pdiff(delta), r)
        check(dprime != 0, "Delta root not simple at %s" % fs(r))
        check(peval(N, r) / dprime == Fraction(1, 2),
              "residue of p != 1/2 at %s" % fs(r))
        check(peval(Q, r) != 0, "q numerator vanishes at %s (apparent?)" % fs(r))
    fin_roots = [Fraction(0), Fraction(1, 2)]
    for rho in fin_roots:
        check(rho * (rho - 1) + Fraction(1, 2) * rho == 0,
              "finite indicial equation failed for %s" % fs(rho))
    # --- symmetric-square exponent sums
    inf_l5 = sorted({a + b for a in inf_roots for b in inf_roots})
    check(inf_l5 == sorted([Fraction(-1, 2), Fraction(-1), Fraction(-3, 2)]),
          "Sym^2 infinity exponents wrong: %s" % [fs(x) for x in inf_l5])
    fin_l5 = sorted({a + b for a in fin_roots for b in fin_roots})
    check(fin_l5 == sorted([Fraction(0), Fraction(1, 2), Fraction(1)]),
          "Sym^2 finite exponents wrong: %s" % [fs(x) for x in fin_l5])
    # --- exact moments via the independent pairing engine
    # n = 3 validation: Newton identities give sum x_i^4 = p2^2/2 = 9/2 exactly
    # on {sum x_i = 0, sum x_i^2 = 3}, so g2 = 3/2 is constant and every
    # moment is (3/2)^k.
    e1 = Fraction(0)
    p2 = Fraction(3)
    e2 = (e1 * e1 - p2) / 2
    p4 = -e2 * p2
    check(p4 == Fraction(9, 2), "Newton p4 != 9/2 at n=3")
    g2_const = p4 / 3
    check(g2_const == Fraction(3, 2), "Newton g2 const != 3/2 at n=3")
    ms3 = g2_moments(3, 3)
    for k in range(1, 4):
        check(ms3[k - 1] == g2_const ** k,
              "n=3 moment m%d != (3/2)^%d: %s" % (k, k, fs(ms3[k - 1])))
    # closed form E[g2] = 3(n-1)/(n+1) for n = 3..10 (engine, k = 1)
    closed_form_ok = []
    for n in range(3, 11):
        m1 = g2_moments(n, 1)[0]
        check(m1 == Fraction(3 * (n - 1), n + 1),
              "closed form E[g2] mismatch at n=%d: %s" % (n, fs(m1)))
        closed_form_ok.append(n)
    # engine moments k = 1..3 for n = 3..8 (recorded), targets at n = 5
    moments_table = []
    for n in range(3, 9):
        ms = g2_moments(n, 3)
        moments_table.append({"n": n, "m1": fs(ms[0]), "m2": fs(ms[1]),
                              "m3": fs(ms[2])})
    ms5 = compute_and_check_moments(
        5, [Fraction(2), Fraction(17, 4), Fraction(267, 28)])
    return {
        "delta_expansion_low_first": [fs(c) for c in delta],
        "delta_roots": [fs(r) for r in roots],
        "delta_p_eq_half_delta_prime": True,
        "p_numerator_low_first": [fs(c) for c in N],
        "q_numerator_low_first": [fs(c) for c in Q],
        "lambda": fs(lam),
        "j_invariant": fs(j_inv),
        "cubic_3torsion_identity": "(6y-7)(12y-35)^2 - 200 == 27(2y-5)(4y-13)(4y-5)",
        "cubic_identity_holds": True,
        "point_doubling": {
            "curve": "V^2 = U^3 + 3969U^2 + 1360800U + 116640000",
            "P_plus": ["0", "10800"],
            "slope": fs(slope),
            "2P_plus": [fs(x2), fs(y2)],
            "equals_minus_P_plus": True,
            "order_3": True,
        },
        "indicial_roots_infinity": [fs(r) for r in inf_roots],
        "indicial_root_difference": "1/2",
        "finite_point_exponents_L2": [fs(r) for r in fin_roots],
        "residue_of_p_at_each_root": "1/2",
        "sym2_exponents_infinity": [fs(x) for x in inf_l5],
        "sym2_exponents_finite": [fs(x) for x in fin_l5],
        "moments_engine": "Helmert-basis sphere moments + explicit pairing "
                          "enumeration over P = I - J/n (independent of the "
                          "conditional-Gaussian Isserlis computation)",
        "moments_n3_newton_constancy": {
            "sum_x4_eq": fs(p4),
            "g2_const": fs(g2_const),
            "engine_moments": [fs(x) for x in ms3],
            "matches_(3/2)^k": True,
        },
        "closed_form_m1_checked_n": closed_form_ok,
        "moments_table_n3_to_n8": moments_table,
        "moments_n5": {"m1": fs(ms5[0]), "m2": fs(ms5[1]), "m3": fs(ms5[2])},
        "moments_n5_match_claimed": True,
    }


# ---------------------------------------------------------------------------
# Part 6: shared-failure pair-scan counterexamples + Kruskal prefix lemma
# ---------------------------------------------------------------------------


def kruskal(n, edges, order, failed, colors):
    """Greedy (Kruskal) scan.  edges: list of (u, v, support).  A failure set
    `failed` kills vertices whose color is failed and edges whose support
    meets `failed`.  Returns the set of accepted edge ids."""
    dead = {i for i in range(n) if colors[i] in failed}
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    accepted = []
    for eid in order:
        u, v, sup = edges[eid]
        if u in dead or v in dead or (sup & failed):
            continue
        ra, rb = find(u), find(v)
        if ra != rb:
            parent[ra] = rb
            accepted.append(eid)
    return set(accepted)


def all_labels(colors, edges):
    s = set(colors)
    for _, _, sup in edges:
        s |= sup
    return s


def direct_union(n, colors, edges, order, f):
    """Union of accepted sets over all failure sets of size <= f."""
    labels = sorted(all_labels(colors, edges))
    union = set()
    nqueries = 0
    for r in range(f + 1):
        for failed in combinations(labels, r):
            union |= kruskal(n, edges, order, set(failed), colors)
            nqueries += 1
    return union, nqueries


def pair_scan_union(n, colors, edges, order):
    """Union over color pairs {a,b} of the scan with all other colors failed."""
    palette = sorted(set(colors))
    union = set()
    npairs = 0
    for a, b in combinations(palette, 2):
        union |= kruskal(n, edges, order, set(palette) - {a, b}, colors)
        npairs += 1
    return union, npairs


def pair_scan_union_induced(n, colors, edges, order):
    """Alternative pair scan: induced subgraph on the pair's vertices, no
    failures.  Equivalent to the complement-failed scan for endpoint-label
    edges; cross-checked below."""
    palette = sorted(set(colors))
    union = set()
    for a, b in combinations(palette, 2):
        keep = {a, b}
        verts = [v for v in range(n) if colors[v] in keep]
        mapping = {v: i for i, v in enumerate(verts)}
        sub = []
        orig = []
        for i in order:
            u, v, sup = edges[i]
            if colors[u] in keep and colors[v] in keep:
                sub.append((mapping[u], mapping[v], sup))
                orig.append(i)
        acc = kruskal(len(verts), sub, list(range(len(sub))), set(),
                      [colors[v] for v in verts])
        union |= {orig[i] for i in acc}
    return union


def check_shared_case(name, n, colors, edges, order, f,
                      expected_direct, expected_pair):
    direct, nq = direct_union(n, colors, edges, order, f)
    pair, npairs = pair_scan_union(n, colors, edges, order)
    pair_ind = pair_scan_union_induced(n, colors, edges, order)
    check(direct == set(expected_direct),
          "%s: direct union %s != %s" % (name, sorted(direct), expected_direct))
    check(pair == set(expected_pair),
          "%s: pair-scan union %s != %s" % (name, sorted(pair), expected_pair))
    check(pair_ind == pair,
          "%s: induced pair scan %s != complement-failed scan %s"
          % (name, sorted(pair_ind), sorted(pair)))
    return {
        "name": name,
        "n_vertices": n,
        "vertex_colors": list(colors),
        "edges": [[u, v, sorted(sup)] for u, v, sup in edges],
        "order": list(order),
        "failure_budget_f": f,
        "num_colors_C": len(set(colors)),
        "direct_failure_queries": nq,
        "direct_union_edge_ids": sorted(direct),
        "pair_scans_run": npairs,
        "pair_scan_union_edge_ids": sorted(pair),
        "pair_scan_definitions_agree": True,
    }


def components_of(n, edge_list, alive):
    """Connected-component partition (frozenset of frozensets) of the graph
    (alive vertices, edge_list)."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in edge_list:
        if u in alive and v in alive:
            ra, rb = find(u), find(v)
            if ra != rb:
                parent[ra] = rb
    comp = {}
    for v in range(n):
        if v in alive:
            comp.setdefault(find(v), set()).add(v)
    return frozenset(frozenset(s) for s in comp.values())


def prefix_lemma_case(n, edges, order, e0, colors, failed):
    """Kruskal partition-prefix lemma: after every prefix of the scan, the
    maintained DSU partition equals the components of (initial edges + the
    whole prefix, accepted or not).  Returns the number of prefix checks."""
    dead = {i for i in range(n) if colors[i] in failed}
    alive = set(range(n)) - dead
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def partition():
        comp = {}
        for v in range(n):
            if v in alive:
                comp.setdefault(find(v), set()).add(v)
        return frozenset(frozenset(s) for s in comp.values())

    init_edges = []
    for eid in e0:
        u, v, sup = edges[eid]
        if u not in dead and v not in dead and not (sup & failed):
            ra, rb = find(u), find(v)
            if ra != rb:
                parent[ra] = rb
            init_edges.append((u, v))
    nchecks = 0
    check(partition() == components_of(n, init_edges, alive),
          "prefix-lemma failure at prefix 0")
    nchecks += 1
    for t in range(1, len(order) + 1):
        eid = order[t - 1]
        u, v, sup = edges[eid]
        if u not in dead and v not in dead and not (sup & failed):
            ra, rb = find(u), find(v)
            if ra != rb:
                parent[ra] = rb
            init_edges.append((u, v))
        check(partition() == components_of(n, init_edges, alive),
              "prefix-lemma failure at prefix %d" % t)
        nchecks += 1
    return nchecks


def part_shared_failure():
    # Legacy output labels mention a proposition whose source is unidentified;
    # these checks establish only the specified finite comparisons.
    # --- below-threshold counterexample (C = 2 < f+2 = 3, f = 1)
    below = check_shared_case(
        "below_C_lt_f_plus_2", 3, [0, 1, 1],
        [(0, 1, {0, 1}), (0, 2, {0, 1}), (1, 2, {1})],
        [0, 1, 2], 1,
        expected_direct=[0, 1, 2], expected_pair=[0, 1])
    check(set(below["direct_union_edge_ids"]) - set(below["pair_scan_union_edge_ids"])
          == {2}, "below: pair scan should miss edge id 2 (edge (1,2))")
    # --- above-threshold counterexample (C = 4 > f+2 = 3, f = 1)
    above = check_shared_case(
        "above_C_gt_f_plus_2", 5, [0, 0, 1, 2, 3],
        [(0, 3, {0, 2}), (3, 1, {0, 2}), (0, 4, {0, 3}), (4, 1, {0, 3}),
         (0, 1, {0})],
        [0, 1, 2, 3, 4], 1,
        expected_direct=[0, 1, 2, 3], expected_pair=[0, 1, 2, 3, 4])
    check(set(above["pair_scan_union_edge_ids"]) - set(above["direct_union_edge_ids"])
          == {4}, "above: pair scans should add edge id 4 (edge (0,1))")
    check(4 not in above["direct_union_edge_ids"],
          "above: edge id 4 must not be in the direct union")
    # --- finite C = f+2 cases comparing pair scan with direct union
    batch_cases = 0
    k3 = [(0, 1), (0, 2), (1, 2)]
    for colors in ([0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]):
        for size in range(0, 4):
            for esub in combinations(range(3), size):
                edges = [(k3[i][0], k3[i][1], {colors[k3[i][0]], colors[k3[i][1]]})
                         for i in esub]
                for order in permutations(range(size)):
                    order = list(order)
                    d, _ = direct_union(3, colors, edges, order, 1)
                    p, _ = pair_scan_union(3, colors, edges, order)
                    check(d == p, "C=f+2 batch mismatch (n=3)")
                    batch_cases += 1
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for colors in ([0, 0, 1, 2], [0, 1, 1, 2], [0, 1, 2, 2], [0, 1, 2, 0]):
        for size in range(0, 4):
            for esub in combinations(range(6), size):
                edges = [(k4[i][0], k4[i][1], {colors[k4[i][0]], colors[k4[i][1]]})
                         for i in esub]
                for order in permutations(range(size)):
                    order = list(order)
                    d, _ = direct_union(4, colors, edges, order, 1)
                    p, _ = pair_scan_union(4, colors, edges, order)
                    check(d == p, "C=f+2 batch mismatch (n=4)")
                    batch_cases += 1
    # --- Kruskal partition-prefix lemma on deterministic small graphs
    lemma_cases = 0
    lemma_checks = 0
    for size in range(0, 4):
        for esub in combinations(range(6), size):
            edges = [(k4[i][0], k4[i][1], {i % 2, (i + 1) % 2}) for i in esub]
            for order in permutations(range(size)):
                order = list(order)
                for e0 in ([], [0] if size > 0 else []):
                    for colors in ([0, 1, 0, 1], [0, 0, 1, 2]):
                        for failed in (set(), {0}, {1}):
                            lemma_checks += prefix_lemma_case(
                                4, edges, order, e0, colors, failed)
                            lemma_cases += 1
    return {
        "counterexamples": {"below": below, "above": above},
        "tightness": "hypothesis C = f+2 of the pair-scan proposition is tight "
                     "in both directions; these are counterexamples to removing "
                     "the hypothesis, not to the theorem",
        "pair_scan_theorem_direction_C_eq_f_plus_2": {
            "deterministic_cases": batch_cases,
            "mismatches": 0,
        },
        "kruskal_partition_prefix_lemma": {
            "statement": "after every prefix, the maintained DSU partition "
                         "equals the components of (initial edges + whole prefix)",
            "deterministic_cases": lemma_cases,
            "prefix_checks": lemma_checks,
        },
    }


# ---------------------------------------------------------------------------
# Mutation traps: each altered input must make its check fail closed
# ---------------------------------------------------------------------------


def expect_trap(name, fn):
    """Run fn(); it must raise CheckFailure.  Returns a report entry."""
    try:
        fn()
    except CheckFailure as exc:
        return {"trap": name, "fired": True, "caught_message": str(exc)}
    raise CheckFailure("mutation trap did not fire: %s" % name)


def run_mutation_traps():
    traps = []
    # 1. altered polynomial coefficient in the claimed Delta expansion
    mutated = list(CLAIMED_DELTA)
    mutated[2] = Fraction(4509)  # was 4508
    traps.append(expect_trap(
        "altered_delta_polynomial_coefficient",
        lambda: check_delta_expansion(mutated)))
    # 2. zeroed diagonal in the pair-collision matrix (m = 5)
    evens5, rows5 = build_pair_matrix(5)
    rows5_mut = [list(r) for r in rows5]
    rows5_mut[3][3] = 0
    traps.append(expect_trap(
        "zeroed_pair_matrix_diagonal",
        lambda: check_pair_matrix(5, evens5, rows5_mut)))
    # 3. broken inclusion scalar (wrong sign) at m=5, k=2 (deg = 1, correct
    #    scalar is -2 mod p; the trap forces +2)
    traps.append(expect_trap(
        "broken_inclusion_scalar",
        lambda: inclusion_case(5, 2, 1000003, "first", scalar_override=2)))
    # 4. wrong moment: engine run with a perturbed sphere radius (R^2 = 6
    #    instead of n = 5) must no longer reproduce 2, 17/4, 267/28
    traps.append(expect_trap(
        "wrong_moment_perturbed_radius",
        lambda: compute_and_check_moments(
            5, [Fraction(2), Fraction(17, 4), Fraction(267, 28)], radius2=6)))
    # 5. changed counterexample edge: above-case edge id 4 (0,1,{0}) becomes
    #    (0,2,{0}); the expected direct/pair unions must then fail
    def mutated_counterexample():
        check_shared_case(
            "above_C_gt_f_plus_2", 5, [0, 0, 1, 2, 3],
            [(0, 3, {0, 2}), (3, 1, {0, 2}), (0, 4, {0, 3}), (4, 1, {0, 3}),
             (0, 2, {0})],
            [0, 1, 2, 3, 4], 1,
            expected_direct=[0, 1, 2, 3], expected_pair=[0, 1, 2, 3, 4])
    traps.append(expect_trap("changed_counterexample_edge", mutated_counterexample))
    return {
        "traps_run": len(traps),
        "all_fired": all(t["fired"] for t in traps),
        "traps": traps,
    }


# ---------------------------------------------------------------------------
# main: run everything, emit one canonical JSON object
# ---------------------------------------------------------------------------


def build_report():
    report = {
        "schema": "verify_tenslot_allm_lame3torsion/v1",
        "status": "PASS",
        "study": "tenslot-allm-lame3torsion-sharedbases",
        "arithmetic": "exact stdlib int / fractions.Fraction / math.comb only; "
                      "zero floats; zero bare asserts; deterministic "
                      "(hand-rolled splitmix64 sampling, sorted output)",
        "parts": {
            "even_subset_filtration": part_even_subsets(),
            "pair_collision_matrix": part_pair_matrix(),
            "lagrange_inclusion": part_inclusion(),
            "dyck_catalan_tables": part_dyck_tables(),
            "modular_rank_law": part_rank_law(),
            "lame_elliptic_moments": part_lame_moments(),
            "shared_failure_bases": part_shared_failure(),
            "mutation_traps": run_mutation_traps(),
        },
        "coverage_limits": [
            "All checks are finite exact computations; no universal analytic "
            "or geometric result is claimed from them.",
            "Lagrange inclusion identity: S columns exhaustive only when "
            "C(2m,m-2) <= 2048 (m <= 7); m = 8..10 use a deterministic "
            "256-column sample (reported per case).",
            "Modular mask-weight rank law recomputed for m = 3..6 at two primes; "
            "m = 7 uses exact Dyck DP and exhaustive enumeration; m = 8..10 "
            "are combinatorial (DP + exhaustive enumeration) only.",
            "Pair-collision triangularity is verified at the single "
            "pair-collision specialization a_{2r}=a_{2r+1}=r+1 (exact "
            "integers, full matrix); generic-rank consequences over Z[a] are "
            "not re-proved here.",
            "Moments are verified at n = 3..10 (engine) with targets at n = 5; "
            "the n = 5 symmetric-square reduction, minimal order, monodromy "
            "group and arithmeticity remain open (not verified here).",
            "Shared-failure counterexamples and the C = f+2 batch are small "
            "deterministic graphs only; the NP-hardness and profile "
            "classifications are not re-proved here.",
        ],
    }
    return report


def emit(obj, stream):
    stream.write(json.dumps(obj, sort_keys=True, separators=(",", ":"),
                            ensure_ascii=True) + "\n")
    stream.flush()


def main():
    if len(sys.argv) != 1:
        emit({"schema": "verify_tenslot_allm_lame3torsion/v1",
              "status": "FAIL",
              "error": "no command-line arguments allowed"}, sys.stdout)
        return 2
    try:
        report = build_report()
    except CheckFailure as exc:
        emit({"schema": "verify_tenslot_allm_lame3torsion/v1",
              "status": "FAIL",
              "error": str(exc)}, sys.stdout)
        return 1
    emit(report, sys.stdout)
    return 0


if __name__ == "__main__":
    sys.exit(main())
