#!/usr/bin/env python3
"""Independent exact CSS oracle for the [[126, 42, 8]] weight-8 qLDPC code.

ZERO-SHARED-CODE verifier: written from scratch for local verification. It
shares no code with any other certifier. It rebuilds both parity-check
matrices directly from the 16 cyclic exponents in F_2[C_21] and re-derives
every claimed property with its own implementations:

  * construction of H_X = [A(P) | B(P)], H_Z = [B*(P) | A*(P)]
  * GF(2) rank via lowest-set-bit pivot basis (own implementation)
  * exact distance lower bound d >= 8 via syndrome injectivity on
    subsets of size <= 3 plus a sorted-list+bisection scan of all
    4-subsets (own implementation, no hash dict)
  * explicit weight-8 logical operators on both Pauli sides

R4 3-mode parity: this file contains ZERO bare `assert` statements and
ZERO floating-point operations, so it behaves identically under
    python3 -I -B        (isolated, no bytecode)
    python3 -I -O -B     (optimized: asserts would be stripped; there are none)
    python3 -I -B -W error   (warnings escalated to errors)
Every check goes through check(), which exits nonzero on the first
mismatch (fail closed).

Exit code 0 iff every exact check passes.
"""

import sys
from bisect import bisect_left

# ---------------------------------------------------------------------------
# The 16 exponents. SA[r][j] / SB[r][j] are the supports of the polynomial
# entries of the 2x3 matrices A, B over R = F_2[x]/(x^21 - 1).
# ---------------------------------------------------------------------------

P = 21                 # cyclic group order
BLOCKS = 6             # 2 block rows x 3 block columns per check matrix
N = P * BLOCKS         # 126 physical qubits
NCHECKS = 2 * P        # 42 checks of each Pauli type

SA = (((17, 19), (7,), (5,)),
      ((9,), (3, 6), (8,)))

SB = (((7, 20), (10,), (3,)),
      ((15,), (1, 16), (18,)))

LOGICAL_X = (0, 1, 33, 39, 60, 85, 97, 122)
LOGICAL_Z = (0, 2, 4, 57, 62, 64, 116, 118)


def check(cond, msg):
    """Fail-closed check: prints PASS, or prints FAIL and exits 1."""
    if cond:
        print("PASS  " + msg)
    else:
        print("FAIL  " + msg)
        sys.exit(1)


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Construction of the check matrices straight from the exponents.
# Row (r, t) (block row r in {0,1}, cyclic shift t in 0..20) of H_X puts
# SA[r][j] into block column j and SB[r][j] into block column 3+j, with
# column index  P*block + (t + s) mod P.
# H_Z swaps the roles (SB in blocks 0..2, SA in blocks 3..5) and negates
# every shift: column index  P*block + (t - s) mod P   (the involution *).
# Each row is returned as a 126-bit integer mask.
# ---------------------------------------------------------------------------

def build_matrix(left, right, shift_sign):
    rows = []
    for r in range(2):
        for t in range(P):
            mask = 0
            for j in range(3):
                for s in left[r][j]:
                    mask |= 1 << (P * j + (t + shift_sign * s) % P)
                for s in right[r][j]:
                    mask |= 1 << (P * (3 + j) + (t + shift_sign * s) % P)
            rows.append(mask)
    return rows


HX = build_matrix(SA, SB, +1)   # [A(P) | B(P)]
HZ = build_matrix(SB, SA, -1)   # [B*(P) | A*(P)]


def columns_of(rows):
    """Column j as a 42-bit integer over the check rows."""
    cols = []
    for j in range(N):
        c = 0
        for i, row in enumerate(rows):
            if (row >> j) & 1:
                c |= 1 << i
        cols.append(c)
    return cols


def gf2_rank(rows):
    """Rank over F_2 via a lowest-set-bit pivot basis (own implementation).

    Invariant: every basis entry's lowest set bit is its pivot column, and
    no two basis entries share a pivot. New rows are reduced against the
    basis in increasing pivot order.
    """
    basis = []          # list of [pivot_col, row_mask], sorted by pivot
    for x in rows:
        y = x
        for entry in basis:
            if (y >> entry[0]) & 1:
                y ^= entry[1]
        if y:
            pivot = (y & -y).bit_length() - 1
            # keep reduced form: clear the new pivot from existing entries
            for entry in basis:
                if (entry[1] >> pivot) & 1:
                    entry[1] ^= y
            basis.append([pivot, y])
            basis.sort(key=lambda e: e[0])
    return len(basis)


def mask_of(indices):
    m = 0
    for i in indices:
        m |= 1 << i
    return m


# ---------------------------------------------------------------------------
# Exact distance lower bound (own implementation).
#
# A nonzero kernel word of weight w <= 7 splits into two disjoint parts of
# sizes a <= 4 and b <= 3 with equal syndrome. Therefore it suffices to show:
#   (i)  all syndromes of subsets of size <= 3 are pairwise distinct, and
#   (ii) no 4-subset syndrome equals any <=3-subset syndrome.
# Implementation: sorted list + bisection (no hash tables).
# ---------------------------------------------------------------------------

def syndromes_upto_three(cols):
    syn = [0]
    n = len(cols)
    for i in range(n):
        ci = cols[i]
        syn.append(ci)
        for j in range(i):
            s2 = ci ^ cols[j]
            syn.append(s2)
            for k in range(j):
                syn.append(s2 ^ cols[k])
    syn.sort()
    return syn


def certify_lower_bound(rows, label):
    cols = columns_of(rows)
    syn3 = syndromes_upto_three(cols)

    expected_small = 1 + N + N * (N - 1) // 2 + N * (N - 1) * (N - 2) // 6
    check(len(syn3) == expected_small == 333502,
          "%s: enumerated %d subsets of size <= 3" % (label, len(syn3)))

    distinct = all(syn3[i] != syn3[i + 1] for i in range(len(syn3) - 1))
    check(distinct,
          "%s: all %d syndromes of size <= 3 distinct (injectivity)"
          % (label, len(syn3)))

    tested = 0
    n = len(cols)
    for i in range(n):
        ci = cols[i]
        for j in range(i):
            s2 = ci ^ cols[j]
            for k in range(j):
                s3 = s2 ^ cols[k]
                for l in range(k):
                    s = s3 ^ cols[l]
                    pos = bisect_left(syn3, s)
                    if pos < len(syn3) and syn3[pos] == s:
                        check(False,
                              "%s: 4-subset syndrome collision -> kernel "
                              "word of weight <= 7 exists" % label)
                    tested += 1
    expected_four = N * (N - 1) * (N - 2) * (N - 3) // 24
    check(tested == expected_four == 10009125,
          "%s: tested all %d four-subsets, zero collisions with size <= 3"
          % (label, tested))
    check(True, "%s: no nonzero kernel word of weight <= 7 (d >= 8)" % label)


def main():
    print("independent CSS oracle: [[126, 42, 8]] from 16 exponents in C_21")

    # --- shape -----------------------------------------------------------
    check(N == 126, "n = 126 physical qubits")
    check(len(HX) == NCHECKS == 42 and len(HZ) == NCHECKS == 42,
          "H_X and H_Z each have exactly 42 rows")

    # --- CSS orthogonality + integer overlap histogram --------------------
    histogram = {}
    for x in HX:
        for z in HZ:
            ov = popcount(x & z)
            histogram[ov] = histogram.get(ov, 0) + 1
    check(all(ov % 2 == 0 for ov in histogram),
          "H_X H_Z^T = 0 (mod 2): all %d check pairs overlap evenly"
          % (len(HX) * len(HZ)))
    check(histogram.get(0, 0) == 1302 and histogram.get(2, 0) == 462
          and len(histogram) == 2,
          "integer overlap histogram {0: 1302, 2: 462}, no odd overlaps")

    # --- ranks and k -------------------------------------------------------
    rx = gf2_rank(HX)
    rz = gf2_rank(HZ)
    check(rx == 42, "rank_F2(H_X) = 42 (got %d)" % rx)
    check(rz == 42, "rank_F2(H_Z) = 42 (got %d)" % rz)
    check(N - rx - rz == 42, "k = 126 - 42 - 42 = 42 logical qubits")

    # --- weights -----------------------------------------------------------
    wx = max(popcount(r) for r in HX)
    wz = max(popcount(r) for r in HZ)
    check(wx == 8 and wz == 8
          and all(popcount(r) == 8 for r in HX + HZ),
          "max row weights (w_X, w_Z) = (8, 8); every row has weight 8")

    for rows, label in ((HX, "H_X"), (HZ, "H_Z")):
        cols = columns_of(rows)
        colw = [popcount(c) for c in cols]
        check(max(colw) == 3, "%s: max column weight q = 3" % label)
        check(colw.count(3) == 84 and colw.count(2) == 42,
              "%s: column weight distribution {3: 84, 2: 42}" % label)

    # --- exact distance lower bounds (both sides) --------------------------
    certify_lower_bound(HZ, "H_Z (certifies d_X)")
    certify_lower_bound(HX, "H_X (certifies d_Z)")

    # --- explicit weight-8 logical operators (upper bounds) ---------------
    lx = mask_of(LOGICAL_X)
    lz = mask_of(LOGICAL_Z)

    check(popcount(lx) == 8, "L_X has exact weight 8")
    check(popcount(lz) == 8, "L_Z has exact weight 8")

    check(all(popcount(z & lx) % 2 == 0 for z in HZ),
          "H_Z L_X^T = 0: L_X commutes with every Z check")
    check(all(popcount(x & lz) % 2 == 0 for x in HX),
          "H_X L_Z^T = 0: L_Z commutes with every X check")

    check(gf2_rank(HX + [lx]) == 43,
          "rank([H_X; L_X]) = 43: L_X is not an X stabilizer")
    check(gf2_rank(HZ + [lz]) == 43,
          "rank([H_Z; L_Z]) = 43: L_Z is not a Z stabilizer")

    check(popcount(lx & lz) == 1,
          "L_X . L_Z = 1 (mod 2): the two logicals anticommute")
    check(set(LOGICAL_X) & set(LOGICAL_Z) == {0},
          "L_X intersect L_Z = {0}")

    check(True, "d_X = 8 and d_Z = 8 exactly (lower bound 8, witness 8)")

    print("ORACLE VERDICT: EXACT_CERTIFIED [[126, 42, 8]] "
          "(d_X = d_Z = 8, w = 8, q = 3, k = 42)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
