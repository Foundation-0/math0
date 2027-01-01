"""Build and verify the pair-deleted 4x10 weight-8 CSS witnesses (P = 61, 127).

Convention: monomial entry A[i][j] = t^s expands to binary block row (i, r) with a
one in column j*P + (r + s) mod P.  The Z matrix is the pair-partition lift
B[i][pi(j)] = t^{h_j} A[i][j](t^{-1}), pi = pair swap.  Writes sparse check
matrices to data/code_P<P>.txt for the C++ searcher and prints exact ranks.
Standard library only; every check raises RuntimeError.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

WITNESS = {
    61: {"A": [[(2, 57), (3, 38), (4, 58), (5, 21), (6, 40), (7, 34), (8, 7), (9, 21)],
               [(0, 45), (1, 12), (4, 30), (5, 51), (6, 57), (7, 11), (8, 36), (9, 7)],
               [(0, 3), (1, 40), (2, 21), (3, 51), (6, 18), (7, 15), (8, 55), (9, 60)],
               [(0, 38), (1, 49), (2, 45), (3, 56), (4, 31), (5, 8), (8, 37), (9, 35)]],
         "h": [49, 49, 6, 6, 20, 20, 2, 2, 26, 26]},
    127: {"A": [[(2, 87), (3, 80), (4, 116), (5, 121), (6, 46), (7, 109), (8, 115), (9, 3)],
                [(0, 106), (1, 43), (4, 51), (5, 57), (6, 5), (7, 69), (8, 92), (9, 107)],
                [(0, 15), (1, 84), (2, 115), (3, 11), (6, 102), (7, 56), (8, 101), (9, 104)],
                [(0, 121), (1, 104), (2, 49), (3, 40), (4, 70), (5, 115), (8, 21), (9, 78)]],
          "h": [81, 81, 63, 63, 125, 125, 67, 67, 87, 87]},
}
NCOL = 10
PI = [c ^ 1 for c in range(NCOL)]


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def lift_z(A, h, P):
    out = []
    for row in A:
        r2 = sorted((PI[j], (h[j] - s) % P) for j, s in row)
        out.append(r2)
    return out


def expand_sparse(A, P):
    rows = []
    for row in A:
        for r in range(P):
            rows.append(sorted(j * P + (r + s) % P for j, s in row))
    return rows


def to_int(idx):
    v = 0
    for c in idx:
        v ^= 1 << c
    return v


def rank(rows):
    piv = {}
    for v in rows:
        while v:
            hb = v.bit_length() - 1
            if hb in piv:
                v ^= piv[hb]
            else:
                piv[hb] = v
                break
    return len(piv)


def build(P):
    A = WITNESS[P]["A"]
    h = WITNESS[P]["h"]
    B = lift_z(A, h, P)
    HX = expand_sparse(A, P)
    HZ = expand_sparse(B, P)
    n = NCOL * P
    xi = [to_int(r) for r in HX]
    zi = [to_int(r) for r in HZ]
    bad = sum(1 for a in xi for b in zi if (a & b).bit_count() & 1)
    check(bad == 0, "H_X H_Z^T != 0")
    colx = [0] * n
    colz = [0] * n
    for r in HX:
        for c in r:
            colx[c] += 1
    for r in HZ:
        for c in r:
            colz[c] += 1
    rx, rz = rank(xi), rank(zi)
    k = n - rx - rz
    info = {"P": P, "n": n, "k": k, "rank_HX": rx, "rank_HZ": rz,
            "row_weights_X": sorted(set(len(r) for r in HX)),
            "row_weights_Z": sorted(set(len(r) for r in HZ)),
            "col_weights_X": sorted(set(colx)), "col_weights_Z": sorted(set(colz)),
            "orthogonal": bad == 0, "A": A, "B": B, "h": h}
    with open(os.path.join(ROOT, "data", "code_P%d.txt" % P), "w") as f:
        f.write("%d %d %d %d\n" % (n, P, len(HX), len(HZ)))
        for r in HX + HZ:
            f.write(" ".join(map(str, r)) + "\n")
    return info


def main():
    out = {}
    for P in (61, 127):
        info = build(P)
        out[P] = info
        print("P=%d n=%d k=%d rank(HX)=%d rank(HZ)=%d wX=%s wZ=%s colX=%s colZ=%s orth=%s" % (
            P, info["n"], info["k"], info["rank_HX"], info["rank_HZ"], info["row_weights_X"],
            info["row_weights_Z"], info["col_weights_X"], info["col_weights_Z"], info["orthogonal"]))
    with open(os.path.join(ROOT, "results", "witness_codes.json"), "w") as f:
        json.dump(out, f, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
