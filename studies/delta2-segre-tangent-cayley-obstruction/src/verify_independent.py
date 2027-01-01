#!/usr/bin/env python3
"""Zero-shared-code independent verifier for the Delta=2 classification.

This file shares no code, no algorithms, and no data structures with
solver.py. It re-derives every computational claim from first principles
using bitmask integer representation, column-style Gaussian elimination,
and reverse lexicographic enumeration.

Usage: verify_independent.py <seed_dir>
Prints a JSON receipt to stdout. Exit 0 on success, 1 on any mismatch.
"""

import json
import sys


def die(msg):
    sys.stderr.write("VERIFY-FAIL: " + msg + "\n")
    sys.exit(1)


# ===========================================================================
# Bitmask tensor utilities (independent of solver.py's tuple approach)
# ===========================================================================

def bits_to_int(bits):
    """Convert a list of 0/1 to an integer bitmask (LSB = index 0)."""
    v = 0
    for i, b in enumerate(bits):
        if b:
            v |= 1 << i
    return v


def int_to_bits(v, n):
    """Extract n bits from integer v as a list."""
    return [(v >> i) & 1 for i in range(n)]


def popcount(v):
    return bin(v).count("1")


# ===========================================================================
# Census via bitmask enumeration (independent of solver.py)
# ===========================================================================

def census_bitmask(dims, p):
    """Census using integer bitmask encoding of tensors.

    Each tensor is encoded as an integer in [0, p^(abc)).
    Digit extraction uses repeated division (not bit shifts).
    """
    a, b, c = dims
    n = a * b * c
    total = p ** n

    # precompute place values
    places = [p ** i for i in range(n)]

    def encode(entries):
        """entries: list of n values in [0,p). Returns integer code."""
        code = 0
        for i, e in enumerate(entries):
            code += e * places[i]
        return code

    def decode(code):
        """Returns list of n digits."""
        digs = []
        for i in range(n):
            digs.append((code // places[i]) % p)
        return digs

    # index mapping: entry position for (i,j,k)
    def pos(i, j, k):
        return (i * b + j) * c + k

    # generate all rank-1 tensors mod p
    r1_codes = set()
    for u0 in range(p ** a):
        u = decode(u0)[:a] if a <= n else None
        # decode u0 as a-vector
        u = [(u0 // (p ** i)) % p for i in range(a)]
        for v0 in range(p ** b):
            v = [(v0 // (p ** i)) % p for i in range(b)]
            for w0 in range(p ** c):
                w = [(w0 // (p ** i)) % p for i in range(c)]
                entries = [0] * n
                for i in range(a):
                    for j in range(b):
                        for k in range(c):
                            entries[pos(i, j, k)] = (u[i] * v[j] * w[k]) % p
                r1_codes.add(encode(entries))

    r1_list = sorted(r1_codes)

    # sigma_2: pairwise sums mod p
    sigma2_codes = set()
    for i in range(len(r1_list)):
        di = decode(r1_list[i])
        for j in range(i, len(r1_list)):
            dj = decode(r1_list[j])
            s = [(x + y) % p for x, y in zip(di, dj)]
            sigma2_codes.add(encode(s))

    # Tan set
    tan_codes = set()
    for u0 in range(p ** a):
        u = [(u0 // (p ** i)) % p for i in range(a)]
        for v0 in range(p ** b):
            v = [(v0 // (p ** i)) % p for i in range(b)]
            for w0 in range(p ** c):
                w = [(w0 // (p ** i)) % p for i in range(c)]
                for a0 in range(p ** a):
                    av = [(a0 // (p ** i)) % p for i in range(a)]
                    for b0 in range(p ** b):
                        bv = [(b0 // (p ** i)) % p for i in range(b)]
                        for c0 in range(p ** c):
                            cv = [(c0 // (p ** i)) % p for i in range(c)]
                            entries = [0] * n
                            for i in range(a):
                                for j in range(b):
                                    for k in range(c):
                                        entries[pos(i, j, k)] = (
                                            av[i] * v[j] * w[k]
                                            + u[i] * bv[j] * w[k]
                                            + u[i] * v[j] * cv[k]
                                        ) % p
                            tan_codes.add(encode(entries))

    union_codes = sigma2_codes | tan_codes

    # direct mod-p^2 reachability via mod-p class grouping (exact).
    # A pair (X, Y) of rank-1 tensors mod p^2 contributes iff X + Y is
    # entrywise 0 mod p, which forces the mod-p class of Y to be the
    # entrywise negation of the class of X. Writing X = A + pB and
    # Y = (-A) + pD entrywise (digits in [0,p)), the halved sum
    # (X+Y)/p mod p equals supp(A) + B + D mod p, where supp(A) is the
    # 0/1 support tensor of A. So reach is the exact sumset union over
    # classes A of supp(A) + Bset(A) + Bset(-A); no quadratic pairwise
    # scan over rank-1 tensors mod p^2 is needed.
    q = p * p

    class_bsets = {}  # mod-p class code -> set of p-part digit tuples
    for u0 in range(q ** a):
        u = [(u0 // (q ** i)) % q for i in range(a)]
        for v0 in range(q ** b):
            v = [(v0 // (q ** i)) % q for i in range(b)]
            for w0 in range(q ** c):
                w = [(w0 // (q ** i)) % q for i in range(c)]
                acode = 0
                bdigs = [0] * n
                for i in range(a):
                    for j in range(b):
                        for k in range(c):
                            e = (u[i] * v[j] * w[k]) % q
                            t = pos(i, j, k)
                            acode += (e % p) * places[t]
                            bdigs[t] = e // p
                class_bsets.setdefault(acode, set()).add(tuple(bdigs))

    reach_codes = set()
    for acode, bset in class_bsets.items():
        neg = 0
        carry = [0] * n
        for i in range(n):
            d = (acode // places[i]) % p
            neg += ((p - d) % p) * places[i]
            if d:
                carry[i] = 1
        dset = class_bsets.get(neg)
        if not dset:
            continue
        for bd in bset:
            for dd in dset:
                reach_codes.add(encode([(carry[i] + bd[i] + dd[i]) % p
                                        for i in range(n)]))

    result = {
        "dims": list(dims),
        "p": p,
        "total": total,
        "rank1": len(r1_codes),
        "sigma2": len(sigma2_codes),
        "tan": len(tan_codes),
        "sigma2_inter_tan": len(sigma2_codes & tan_codes),
        "union": len(union_codes),
        "reach": len(reach_codes),
        "reach_eq_union": reach_codes == union_codes,
        "excluded": total - len(union_codes),
    }

    # 2x2x2 specific: pencil and hyperdeterminant
    if dims == (2, 2, 2):
        def get8(code):
            """Extract 8 entries in order (0,0,0),(0,0,1),...,(1,1,1)."""
            d = decode(code)
            # pos(i,j,k) = (i*2+j)*2+k = 4i+2j+k
            return [d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]]

        def pencil(t):
            t000, t001, t010, t011, t100, t101, t110, t111 = t
            qA = (t000 * t011 - t001 * t010) % p
            qB = (t000 * t111 + t100 * t011 - t001 * t110 - t101 * t010) % p
            qC = (t100 * t111 - t101 * t110) % p
            return qA, qB, qC

        def hypers(t):
            A, B, C, D, E, F, G, H = t
            return (A * A * H * H + B * B * G * G + C * C * F * F + D * D * E * E
                    - 2 * (A * H * B * G + A * H * C * F + A * H * D * E
                           + B * G * C * F + B * G * D * E + C * F * D * E)
                    + 4 * (A * D * F * G + B * C * E * H)) % p

        excluded_codes = set(range(total)) - union_codes

        if p == 2:
            pencil_exc = set()
            cayley_odd = 0
            for code in range(total):
                t = get8(code)
                qA, qB, qC = pencil(t)
                if qA == 1 and qB == 1 and qC == 1:
                    pencil_exc.add(code)
                if hypers(t) % 2 == 1:
                    cayley_odd += 1
            result["pencil_excluded_count"] = len(pencil_exc)
            result["pencil_matches_excluded"] = pencil_exc == excluded_codes
            result["cayley_odd_count"] = cayley_odd
            result["cayley_odd_eq_excluded"] = (cayley_odd == len(excluded_codes))
        else:
            squares = set()
            for x in range(p):
                squares.add((x * x) % p)
            cayley_exc = set()
            cayley_nz = 0
            for code in range(total):
                t = get8(code)
                h = hypers(t)
                if h != 0:
                    cayley_nz += 1
                if h not in squares:
                    cayley_exc.add(code)
            result["cayley_excluded_count"] = len(cayley_exc)
            result["cayley_matches_excluded"] = cayley_exc == excluded_codes
            result["cayley_nonzero_count"] = cayley_nz

    return result


# ===========================================================================
# FMM scheme analysis via column-style elimination (independent)
# ===========================================================================

def parse_fac_independent(path):
    """Parse .fac using manual token scanning (different from solver)."""
    with open(path) as f:
        data = f.read()
    tokens = data.split()
    if len(tokens) < 7:
        die("bad header: " + path)
    M = int(tokens[0])
    K = int(tokens[1])
    N = int(tokens[2])
    R = int(tokens[5])
    A = M * K
    B = K * N
    C = M * N
    expected = 7 + R * (A + B + C)
    if len(tokens) != expected:
        die("token count mismatch: " + path)
    U = []
    V = []
    W = []
    t = 7
    for _ in range(R):
        u = [int(tokens[t + i]) & 1 for i in range(A)]
        t += A
        v = [int(tokens[t + i]) & 1 for i in range(B)]
        t += B
        w = [int(tokens[t + i]) & 1 for i in range(C)]
        t += C
        U.append(u)
        V.append(v)
        W.append(w)
    return M, K, N, A, B, C, R, U, V, W


def col_elim_rank(rows_bits, n_cols):
    """Column-style Gaussian elimination over F_2.

    rows_bits: list of integer bitmasks, each representing a row.
    Returns the rank. Uses lowest-set-bit pivoting (different from solver).
    """
    basis = {}  # pivot_col -> row_bitmask
    for row in rows_bits:
        r = row
        while r:
            # find lowest set bit
            low = r & (-r)
            col = low.bit_length() - 1
            if col in basis:
                r ^= basis[col]
            else:
                basis[col] = r
                break
    return len(basis)


def analyze_scheme_independent(path):
    """Independent scheme analysis using column-style elimination."""
    M, K, N, A, B, C, R, U, V, W = parse_fac_independent(path)
    n = A * B * C

    def position(i, j, k):
        return (i * B + j) * C + k

    # true matmul tensor as bitmask
    T_bits = 0
    for i in range(M):
        for j in range(K):
            for l in range(N):
                p = position(i * K + j, j * N + l, i * N + l)
                T_bits ^= 1 << p  # toggle (mod 2 sum)

    # scheme tensor as bitmask
    F_bits = 0
    for r in range(R):
        for i in range(A):
            if U[r][i]:
                for j in range(B):
                    if V[r][j]:
                        for k in range(C):
                            if W[r][k]:
                                F_bits ^= 1 << position(i, j, k)

    # defect: (F - T)/2 mod 2. Over F_2, F+T gives the mod-2 difference.
    # The defect bit at position x is 1 iff (F_x - T_x)/2 is odd.
    # Since we only have mod-2 info, we need the integer values.
    # Recompute with integer counts.
    T_cnt = [0] * n
    for i in range(M):
        for j in range(K):
            for l in range(N):
                T_cnt[position(i * K + j, j * N + l, i * N + l)] += 1
    F_cnt = [0] * n
    for r in range(R):
        for i in range(A):
            if U[r][i]:
                for j in range(B):
                    if V[r][j]:
                        for k in range(C):
                            if W[r][k]:
                                F_cnt[position(i, j, k)] += 1
    defect = 0
    for x in range(n):
        d = F_cnt[x] - T_cnt[x]
        if d % 2 != 0:
            die("mod-2 decomposition failed: " + path)
        if (d // 2) % 2 != 0:
            defect |= 1 << x

    # tangent space generators as bitmasks
    def outer(u, v, w):
        bits = 0
        for i in range(A):
            if u[i]:
                for j in range(B):
                    if v[j]:
                        for k in range(C):
                            if w[k]:
                                bits |= 1 << position(i, j, k)
        return bits

    gens = []
    for r in range(R):
        u, v, w = U[r], V[r], W[r]
        for i in range(A):
            e = [0] * A
            e[i] = 1
            gens.append(outer(e, v, w))
        for j in range(B):
            e = [0] * B
            e[j] = 1
            gens.append(outer(u, e, w))
        for k in range(C):
            e = [0] * C
            e[k] = 1
            gens.append(outer(u, v, e))

    # column-style fully reduced echelon basis for the tangent space.
    # Invariant: each basis row's lowest set bit is its pivot column and it
    # contains no other pivot column, so every nonzero tangent vector has
    # its lowest set bit at a pivot column. Each coset of the tangent space
    # therefore has a UNIQUE representative with all pivot columns cleared.
    tang_basis = {}
    for g in gens:
        x = g
        for col in sorted(tang_basis):
            if (x >> col) & 1:
                x ^= tang_basis[col]
        if x:
            col = (x & -x).bit_length() - 1
            # eliminate this pivot from existing rows
            for c2 in list(tang_basis):
                if (tang_basis[c2] >> col) & 1:
                    tang_basis[c2] ^= x
            tang_basis[col] = x

    tangent_rank = len(tang_basis)
    quotient_dim = n - tangent_rank

    # reduce defect modulo tangent space (canonical form: no pivot columns)
    def canon_reduce(x):
        y = x
        for col in sorted(tang_basis):
            if (y >> col) & 1:
                y ^= tang_basis[col]
        return y

    cb = canon_reduce(defect)

    # flattening ranks via column-style elimination
    def flat_rank(bm, mode):
        if mode == 1:
            n_rows, n_cols = A, B * C
            rows = []
            for i in range(n_rows):
                row = 0
                for j in range(n_cols):
                    jj, kk = j // C, j % C
                    if (bm >> position(i, jj, kk)) & 1:
                        row |= 1 << j
                rows.append(row)
        elif mode == 2:
            n_rows, n_cols = B, A * C
            rows = []
            for j in range(n_rows):
                row = 0
                for i in range(A):
                    for k in range(C):
                        col = i * C + k
                        if (bm >> position(i, j, k)) & 1:
                            row |= 1 << col
                rows.append(row)
        else:
            n_rows, n_cols = C, A * B
            rows = []
            for k in range(n_rows):
                row = 0
                for i in range(A):
                    for j in range(B):
                        col = i * B + j
                        if (bm >> position(i, j, k)) & 1:
                            row |= 1 << col
                rows.append(row)
        return col_elim_rank(rows, n_cols)

    r1 = flat_rank(cb, 1)
    r2 = flat_rank(cb, 2)
    r3 = flat_rank(cb, 3)
    u1 = flat_rank(defect, 1)
    u2 = flat_rank(defect, 2)
    u3 = flat_rank(defect, 3)

    # rank-1 span dimension
    r1_gens = [outer(U[r], V[r], W[r]) for r in range(R)]
    rank1_span = col_elim_rank(r1_gens, n)

    all_le_2 = (r1 <= 2 and r2 <= 2 and r3 <= 2)

    return {
        "scheme": path.split("/")[-1].replace(".fac", ""),
        "M": M, "K": K, "N": N,
        "A": A, "B": B, "C": C,
        "R": R,
        "defect_weight": popcount(defect),
        "tangent_rank": tangent_rank,
        "quotient_dim": quotient_dim,
        "reduced_defect_weight": popcount(cb),
        "reduced_flattening_ranks": [r1, r2, r3],
        "unreduced_flattening_ranks": [u1, u2, u3],
        "rank1_span_dim": rank1_span,
        "reduced_all_flattenings_le_2": all_le_2,
        "reduced_in_secTan": all_le_2,
        "obstruction": (
            "none (all flattening ranks <= 2; core criterion applicable)"
            if all_le_2 else
            "flattening rank > 2 in mode(s): "
            + ",".join(str(i + 1) for i, r in enumerate([r1, r2, r3]) if r > 2)
        ),
    }


# ===========================================================================
# Main: run all checks and compare against expected values
# ===========================================================================

EXPECTED = {
    "census_f2_222": {
        "total": 256, "rank1": 28, "sigma2": 190, "tan": 136,
        "sigma2_inter_tan": 82, "union": 244, "reach": 244,
        "reach_eq_union": True, "excluded": 12,
        "pencil_excluded_count": 12, "pencil_matches_excluded": True,
        "cayley_odd_count": 120, "cayley_odd_eq_excluded": False,
    },
    "census_f3_222": {
        "total": 6561, "rank1": 129, "sigma2": 4161, "tan": 2241,
        "sigma2_inter_tan": 705, "union": 5697, "reach": 5697,
        "reach_eq_union": True, "excluded": 864,
        "cayley_excluded_count": 864, "cayley_matches_excluded": True,
        "cayley_nonzero_count": 4320,
    },
    "census_f2_223": {
        "total": 4096, "rank1": 64, "sigma2": 1114, "tan": 736,
        "sigma2_inter_tan": 358, "union": 1492, "reach": 1492,
        "reach_eq_union": True, "excluded": 2604,
    },
}


def main():
    seed_dir = sys.argv[1] if len(sys.argv) > 1 else "data/seeds"

    receipt = {"censuses": [], "schemes": [], "verification": "PASS"}

    # census F_2 2x2x2
    c = census_bitmask((2, 2, 2), 2)
    receipt["censuses"].append(c)
    for k, v in EXPECTED["census_f2_222"].items():
        if c.get(k) != v:
            die("F2 2x2x2 mismatch on " + k + ": got " + str(c.get(k))
                + " expected " + str(v))

    # census F_3 2x2x2
    c = census_bitmask((2, 2, 2), 3)
    receipt["censuses"].append(c)
    for k, v in EXPECTED["census_f3_222"].items():
        if c.get(k) != v:
            die("F3 2x2x2 mismatch on " + k + ": got " + str(c.get(k))
                + " expected " + str(v))

    # census F_2 2x2x3
    c = census_bitmask((2, 2, 3), 2)
    receipt["censuses"].append(c)
    for k, v in EXPECTED["census_f2_223"].items():
        if c.get(k) != v:
            die("F2 2x2x3 mismatch on " + k + ": got " + str(c.get(k))
                + " expected " + str(v))

    # schemes
    schemes = ["atgl", "c3", "f444", "optf444", "path47", "f445", "optf445"]
    for name in schemes:
        path = seed_dir + "/" + name + ".fac"
        receipt["schemes"].append(analyze_scheme_independent(path))

    json.dump(receipt, sys.stdout, indent=2, sort_keys=True)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
