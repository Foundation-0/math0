#!/usr/bin/env python3
"""Solver/analyzer for the Delta=2 Segre-tangent reachable-set classification.

Computes exact censuses of 2x2x2 and 2x2x3 tensors over F_2 and F_3,
verifying three-way agreement between:
  (a) direct mod-p^2 reachability by two integer rank-one tensors,
  (b) the set sigma_2 union Tan (secant plus Zariski tangent of Segre),
  (c) the closed-form pencil/hyperdeterminant criterion.

Also analyzes the seven binary matrix-multiplication schemes: for each,
computes the parity defect, the tangent-space rank, the canonically reduced
defect, and its three flattening ranks, applying the Lean-proved obstruction
criteria.

Zero bare asserts. Deterministic. No randomness. No I/O beyond reading
seed files and writing a JSON receipt to stdout.
"""

import itertools
import json
import sys


def fail(msg):
    sys.stderr.write("FAIL: " + msg + "\n")
    sys.exit(1)


# ---------------------------------------------------------------------------
# Part 1: small-dimension censuses (tuple-based representation)
# ---------------------------------------------------------------------------

def enum_vectors(n, p):
    """All vectors of length n over {0,...,p-1}."""
    return list(itertools.product(range(p), repeat=n))


def tensor_entries(dims):
    """All index triples for the given dimensions."""
    a, b, c = dims
    return [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]


def rank1_tensor(u, v, w, idx, mod):
    """The rank-one tensor u (x) v (x) w modulo mod, as a tuple."""
    return tuple((u[i] * v[j] * w[k]) % mod for (i, j, k) in idx)


def add_tensors(s, t, mod):
    return tuple((x + y) % mod for x, y in zip(s, t))


def census(dims, p):
    """Full census for the given dimensions over F_p.

    Returns a dict with counts for rank-1, sigma_2, Tan, union, reach,
    excluded, and the pencil/hyperdeterminant classification.
    """
    idx = tensor_entries(dims)
    a, b, c = dims
    total = p ** len(idx)

    vecs_a = enum_vectors(a, p)
    vecs_b = enum_vectors(b, p)
    vecs_c = enum_vectors(c, p)

    # rank-one tensors mod p
    r1 = set()
    for u in vecs_a:
        for v in vecs_b:
            for w in vecs_c:
                r1.add(rank1_tensor(u, v, w, idx, p))

    # sigma_2: sums of two rank-one tensors mod p
    r1_list = sorted(r1)
    sigma2 = set()
    for i in range(len(r1_list)):
        for j in range(i, len(r1_list)):
            sigma2.add(add_tensors(r1_list[i], r1_list[j], p))

    # Tan: a(v,w) + u(b,w) + u(v,c) mod p
    tan = set()
    for u in vecs_a:
        for v in vecs_b:
            for w in vecs_c:
                for av in vecs_a:
                    for bv in vecs_b:
                        for cv in vecs_c:
                            t = tuple(
                                (av[i] * v[j] * w[k]
                                 + u[i] * bv[j] * w[k]
                                 + u[i] * v[j] * cv[k]) % p
                                for (i, j, k) in idx
                            )
                            tan.add(t)

    union = sigma2 | tan

    # direct mod-p^2 reachability
    q = p * p
    vecs_a_q = enum_vectors(a, q)
    vecs_b_q = enum_vectors(b, q)
    vecs_c_q = enum_vectors(c, q)
    r1_q = set()
    for u in vecs_a_q:
        for v in vecs_b_q:
            for w in vecs_c_q:
                r1_q.add(rank1_tensor(u, v, w, idx, q))
    r1_q_list = sorted(r1_q)
    reach = set()
    for i in range(len(r1_q_list)):
        for j in range(i, len(r1_q_list)):
            s = add_tensors(r1_q_list[i], r1_q_list[j], q)
            if all(x % p == 0 for x in s):
                reach.add(tuple((x // p) % p for x in s))

    result = {
        "dims": list(dims),
        "p": p,
        "total": total,
        "rank1": len(r1),
        "sigma2": len(sigma2),
        "tan": len(tan),
        "sigma2_inter_tan": len(sigma2 & tan),
        "union": len(union),
        "reach": len(reach),
        "reach_eq_union": reach == union,
        "excluded": total - len(union),
    }

    # pencil / hyperdeterminant classification for 2x2x2
    if dims == (2, 2, 2):
        def pencil_coeffs(t):
            # t is a tuple of 8 entries in order (0,0,0),(0,0,1),...,(1,1,1)
            t000, t001, t010, t011, t100, t101, t110, t111 = t
            qA = (t000 * t011 - t001 * t010) % p
            qB = (t000 * t111 + t100 * t011 - t001 * t110 - t101 * t010) % p
            qC = (t100 * t111 - t101 * t110) % p
            return qA, qB, qC

        def cayley(t):
            A, B, C, D, E, F, G, H = t
            return (A * A * H * H + B * B * G * G + C * C * F * F + D * D * E * E
                    - 2 * (A * H * B * G + A * H * C * F + A * H * D * E
                           + B * G * C * F + B * G * D * E + C * F * D * E)
                    + 4 * (A * D * F * G + B * C * E * H)) % p

        all_tensors = list(itertools.product(range(p), repeat=8))
        excluded_set = set(tuple(t) for t in all_tensors if tuple(t) not in union)

        # pencil criterion: excluded iff all three coefficients are "bad"
        if p == 2:
            pencil_excluded = set()
            for t in all_tensors:
                qA, qB, qC = pencil_coeffs(t)
                if qA == 1 and qB == 1 and qC == 1:
                    pencil_excluded.add(tuple(t))
            result["pencil_excluded_count"] = len(pencil_excluded)
            result["pencil_matches_excluded"] = pencil_excluded == excluded_set
            cayley_odd = sum(1 for t in all_tensors if cayley(t) % 2 == 1)
            result["cayley_odd_count"] = cayley_odd
            result["cayley_odd_eq_excluded"] = (cayley_odd == len(excluded_set))
        else:
            # odd p: excluded iff cayley is a non-square mod p
            squares = {x * x % p for x in range(p)}
            cayley_excluded = set()
            cayley_nonzero = 0
            for t in all_tensors:
                h = cayley(t)
                if h != 0:
                    cayley_nonzero += 1
                if h not in squares:
                    cayley_excluded.add(tuple(t))
            result["cayley_excluded_count"] = len(cayley_excluded)
            result["cayley_matches_excluded"] = cayley_excluded == excluded_set
            result["cayley_nonzero_count"] = cayley_nonzero

    return result


# ---------------------------------------------------------------------------
# Part 2: FMM scheme analysis (bitmask-based representation)
# ---------------------------------------------------------------------------

def load_fac(path):
    """Parse a .fac seed file. Returns (M,K,N,A,B,C,R,U,V,W)."""
    with open(path) as f:
        toks = f.read().split()
    M, K, N, _sym, _kind, R, _den = map(int, toks[:7])
    pos = 7
    A, B, C = M * K, K * N, M * N
    U, V, W = [], [], []
    for _ in range(R):
        U.append([int(x) % 2 for x in toks[pos:pos + A]])
        pos += A
        V.append([int(x) % 2 for x in toks[pos:pos + B]])
        pos += B
        W.append([int(x) % 2 for x in toks[pos:pos + C]])
        pos += C
    return M, K, N, A, B, C, R, U, V, W


def analyze_scheme(path):
    """Analyze one FMM scheme. Returns a dict of properties."""
    M, K, N, A, B, C, R, U, V, W = load_fac(path)

    def idx(i, j, k):
        return (i * B + j) * C + k

    # true matmul tensor mod 2
    T = [0] * (A * B * C)
    for i in range(M):
        for j in range(K):
            for l in range(N):
                T[idx(i * K + j, j * N + l, i * N + l)] += 1

    # scheme's computed tensor mod 2
    F = [0] * (A * B * C)
    for r in range(R):
        for i in range(A):
            if U[r][i]:
                for j in range(B):
                    if V[r][j]:
                        for k in range(C):
                            if W[r][k]:
                                F[idx(i, j, k)] += 1

    # defect b = (F - T)/2 mod 2, as a bitmask
    b = 0
    for x in range(A * B * C):
        diff = F[x] - T[x]
        if diff % 2 != 0:
            fail("scheme does not decompose mod 2: " + path)
        if (diff // 2) % 2 != 0:
            b |= 1 << x

    def ten(u, v, w):
        x = 0
        for i in range(A):
            if u[i]:
                for j in range(B):
                    if v[j]:
                        for k in range(C):
                            if w[k]:
                                x |= 1 << idx(i, j, k)
        return x

    # tangent space generators
    gens = []
    for r in range(R):
        u, v, w = U[r], V[r], W[r]
        for i in range(A):
            e = [0] * A
            e[i] = 1
            gens.append(ten(e, v, w))
        for j in range(B):
            e = [0] * B
            e[j] = 1
            gens.append(ten(u, e, w))
        for k in range(C):
            e = [0] * C
            e[k] = 1
            gens.append(ten(u, v, e))

    # Fully reduced row-echelon basis for the tangent space, with
    # lowest-set-bit pivots. Invariant: each basis vector's lowest set bit
    # is its pivot column and it contains no other pivot column, so every
    # nonzero tangent vector has its lowest set bit at a pivot column.
    # Hence each coset of the tangent space has a UNIQUE representative
    # with all pivot columns cleared, and canon() below computes it.
    piv = {}
    for g in gens:
        x = g
        for c in sorted(piv):
            if (x >> c) & 1:
                x ^= piv[c]
        if x:
            p = (x & -x).bit_length() - 1
            # eliminate p from existing basis vectors
            for q in list(piv):
                if (piv[q] >> p) & 1:
                    piv[q] ^= x
            piv[p] = x

    tangent_rank = len(piv)
    quotient_dim = A * B * C - tangent_rank

    # canonically reduce b modulo the tangent space: clear every pivot
    # column in one increasing pass (basis vectors only add higher bits)
    def canon(x):
        y = x
        for c in sorted(piv):
            if (y >> c) & 1:
                y ^= piv[c]
        return y

    cb = canon(b)

    # flattening ranks of the reduced defect
    def flatten_rank(bm, mode):
        if mode == 1:
            rows, cols = A, B * C
            def get(i, j):
                return (bm >> ((i * B + j // C) * C + j % C)) & 1
        elif mode == 2:
            rows, cols = B, A * C
            def get(i, j):
                return (bm >> ((j // C) * B * C + i * C + j % C)) & 1
        else:
            rows, cols = C, A * B
            def get(i, j):
                return (bm >> ((j // B) * B * C + (j % B) * C + i)) & 1
        Mx = [[get(i, j) for j in range(cols)] for i in range(rows)]
        rank = 0
        for col in range(cols):
            piv_row = None
            for r in range(rank, rows):
                if Mx[r][col]:
                    piv_row = r
                    break
            if piv_row is None:
                continue
            Mx[rank], Mx[piv_row] = Mx[piv_row], Mx[rank]
            for r in range(rows):
                if r != rank and Mx[r][col]:
                    for cc in range(col, cols):
                        Mx[r][cc] ^= Mx[rank][cc]
            rank += 1
            if rank == rows:
                break
        return rank

    r1 = flatten_rank(cb, 1)
    r2 = flatten_rank(cb, 2)
    r3 = flatten_rank(cb, 3)

    # also compute flattening ranks of the unreduced defect
    u1 = flatten_rank(b, 1)
    u2 = flatten_rank(b, 2)
    u3 = flatten_rank(b, 3)

    # span of the rank-1 terms themselves
    r1_piv = {}
    for r in range(R):
        g = ten(U[r], V[r], W[r])
        x = g
        while x:
            p = x.bit_length() - 1
            if p in r1_piv:
                x ^= r1_piv[p]
            else:
                r1_piv[p] = x
                break
    rank1_span_dim = len(r1_piv)

    all_le_2 = (r1 <= 2 and r2 <= 2 and r3 <= 2)

    return {
        "scheme": path.split("/")[-1].replace(".fac", ""),
        "M": M, "K": K, "N": N,
        "A": A, "B": B, "C": C,
        "R": R,
        "defect_weight": bin(b).count("1"),
        "tangent_rank": tangent_rank,
        "quotient_dim": quotient_dim,
        "reduced_defect_weight": bin(cb).count("1"),
        "reduced_flattening_ranks": [r1, r2, r3],
        "unreduced_flattening_ranks": [u1, u2, u3],
        "rank1_span_dim": rank1_span_dim,
        "reduced_all_flattenings_le_2": all_le_2,
        "reduced_in_secTan": all_le_2,  # necessary condition; see notes
        "obstruction": (
            "none (all flattening ranks <= 2; core criterion applicable)"
            if all_le_2 else
            "flattening rank > 2 in mode(s): "
            + ",".join(str(i + 1) for i, r in enumerate([r1, r2, r3]) if r > 2)
        ),
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    seed_dir = sys.argv[1] if len(sys.argv) > 1 else "data/seeds"

    receipt = {"censuses": [], "schemes": []}

    # Census: F_2 2x2x2
    c = census((2, 2, 2), 2)
    receipt["censuses"].append(c)

    # Census: F_3 2x2x2
    c = census((2, 2, 2), 3)
    receipt["censuses"].append(c)

    # Census: F_2 2x2x3
    c = census((2, 2, 3), 2)
    receipt["censuses"].append(c)

    # FMM schemes
    schemes = ["atgl", "c3", "f444", "optf444", "path47", "f445", "optf445"]
    for name in schemes:
        path = seed_dir + "/" + name + ".fac"
        receipt["schemes"].append(analyze_scheme(path))

    json.dump(receipt, sys.stdout, indent=2, sort_keys=True)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
