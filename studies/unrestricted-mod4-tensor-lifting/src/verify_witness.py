#!/usr/bin/env python3
"""Independent replay of a flattening-rank witness E for a binary decomposition D.

Shares no code with the C++ search.  Given a .fac file (binary factors of a
<m,k,n> decomposition, valid mod 2) and the hex tensor E printed by the search:

  1. rebuild T (matrix multiplication tensor), D, and the parity defect b = (D - T)/2 mod 2;
  2. solve J_D(d) = E + b over F2 by Gaussian elimination (d = factor perturbations);
  3. form the integer tensor  sum_r (u_r + 2 du_r)(x)(v_r + 2 dv_r)(x)(w_r + 2 dw_r) + 2 E
     and check it equals T modulo 4 entry by entry;
  4. report rank_F2 of all three flattenings of E and its weight.

Exit status 0 only if every check passes.
"""
import sys


def fail(msg):
    print("FAIL:", msg)
    raise SystemExit(1)


def load_fac(path):
    with open(path) as fh:
        toks = fh.read().split()
    m, k, n, sym, _kind, rank, _den = (int(t) for t in toks[:7])
    if sym != 0:
        fail("symmetric format unsupported")
    a, b, c = m * k, k * n, m * n
    pos = 7
    us, vs, ws = [], [], []
    for _ in range(rank):
        us.append([int(t) % 2 for t in toks[pos:pos + a]]); pos += a
        vs.append([int(t) % 2 for t in toks[pos:pos + b]]); pos += b
        ws.append([int(t) % 2 for t in toks[pos:pos + c]]); pos += c
    if pos != len(toks):
        fail("trailing tokens in factor file")
    return (m, k, n), (a, b, c), us, vs, ws


def rank_f2(rows):
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in basis:
                r ^= basis[h]
            else:
                basis[h] = r
                break
    return len(basis)


def main():
    if len(sys.argv) != 3:
        fail("usage: verify_witness.py <file.fac> <witness.txt>")
    (m, k, n), (A, B, C), us, vs, ws = load_fac(sys.argv[1])
    ehex = None
    with open(sys.argv[2]) as fh:
        for line in fh:
            line = line.strip()
            if line.startswith("E_hex"):
                ehex = line.split()[3]
    if ehex is None:
        fail("no E_hex line")
    NT = A * B * C

    def ix(i, j, l):
        return (i * B + j) * C + l

    Eint = int(ehex, 16)
    E = [(Eint >> x) & 1 for x in range(NT)]
    if Eint >> NT:
        fail("E has bits beyond tensor size")
    T = [0] * NT
    for i in range(m):
        for j in range(k):
            for l in range(n):
                T[ix(i * k + j, j * n + l, i * n + l)] += 1
    R = len(us)
    D = [0] * NT
    for r in range(R):
        for i in range(A):
            if us[r][i]:
                for j in range(B):
                    if vs[r][j]:
                        for l in range(C):
                            if ws[r][l]:
                                D[ix(i, j, l)] += 1
    if any((D[x] - T[x]) % 2 for x in range(NT)):
        fail("D is not congruent to T mod 2")
    bdef = [((D[x] - T[x]) // 2) % 2 for x in range(NT)]

    # columns of J_D as bit-integers over NT positions; variable list
    cols, names = [], []
    for r in range(R):
        vw = [ix(0, j, l) for j in range(B) if vs[r][j] for l in range(C) if ws[r][l]]
        for i in range(A):
            cols.append(sum(1 << (p + i * B * C) for p in vw)); names.append((r, 0, i))
        uw = [(i, l) for i in range(A) if us[r][i] for l in range(C) if ws[r][l]]
        for j in range(B):
            cols.append(sum(1 << ix(i, j, l) for (i, l) in uw)); names.append((r, 1, j))
        uv = [(i, j) for i in range(A) if us[r][i] for j in range(B) if vs[r][j]]
        for l in range(C):
            cols.append(sum(1 << ix(i, j, l) for (i, j) in uv)); names.append((r, 2, l))
    target = 0
    for x in range(NT):
        if E[x] ^ bdef[x]:
            target |= 1 << x
    basis = {}
    for g, col in enumerate(cols):
        v, t = col, 1 << g
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h][0]; t ^= basis[h][1]
            else:
                basis[h] = (v, t)
                break
    v, t = target, 0
    while v:
        h = v.bit_length() - 1
        if h not in basis:
            fail("E + b is not in the image of J_D (E not in the coset)")
        v ^= basis[h][0]; t ^= basis[h][1]
    du = [[0] * A for _ in range(R)]
    dv = [[0] * B for _ in range(R)]
    dw = [[0] * C for _ in range(R)]
    for g in range(len(cols)):
        if (t >> g) & 1:
            r, which, i = names[g]
            (du, dv, dw)[which][r][i] = 1
    # full integer expansion modulo 4
    L = [2 * E[x] for x in range(NT)]
    for r in range(R):
        U = [us[r][i] + 2 * du[r][i] for i in range(A)]
        V = [vs[r][j] + 2 * dv[r][j] for j in range(B)]
        W = [ws[r][l] + 2 * dw[r][l] for l in range(C)]
        for i in range(A):
            if U[i]:
                for j in range(B):
                    if V[j]:
                        uv = U[i] * V[j]
                        for l in range(C):
                            if W[l]:
                                L[ix(i, j, l)] += uv * W[l]
    bad = sum(1 for x in range(NT) if (L[x] - T[x]) % 4)
    if bad:
        fail("lift identity fails at %d entries" % bad)
    f1 = [sum(E[ix(i, j, l)] << (j * C + l) for j in range(B) for l in range(C)) for i in range(A)]
    f2 = [sum(E[ix(i, j, l)] << (i * C + l) for i in range(A) for l in range(C)) for j in range(B)]
    f3 = [sum(E[ix(i, j, l)] << (i * B + j) for i in range(A) for j in range(B)) for l in range(C)]
    print("OK coset membership: E + b = J_D(d) with |d| = %d nonzero perturbation entries" % bin(t).count("1"))
    print("OK integer identity: sum_r (u+2du)(x)(v+2dv)(x)(w+2dw) + 2E == T (mod 4) at all %d entries" % NT)
    print("E weight %d  rank_F2 flatten_1/2/3 = %d %d %d" % (sum(E), rank_f2(f1), rank_f2(f2), rank_f2(f3)))
    nz = [i for i in range(A) if f1[i]]
    print("mode-1 nonzero slices:", nz)


if __name__ == "__main__":
    main()
