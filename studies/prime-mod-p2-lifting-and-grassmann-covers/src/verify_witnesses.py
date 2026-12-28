#!/usr/bin/env python3
"""Independent zero-shared-code replayer for Grassmannian dual-cover witnesses.

For each witness file in results/ this script:
  1. Parses the corresponding .fac seed tensor from data/seeds/.
  2. Rebuilds the matrix-multiplication tensor T and the binary scheme D
     as integer entry-count tensors, verifies D == T (mod 2) entrywise,
     and computes the defect b = (D - T)/2 (mod 2).
  3. Builds the F2 tangent space im J of D (all first-order perturbation
     directions e_i (x) v_r (x) w_r, u_r (x) e_j (x) w_r, u_r (x) v_r (x) e_k)
     as a reduced row-echelon basis over F2.
  4. Parses the witness (mode, p1, p2, E_hex) and checks:
       (a) every mode-i fiber of E lies in span(p1, p2) over F2;
       (b) the mode-i flattening of E has F2 rank <= 2;
       (c) E + b lies in im J (the F2 affine-perturbation equation),
           i.e. there exist F2 coefficients on the tangent directions
           whose sum equals E + b.

Zero shared code with the C++ search tool: all linear algebra here is
pure-Python integer-bitmask Gaussian elimination written from scratch.
Zero bare asserts: every check is an explicit conditional with sys.exit(1).
"""

import sys
import os


def fail(msg):
    sys.stderr.write("FAIL: " + msg + "\n")
    sys.exit(1)


def parse_fac(path):
    """Parse a .fac seed file. Returns (Mm,Kk,Nn,R,DA,DB,DC,FU,FV,FW)."""
    with open(path, "r") as f:
        tokens = f.read().split()
    vals = [int(t) for t in tokens]
    if len(vals) < 7:
        fail("fac header too short: " + path)
    Mm, Kk, Nn, sym, kind, R, den = vals[0:7]
    if sym != 0:
        fail("fac sym != 0: " + path)
    DA = Mm * Kk
    DB = Kk * Nn
    DC = Mm * Nn
    need = 7 + R * (DA + DB + DC)
    if len(vals) < need:
        fail("fac body too short: " + path)
    idx = 7
    FU = []
    FV = []
    FW = []
    for _ in range(R):
        FU.append([v % 2 for v in vals[idx:idx + DA]])
        idx += DA
        FV.append([v % 2 for v in vals[idx:idx + DB]])
        idx += DB
        FW.append([v % 2 for v in vals[idx:idx + DC]])
        idx += DC
    return Mm, Kk, Nn, R, DA, DB, DC, FU, FV, FW


def tidx(i, j, k, DB, DC):
    return (i * DB + j) * DC + k


def build_defect(Mm, Kk, Nn, R, DA, DB, DC, FU, FV, FW):
    """Build T and D as integer count tensors, verify D == T (mod 2),
    return (b, NT) where b is the F2 defect (D-T)/2 mod 2 as a Python int."""
    NT = DA * DB * DC
    cnt = [0] * NT
    # subtract the matrix-multiplication tensor T
    for i in range(Mm):
        for j in range(Kk):
            for l in range(Nn):
                cnt[tidx(i * Kk + j, j * Nn + l, i * Nn + l, DB, DC)] -= 1
    # add the binary scheme D = sum_r u_r (x) v_r (x) w_r
    for r in range(R):
        fu = FU[r]
        fv = FV[r]
        fw = FW[r]
        for i in range(DA):
            if fu[i]:
                base = i * DB * DC
                for j in range(DB):
                    if fv[j]:
                        base2 = base + j * DC
                        for k in range(DC):
                            if fw[k]:
                                cnt[base2 + k] += 1
    b = 0
    for x in range(NT):
        c = cnt[x]
        if c % 2 != 0:
            fail("seed is not a mod-2 scheme at index %d" % x)
        if (c // 2) % 2 != 0:
            b |= 1 << x
    return b, NT


def build_tangent_rref(R, DA, DB, DC, FU, FV, FW):
    """Build the F2 tangent space im J as a reduced row-echelon basis.

    Returns a dict {pivot_bit: row_int} in proper RREF: each pivot row has
    its pivot bit set and every other pivot bit clear.
    """
    pivots = {}
    pivot_list = []  # kept in increasing pivot order

    def add_row(v):
        w = v
        # reduce by existing pivots, lowest set bit first
        while w:
            low = w & -w
            c = low.bit_length() - 1
            if c in pivots:
                w ^= pivots[c]
            else:
                # back-clear column c from all existing pivot rows
                for c2 in pivot_list:
                    if (pivots[c2] >> c) & 1:
                        pivots[c2] ^= w
                pivots[c] = w
                pivot_list.append(c)
                pivot_list.sort()
                return
        # w reduced to zero: dependent row, skip

    for r in range(R):
        fu = FU[r]
        fv = FV[r]
        fw = FW[r]
        # direction: perturb u_r at position i  -->  e_i (x) v_r (x) w_r
        for i in range(DA):
            v = 0
            base = i * DB * DC
            for j in range(DB):
                if fv[j]:
                    base2 = base + j * DC
                    for k in range(DC):
                        if fw[k]:
                            v |= 1 << (base2 + k)
            if v:
                add_row(v)
        # direction: perturb v_r at position j  -->  u_r (x) e_j (x) w_r
        for j in range(DB):
            v = 0
            for i in range(DA):
                if fu[i]:
                    base = i * DB * DC + j * DC
                    for k in range(DC):
                        if fw[k]:
                            v |= 1 << (base + k)
            if v:
                add_row(v)
        # direction: perturb w_r at position k  -->  u_r (x) v_r (x) e_k
        for k in range(DC):
            v = 0
            for i in range(DA):
                if fu[i]:
                    base = i * DB * DC + k
                    for j in range(DB):
                        if fv[j]:
                            v |= 1 << (base + j * DC)
            if v:
                add_row(v)
    return pivots, pivot_list


def in_span(w, pivots, pivot_list):
    """Reduce w against the RREF; return True iff w is in the span."""
    for c in pivot_list:
        if (w >> c) & 1:
            w ^= pivots[c]
    return w == 0


def posof(mode, p, m, DB, DC):
    """Map (mode-position p, rest-position m) to a flat tensor index."""
    if mode == 1:
        return tidx(p, m // DC, m % DC, DB, DC)
    if mode == 2:
        return tidx(m // DC, p, m % DC, DB, DC)
    return tidx(m // DB, m % DB, p, DB, DC)


def flatten_rank(E, mode, DIM, REST, DB, DC):
    """F2 rank of the mode-i flattening of E (a DIM x REST matrix)."""
    rows = []
    for a in range(DIM):
        row = 0
        for m in range(REST):
            if (E >> posof(mode, a, m, DB, DC)) & 1:
                row |= 1 << m
        rows.append(row)
    # Gaussian elimination on the DIM rows
    piv = {}
    for v in rows:
        w = v
        while w:
            low = w & -w
            c = low.bit_length() - 1
            if c in piv:
                w ^= piv[c]
            else:
                piv[c] = w
                break
    return len(piv)


def parse_witness(path):
    """Parse a witness file. Returns (mode, p1, p2, E_int, nwt)."""
    with open(path, "r") as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    if len(lines) < 2:
        fail("witness file too short: " + path)
    head = lines[0].split()
    # expected: witness mode <m> p1=<p1> p2=<p2> feasible 1
    if len(head) < 7 or head[0] != "witness" or head[1] != "mode":
        fail("bad witness header: " + path)
    mode = int(head[2])
    p1 = int(head[3].split("=")[1])
    p2 = int(head[4].split("=")[1])
    if head[5] != "feasible":
        fail("bad witness header token: " + path)
    feasible = int(head[6])
    if feasible != 1:
        fail("witness not feasible: " + path)
    hexline = lines[1].split()
    # expected: E_hex <mode> 2 <hex...>
    if len(hexline) < 4 or hexline[0] != "E_hex":
        fail("bad E_hex line: " + path)
    if int(hexline[1]) != mode:
        fail("E_hex mode mismatch: " + path)
    if int(hexline[2]) != 2:
        fail("E_hex rank field != 2: " + path)
    hexstr = hexline[3]
    nwt = len(hexstr) // 16
    # words are printed big-endian (word NWT-1 first); bit x of the tensor
    # is bit (x % 64) of word (x // 64).
    E = 0
    for wi in range(nwt):
        word = int(hexstr[wi * 16:(wi + 1) * 16], 16)
        # word index from the end: printed order is w = NWT-1 .. 0
        actual_w = nwt - 1 - wi
        E |= word << (actual_w * 64)
    return mode, p1, p2, E, nwt


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(here)  # deliverable/
    seeds_dir = os.path.join(root, "data", "seeds")
    results_dir = os.path.join(root, "results")

    # map witness-file prefix -> seed name
    cases = [
        ("f444_mode3_witness.txt", "f444"),
        ("path47_mode2_witness_132_8320.txt", "path47"),
        ("path47_mode2_witness_768_183.txt", "path47"),
        ("atgl_mode3_witness_8224_32779.txt", "atgl"),
        ("c3_mode1_witness_3590_57504.txt", "c3"),
        ("c3_mode1_witness_3598_57512.txt", "c3"),
        ("c3_mode1_witness_3654_57568.txt", "c3"),
    ]

    # cache per-seed computed data
    seed_cache = {}

    total = 0
    passed = 0
    for wname, seed in cases:
        wpath = os.path.join(results_dir, wname)
        if not os.path.exists(wpath):
            fail("missing witness file: " + wname)
        total += 1

        if seed not in seed_cache:
            fpath = os.path.join(seeds_dir, seed + ".fac")
            Mm, Kk, Nn, R, DA, DB, DC, FU, FV, FW = parse_fac(fpath)
            b, NT = build_defect(Mm, Kk, Nn, R, DA, DB, DC, FU, FV, FW)
            pivots, pivot_list = build_tangent_rref(R, DA, DB, DC, FU, FV, FW)
            seed_cache[seed] = (Mm, Kk, Nn, R, DA, DB, DC, b, NT,
                                pivots, pivot_list)
        (Mm, Kk, Nn, R, DA, DB, DC, b, NT,
         pivots, pivot_list) = seed_cache[seed]

        mode, p1, p2, E, nwt = parse_witness(wpath)

        if mode < 1 or mode > 3:
            fail("bad mode %d in %s" % (mode, wname))
        DIM = DA if mode == 1 else (DB if mode == 2 else DC)
        REST = NT // DIM
        if DIM != 16:
            fail("DIM != 16 for %s" % wname)
        if p1 >= (1 << DIM) or p2 >= (1 << DIM) or p1 == 0 or p2 == 0:
            fail("bad p1/p2 in %s" % wname)
        if p1 == p2:
            fail("p1 == p2 in %s" % wname)
        if E >= (1 << NT):
            fail("E too large in %s" % wname)

        # (a) every mode-i fiber of E lies in span(p1, p2)
        span_set = {0, p1, p2, p1 ^ p2}
        fiber_ok = True
        for m in range(REST):
            fib = 0
            for a in range(DIM):
                if (E >> posof(mode, a, m, DB, DC)) & 1:
                    fib |= 1 << a
            if fib not in span_set:
                fiber_ok = False
                break
        if not fiber_ok:
            fail("fiber outside span(p1,p2) in %s" % wname)

        # (b) mode-i flattening rank <= 2
        rk = flatten_rank(E, mode, DIM, REST, DB, DC)
        if rk > 2:
            fail("flattening rank %d > 2 in %s" % (rk, wname))

        # (c) E + b lies in im J (F2 affine-perturbation equation)
        if not in_span(E ^ b, pivots, pivot_list):
            fail("E + b not in im J in %s" % wname)

        passed += 1
        sys.stdout.write(
            "OK %s seed=%s mode=%d p1=%d p2=%d flat_rank=%d fiber_span=yes "
            "affine_eq=yes\n" % (wname, seed, mode, p1, p2, rk))

    sys.stdout.write("witness_replay: %d/%d witnesses verified\n" % (passed, total))
    if passed != total:
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main()
