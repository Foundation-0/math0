#!/usr/bin/env python3
"""Exact R4 finite checks for the width-3 triad and chirality wall.
The wall-nullity checks compare the proposed dimension formula for N=4..10;
these finite checks do not prove a general invariant-space dimension theorem.

Stdlib only. Integer and Fraction arithmetic. No bare asserts.
"""

import sys
from fractions import Fraction
from math import gcd


def fail(msg):
    raise AssertionError(msg)


def mod6_dim(n):
    return (8, 2, 3, 7, 3, 2)[n % 6]


def predicted_dim(n):
    g = gcd(n, 3)
    p2 = gcd(n, 2)
    return g * (g + 1) // 2 + p2


def triad(n, a, b, u, k):
    return u[(k + a) % n] * u[(k + b) % n] - u[(k - a) % n] * u[(k - b) % n]


def energy_raw(n, a, b, u):
    total = 0
    for k in range(n):
        total += u[k] * triad(n, a, b, u, k)
    return total


def spike(n, a, b):
    return [1 if i in (0, a, b) else 0 for i in range(n)]


def sym_index(n):
    idx = {}
    t = 0
    for i in range(n):
        for j in range(i, n):
            idx[(i, j)] = t
            t += 1
    return idx


def sym_dim(n):
    return n * (n + 1) // 2


def pair_key(i, j):
    return (i, j) if i <= j else (j, i)


def charge_rows(n):
    g = gcd(n, 3)
    rows = []
    for r in range(g):
        for s in range(r, g):
            row = {}
            for i in range(n):
                for j in range(n):
                    ir, js = i % g, j % g
                    hit = (ir == r and js == s) or (ir == s and js == r)
                    if hit:
                        row[pair_key(i, j)] = row.get(pair_key(i, j), 0) + 1
            # pair_key counted twice for i!=j when both orders hit; store the symmetric entry once
            # The reconstruction uses H_ij = 1 on each ordered hit of an unordered pair.
            # Rebuild directly on unordered pairs.
            rows.append((r, s))
    return rows


def charge_hess(n, r, s):
    g = gcd(n, 3)
    h = {}
    for i in range(n):
        for j in range(i, n):
            ir, jr = i % g, j % g
            if (ir == r and jr == s) or (ir == s and jr == r):
                h[pair_key(i, j)] = 1
    return h


def parity_hess(n, par):
    h = {}
    for i in range(n):
        if i % 2 == par:
            h[(i, i)] = 1
    return h


def energy_hess(n):
    return {(i, i): 1 for i in range(n)}


def basis_hessians(n):
    g = gcd(n, 3)
    p2 = gcd(n, 2)
    out = []
    for r in range(g):
        for s in range(r, g):
            out.append(charge_hess(n, r, s))
    if p2 == 1:
        out.append(energy_hess(n))
    else:
        out.append(parity_hess(n, 0))
        out.append(parity_hess(n, 1))
    return out


def cubic_image(n, hess):
    """Monomial image of sum_{i,j} H_ij u_i (P u)_j. Keys are sorted multiplicity triples."""
    image = {}

    def add(coeff, idxs):
        if coeff == 0:
            return
        key = tuple(sorted(idxs))
        image[key] = image.get(key, 0) + coeff
        if image[key] == 0:
            del image[key]

    for i in range(n):
        for j in range(n):
            hij = hess.get(pair_key(i, j), 0)
            if hij == 0:
                continue
            add(hij, (i, (j + 1) % n, (j + 2) % n))
            add(-hij, (i, (j - 2) % n, (j - 1) % n))
    return image


def rank_rows(rows, width):
    """Exact rank of integer rows over Q. Each row is a dict column -> int."""
    mat = [[Fraction(row.get(c, 0)) for c in range(width)] for row in rows]
    rank = 0
    row_i = 0
    for col in range(width):
        if row_i >= len(mat):
            break
        pivot = None
        for i in range(row_i, len(mat)):
            if mat[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        mat[row_i], mat[pivot] = mat[pivot], mat[row_i]
        scale = mat[row_i][col]
        mat[row_i] = [v / scale for v in mat[row_i]]
        for i in range(len(mat)):
            if i != row_i and mat[i][col] != 0:
                factor = mat[i][col]
                mat[i] = [a - factor * b for a, b in zip(mat[i], mat[row_i])]
        row_i += 1
        rank += 1
    return rank


def hess_vector(n, hess, index):
    vec = {}
    for (i, j), col in index.items():
        vec[col] = hess.get((i, j), 0)
    return vec


def wall_rows(n, index):
    rows = []

    def add_eq(terms):
        row = {}
        for (i, j), coeff in terms:
            col = index[pair_key(i % n, j % n)]
            row[col] = row.get(col, 0) + coeff
        if any(v != 0 for v in row.values()):
            rows.append(row)

    for p in range(n):
        add_eq([((p, (p - 1) % n), 1), ((p, (p + 2) % n), -1)])
        add_eq([((p, (p + 1) % n), 1), ((p, (p - 2) % n), -1)])
        add_eq([
            ((p, p), 1),
            (((p + 2) % n, (p + 2) % n), -1),
            (((p - 1) % n, (p + 2) % n), 1),
            ((p, (p + 3) % n), -1),
        ])
        window = {(p - 1) % n, p, (p + 1) % n, (p + 2) % n}
        for j in range(n):
            if j not in window:
                add_eq([(((p - 1) % n, j), 1), (((p + 2) % n, j), -1)])
    return rows


def require_mod6():
    table = (8, 2, 3, 7, 3, 2)
    for n in range(0, 61):
        if predicted_dim(n) != mod6_dim(n):
            fail("mod6 mismatch N=%d pred=%d table=%d" % (n, predicted_dim(n), mod6_dim(n)))
        if mod6_dim(n) != table[n % 6]:
            fail("table drift N=%d" % n)
    certified = {
        4: 3, 5: 2, 6: 8, 7: 2, 8: 3, 9: 7, 11: 2, 12: 8, 15: 7, 16: 3, 21: 7, 30: 8,
    }
    for n, dim in certified.items():
        if predicted_dim(n) != dim:
            fail("certified length N=%d" % n)


def require_chirality():
    for n in range(4, 10):
        for a in range(1, n):
            for b in range(1, n):
                if a == b or a + b == n:
                    continue
                rigid = b == (2 * a) % n or a == (2 * b) % n
                got = energy_raw(n, a, b, spike(n, a, b))
                if rigid:
                    if got != 0:
                        fail("rigid pair broke N=%d a=%d b=%d spike=%d" % (n, a, b, got))
                    # Shift the backward leg by the doubled step. Swapping (a,b) covers a=2b.
                    pa, pb, step = (a, b, b) if b == (2 * a) % n else (b, a, a)
                    forward = sorted(
                        tuple(sorted((k, (k + pa) % n, (k + pb) % n))) for k in range(n)
                    )
                    backward = []
                    for k in range(n):
                        j = (k + step) % n
                        backward.append(tuple(sorted((
                            j,
                            (j + (n - pa)) % n,
                            (j + (n - pb)) % n,
                        ))))
                    if forward != sorted(backward):
                        fail("double-leg mismatch N=%d a=%d b=%d" % (n, a, b))
                else:
                    if got != 1:
                        fail("off-wall spike N=%d a=%d b=%d got=%d" % (n, a, b, got))
    if energy_raw(6, 1, 3, spike(6, 1, 3)) != 1:
        fail("minimal counterexample N=6")
    if energy_raw(7, 1, 3, spike(7, 1, 3)) != 1:
        fail("counterexample N=7")
    for n, a, b in ((4, 1, 2), (5, 1, 3)):
        if energy_raw(n, a, b, spike(n, a, b)) != 0:
            fail("small rigid pair N=%d" % n)


def weight_raw(n, w, u):
    total = 0
    for k in range(n):
        pk = (
            w[(k + 1) % n] * u[(k + 1) % n] * u[(k + 2) % n]
            - w[(k - 2) % n] * u[(k - 2) % n] * u[(k - 1) % n]
        )
        total += u[k] * pk
    return total


def weight_telescope(n, w, u):
    total = 0
    for j in range(n):
        total += (w[(j + 1) % n] - w[j]) * u[j] * u[(j + 1) % n] * u[(j + 2) % n]
    return total


def require_weights():
    for n in range(4, 11):
        for shift in range(n):
            u = [(i + 1) * (i - shift + 3) for i in range(n)]
            w = [(2 * i + 1) * ((i + shift) % 5 + 1) for i in range(n)]
            if weight_raw(n, w, u) != weight_telescope(n, w, u):
                fail("weight telescope N=%d shift=%d" % (n, shift))
            const = [5 for _ in range(n)]
            if weight_raw(n, const, u) != 0:
                fail("constant weight N=%d" % n)
        # Symbolic identity: coefficient of each w_t * monomial.
        left = {}
        right = {}

        def add(bucket, wt, idxs, coeff):
            key = (wt, tuple(sorted(idxs)))
            bucket[key] = bucket.get(key, 0) + coeff
            if bucket[key] == 0:
                del bucket[key]

        for k in range(n):
            add(left, (k + 1) % n, (k, (k + 1) % n, (k + 2) % n), 1)
            add(left, (k - 2) % n, (k, (k - 2) % n, (k - 1) % n), -1)
            add(right, (k + 1) % n, (k, (k + 1) % n, (k + 2) % n), 1)
            add(right, k, (k, (k + 1) % n, (k + 2) % n), -1)
        if left != right:
            fail("symbolic weight identity N=%d" % n)
    point = {
        5: {"alt": 88, "ramp": 140},
        6: {"alt": -240, "ramp": 360},
    }
    for n, kinds in point.items():
        u = [i + 1 for i in range(n)]
        for kind, expected in kinds.items():
            if kind == "alt":
                w = [1 if i % 2 == 0 else 3 for i in range(n)]
            else:
                w = [i + 1 for i in range(n)]
            got = 2 * weight_raw(n, w, u)
            if got != expected:
                fail("weighted break N=%d %s got=%d expected=%d" % (n, kind, got, expected))
            if got == 0:
                fail("weighted break vanished")


def require_basis_and_walls():
    for n in range(4, 11):
        forms = basis_hessians(n)
        if len(forms) != predicted_dim(n):
            fail("basis count N=%d got=%d" % (n, len(forms)))
        index = sym_index(n)
        vecs = [hess_vector(n, h, index) for h in forms]
        if rank_rows(vecs, sym_dim(n)) != predicted_dim(n):
            fail("basis rank N=%d" % n)
        for h in forms:
            if cubic_image(n, h):
                fail("basis form not invariant N=%d" % n)
        walls = wall_rows(n, index)
        rank = rank_rows(walls, sym_dim(n))
        nullity = sym_dim(n) - rank
        if nullity != predicted_dim(n):
            fail("wall nullity N=%d got=%d want=%d" % (n, nullity, predicted_dim(n)))
        # Distance-2 pairing misses (R1).
        decoy = {}
        for i in range(n):
            j = (i + 2) % n
            decoy[pair_key(i, j)] = 1
        if not cubic_image(n, decoy):
            fail("distance-2 decoy invariant N=%d" % n)


def require_adjacent_witnesses():
    expected = {11: -176, 12: -216, 15: -360, 16: -416, 21: -756}
    for n, want in expected.items():
        u = [i + 1 for i in range(n)]
        # Derivative of sum_i u_i u_{i+1} along P.
        total = 0
        for k in range(n):
            pk = u[(k + 1) % n] * u[(k + 2) % n] - u[(k - 2) % n] * u[(k - 1) % n]
            total += pk * (u[(k + 1) % n] + u[(k - 1) % n])
        if total != want:
            fail("adjacent witness N=%d got=%d" % (n, total))
        if energy_raw(n, 1, 2, u) != 0:
            fail("energy moved on the ramp N=%d" % n)


def require_n3_and_separation():
    for k in range(3):
        # On every 0-1-2 pattern the two legs agree, so P is the zero field.
        for mask in range(27):
            u = [(mask // (3 ** i)) % 3 for i in range(3)]
            if triad(3, 1, 2, u, k) != 0:
                fail("N=3 field not zero")
    if predicted_dim(3) != 7 or sym_dim(3) != 6:
        fail("N=3 boundary arithmetic")
    for n in (4, 5, 6, 7, 8, 9, 12):
        u = [0 for _ in range(n)]
        u[0] = 1
        u[3] = -1
        g = gcd(n, 3)
        for r in range(g):
            charge = sum(u[i] for i in range(n) if i % g == r)
            if charge != 0:
                fail("separation charge N=%d r=%d" % (n, r))
        if sum(v * v for v in u) != 2:
            fail("separation energy N=%d" % n)


def main():
    require_mod6()
    require_chirality()
    require_weights()
    require_basis_and_walls()
    require_adjacent_witnesses()
    require_n3_and_separation()
    lines = [
        "W3_TRIAD_RIGIDITY width3_chirality_mod6",
        "mod6_table 8 2 3 7 3 2",
        "certified_dims 4:3 5:2 6:8 7:2 8:3 9:7 11:2 12:8 15:7 16:3 21:7 30:8",
        "chirality_wall nondeg N=4..9 spike 0 iff b=2a or a=2b",
        "minimal_break N=6 (1,3) spike:1",
        "counterexample N=7 (1,3) spike:1",
        "small_rigid N=4 all N=5 all",
        "weight_telescope N=4..10 symbolic",
        "weighted_break N=5 alt:88 ramp:140 N=6 alt:-240 ramp:360",
        "basis_sound_independent_wall_nullity N=4..10",
        "adjacent_witness N=11:-176 N=12:-216 N=15:-360 N=16:-416 N=21:-756",
        "n3_boundary excluded naive:7 ambient:6 field:0",
        "separation u0=1 u3=-1 charges:0 energy:2",
        "status PASS",
    ]
    sys.stdout.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        sys.stderr.write("FAIL %s\n" % exc)
        sys.exit(1)
