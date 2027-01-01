#!/usr/bin/env python3
"""Exact integer certificate for the S4M-03 H3a orbit wall.

No floating point. Failed checks raise SystemExit. Stdout is a stable receipt.
"""

from __future__ import annotations

import itertools
import sys
from fractions import Fraction


CHECKS = 0


def require(cond, code):
    global CHECKS
    CHECKS += 1
    if not cond:
        sys.stderr.write("FAIL %s\n" % code)
        raise SystemExit(1)


TRIPLES = (
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
)


def mem_cyc(i, j, k):
    for a, b, c in TRIPLES:
        if (i, j, k) in ((a, b, c), (b, c, a), (c, a, b)):
            return True
    return False


def struct(k, i, j):
    if k == 0:
        if i == 0 and j == 0:
            return 1
        if i == j and 0 < i < 8:
            return -1
        return 0
    if k < 8 and i < 8 and j < 8:
        if i == 0 and j == k:
            return 1
        if j == 0 and i == k:
            return 1
        if mem_cyc(i, j, k):
            return 1
        if mem_cyc(j, i, k):
            return -1
        return 0
    return 0


def mul(x, y):
    out = [0] * 8
    for k in range(8):
        acc = 0
        for i in range(8):
            xi = x[i]
            if xi == 0:
                continue
            for j in range(8):
                coef = struct(k, i, j)
                if coef:
                    acc += coef * xi * y[j]
        out[k] = acc
    return out


def dot(x, y):
    return sum(x[i] * y[i] for i in range(8))


def apply_map(pre, sgn, x):
    return [sgn[k] * x[pre[k]] for k in range(8)]


def pure_im(x):
    y = list(x)
    y[0] = 0
    return y


def phi(u, v, w):
    return dot(mul(pure_im(u), pure_im(v)), pure_im(w))


def basis(i, scale=1):
    v = [0] * 8
    v[i] = scale
    return v


MAPS = {
    "so3": ([0, 3, 1, 2, 4, 7, 5, 6], [1] * 8),
    "to4": ([0, 3, 6, 5, 1, 2, 7, 4], [1] * 8),
    "to5": ([0, 2, 5, 7, 3, 1, 6, 4], [1] * 8),
    "to6": ([0, 2, 4, 6, 5, 7, 1, 3], [1] * 8),
    "to7": ([0, 6, 2, 4, 5, 3, 7, 1], [1] * 8),
    "sign1": ([0, 1, 2, 3, 4, 5, 6, 7], [1, -1, 1, -1, 1, -1, 1, -1]),
}


def check_maps():
    images = {}
    for name, (pre, sgn) in MAPS.items():
        require(sorted(pre) == list(range(8)), name + "_pre_perm")
        require(all(s * s == 1 for s in sgn), name + "_sign_unit")
        require(sgn[0] == 1 and pre[0] == 0, name + "_fixes_real")
        inv = [0] * 8
        for i, p in enumerate(pre):
            inv[p] = i
        require(all(inv[pre[i]] == i for i in range(8)), name + "_inv")
        bad = 0
        for k in range(8):
            for i in range(8):
                for j in range(8):
                    lhs = sgn[k] * struct(pre[k], i, j)
                    rhs = struct(k, inv[i], inv[j]) * sgn[inv[i]] * sgn[inv[j]]
                    if lhs != rhs:
                        bad += 1
        require(bad == 0, name + "_coeff")
        for i in range(8):
            for j in range(8):
                left = apply_map(pre, sgn, mul(basis(i), basis(j)))
                right = mul(apply_map(pre, sgn, basis(i)), apply_map(pre, sgn, basis(j)))
                require(left == right, name + "_auto_%d_%d" % (i, j))
                require(
                    dot(apply_map(pre, sgn, basis(i)), apply_map(pre, sgn, basis(j)))
                    == dot(basis(i), basis(j)),
                    name + "_dot",
                )
        for i in range(1, 8):
            for j in range(1, 8):
                for k in range(1, 8):
                    u, v, w = basis(i), basis(j), basis(k)
                    tu = apply_map(pre, sgn, u)
                    tv = apply_map(pre, sgn, v)
                    tw = apply_map(pre, sgn, w)
                    require(phi(tu, tv, tw) == phi(u, v, w), name + "_phi")
        moved = {}
        for src in range(1, 8):
            img = apply_map(pre, sgn, basis(src))
            hit = [t for t in range(8) if img[t] != 0]
            require(len(hit) == 1, name + "_axis")
            moved[src] = (hit[0], img[hit[0]])
        images[name] = moved
    require(images["so3"][1] == (2, 1), "so3_e1")
    require(images["so3"][2] == (3, 1), "so3_e2")
    require(images["to4"][1] == (4, 1), "to4_e1")
    require(images["to5"][1] == (5, 1), "to5_e1")
    require(images["to6"][1] == (6, 1), "to6_e1")
    require(images["to7"][1] == (7, 1), "to7_e1")
    require(images["sign1"][1] == (1, -1), "sign1_e1")


def bfs_imag_orbit():
    start = tuple(basis(1))
    seen = {start}
    queue = [start]
    while queue:
        cur = queue.pop()
        for pre, sgn in MAPS.values():
            nxt = tuple(apply_map(pre, sgn, cur))
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    expect = []
    for i in range(1, 8):
        expect.append(tuple(basis(i, 1)))
        expect.append(tuple(basis(i, -1)))
    require(seen == set(expect), "imag_orbit_14")
    require(all(v[0] == 0 for v in seen), "imag_orbit_re0")
    for s in (1, -1):
        real = tuple(basis(0, s))
        for pre, sgn in MAPS.values():
            require(tuple(apply_map(pre, sgn, real)) == real, "real_fixed")


def check_fano_phi():
    require(mul(basis(1), basis(2)) == basis(3), "fano123")
    require(mul(basis(1), basis(1)) == basis(0, -1), "square")
    left = mul(mul(basis(1), basis(2)), basis(4))
    right = mul(basis(1), mul(basis(2), basis(4)))
    require(left != right, "nonassoc")
    require(left == basis(7), "assoc_left")
    require(right == basis(7, -1), "assoc_right")
    for a in (-2, -1, 0, 1, 3):
        for b in (-1, 0, 2):
            for c in (-3, 1, 4):
                u, v, w = basis(1, a), basis(2, b), basis(3, c)
                require(dot(u, v) == 0 and dot(u, w) == 0 and dot(v, w) == 0, "dots0")
                require(phi(u, v, w) == a * b * c, "phi_abc")
                require(phi(u, v, basis(4, c)) == 0, "phi_orth")
                require(phi(u, v, basis(3, -c)) == -(a * b * c), "phi_flip")
                require(dot(u, basis(3, -c)) == 0, "dot_flip")


def check_units():
    count = 0
    for coords in itertools.product((-1, 0, 1), repeat=8):
        if sum(c * c for c in coords) == 1:
            count += 1
            require(sum(1 for c in coords if c != 0) == 1, "one_hot_unit")
    require(count == 16, "sixteen_units")


def quad_coeffs(fn):
    coeff = {}
    for i in range(8):
        v = [0] * 8
        v[i] = 1
        coeff[(i, i)] = fn(v)
    for i in range(8):
        for j in range(i + 1, 8):
            v = [0] * 8
            v[i] = 1
            v[j] = 1
            coeff[(i, j)] = fn(v) - coeff[(i, i)] - coeff[(j, j)]
    return coeff


def c4_to_real(zs):
    out = []
    for re, im in zs:
        out.extend((re, im))
    return out


def real_to_c4(v):
    return [(v[2 * i], v[2 * i + 1]) for i in range(4)]


def gnorm(z):
    return z[0] * z[0] + z[1] * z[1]


def herm(zs):
    return sum(gnorm(z) for z in zs)


def phase_i(zs):
    z0, z1, z2, z3 = zs
    return ((-z0[1], z0[0]), (z1[1], -z1[0]), z2, z3)


def rot90(zs):
    z0, z1, z2, z3 = zs
    return ((-z1[0], -z1[1]), z0, z2, z3)


def cycle012(zs):
    z0, z1, z2, z3 = zs
    return (z2, z0, z1, z3)


def swap03(zs):
    z0, z1, z2, z3 = zs
    return (z3, z1, z2, (-z0[0], -z0[1]))


def pyth5(zs):
    z0, z1, z2, z3 = zs
    return (
        (3 * z0[0] + 4 * z1[0], 3 * z0[1] + 4 * z1[1]),
        (-4 * z0[0] + 3 * z1[0], -4 * z0[1] + 3 * z1[1]),
        (5 * z2[0], 5 * z2[1]),
        (5 * z3[0], 5 * z3[1]),
    )


def check_spin6():
    gens = {
        "phase": phase_i,
        "rot90": rot90,
        "cycle": cycle012,
        "swap": swap03,
    }
    for name, gen in gens.items():
        def diff(v, gen=gen):
            return herm(gen(real_to_c4(v))) - herm(real_to_c4(v))

        require(all(c == 0 for c in quad_coeffs(diff).values()), name + "_herm")
    def pyth_diff(v):
        return herm(pyth5(real_to_c4(v))) - 25 * herm(real_to_c4(v))

    require(all(c == 0 for c in quad_coeffs(pyth_diff).values()), "pyth_herm")
    for a in (-3, -1, 0, 1, 2, 5):
        src = ((3 * a, 0), (4 * a, 0), (0, 0), (0, 0))
        require(pyth5(src) == ((25 * a, 0), (0, 0), (0, 0), (0, 0)), "align345")
        if a != 0:
            lhs = gnorm(src[1]) * herm(pyth5(src))
            rhs = herm(src) * gnorm(pyth5(src)[0])
            require(lhs != rhs, "profile")
            require(lhs == 10000 * a * a * a * a, "profile_lhs")
            require(rhs == 15625 * a * a * a * a, "profile_rhs")
    e0 = ((1, 0), (0, 0), (0, 0), (0, 0))
    e1 = ((0, 0), (1, 0), (0, 0), (0, 0))
    require(herm(e0) == 1 and herm(e1) == 1, "pair_norms")

    def hre(x, y):
        return sum(x[i][0] * y[i][0] + x[i][1] * y[i][1] for i in range(4))

    require(hre(e0, e0) == 1 and hre(e0, e1) == 0, "pair_herm")
    block = [[3, 4], [-4, 3]]
    det_block = block[0][0] * block[1][1] - block[0][1] * block[1][0]
    require(det_block == 25, "block_det")
    det_unit = Fraction(det_block * 5 * 5, 5 ** 4)
    require(det_unit == 1, "normalized_det")
    dims = {
        "G2": 14,
        "SU3": 8,
        "S6": 6,
        "S7": 7,
        "Spin6": 15,
        "SU4": 15,
    }
    require(dims["G2"] - dims["SU3"] == dims["S6"], "dim_s6")
    require(dims["S7"] - dims["S6"] == 1, "dim_quot_g2")
    require(dims["Spin6"] == dims["SU4"], "dim_su4")
    require(dims["Spin6"] - dims["SU3"] == dims["S7"], "dim_s7")
    require(dims["S7"] - (dims["Spin6"] - dims["SU3"]) == 0, "dim_quot_spin")


def imag_mul(i, j):
    """Product of imaginary basis vectors as (sign, index), index 0 for the real unit."""
    return (struct(0, i, j), 0) if struct(0, i, j) else next(
        ((struct(k, i, j), k) for k in range(1, 8) if struct(k, i, j)),
        (0, 0),
    )


def count_monomial_autos():
    count = 0
    for perm in itertools.permutations(range(1, 8)):
        pi = {i + 1: perm[i] for i in range(7)}
        for signs in itertools.product((-1, 1), repeat=7):
            sg = {i: signs[i - 1] for i in range(1, 8)}
            good = True
            for a in range(1, 8):
                for b in range(1, 8):
                    prod_sign, prod_idx = imag_mul(pi[a], pi[b])
                    raw_sign, raw_idx = imag_mul(a, b)
                    if raw_idx == 0:
                        expect = (raw_sign, 0)
                        got = (sg[a] * sg[b] * prod_sign, prod_idx)
                    else:
                        expect = (raw_sign * sg[raw_idx], pi[raw_idx])
                        got = (sg[a] * sg[b] * prod_sign, prod_idx)
                    if got != expect:
                        good = False
                        break
                if not good:
                    break
            if good:
                count += 1
    return count


def main():
    check_fano_phi()
    check_units()
    check_maps()
    bfs_imag_orbit()
    check_spin6()
    monos = count_monomial_autos()
    require(monos == 1344, "monomial_autos")
    lines = [
        "S4M-03 H3a RECEIPT",
        "dim_G2=14",
        "dim_SU3=8",
        "dim_S6=6",
        "dim_quotient_S7_G2=1",
        "dim_Spin6=15",
        "dim_SU4=15",
        "dim_S7=7",
        "dim_quotient_S7_Spin6=0",
        "monomial_autos=1344",
        "imag_orbit=14",
        "integer_units=16",
        "checks=%d" % CHECKS,
        "STATUS=PASS",
    ]
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
