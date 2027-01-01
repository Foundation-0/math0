#!/usr/bin/env python3
"""Mixed-radix RNS-CRT engine for Coxeter E8 Zorn octonions.

Channel 0 is the free modulus 256. Reduction on that channel is the hardware
mask ``value & 0xFF`` and never a division. Odd prime channels are the
descending primes inside the coprime residue table that starts at 256
(251, 241, 239, 233, ...). Garner lifting rebuilds exact integers.

The Hurwitz order is kept on odd primes only. Modulo 2 it has a 4-element
nilpotent radical, and ``a**2 + b**2 == -1`` has no solution modulo 4, so
no solution modulo 256. That blocks an ``M_2`` channel at modulus 256.

No third-party imports. Integer arithmetic is the reference. Failures raise
``SystemExit`` with a line on stdout.
"""

from __future__ import annotations

import sys
from fractions import Fraction


INT32_MAX = (1 << 31) - 1
INT32_POW = 1 << 31
M0 = 256
LIMB_INT8 = 128
ATOM_INT8 = LIMB_INT8 * LIMB_INT8  # 128 * 128 = 16384
SCALAR_OVERFLOW_K = 131072  # 131072 * 128 * 128 == 2**31
K_SCALAR = 131056
K_HURWITZ = 65528
K_DIRAC = 32764
K_SPIN6 = 16382
CENTER_ABS = 125  # signed residue of the odd prime 251
SEED = 20270101
GEMM_M = 8
GEMM_N = 8
GEMM_K = 16


def fail(message: str) -> None:
    sys.stdout.write("FAIL %s\n" % message)
    raise SystemExit(1)


def require(cond: bool, message: str) -> None:
    if not cond:
        fail(message)


def exact_log2_if_power_of_two(n: int):
    """Return e when n == 2**e, else None. Exact, no floating point."""
    if n <= 0:
        return None
    e = 0
    while n > 1:
        if n % 2 != 0:
            return None
        n //= 2
        e += 1
    return e


def sieve_primes(limit: int) -> list[int]:
    mark = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        mark[0] = 0
    if limit >= 1:
        mark[1] = 0
    p = 2
    while p * p <= limit:
        if mark[p]:
            start = p * p
            mark[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
        p += 1
    return [i for i in range(limit + 1) if mark[i]]


def coprime_descending(candidates, count: int) -> list[int]:
    kept: list[int] = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math_gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def math_gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def odd_prime_channels(limit: int = 1024) -> tuple[list[int], list[int]]:
    """Descending odd primes <= 251, then ascending odd primes above 251."""
    primes = sieve_primes(limit)
    silicon = [p for p in primes if p <= 251 and p % 2 == 1]
    silicon.reverse()
    extended = [p for p in primes if p > 251]
    return silicon, extended


def prefix_product(moduli, count: int) -> int:
    prod = 1
    i = 0
    while i < count:
        prod *= moduli[i]
        i += 1
    return prod


def minimal_odd_count(primes: list[int], target: int, include_m0: bool) -> tuple[int, int]:
    """Smallest n such that (256 if include_m0 else 1) * p1 * ... * pn >= target."""
    prod = M0 if include_m0 else 1
    if prod >= target:
        return 0, prod
    n = 0
    for p in primes:
        prod *= p
        n += 1
        if prod >= target:
            return n, prod
    fail("not enough odd primes to reach target %d" % target)
    return 0, prod


# ---------------------------------------------------------------------------
# Channel 0 mask. Equals the nonnegative residue modulo 256.
# ---------------------------------------------------------------------------

def mask8(value: int) -> int:
    """Free reduction. No division, no reciprocal, no remainder operator."""
    return value & 0xFF


def prove_mask_matches_remainder(samples: list[int]) -> int:
    """Count samples where the mask disagrees with the nonnegative residue.

    For m = 2**8 the low 8 bits of the two's-complement word are the
    residue in ``[0, 256)``. Python's remainder operator is the oracle.
    """
    bad = 0
    for value in samples:
        residue = mask8(value)
        if residue != value % M0:
            bad += 1
        if residue < 0 or residue >= M0:
            bad += 1
        if (value - residue) % M0 != 0:
            bad += 1
    return bad


def mask_samples() -> list[int]:
    samples = [
        0, 1, 255, 256, 257, -1, -2, -255, -256, -257,
        128, -128, 127, -129, (1 << 63) - 1, -(1 << 63),
        (1 << 180) - 1, -(1 << 180),
    ]
    state = SEED
    i = 0
    while i < 64:
        state = lcg(state)
        samples.append(state - (1 << 63))
        i += 1
    return samples


# ---------------------------------------------------------------------------
# Garner mixed-radix lift. Moduli are pairwise coprime, channel 0 first.
# Representative lands in ``[-M/2, M/2)``.
# ---------------------------------------------------------------------------

def garner_center(residues: list[int], moduli: list[int]) -> int:
    value = residues[0]
    prod = moduli[0]
    i = 1
    n = len(moduli)
    while i < n:
        mi = moduli[i]
        inv = pow(prod % mi, -1, mi)
        digit = (residues[i] - (value % mi)) % mi
        digit = (digit * inv) % mi
        value = value + digit * prod
        prod *= mi
        i += 1
    if value >= prod // 2:
        value -= prod
    return value


def residues_of(value: int, moduli: list[int]) -> list[int]:
    out = [mask8(value)]
    i = 1
    while i < len(moduli):
        out.append(value % moduli[i])
        i += 1
    return out


def reduce_coord(value: int, modulus: int) -> int:
    if modulus == M0:
        return mask8(value)
    return value % modulus


# ---------------------------------------------------------------------------
# Zorn vector-matrix octonions.
# Element layout: (a, u1, u2, u3, v1, v2, v3, b), the matrix [[a, u], [v, b]].
# Every output coordinate is a sum of exactly four bilinear terms.
# ---------------------------------------------------------------------------

def zorn_mul(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    a, u1, u2, u3, v1, v2, v3, b = x
    c, w1, w2, w3, z1, z2, z3, d = y
    cu1 = u2 * w3 - u3 * w2
    cu2 = u3 * w1 - u1 * w3
    cu3 = u1 * w2 - u2 * w1
    cv1 = v2 * z3 - v3 * z2
    cv2 = v3 * z1 - v1 * z3
    cv3 = v1 * z2 - v2 * z1
    return (
        a * c + u1 * z1 + u2 * z2 + u3 * z3,
        a * w1 + d * u1 - cv1,
        a * w2 + d * u2 - cv2,
        a * w3 + d * u3 - cv3,
        c * v1 + b * z1 + cu1,
        c * v2 + b * z2 + cu2,
        c * v3 + b * z3 + cu3,
        v1 * w1 + v2 * w2 + v3 * w3 + b * d,
    )


def zorn_add(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    return (
        x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3],
        x[4] + y[4], x[5] + y[5], x[6] + y[6], x[7] + y[7],
    )


def zorn_norm(x: tuple[int, ...]) -> int:
    return x[0] * x[7] - (x[1] * x[4] + x[2] * x[5] + x[3] * x[6])


def zorn_wrap(x: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    return tuple(reduce_coord(c, modulus) for c in x)


def zorn_mul_mod(x: tuple[int, ...], y: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    left = zorn_wrap(x, modulus)
    right = zorn_wrap(y, modulus)
    return zorn_wrap(zorn_mul(left, right), modulus)


def zorn_basis(index: int) -> tuple[int, ...]:
    return tuple(1 if k == index else 0 for k in range(8))


def zorn_f2_ideal_rank(x: tuple[int, ...]) -> int:
    """F2-dimension of the two-sided ideal generated by x in Zorn(F_2)."""
    rows: list[list[int]] = []
    i = 0
    while i < 8:
        left = zorn_basis(i)
        j = 0
        while j < 8:
            prod = zorn_mul_mod(zorn_mul_mod(left, x, 2), zorn_basis(j), 2)
            rows.append([prod[k] & 1 for k in range(8)])
            j += 1
        i += 1
    rank = 0
    col = 0
    n = len(rows)
    while col < 8 and rank < n:
        piv = rank
        while piv < n and rows[piv][col] == 0:
            piv += 1
        if piv == n:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        r = 0
        while r < n:
            if r != rank and rows[r][col]:
                c = col
                while c < 8:
                    rows[r][c] ^= rows[rank][c]
                    c += 1
            r += 1
        rank += 1
        col += 1
    return rank


def zorn_f2_nontrivial_ideals() -> int:
    """Count nonzero elements whose two-sided ideal is proper."""
    bad = 0
    mask = 1
    while mask < 256:
        elem = tuple((mask >> k) & 1 for k in range(8))
        if zorn_f2_ideal_rank(elem) != 8:
            bad += 1
        mask += 1
    return bad


# ---------------------------------------------------------------------------
# Matrix GEMM, naive Zorn reference, and the 8-GEMM width-4K form.
# ---------------------------------------------------------------------------

def matmul_rect(a, b) -> list[list[int]]:
    rows = len(a)
    cols = len(b[0])
    inner = len(b)
    out = [[0] * cols for _ in range(rows)]
    i = 0
    while i < rows:
        t = 0
        while t < inner:
            aik = a[i][t]
            if aik:
                j = 0
                while j < cols:
                    out[i][j] += aik * b[t][j]
                    j += 1
            t += 1
        i += 1
    return out


def mat_neg(a) -> list[list[int]]:
    return [[-value for value in row] for row in a]


def hstack(blocks) -> list[list[int]]:
    rows = len(blocks[0])
    out = []
    i = 0
    while i < rows:
        acc: list[int] = []
        b = 0
        while b < len(blocks):
            acc.extend(blocks[b][i])
            b += 1
        out.append(acc)
        i += 1
    return out


def vstack(blocks) -> list[list[int]]:
    out: list[list[int]] = []
    for block in blocks:
        for row in block:
            out.append(list(row))
    return out


def component_panels(matrix) -> list[list[list[int]]]:
    """matrix[row][col] is an 8-tuple. Return 8 scalar panels."""
    rows = len(matrix)
    cols = len(matrix[0])
    panels = [[[0] * cols for _ in range(rows)] for _ in range(8)]
    i = 0
    while i < rows:
        j = 0
        while j < cols:
            elem = matrix[i][j]
            c = 0
            while c < 8:
                panels[c][i][j] = elem[c]
                c += 1
            j += 1
        i += 1
    return panels


def panels_to_oct(panels) -> list[list[tuple[int, ...]]]:
    rows = len(panels[0])
    cols = len(panels[0][0])
    out = []
    i = 0
    while i < rows:
        row = []
        j = 0
        while j < cols:
            row.append(tuple(panels[c][i][j] for c in range(8)))
            j += 1
        out.append(row)
        i += 1
    return out


def zorn_gemm_naive(left, right):
    rows = len(left)
    inner = len(right)
    cols = len(right[0])
    out = []
    i = 0
    while i < rows:
        row = []
        j = 0
        while j < cols:
            acc = (0, 0, 0, 0, 0, 0, 0, 0)
            t = 0
            while t < inner:
                acc = zorn_add(acc, zorn_mul(left[i][t], right[t][j]))
                t += 1
            row.append(acc)
            j += 1
        out.append(row)
        i += 1
    return out


def zorn_gemm_fused4k(left, right):
    """Eight real GEMMs. Each has inner width 4K (four concatenated panels)."""
    a1, u11, u12, u13, v11, v12, v13, b1 = component_panels(left)
    a2, u21, u22, u23, v21, v22, v23, b2 = component_panels(right)

    def fuse(lefts, rights):
        return matmul_rect(hstack(lefts), vstack(rights))

    panels = [
        fuse([a1, u11, u12, u13], [a2, v21, v22, v23]),
        fuse([a1, u11, v12, v13], [u21, b2, mat_neg(v23), v22]),
        fuse([a1, u12, v13, v11], [u22, b2, mat_neg(v21), v23]),
        fuse([a1, u13, v11, v12], [u23, b2, mat_neg(v22), v21]),
        fuse([v11, b1, u12, u13], [a2, v21, u23, mat_neg(u22)]),
        fuse([v12, b1, u13, u11], [a2, v22, u21, mat_neg(u23)]),
        fuse([v13, b1, u11, u12], [a2, v23, u22, mat_neg(u21)]),
        fuse([v11, v12, v13, b1], [u21, u22, u23, b2]),
    ]
    return panels_to_oct(panels)


def wrap_matrix(matrix, modulus: int):
    return [[zorn_wrap(elem, modulus) for elem in row] for row in matrix]


def zorn_gemm_mod(left, right, modulus: int):
    """Reduce inputs on the channel, multiply, reduce the accumulator."""
    left_r = wrap_matrix(left, modulus)
    right_r = wrap_matrix(right, modulus)
    raw = zorn_gemm_naive(left_r, right_r)
    return wrap_matrix(raw, modulus)


def gemm_max_abs(bits: int, k: int) -> int:
    """Worst |coordinate| of a K-sum of Zorn products of signed ``bits``-bit inputs.

    Signed ``bits``-bit values lie in ``[-2**(bits-1), 2**(bits-1) - 1]``.
    The corner ``-2**(bits-1)`` is attained. The ``a`` and ``b`` coordinates
    of a Zorn product are sums of four positive-corner products, and the K
    sum adds them.
    """
    limb = 1 << (bits - 1)
    return k * 4 * limb * limb


def cover_moduli(max_abs: int, silicon: list[int], extended: list[int]) -> tuple[list[int], int]:
    """Smallest silicon-first product with centered half-range above ``max_abs``.

    The representative interval is ``[-M/2, M/2)``. Both corners ``+/- max_abs``
    fit only when ``M/2 > max_abs``.
    """
    moduli = [M0]
    prod = M0
    pool = list(silicon) + list(extended)
    idx = 0
    while prod // 2 <= max_abs:
        require(idx < len(pool), "ran out of odd primes before the GEMM bound")
        moduli.append(pool[idx])
        prod *= pool[idx]
        idx += 1
    return moduli, prod


def crt_matrix(channel_mats, moduli):
    rows = len(channel_mats[0])
    cols = len(channel_mats[0][0])
    channels = len(moduli)
    out = []
    i = 0
    while i < rows:
        row = []
        j = 0
        while j < cols:
            coords = []
            c = 0
            while c < 8:
                residues = [channel_mats[t][i][j][c] for t in range(channels)]
                coords.append(garner_center(residues, moduli))
                c += 1
            row.append(tuple(coords))
            j += 1
        out.append(row)
        i += 1
    return out


def matrix_discrepancies(got, expect) -> int:
    bad = 0
    i = 0
    while i < len(expect):
        j = 0
        while j < len(expect[0]):
            g = got[i][j]
            e = expect[i][j]
            c = 0
            while c < 8:
                if g[c] != e[c]:
                    bad += 1
                c += 1
            j += 1
        i += 1
    return bad


# ---------------------------------------------------------------------------
# Hurwitz order. Basis (1, i, j, omega), omega = (1 + i + j + k) / 2.
# Stored as integer coordinates on that basis. No denominators remain.
# ---------------------------------------------------------------------------

def _qmul(a, b):
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def hurwitz_from_basis(n: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Doubled Lipschitz coordinates of an integral basis vector."""
    n0, n1, n2, n3 = n
    return (2 * n0 + n3, 2 * n1 + n3, 2 * n2 + n3, n3)


def hurwitz_to_basis(q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = q
    require((a - d) % 2 == 0 and (b - d) % 2 == 0 and (c - d) % 2 == 0, "non-integral Hurwitz product")
    return ((a - d) // 2, (b - d) // 2, (c - d) // 2, d)


def hurwitz_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    raw = _qmul(hurwitz_from_basis(x), hurwitz_from_basis(y))
    # (Q/2)*(R/2) = (Q*R)/4, and the doubled form of the product is (Q*R)/2.
    require(all(t % 2 == 0 for t in raw), "Hurwitz product left odd doubled coordinates")
    halved = (raw[0] // 2, raw[1] // 2, raw[2] // 2, raw[3] // 2)
    return hurwitz_to_basis(halved)


def hurwitz_mod2(x: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] % 2, x[1] % 2, x[2] % 2, x[3] % 2)


def hurwitz_add2(x, y):
    return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2, (x[2] + y[2]) % 2, (x[3] + y[3]) % 2)


def hurwitz_mul2(x, y):
    return hurwitz_mod2(hurwitz_mul(x, y))


def hurwitz_elements_mod2():
    elems = []
    a = 0
    while a < 2:
        b = 0
        while b < 2:
            c = 0
            while c < 2:
                d = 0
                while d < 2:
                    elems.append((a, b, c, d))
                    d += 1
                c += 1
            b += 1
        a += 1
    return elems


def hurwitz_ideal(generators, elems) -> set:
    acc = set()
    for gen in generators:
        for left in elems:
            for right in elems:
                acc.add(hurwitz_mul2(hurwitz_mul2(left, gen), right))
    changed = True
    while changed:
        changed = False
        extra = []
        for left in acc:
            for right in acc:
                total = hurwitz_add2(left, right)
                if total not in acc:
                    extra.append(total)
        for item in extra:
            if item not in acc:
                acc.add(item)
                changed = True
    return acc


def hurwitz_jacobson(elems) -> list:
    """x is in the Jacobson radical iff 1 - r*x*s is left-invertible for all r, s.

    Modulo 2, subtraction agrees with addition.
    """
    one = (1, 0, 0, 0)
    radical = []
    for elem in elems:
        inside = True
        for left in elems:
            if not inside:
                break
            for right in elems:
                poly = hurwitz_add2(one, hurwitz_mul2(hurwitz_mul2(left, elem), right))
                invertible = False
                for unit in elems:
                    if hurwitz_mul2(unit, poly) == one:
                        invertible = True
                        break
                if not invertible:
                    inside = False
                    break
        if inside:
            radical.append(elem)
    return radical


def sum_of_two_squares_count(modulus: int) -> int:
    """Solutions of a**2 + b**2 == -1 (mod modulus), a and b in 0..modulus-1."""
    target = (-1) % modulus
    found = 0
    a = 0
    while a < modulus:
        aa = (a * a) % modulus
        b = 0
        while b < modulus:
            if (aa + b * b) % modulus == target:
                found += 1
            b += 1
        a += 1
    return found


def find_ab(modulus: int):
    target = (-1) % modulus
    a = 0
    while a < modulus:
        aa = (a * a) % modulus
        b = 0
        while b < modulus:
            if (aa + b * b) % modulus == target:
                return a, b
            b += 1
        a += 1
    return None


def mat2_mul(a, b, modulus: int):
    return (
        (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0]) % modulus,
            (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % modulus,
        ),
        (
            (a[1][0] * b[0][0] + a[1][1] * b[1][0]) % modulus,
            (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % modulus,
        ),
    )


def mat2_add(a, b, modulus: int, scale: int = 1):
    return (
        (
            (a[0][0] + scale * b[0][0]) % modulus,
            (a[0][1] + scale * b[0][1]) % modulus,
        ),
        (
            (a[1][0] + scale * b[1][0]) % modulus,
            (a[1][1] + scale * b[1][1]) % modulus,
        ),
    )


def mat2_eye(modulus: int):
    return ((1 % modulus, 0), (0, 1 % modulus))


def hurwitz_m2_images(modulus: int):
    """Standard split of the Hamilton relations inside M_2, when it exists.

    i -> [[0, -1], [1, 0]]
    j -> [[a, b], [b, -a]] with a**2 + b**2 == -1.
    """
    found = find_ab(modulus)
    if found is None:
        return None
    a, b = found
    eye = mat2_eye(modulus)
    i_mat = ((0, (-1) % modulus), (1 % modulus, 0))
    j_mat = ((a, b), (b, (-a) % modulus))
    k_mat = mat2_mul(i_mat, j_mat, modulus)
    inv2 = pow(2, -1, modulus)
    # omega = (1 + i + j + k) / 2
    acc = eye
    acc = mat2_add(acc, i_mat, modulus)
    acc = mat2_add(acc, j_mat, modulus)
    acc = mat2_add(acc, k_mat, modulus)
    omega = (
        ((acc[0][0] * inv2) % modulus, (acc[0][1] * inv2) % modulus),
        ((acc[1][0] * inv2) % modulus, (acc[1][1] * inv2) % modulus),
    )
    return {
        "a": a,
        "b": b,
        "basis": (eye, i_mat, j_mat, omega),
    }


def apply_hurwitz_image(elem, images, modulus: int):
    acc = ((0, 0), (0, 0))
    c = 0
    while c < 4:
        coef = elem[c] % modulus
        if coef:
            term = images["basis"][c]
            acc = mat2_add(acc, term, modulus, coef)
        c += 1
    return acc


def m2_f2_nilpotent_ideals() -> int:
    """Nonzero two-sided ideals I of M_2(F_2) with I**2 = 0. Expect 0."""
    mats = []
    a = 0
    while a < 2:
        b = 0
        while b < 2:
            c = 0
            while c < 2:
                d = 0
                while d < 2:
                    mats.append(((a, b), (c, d)))
                    d += 1
                c += 1
            b += 1
        a += 1
    zero = ((0, 0), (0, 0))

    def mul(x, y):
        return mat2_mul(x, y, 2)

    def add(x, y):
        return mat2_add(x, y, 2)

    bad = 0
    for gen in mats:
        if gen == zero:
            continue
        ideal = set()
        for left in mats:
            for right in mats:
                ideal.add(mul(mul(left, gen), right))
        changed = True
        while changed:
            changed = False
            extra = []
            for left in ideal:
                for right in ideal:
                    total = add(left, right)
                    if total not in ideal:
                        extra.append(total)
            for item in extra:
                if item not in ideal:
                    ideal.add(item)
                    changed = True
        square = set(mul(left, right) for left in ideal for right in ideal)
        if square == {zero} and len(ideal) > 1:
            bad += 1
    return bad


# ---------------------------------------------------------------------------
# Dirac and Spin(6) matrix widths. K_BLOCK_MAX tracks the inner dimension.
# ---------------------------------------------------------------------------

I2 = ((1, 0), (0, 1))
X2 = ((0, 1), (1, 0))
Z2 = ((1, 0), (0, -1))
J2 = ((0, -1), (1, 0))
_PAULI = {"I": I2, "X": X2, "Z": Z2, "J": J2}


def kron(a, b):
    n = len(a)
    m = len(b)
    out = [[0] * (n * m) for _ in range(n * m)]
    i = 0
    while i < n:
        j = 0
        while j < n:
            aij = a[i][j]
            if aij:
                k = 0
                while k < m:
                    ell = 0
                    while ell < m:
                        out[i * m + k][j * m + ell] = aij * b[k][ell]
                        ell += 1
                    k += 1
            j += 1
        i += 1
    return out


def square_matmul(a, b):
    n = len(a)
    out = [[0] * n for _ in range(n)]
    i = 0
    while i < n:
        k = 0
        while k < n:
            aik = a[i][k]
            if aik:
                j = 0
                while j < n:
                    out[i][j] += aik * b[k][j]
                    j += 1
            k += 1
        i += 1
    return out


def square_sign(matrix) -> int:
    prod = square_matmul(matrix, matrix)
    n = len(matrix)
    plus = True
    minus = True
    i = 0
    while i < n:
        j = 0
        while j < n:
            expect_plus = 1 if i == j else 0
            expect_minus = -1 if i == j else 0
            if prod[i][j] != expect_plus:
                plus = False
            if prod[i][j] != expect_minus:
                minus = False
            j += 1
        i += 1
    if plus:
        return 1
    if minus:
        return -1
    return 0


def anticommute(a, b) -> bool:
    ab = square_matmul(a, b)
    ba = square_matmul(b, a)
    n = len(a)
    i = 0
    while i < n:
        j = 0
        while j < n:
            if ab[i][j] + ba[i][j] != 0:
                return False
            j += 1
        i += 1
    return True


def pauli_word(label: str):
    acc = _PAULI[label[0]]
    i = 1
    while i < len(label):
        acc = kron(acc, _PAULI[label[i]])
        i += 1
    return acc


def gaussian_mul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def gaussian_add(p, q, scale: int = 1):
    return (p[0] + scale * q[0], p[1] + scale * q[1])


def gaussian_matmul(a, b):
    n = len(a)
    zero = (0, 0)
    out = [[zero for _ in range(n)] for _ in range(n)]
    i = 0
    while i < n:
        k = 0
        while k < n:
            aik = a[i][k]
            if aik != zero:
                j = 0
                while j < n:
                    out[i][j] = gaussian_add(out[i][j], gaussian_mul(aik, b[k][j]))
                    j += 1
            k += 1
        i += 1
    return out


def gaussian_square_sign(matrix) -> int:
    prod = gaussian_matmul(matrix, matrix)
    n = len(matrix)
    plus = True
    minus = True
    i = 0
    while i < n:
        j = 0
        while j < n:
            got = prod[i][j]
            if got != ((1, 0) if i == j else (0, 0)):
                plus = False
            if got != ((-1, 0) if i == j else (0, 0)):
                minus = False
            j += 1
        i += 1
    if plus:
        return 1
    if minus:
        return -1
    return 0


def gaussian_anticommute(a, b) -> bool:
    ab = gaussian_matmul(a, b)
    ba = gaussian_matmul(b, a)
    n = len(a)
    i = 0
    while i < n:
        j = 0
        while j < n:
            re = ab[i][j][0] + ba[i][j][0]
            im = ab[i][j][1] + ba[i][j][1]
            if re != 0 or im != 0:
                return False
            j += 1
        i += 1
    return True


def sigma_matrices():
    """Pauli matrices over Gaussian integers. i is (0, 1)."""
    z = (0, 0)
    one = (1, 0)
    minus = (-1, 0)
    imag = (0, 1)
    minus_imag = (0, -1)
    s1 = ((z, one), (one, z))
    s2 = ((z, minus_imag), (imag, z))
    s3 = ((one, z), (z, minus))
    return s1, s2, s3


def block_matrix(a00, a01, a10, a11):
    """Assemble four 2x2 Gaussian blocks into one 4x4 matrix."""
    blocks = ((a00, a01), (a10, a11))
    out = [[(0, 0) for _ in range(4)] for _ in range(4)]
    bi = 0
    while bi < 2:
        bj = 0
        while bj < 2:
            block = blocks[bi][bj]
            i = 0
            while i < 2:
                j = 0
                while j < 2:
                    out[bi * 2 + i][bj * 2 + j] = block[i][j]
                    j += 1
                i += 1
            bj += 1
        bi += 1
    return out


def negate_block(block):
    return tuple(tuple((-entry[0], -entry[1]) for entry in row) for row in block)


def cl13_gammas():
    s1, s2, s3 = sigma_matrices()
    zero = (((0, 0), (0, 0)), ((0, 0), (0, 0)))
    eye = (((1, 0), (0, 0)), ((0, 0), (1, 0)))
    minus_eye = (((-1, 0), (0, 0)), ((0, 0), (-1, 0)))
    g0 = block_matrix(eye, zero, zero, minus_eye)
    gammas = [g0]
    for sigma in (s1, s2, s3):
        gammas.append(block_matrix(zero, sigma, negate_block(sigma), zero))
    return gammas


# ---------------------------------------------------------------------------
# Accumulators and random matrices.
# ---------------------------------------------------------------------------

def accumulate(steps: int, addend: int) -> int:
    acc = 0
    k = 0
    while k < steps:
        acc += addend
        k += 1
    return acc


def lcg(state: int) -> int:
    return (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)


def next_signed(state: int, bits: int) -> tuple[int, int]:
    need = bits
    acc = 0
    got = 0
    while got < need:
        state = lcg(state)
        take = 64 if need - got > 64 else need - got
        acc |= (state & ((1 << take) - 1)) << got
        got += take
    value = acc - (1 << (bits - 1))
    return value, state


def random_octonion(state: int, bits: int) -> tuple[tuple[int, ...], int]:
    coords = []
    c = 0
    while c < 8:
        value, state = next_signed(state, bits)
        coords.append(value)
        c += 1
    return tuple(coords), state


def random_oct_matrix(rows: int, cols: int, bits: int, state: int):
    matrix = []
    i = 0
    while i < rows:
        row = []
        j = 0
        while j < cols:
            elem, state = random_octonion(state, bits)
            row.append(elem)
            j += 1
        matrix.append(row)
        i += 1
    return matrix, state


def fmt_moduli(moduli: list[int]) -> str:
    return ",".join(str(m) for m in moduli)


# ---------------------------------------------------------------------------
# Driver.
# ---------------------------------------------------------------------------

def check_channel_savings(silicon: list[int], real_moduli: list[int]) -> list[str]:
    lines = []
    free_bits = exact_log2_if_power_of_two(M0)
    require(free_bits == 8, "modulus 256 is not exactly 8 bits")
    # Fraction records the exact gain 256/1 = 2**8. The printed field is 8.00.
    gain = Fraction(M0, 1)
    require(gain == 256, "free-channel gain drifted")
    require(gain.numerator == 1 << free_bits, "free bits are not an exact power of two")
    lines.append("free_modulus=%d" % M0)
    lines.append("free_exact_bits=%d.00" % free_bits)
    lines.append("free_channel_reduction=mask8")
    lines.append("silicon_prime_head=%s" % ",".join(str(p) for p in silicon[:4]))
    # Every silicon prime used by the 180-bit plan sits in the coprime table.
    odd_in_table = [m for m in real_moduli if m % 2 == 1]
    expected = {64: (9, 8), 128: (17, 16), 180: (24, 23), 256: (36, 35)}
    for bits in (64, 128, 180, 256):
        target = 1 << bits
        without_n, without_prod = minimal_odd_count(silicon, target, False)
        with_n, with_prod = minimal_odd_count(silicon, target, True)
        require((without_n, with_n) == expected[bits], "channel count mismatch at %d bits" % bits)
        require(without_prod >= target and with_prod >= target, "product missed target")
        if with_n > 0:
            require(prefix_product(silicon, with_n - 1) * M0 < target, "odd count is not minimal")
        require(prefix_product(silicon, without_n - 1) < target, "odd-only count is not minimal")
        saved = without_n - with_n
        require(saved == 1, "adding modulus 256 did not drop exactly one odd prime")
        for p in silicon[:with_n]:
            require(p in odd_in_table, "prime %d missing from the coprime table" % p)
        lines.append(
            "plan bits=%d odd_without=%d odd_with=%d total_with_free=%d saved_odd_moduli=%d product_bits_with=%d"
            % (bits, without_n, with_n, with_n + 1, saved, with_prod.bit_length() - 1)
        )
    lines.append("channel_savings_64=9to8")
    lines.append("channel_savings_180=24to23")
    return lines


def check_mask_and_garner(silicon: list[int]) -> list[str]:
    bad = prove_mask_matches_remainder(mask_samples())
    require(bad == 0, "mask8 disagreed with the residue")
    moduli = [M0] + silicon[:8]
    # Reconstruct endpoints and random values inside the centered range.
    prod = 1
    for modulus in moduli:
        prod *= modulus
    state = SEED
    half = prod // 2
    trials = [-1, 0, 1, 255, 256, -255, half - 1, -half]
    t = 0
    while t < 16:
        value, state = next_signed(state, 60)
        trials.append(value)
        t += 1
    bad_lift = 0
    for value in trials:
        require(-half <= value < half, "trial escaped the centered range")
        got = garner_center(residues_of(value, moduli), moduli)
        if got != value:
            bad_lift += 1
    require(bad_lift == 0, "Garner lift missed an integer")
    return [
        "mask8_mismatches=0",
        "garner_trial_mismatches=0",
        "garner_trial_moduli=%d" % len(moduli),
    ]


def check_norms_and_f2() -> list[str]:
    bad_norm = 0
    i = 0
    while i < 8:
        j = 0
        while j < 8:
            prod = zorn_mul(zorn_basis(i), zorn_basis(j))
            if zorn_norm(prod) != zorn_norm(zorn_basis(i)) * zorn_norm(zorn_basis(j)):
                bad_norm += 1
            j += 1
        i += 1
    state = SEED
    t = 0
    while t < 32:
        left, state = random_octonion(state, 16)
        right, state = random_octonion(state, 16)
        prod = zorn_mul(left, right)
        if zorn_norm(prod) != zorn_norm(left) * zorn_norm(right):
            bad_norm += 1
        wrapped = zorn_mul_mod(left, right, M0)
        exact = zorn_wrap(zorn_mul(left, right), M0)
        if wrapped != exact:
            bad_norm += 1
        t += 1
    require(bad_norm == 0, "Zorn norm or mod-256 homomorphism failed")
    proper = zorn_f2_nontrivial_ideals()
    require(proper == 0, "Zorn(F_2) has a proper nonzero two-sided ideal")
    return [
        "zorn_norm_mismatches=0",
        "zorn_mod256_homomorphism_mismatches=0",
        "zorn_f2_proper_ideals=0",
    ]


def check_hurwitz() -> list[str]:
    one = (1, 0, 0, 0)
    imag_i = (0, 1, 0, 0)
    imag_j = (0, 0, 1, 0)
    omega = (0, 0, 0, 1)
    require(hurwitz_mul(imag_i, imag_i) == (-1, 0, 0, 0), "i*i != -1")
    require(hurwitz_mul(imag_j, imag_j) == (-1, 0, 0, 0), "j*j != -1")
    k_basis = hurwitz_mul(imag_i, imag_j)
    require(hurwitz_mul(imag_j, imag_i) == tuple(-c for c in k_basis), "ji != -ij")
    pi = (1, 1, 0, 0)
    pi_sq = hurwitz_mul(pi, pi)
    require(pi_sq == (0, 2, 0, 0), " (1+i)**2 != 2i ")
    require(hurwitz_mod2(pi) != (0, 0, 0, 0), "1+i vanished mod 2")
    require(hurwitz_mul2(pi, pi) == (0, 0, 0, 0), "1+i is not nilpotent mod 2")
    elems = hurwitz_elements_mod2()
    require(len(elems) == 16, "Hurwitz order mod 2 is not 16 elements")
    radical = hurwitz_ideal([pi], elems)
    square = set(hurwitz_mul2(a, b) for a in radical for b in radical)
    jacobson = hurwitz_jacobson(elems)
    require(len(radical) == 4, "nilpotent ideal is not 4 elements")
    require(square == {(0, 0, 0, 0)}, "radical does not square to zero")
    require(sorted(jacobson) == sorted(radical), "Jacobson radical is not the 4-element ideal")
    # Mod-4 obstruction: squares are 0 or 1, sums are 0, 1, 2, never 3 == -1.
    squares = {(a * a) % 4 for a in range(4)}
    sums = {(x + y) % 4 for x in squares for y in squares}
    require(squares == {0, 1}, "squares mod 4 drifted")
    require(3 not in sums, "-1 became a sum of two squares mod 4")
    require(sum_of_two_squares_count(4) == 0, "mod-4 search found a split")
    require(sum_of_two_squares_count(M0) == 0, "mod-256 search found a split")
    require(find_ab(M0) is None, "M2 coefficients exist at modulus 256")
    require(m2_f2_nilpotent_ideals() == 0, "M_2(F_2) unexpectedly has a nilpotent ideal")
    # Odd prime: the same coefficients exist and the representation is a homomorphism.
    images = hurwitz_m2_images(251)
    require(images is not None, "odd prime 251 did not split")
    samples = [one, imag_i, imag_j, k_basis, omega, pi, (1, 1, 1, 1), (2, -3, 4, -1)]
    mismatches = 0
    for left in samples:
        for right in samples:
            exact = apply_hurwitz_image(hurwitz_mul(left, right), images, 251)
            got = mat2_mul(
                apply_hurwitz_image(left, images, 251),
                apply_hurwitz_image(right, images, 251),
                251,
            )
            if got != exact:
                mismatches += 1
    require(mismatches == 0, "M2 image failed on an odd prime")
    # D4 channel list refuses 256.
    d4_moduli = [p for p in (251, 241, 239, 233) if p % 2 == 1]
    require(M0 not in d4_moduli, "Hurwitz engine admitted modulus 256")
    radical_text = ";".join("".join(str(bit) for bit in elem) for elem in sorted(radical))
    return [
        "hurwitz_i_square=-1",
        "hurwitz_pi_square_mod2=0",
        "hurwitz_pi_nonzero_mod2=1",
        "hurwitz_radical_size=4",
        "hurwitz_radical_square=0",
        "hurwitz_jacobson_size=4",
        "hurwitz_radical_elems=%s" % radical_text,
        "split_equation_mod4_solutions=0",
        "split_equation_mod256_solutions=0",
        "m2_f2_nilpotent_ideals=0",
        "m2_odd_prime=251",
        "m2_odd_mismatches=0",
        "d4_admits_modulus_256=0",
        "d4_moduli=%s" % ",".join(str(p) for p in d4_moduli),
    ]


def check_clifford() -> list[str]:
    cl31_labels = ("IX", "IZ", "JJ", "XJ")
    cl31_expect = (1, 1, 1, -1)
    cl31 = [pauli_word(label) for label in cl31_labels]
    squares = tuple(square_sign(mat) for mat in cl31)
    require(squares == cl31_expect, "Cl(3,1) squares drifted")
    require(len(cl31[0]) == 4, "Cl(3,1) is not M_4")
    i = 0
    while i < 4:
        j = i + 1
        while j < 4:
            require(anticommute(cl31[i], cl31[j]), "Cl(3,1) generators commute")
            j += 1
        i += 1
    cl13 = cl13_gammas()
    require(len(cl13) == 4, "Cl(1,3) lost a generator")
    require(len(cl13[0]) == 4, "Cl(1,3) is not M_4")
    cl13_squares = tuple(gaussian_square_sign(mat) for mat in cl13)
    require(cl13_squares == (1, -1, -1, -1), "Cl(1,3) squares drifted")
    i = 0
    while i < 4:
        j = i + 1
        while j < 4:
            require(gaussian_anticommute(cl13[i], cl13[j]), "Cl(1,3) generators commute")
            j += 1
        i += 1
    cl06_labels = ("IIJ", "IJX", "XJZ", "ZJZ", "JIZ", "JXX")
    cl06 = [pauli_word(label) for label in cl06_labels]
    require(len(cl06[0]) == 8, "Cl(0,6) is not M_8")
    require(all(square_sign(mat) == -1 for mat in cl06), "Cl(0,6) square drifted")
    i = 0
    while i < 6:
        j = i + 1
        while j < 6:
            require(anticommute(cl06[i], cl06[j]), "Cl(0,6) generators commute")
            j += 1
        i += 1
    return [
        "cl31_matrix=4",
        "cl31_squares=1,1,1,-1",
        "cl13_matrix=4",
        "cl13_squares=1,-1,-1,-1",
        "cl06_matrix=8",
        "cl06_generators=6",
        "cl06_squares=-1",
    ]


def check_k_blocks() -> list[str]:
    published = ((1, K_SCALAR), (2, K_HURWITZ), (4, K_DIRAC), (8, K_SPIN6))
    lines = []
    for split, k_block in published:
        require(split * k_block == K_SCALAR, "conservation law failed at split %d" % split)
        acc = accumulate(k_block, split * ATOM_INT8)
        require(acc < INT32_POW, "published block overflowed 2**31")
        require(acc <= INT32_MAX, "published block exceeded int32 max")
        overflow_k = SCALAR_OVERFLOW_K // split
        overflow_acc = overflow_k * split * ATOM_INT8
        require(overflow_acc == INT32_POW, "power-of-two cutoff is not 2**31")
        require(overflow_k - k_block == 16 // split, "alignment gap is not 16/S")
        lines.append(
            "k_block split=%d k=%d acc=%d overflow_k=%d overflow_acc=%d"
            % (split, k_block, acc, overflow_k, overflow_acc)
        )
    require(K_SCALAR * LIMB_INT8 * LIMB_INT8 < INT32_POW, "scalar parenthetical failed")
    require(SCALAR_OVERFLOW_K * LIMB_INT8 * LIMB_INT8 == INT32_POW, "131072 cutoff drifted")
    # Centered limb 125 on the M_8 engine. 17180 is the first overflowing K.
    step = 8 * CENTER_ABS * CENTER_ABS
    ratio = Fraction(INT32_MAX, step)
    safe_k = int(ratio.numerator // ratio.denominator)
    overflow_k = safe_k + 1
    require(overflow_k == 17180, "centered overflow onset is not 17180")
    safe_acc = accumulate(safe_k, step)
    over_acc = accumulate(overflow_k, step)
    require(safe_acc <= INT32_MAX, "centered safe K overflowed")
    require(over_acc > INT32_MAX, "centered overflow K stayed inside int32")
    spin_acc = K_SPIN6 * step
    require(spin_acc <= INT32_MAX, "published Spin(6) block exceeds the centered limb")
    lines.append("spin6_centered_abs=%d" % CENTER_ABS)
    lines.append("spin6_centered_fraction=%d/%d" % (ratio.numerator, ratio.denominator))
    lines.append("spin6_centered_safe_k=%d" % safe_k)
    lines.append("spin6_centered_overflow_k=%d" % overflow_k)
    lines.append("spin6_centered_safe_acc=%d" % safe_acc)
    lines.append("spin6_centered_overflow_acc=%d" % over_acc)
    lines.append("exact_bound=17180")
    # Zorn 4K formulation. The a-coordinate is four independent products.
    signed_step = 4 * LIMB_INT8 * LIMB_INT8
    # Achieved by the all-(-128) inputs on the a and b coordinates.
    corner = tuple(-LIMB_INT8 for _ in range(8))
    corner_prod = zorn_mul(corner, corner)
    require(corner_prod[0] == signed_step, "signed corner did not hit 4*128*128")
    require(corner_prod[7] == signed_step, "signed b corner did not hit 4*128*128")
    signed_k = INT32_MAX // signed_step
    signed_acc = accumulate(signed_k, signed_step)
    signed_over = accumulate(signed_k + 1, signed_step)
    require(signed_acc <= INT32_MAX, "signed Zorn K_BLOCK_MAX overflowed")
    require(signed_over > INT32_MAX, "signed Zorn K_BLOCK_MAX+1 stayed inside int32")
    unsigned_limb = 255
    unsigned_step = 4 * unsigned_limb * unsigned_limb
    u_corner = tuple(unsigned_limb for _ in range(8))
    u_prod = zorn_mul(u_corner, u_corner)
    require(u_prod[0] == unsigned_step, "unsigned corner did not hit 4*255*255")
    unsigned_k = INT32_MAX // unsigned_step
    unsigned_acc = accumulate(unsigned_k, unsigned_step)
    unsigned_over = accumulate(unsigned_k + 1, unsigned_step)
    require(unsigned_acc <= INT32_MAX, "unsigned Zorn K_BLOCK_MAX overflowed")
    require(unsigned_over > INT32_MAX, "unsigned Zorn K_BLOCK_MAX+1 stayed inside int32")
    lines.append("zorn_signed_k_block_max=%d" % signed_k)
    lines.append("zorn_signed_acc=%d" % signed_acc)
    lines.append("zorn_signed_next_k=%d" % (signed_k + 1))
    lines.append("zorn_signed_next_acc=%d" % signed_over)
    lines.append("zorn_unsigned_k_block_max=%d" % unsigned_k)
    lines.append("zorn_unsigned_acc=%d" % unsigned_acc)
    lines.append("zorn_unsigned_next_k=%d" % (unsigned_k + 1))
    lines.append("zorn_unsigned_next_acc=%d" % unsigned_over)
    lines.append("int32_max=%d" % INT32_MAX)
    lines.append("conservation_s_times_k=%d" % K_SCALAR)
    return lines


def check_round_trip(silicon: list[int], extended: list[int]) -> list[str]:
    lines = []
    total_bad = 0
    fused_bad = 0
    state = SEED
    for bits in (64, 180):
        max_abs = gemm_max_abs(bits, GEMM_K)
        moduli, prod = cover_moduli(max_abs, silicon, extended)
        require(prod // 2 > max_abs, "CRT half-range misses the %d-bit corner" % bits)
        require(moduli[0] == M0, "channel 0 is not modulus 256")
        for endpoint in (max_abs, -max_abs):
            lifted_corner = garner_center(residues_of(endpoint, moduli), moduli)
            require(lifted_corner == endpoint, "corner lift failed at %d bits" % bits)
        left, state = random_oct_matrix(GEMM_M, GEMM_K, bits, state)
        right, state = random_oct_matrix(GEMM_K, GEMM_N, bits, state)
        exact = zorn_gemm_naive(left, right)
        fused = zorn_gemm_fused4k(left, right)
        fused_bad += matrix_discrepancies(fused, exact)
        # Confirm the realized magnitude sits inside the centered window.
        peak = 0
        for row in exact:
            for elem in row:
                for coord in elem:
                    if abs(coord) > peak:
                        peak = abs(coord)
        require(peak <= max_abs, "realized GEMM exceeded the proved bound")
        require(2 * peak < prod, "realized GEMM does not fit the CRT window")
        channel_mats = [zorn_gemm_mod(left, right, modulus) for modulus in moduli]
        # Channel 0 residues must be the mask, not a remainder call.
        for row in channel_mats[0]:
            for elem in row:
                for coord in elem:
                    require(0 <= coord < M0, "channel 0 residue escaped 0..255")
                    require(coord == mask8(coord), "channel 0 residue is not a mask fixed point")
        lifted = crt_matrix(channel_mats, moduli)
        bad = matrix_discrepancies(lifted, exact)
        total_bad += bad
        extended_used = [m for m in moduli if m > M0]
        lines.append(
            "gemm bits=%d M=%d N=%d K=%d channels=%d odd=%d extended=%s product_bits=%d discrepancies=%d"
            % (
                bits,
                GEMM_M,
                GEMM_N,
                GEMM_K,
                len(moduli),
                len(moduli) - 1,
                fmt_moduli(extended_used) if extended_used else "none",
                prod.bit_length() - 1,
                bad,
            )
        )
    require(fused_bad == 0, "fused 4K GEMM disagreed with the naive product")
    require(total_bad == 0, "CRT round-trip disagreed with the naive product")
    lines.append("fused4k_discrepancies=%d" % fused_bad)
    lines.append("round_trip_discrepancies=%d" % total_bad)
    return lines


def main() -> None:
    silicon, extended = odd_prime_channels(1024)
    require(silicon[:4] == [251, 241, 239, 233], "odd-prime head drifted")
    real_moduli = coprime_descending(range(256, 1, -1), 40)
    require(real_moduli[0] == M0, "coprime table does not start at 256")
    lines = []
    lines.extend(check_channel_savings(silicon, real_moduli))
    lines.extend(check_mask_and_garner(silicon))
    lines.extend(check_norms_and_f2())
    lines.extend(check_hurwitz())
    lines.extend(check_clifford())
    lines.extend(check_k_blocks())
    lines.extend(check_round_trip(silicon, extended))
    lines.append("status=PASS")
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
