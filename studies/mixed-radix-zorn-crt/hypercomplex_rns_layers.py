#!/usr/bin/env python3
"""Exact W8A8 hypercomplex linear layers.

Pure Python. Numeric types are int and fractions.Fraction. The math module
is used only inside the FP32 baseline comparison. There is no GPU timing.

Algebras
  Gaussian Z[i] and Eisenstein Z[w]: 2 stored components against a real
    dense map on 2d coordinates (2x weight sharing). Split primes replace
    one product by two scalar products.
  Lipschitz / Hurwitz quaternions: 4 stored components (4x). An odd prime
    replaces the 16-multiply Hamilton product by an 8-multiply M_2 product.
    The 2-power channel is rejected: O_D4 / (2) has a nilpotent ideal.
  Dirac Cl(3,1): 16 coefficients, witness-free 4 by 4 integer matrices
    (entries in {-1, 0, +1} on the generators). 256 multiplies become 64.
  Spin(6) Cl(0,6): 64 coefficients, 8 by 8 integer matrices. 4096
    multiplies become 512. The matrix image over Z has index 2^96.
    Modulo an odd prime the map is an isomorphism.
  Coxeter E8 / Zorn octonions: 8 stored components (8x). The product is
    32 real multiplies. Channel 0 is reduction modulo 256 by a bitmask.
    Further odd prime channels lift through an explicit Garner CRT.

A square layer of logical width d stores n*d*d int8 coefficients. The
matching dense real map on n*d coordinates stores n*n*d*d coefficients.
The contraction length K is limited by a signed INT32 lane:
  K_1 = 131056 is the scalar length aligned to a multiple of 16.
  The listed operational lengths satisfy S * K_op(S) = K_1 for
  S in {1, 2, 4, 8, 16} and K_op(S) * S * 128 * 128 < 2^31.
  The unrestricted scalar cutoff is 131071; these operational lengths
  are not claimed maximal.
The first length that reaches 2^31 at S = 1 and radius 128 is 131072.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction


class ExactError(RuntimeError):
    """A failed exact identity or a bad input shape."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise ExactError(message)


def gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def extended_gcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = extended_gcd(b, a % b)
    return g, y, x - (a // b) * y


def modinv(a: int, modulus: int) -> int:
    require(modulus > 0, "modulus must be positive")
    g, x, _y = extended_gcd(a % modulus, modulus)
    require(g == 1, "value is not invertible")
    return x % modulus


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def signed_center(value: int, modulus: int) -> int:
    """Representative in [-M/2, M/2). Odd moduli keep +floor(M/2)."""
    residue = value % modulus
    half = modulus // 2
    if residue > half or (modulus % 2 == 0 and residue == half):
        residue -= modulus
    return residue


def center_tuple(elem: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    return tuple(signed_center(c, modulus) for c in elem)


class LCG:
    """Fixed 64-bit LCG. The stream depends only on the seed."""

    def __init__(self, seed: int) -> None:
        self.state = seed & ((1 << 64) - 1)

    def next(self) -> int:
        self.state = (self.state * 6364136223846793005 + 1) & ((1 << 64) - 1)
        return self.state

    def int8(self) -> int:
        return (self.next() % 256) - 128

    def below(self, bound: int) -> int:
        require(bound > 0, "bound must be positive")
        return self.next() % bound


# ---------------------------------------------------------------------------
# Small integer matrices.
# ---------------------------------------------------------------------------

def eye(n: int, scale: int = 1) -> tuple[tuple[int, ...], ...]:
    return tuple(tuple(scale if i == j else 0 for j in range(n)) for i in range(n))


def mat_add(a, b):
    n = len(a)
    return tuple(tuple(a[i][j] + b[i][j] for j in range(n)) for i in range(n))


def mat_scale(a, s: int):
    n = len(a)
    return tuple(tuple(s * a[i][j] for j in range(len(a))) for i in range(n))


def mat_mod(a, modulus: int):
    return tuple(tuple(entry % modulus for entry in row) for row in a)


def matmul(a, b):
    n = len(a)
    m = len(b[0])
    kdim = len(b)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(kdim):
            aik = a[i][k]
            if aik == 0:
                continue
            bk = b[k]
            row = out[i]
            for j in range(m):
                row[j] += aik * bk[j]
    return tuple(tuple(row) for row in out)


def matvec(a, v: tuple[int, ...]) -> tuple[int, ...]:
    out = []
    for row in a:
        total = 0
        for j, entry in enumerate(row):
            total += entry * v[j]
        out.append(total)
    return tuple(out)


def kron(a, b):
    n = len(a)
    m = len(b)
    out = [[0] * (n * m) for _ in range(n * m)]
    for i in range(n):
        for j in range(n):
            aij = a[i][j]
            if aij == 0:
                continue
            for k in range(m):
                for ell in range(m):
                    out[i * m + k][j * m + ell] = aij * b[k][ell]
    return tuple(tuple(row) for row in out)


def frobenius(a, b) -> int:
    total = 0
    n = len(a)
    for i in range(n):
        for j in range(n):
            total += a[i][j] * b[i][j]
    return total


I2 = ((1, 0), (0, 1))
X2 = ((0, 1), (1, 0))
Z2 = ((1, 0), (0, -1))
J2 = ((0, -1), (1, 0))
_PAULI = {"I": I2, "X": X2, "Z": Z2, "J": J2}


def label_matrix(label: str):
    acc = _PAULI[label[0]]
    for ch in label[1:]:
        acc = kron(acc, _PAULI[ch])
    return acc


# ---------------------------------------------------------------------------
# Gaussian and Eisenstein.
# ---------------------------------------------------------------------------

def gaussian_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    ar, ai = a
    br, bi = b
    return (ar * br - ai * bi, ar * bi + ai * br)


def gaussian_left_matrix(a: tuple[int, int]):
    ar, ai = a
    return ((ar, -ai), (ai, ar))


def eisenstein_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """(a + b w)(c + d w) with w^2 = -1 - w. The product bd is shared, so the
    expanded form uses 4 multiplies: ac, bd, bc, (a - b) * d."""
    ar, ai = a
    br, bi = b
    return (ar * br - ai * bi, ai * br + (ar - ai) * bi)


def eisenstein_left_matrix(a: tuple[int, int]):
    ar, ai = a
    return ((ar, -ai), (ai, ar - ai))


def sqrt_minus_one(prime: int) -> int:
    require(is_prime(prime) and prime % 4 == 1, "split prime must be 1 mod 4")
    for s in range(1, prime):
        if (s * s + 1) % prime == 0:
            return s
    raise ExactError("missing square root of -1")


def cube_root_unity(prime: int) -> int:
    """Primitive cube root: rho^2 + rho + 1 = 0 and rho != 1."""
    require(is_prime(prime) and prime % 3 == 1, "split prime must be 1 mod 3")
    exponent = (prime - 1) // 3
    for base in range(2, prime):
        rho = pow(base, exponent, prime)
        if rho != 1 and (rho * rho + rho + 1) % prime == 0:
            return rho
    raise ExactError("missing cube root of unity")


class GaussianSplit:
    def __init__(self, prime: int) -> None:
        self.prime = prime
        self.s = sqrt_minus_one(prime)
        self.inv2 = modinv(2, prime)
        self.inv_2s = modinv((2 * self.s) % prime, prime)

    def encode(self, elem: tuple[int, int]) -> tuple[int, int]:
        a, b = elem[0] % self.prime, elem[1] % self.prime
        u = (a + self.s * b) % self.prime
        v = (a - self.s * b) % self.prime
        return (u, v)

    def decode(self, uv: tuple[int, int]) -> tuple[int, int]:
        u, v = uv[0] % self.prime, uv[1] % self.prime
        a = ((u + v) * self.inv2) % self.prime
        b = ((u - v) * self.inv_2s) % self.prime
        return (a, b)

    def mul(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        ua, va = self.encode(a)
        ub, vb = self.encode(b)
        return self.decode(((ua * ub) % self.prime, (va * vb) % self.prime))


class EisensteinSplit:
    def __init__(self, prime: int) -> None:
        self.prime = prime
        self.rho = cube_root_unity(prime)
        self.rho2 = (-1 - self.rho) % prime
        self.det = (self.rho2 - self.rho) % prime
        self.inv_det = modinv(self.det, prime)

    def encode(self, elem: tuple[int, int]) -> tuple[int, int]:
        a, b = elem[0] % self.prime, elem[1] % self.prime
        u = (a + b * self.rho) % self.prime
        v = (a + b * self.rho2) % self.prime
        return (u, v)

    def decode(self, uv: tuple[int, int]) -> tuple[int, int]:
        u, v = uv[0] % self.prime, uv[1] % self.prime
        a = ((u * self.rho2 - v * self.rho) * self.inv_det) % self.prime
        b = ((v - u) * self.inv_det) % self.prime
        return (a, b)

    def mul(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        ua, va = self.encode(a)
        ub, vb = self.encode(b)
        return self.decode(((ua * ub) % self.prime, (va * vb) % self.prime))


# ---------------------------------------------------------------------------
# Quaternions. Hamilton product on Z^4, plus M_2(F_p) for odd p.
# ---------------------------------------------------------------------------

def hamilton_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    w, x, y, z = a
    e, f, g, h = b
    return (
        w * e - x * f - y * g - z * h,
        w * f + x * e + y * h - z * g,
        w * g - x * h + y * e + z * f,
        w * h + x * g - y * f + z * e,
    )


def hamilton_left_matrix(q: tuple[int, int, int, int]):
    """Matrix of p |-> q p."""
    w, x, y, z = q
    return (
        (w, -x, -y, -z),
        (x, w, -z, y),
        (y, z, w, -x),
        (z, -y, x, w),
    )


def hamilton_right_matrix(q: tuple[int, int, int, int]):
    """Matrix of p |-> p q. The lower 3 by 3 block is not the left-multiply block."""
    w, x, y, z = q
    return (
        (w, -x, -y, -z),
        (x, w, z, -y),
        (y, -z, w, x),
        (z, y, -x, w),
    )


def hamilton_norm(q: tuple[int, int, int, int]) -> int:
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def hamilton_conj(q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (q[0], -q[1], -q[2], -q[3])


LIPSCHITZ_UNITS = (
    (1, 0, 0, 0),
    (-1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, -1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, -1, 0),
    (0, 0, 0, 1),
    (0, 0, 0, -1),
)


def find_s_t(prime: int) -> tuple[int, int]:
    """s^2 + t^2 ≡ -1 (mod prime). Exists for every odd prime."""
    require(is_prime(prime) and prime % 2 == 1, "Hurwitz split prime must be odd")
    target = (-1) % prime
    squares = {}
    for i in range(prime):
        squares.setdefault((i * i) % prime, i)
    for s in range(prime):
        need = (target - (s * s) % prime) % prime
        if need in squares:
            return s, squares[need]
    raise ExactError("no s, t with s^2 + t^2 = -1")


def hurwitz_matrix(coef: tuple[int, ...], s: int, t: int, prime: int):
    """Lipschitz coordinates to M_2. i -> [[0, -1], [1, 0]], j -> [[s, t], [t, -s]]."""
    w, x, y, z = (c % prime for c in coef)
    return (
        ((w + y * s - z * t) % prime, (-x + y * t + z * s) % prime),
        ((x + y * t + z * s) % prime, (w - y * s + z * t) % prime),
    )


def hurwitz_decode(block, s: int, t: int, inv2: int, prime: int) -> tuple[int, int, int, int]:
    a = block[0][0] % prime
    b = block[0][1] % prime
    c = block[1][0] % prime
    d = block[1][1] % prime
    w = ((a + d) * inv2) % prime
    x = ((c - b) * inv2) % prime
    u = ((a - d) * inv2) % prime
    v = ((b + c) * inv2) % prime
    # [[s, -t], [t, s]] (y, z)^T = (u, v), determinant s^2 + t^2 ≡ -1.
    y = (-(s * u + t * v)) % prime
    z = ((t * u - s * v)) % prime
    return (w, x, y, z)


class HurwitzSplit:
    def __init__(self, prime: int) -> None:
        self.prime = prime
        self.s, self.t = find_s_t(prime)
        require((self.s * self.s + self.t * self.t + 1) % prime == 0, "s^2 + t^2 != -1")
        self.inv2 = modinv(2, prime)

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, int, int, int]:
        left = hurwitz_matrix(a, self.s, self.t, self.prime)
        right = hurwitz_matrix(b, self.s, self.t, self.prime)
        return hurwitz_decode(matmul(left, right), self.s, self.t, self.inv2, self.prime)


def hurwitz_to_lipschitz(coefs: tuple[int, int, int, int]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Basis {1, i, j, w} with w = (1 + i + j + k) / 2."""
    a, b, c, d = coefs
    half = Fraction(d, 2)
    return (Fraction(a) + half, Fraction(b) + half, Fraction(c) + half, half)


def lipschitz_to_hurwitz(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> tuple[int, int, int, int]:
    d_frac = q[3] * 2
    a_frac = q[0] - q[3]
    b_frac = q[1] - q[3]
    c_frac = q[2] - q[3]
    out = []
    for value in (a_frac, b_frac, c_frac, d_frac):
        require(value.denominator == 1, "Hurwitz product left the order")
        out.append(value.numerator)
    return (out[0], out[1], out[2], out[3])


def _lip_frac(a, b):
    w, x, y, z = a
    e, f, g, h = b
    return (
        w * e - x * f - y * g - z * h,
        w * f + x * e + y * h - z * g,
        w * g - x * h + y * e + z * f,
        w * h + x * g - y * f + z * e,
    )


def hurwitz_order_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return lipschitz_to_hurwitz(_lip_frac(hurwitz_to_lipschitz(a), hurwitz_to_lipschitz(b)))


def d4_mod2_obstruction() -> int:
    """Return 0 when O_D4 / (2) is shown to block a 2-power matrix channel.

    pi = 1 + i is nonzero mod 2 and pi^2 = 2 i is zero mod 2.
    The map x |-> pi x pi sends every basis element into 2 O_D4, hence every
    lattice element, because the map is Z-linear.
    Separately, the M_2 formula at modulus 2 sends the nonzero class of j - 1
    to the zero matrix, so it is not injective.
    """
    pi = (1, 1, 0, 0)
    pi_sq = hurwitz_order_mul(pi, pi)
    require(pi_sq == (0, 2, 0, 0), "pi^2 is not 2 i")
    require(tuple(c % 2 for c in pi) != (0, 0, 0, 0), "pi vanished mod 2")
    require(tuple(c % 2 for c in pi_sq) == (0, 0, 0, 0), "pi^2 did not vanish mod 2")
    for i in range(4):
        basis = tuple(1 if j == i else 0 for j in range(4))
        image = hurwitz_order_mul(hurwitz_order_mul(pi, basis), pi)
        require(all(coord % 2 == 0 for coord in image), "pi x pi is not in 2 O_D4")
    ghost = (-1, 0, 1, 0)
    require(any(coord % 2 != 0 for coord in ghost), "witness vanished mod 2")
    collapsed = hurwitz_matrix(ghost, 1, 0, 2)
    require(collapsed == ((0, 0), (0, 0)), "M_2 mod 2 did not kill j - 1")
    return 0


# ---------------------------------------------------------------------------
# Clifford geometric product and witness-free matrix images.
# ---------------------------------------------------------------------------

class CliffordLaw:
    def __init__(self, squares: tuple[int, ...]) -> None:
        require(all(s in (-1, 1) for s in squares), "squares must be +1 or -1")
        self.squares = squares
        self.n = len(squares)
        self.rank = 1 << self.n
        self.table = self._build_table()

    def _reduce(self, gens: list[int]) -> tuple[int, int]:
        sign = 1
        changed = True
        while changed:
            changed = False
            j = 0
            while j < len(gens) - 1:
                if gens[j] == gens[j + 1]:
                    sign *= self.squares[gens[j]]
                    del gens[j : j + 2]
                    changed = True
                elif gens[j] > gens[j + 1]:
                    gens[j], gens[j + 1] = gens[j + 1], gens[j]
                    sign = -sign
                    changed = True
                    j += 1
                else:
                    j += 1
        mask = 0
        for g in gens:
            mask |= 1 << g
        return sign, mask

    def _build_table(self):
        table = []
        for left in range(self.rank):
            row = []
            left_gens = [i for i in range(self.n) if (left >> i) & 1]
            for right in range(self.rank):
                gens = left_gens + [i for i in range(self.n) if (right >> i) & 1]
                row.append(self._reduce(gens))
            table.append(tuple(row))
        return tuple(table)

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * self.rank
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            row = self.table[i]
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                sign, k = row[j]
                out[k] += sign * ai * bj
        return tuple(out)


def monomial_basis(generators):
    n = len(generators)
    rank = 1 << n
    dim = len(generators[0])
    basis = [None] * rank
    basis[0] = eye(dim)
    for mask in range(1, rank):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = matmul(generators[bit], basis[rest])
    return tuple(basis)


def entries_in_unit(matrix) -> bool:
    for row in matrix:
        for entry in row:
            if entry not in (-1, 0, 1):
                return False
    return True


def pack(coefs: tuple[int, ...], basis) -> tuple[tuple[int, ...], ...]:
    dim = len(basis[0])
    out = [[0] * dim for _ in range(dim)]
    for k, coef in enumerate(coefs):
        if coef == 0:
            continue
        mat = basis[k]
        for i in range(dim):
            row_m = mat[i]
            row_o = out[i]
            for j in range(dim):
                vij = row_m[j]
                if vij:
                    row_o[j] += coef * vij
    return tuple(tuple(row) for row in out)


def unpack(matrix, basis, scale: int) -> tuple[int, ...]:
    coefs = []
    for mat in basis:
        dot = frobenius(matrix, mat)
        if dot % scale != 0:
            raise ExactError("matrix is outside the Clifford image lattice")
        coefs.append(dot // scale)
    return tuple(coefs)


# Cl(3,1): three squares +1 and one square -1. No auxiliary root of -1.
CL31_LABELS = ("IX", "IZ", "JJ", "XJ")
CL31_SQUARES = (1, 1, 1, -1)
CL31_GENERATORS = tuple(label_matrix(label) for label in CL31_LABELS)
CL31_LAW = CliffordLaw(CL31_SQUARES)
CL31_BASIS = monomial_basis(CL31_GENERATORS)

# Cl(0,6): six squares -1 inside M_8(Z).
CL06_LABELS = ("IIJ", "IJX", "XJZ", "ZJZ", "JIZ", "JXX")
CL06_GENERATORS = tuple(label_matrix(label) for label in CL06_LABELS)
CL06_LAW = CliffordLaw((-1, -1, -1, -1, -1, -1))
CL06_BASIS = monomial_basis(CL06_GENERATORS)


def gram_scale(basis) -> int:
    scale = frobenius(basis[0], basis[0])
    for i, left in enumerate(basis):
        for j, right in enumerate(basis):
            dot = frobenius(left, right)
            if i == j:
                require(dot == scale, "uneven monomial norm")
            else:
                require(dot == 0, "monomials are not orthogonal")
    return scale


CL31_GRAM = gram_scale(CL31_BASIS)
CL06_GRAM = gram_scale(CL06_BASIS)


def cl31_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return CL31_LAW.mul(a, b)


def cl06_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return CL06_LAW.mul(a, b)


def cl31_mul_matrix(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return unpack(matmul(pack(a, CL31_BASIS), pack(b, CL31_BASIS)), CL31_BASIS, CL31_GRAM)


def cl06_mul_matrix(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return unpack(matmul(pack(a, CL06_BASIS), pack(b, CL06_BASIS)), CL06_BASIS, CL06_GRAM)


# ---------------------------------------------------------------------------
# Zorn octonions.
# ---------------------------------------------------------------------------

def _dot3(u: tuple[int, int, int], v: tuple[int, int, int]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def _cross(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def zorn_mul(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    a = x[0]
    u = (x[1], x[2], x[3])
    v = (x[4], x[5], x[6])
    b = x[7]
    c = y[0]
    w = (y[1], y[2], y[3])
    z = (y[4], y[5], y[6])
    d = y[7]
    vx = _cross(v, z)
    ux = _cross(u, w)
    out_u = (
        a * w[0] + d * u[0] - vx[0],
        a * w[1] + d * u[1] - vx[1],
        a * w[2] + d * u[2] - vx[2],
    )
    out_v = (
        c * v[0] + b * z[0] + ux[0],
        c * v[1] + b * z[1] + ux[1],
        c * v[2] + b * z[2] + ux[2],
    )
    return (
        a * c + _dot3(u, z),
        out_u[0],
        out_u[1],
        out_u[2],
        out_v[0],
        out_v[1],
        out_v[2],
        b * d + _dot3(v, w),
    )


# (destination, sign, left index, right index). 32 nonzero structure constants.
ZORN_TERMS = (
    (0, 1, 0, 0), (0, 1, 1, 4), (0, 1, 2, 5), (0, 1, 3, 6),
    (7, 1, 7, 7), (7, 1, 4, 1), (7, 1, 5, 2), (7, 1, 6, 3),
    (1, 1, 0, 1), (1, 1, 1, 7), (1, -1, 5, 6), (1, 1, 6, 5),
    (2, 1, 0, 2), (2, 1, 2, 7), (2, -1, 6, 4), (2, 1, 4, 6),
    (3, 1, 0, 3), (3, 1, 3, 7), (3, -1, 4, 5), (3, 1, 5, 4),
    (4, 1, 4, 0), (4, 1, 7, 4), (4, 1, 2, 3), (4, -1, 3, 2),
    (5, 1, 5, 0), (5, 1, 7, 5), (5, 1, 3, 1), (5, -1, 1, 3),
    (6, 1, 6, 0), (6, 1, 7, 6), (6, 1, 1, 2), (6, -1, 2, 1),
)


def zorn_mul_terms(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    out = [0, 0, 0, 0, 0, 0, 0, 0]
    for dest, sign, i, j in ZORN_TERMS:
        out[dest] += sign * x[i] * y[j]
    return tuple(out)


def zorn_basis(i: int) -> tuple[int, ...]:
    return tuple(1 if k == i else 0 for k in range(8))


def _build_zorn_cayley():
    rows = []
    for i in range(8):
        row = []
        for j in range(8):
            row.append(zorn_mul(zorn_basis(i), zorn_basis(j)))
        rows.append(tuple(row))
    return tuple(rows)


ZORN_CAYLEY = _build_zorn_cayley()


def zorn_mul_cayley(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * 8
    for i in range(8):
        xi = x[i]
        if xi == 0:
            continue
        row = ZORN_CAYLEY[i]
        for j in range(8):
            yj = y[j]
            if yj == 0:
                continue
            coef = xi * yj
            prod = row[j]
            for k in range(8):
                pk = prod[k]
                if pk:
                    out[k] += coef * pk
    return tuple(out)


def zorn_norm(x: tuple[int, ...]) -> int:
    return x[0] * x[7] - (x[1] * x[4] + x[2] * x[5] + x[3] * x[6])


def zorn_add(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x[i] + y[i] for i in range(8))


def zorn_wrap(x: tuple[int, ...], mask: int = 0xFF) -> tuple[int, ...]:
    return tuple(c & mask for c in x)


def zorn_mul_mask(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    """Channel 0. Inputs and the eight outputs are reduced by & 0xFF.

    The sum itself is exact integer arithmetic. Masking the finished
    coordinate matches a uint8 accumulator because every structure constant
    is an integer and reduction modulo 256 is a ring homomorphism.
    """
    return zorn_wrap(zorn_mul(zorn_wrap(x), zorn_wrap(y)))


def zorn_mul_step_mask(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    """Same channel, masking after every structure-constant term."""
    left = zorn_wrap(x)
    right = zorn_wrap(y)
    out = [0, 0, 0, 0, 0, 0, 0, 0]
    for dest, sign, i, j in ZORN_TERMS:
        out[dest] = (out[dest] + sign * left[i] * right[j]) & 0xFF
    return tuple(out)


def zorn_mul_mod(x: tuple[int, ...], y: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    left = tuple(c % modulus for c in x)
    right = tuple(c % modulus for c in y)
    return tuple(c % modulus for c in zorn_mul(left, right))


def garner(residues: tuple[int, ...] | list[int], moduli: tuple[int, ...] | list[int]) -> int:
    """Mixed-radix Garner lift. Result lies in [0, M) before centering is applied
    by the caller. Channel 0 may be the power-of-two residue."""
    require(len(residues) == len(moduli) and len(moduli) > 0, "garner shape")
    x = residues[0] % moduli[0]
    mprod = moduli[0]
    for residue, modulus in zip(residues[1:], moduli[1:]):
        inv = modinv(mprod % modulus, modulus)
        step = ((residue - x) * inv) % modulus
        x = x + mprod * step
        mprod *= modulus
    return x


def center_mod(value: int, modulus: int) -> int:
    """Lift into [-M/2, M/2)."""
    value %= modulus
    half = modulus // 2
    if value >= half:
        value -= modulus
    return value


def zorn_dot(xs: list[tuple[int, ...]], ws: list[tuple[int, ...]]) -> tuple[int, ...]:
    acc = (0, 0, 0, 0, 0, 0, 0, 0)
    for x, w in zip(xs, ws):
        acc = zorn_add(acc, zorn_mul(w, x))
    return acc


def zorn_dot_crt(
    xs: list[tuple[int, ...]],
    ws: list[tuple[int, ...]],
    moduli: tuple[int, ...],
) -> tuple[int, ...]:
    """Dot product on each channel, then Garner per coordinate.

    Channel 0 uses the bitmask. Later channels use remainder.
    """
    per_channel = []
    for index, modulus in enumerate(moduli):
        acc = (0, 0, 0, 0, 0, 0, 0, 0)
        for x, w in zip(xs, ws):
            if index == 0 and modulus == 256:
                prod = zorn_mul_mask(w, x)
                acc = tuple((acc[c] + prod[c]) & 0xFF for c in range(8))
            else:
                prod = zorn_mul_mod(w, x, modulus)
                acc = tuple((acc[c] + prod[c]) % modulus for c in range(8))
        per_channel.append(acc)
    mprod = 1
    for modulus in moduli:
        mprod *= modulus
    out = []
    for coord in range(8):
        residues = [per_channel[t][coord] for t in range(len(moduli))]
        lifted = center_mod(garner(residues, moduli), mprod)
        out.append(lifted)
    return tuple(out)


def _in_span(vec: tuple[int, ...], basis: list[tuple[int, ...]]) -> bool:
    # Row-reduce over F2. Append vec and see if the rank grows.
    rows = [list(v) for v in basis] + [list(vec)]
    rank = 0
    col = 0
    while rank < len(rows) and col < 8:
        pivot = None
        for i in range(rank, len(rows)):
            if rows[i][col] & 1:
                pivot = i
                break
        if pivot is None:
            col += 1
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(len(rows)):
            if i != rank and (rows[i][col] & 1):
                for j in range(8):
                    rows[i][j] ^= rows[rank][j]
        rank += 1
        col += 1
    return rank == len(basis)


def zorn_f2_proper_ideals() -> int:
    """Count nonzero elements whose two-sided ideal is proper. Expect 0."""
    proper = 0
    elements = []
    for mask in range(256):
        elements.append(tuple((mask >> i) & 1 for i in range(8)))
    for x in elements[1:]:
        span = [x]
        grew = True
        while grew:
            grew = False
            for current in list(span):
                for i in range(8):
                    e = zorn_basis(i)
                    for prod in (
                        tuple(c & 1 for c in zorn_mul(e, current)),
                        tuple(c & 1 for c in zorn_mul(current, e)),
                    ):
                        if prod == (0, 0, 0, 0, 0, 0, 0, 0):
                            continue
                        if not _in_span(prod, span):
                            span.append(prod)
                            grew = True
                            if len(span) == 8:
                                grew = False
                                break
                if len(span) == 8:
                    break
            if len(span) == 8:
                break
        if len(span) != 8:
            proper += 1
    return proper


# ---------------------------------------------------------------------------
# Layers: linear projection, rotary block, Dirac spinor.
# ---------------------------------------------------------------------------

def quantize_int8(value: int) -> int:
    if value > 127:
        return 127
    if value < -128:
        return -128
    return value


def add_tuple(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def dot_left(mul, xs: list[tuple[int, ...]], ws: list[tuple[int, ...]]) -> tuple[int, ...]:
    """y = sum_k W_k * x_k. Weight acts on the left."""
    require(len(xs) == len(ws) and len(xs) > 0, "dot shape")
    acc = mul(ws[0], xs[0])
    for x, w in zip(xs[1:], ws[1:]):
        acc = add_tuple(acc, mul(w, x))
    return acc


def linear_layer(mul, x: list[tuple[int, ...]], weight: list[list[tuple[int, ...]]]) -> list[tuple[int, ...]]:
    """Square or rectangular hypercomplex linear map.

    weight[i][j] is the algebra element taking input j to output i.
    """
    require(len(weight) > 0, "empty layer")
    outputs = []
    for row in weight:
        require(len(row) == len(x), "layer width")
        outputs.append(dot_left(mul, x, row))
    return outputs


def gaussian_rotary(vec: tuple[int, int], rotor: tuple[int, int]) -> tuple[int, int]:
    """Integer rotor. The 2 by 2 real block is [[a, -b], [b, a]]."""
    return gaussian_mul(rotor, vec)


def gaussian_rotary_matrix(vec: tuple[int, int], rotor: tuple[int, int]) -> tuple[int, int]:
    return matvec(gaussian_left_matrix(rotor), vec)


def quaternion_rotary(vec: tuple[int, int, int, int], unit: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Sandwich v |-> u v u^{-1} for a Lipschitz unit (norm 1, so inverse = conjugate)."""
    require(hamilton_norm(unit) == 1, "rotary unit must have norm 1")
    return hamilton_mul(hamilton_mul(unit, vec), hamilton_conj(unit))


def quaternion_rotary_matrix(vec: tuple[int, int, int, int], unit: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """(u v) then right-multiply by u^{-1}. Quaternions associate, so this is u v u^{-1}."""
    require(hamilton_norm(unit) == 1, "rotary unit must have norm 1")
    mid = matvec(hamilton_left_matrix(unit), vec)
    return matvec(hamilton_right_matrix(hamilton_conj(unit)), mid)


def dirac_spinor(element: tuple[int, ...], spinor: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Witness-free Cl(3,1) action on a 4-spinor: the packed M_4(Z) matrix times the column."""
    require(len(element) == 16, "Dirac element has 16 coefficients")
    return matvec(pack(element, CL31_BASIS), spinor)


def dirac_spinor_product(
    left: tuple[int, ...],
    right: tuple[int, ...],
    spinor: tuple[int, int, int, int],
) -> tuple[int, int, int, int]:
    return dirac_spinor(cl31_mul(left, right), spinor)


def dirac_spinor_matrices(
    left: tuple[int, ...],
    right: tuple[int, ...],
    spinor: tuple[int, int, int, int],
) -> tuple[int, int, int, int]:
    matrix = matmul(pack(left, CL31_BASIS), pack(right, CL31_BASIS))
    return matvec(matrix, spinor)


# ---------------------------------------------------------------------------
# Footprint, multiply counts, INT32 lane bound.
# ---------------------------------------------------------------------------

INT8_RADIUS = 128
INT32_MAX = 2**31 - 1
INT32_POW = 2**31
K1 = 131056
L2_4_MIB = 4 * 1024 * 1024
L2_24_MIB = 24 * 1024 * 1024
WIDTHS = (64, 128, 256, 512, 1024)
SPLIT_RANKS = (1, 2, 4, 8, 16)

# name, components, naive muls / product, split muls / product, accumulator rank S
ALGEBRAS = (
    ("gaussian", 2, 4, 2, 1),
    ("eisenstein", 2, 4, 2, 1),
    ("hurwitz", 4, 16, 8, 2),
    ("dirac_cl31", 16, 256, 64, 4),
    ("spin6_cl06", 64, 4096, 512, 8),
    ("zorn_e8", 8, 64, 32, 4),
)


def layer_bytes(components: int, width: int) -> dict[str, int]:
    """Parameter bytes of one square map of logical width `width`.

    Shared int8 stores one int8 per algebra component.
    Dense int8 unfolds each algebra element into `components` real lanes.
    Dense FP32 is 4 bytes per dense real coefficient. No runtime is measured.
    """
    shared = components * width * width
    dense = components * components * width * width
    return {
        "shared_int8": shared,
        "dense_int8": dense,
        "shared_fp32": 4 * shared,
        "dense_fp32": 4 * dense,
        "compression": components,
        "fits_4_shared": 1 if shared <= L2_4_MIB else 0,
        "fits_24_shared": 1 if shared <= L2_24_MIB else 0,
        "fits_4_dense_int8": 1 if dense <= L2_4_MIB else 0,
        "fits_24_dense_int8": 1 if dense <= L2_24_MIB else 0,
        "fits_4_dense_fp32": 1 if 4 * dense <= L2_4_MIB else 0,
        "fits_24_dense_fp32": 1 if 4 * dense <= L2_24_MIB else 0,
        "shared_copies_4": L2_4_MIB // shared,
        "shared_copies_24": L2_24_MIB // shared,
    }


def layer_muls(naive_per: int, split_per: int, components: int, width: int) -> dict[str, int]:
    """One token, contraction length equal to the logical width."""
    pairs = width * width
    return {
        "naive_hypercomplex_muls": pairs * naive_per,
        "split_matrix_muls": pairs * split_per,
        "dense_real_muls": (components * width) * (components * width),
    }


def k_operational(rank: int) -> int:
    require(rank in SPLIT_RANKS, "rank is outside the conservation family")
    require(K1 % rank == 0, "K_1 is not divisible by the split rank")
    return K1 // rank


def k_sharp(rank: int, radius: int = INT8_RADIUS) -> int:
    """Largest K with K * rank * radius^2 <= 2^31 - 1."""
    denom = rank * radius * radius
    return INT32_MAX // denom


def lane_peak(k: int, rank: int, radius: int = INT8_RADIUS) -> int:
    return k * rank * radius * radius


def conservation_ok(rank: int) -> bool:
    kmax = k_operational(rank)
    ratio = Fraction(rank, 1) * Fraction(kmax, K1)
    safe = lane_peak(kmax, rank) < INT32_POW and lane_peak(kmax, rank) <= INT32_MAX
    return ratio == 1 and safe


# ---------------------------------------------------------------------------
# 180-bit algebraic channel counts. Recomputed, not copied from a table.
# Split moduli contribute 2 channels, inert moduli contribute 3.
# ---------------------------------------------------------------------------

REDUNDANT_BITS = 9
CHANNEL_BITS = (90, 128, 180, 204)


def _coprime_descending(candidates: list[int], count: int, avoid: tuple[int, ...] = ()) -> list[int]:
    kept: list[int] = []
    for value in candidates:
        if len(kept) == count:
            break
        if all(gcd(value, prev) == 1 for prev in avoid) and all(gcd(value, prev) == 1 for prev in kept):
            kept.append(value)
    return kept


def _has_root_of_minus_one(n: int) -> bool:
    return any((x * x + 1) % n == 0 for x in range(n))


def _has_square(n: int, target: int) -> bool:
    want = target % n
    return any((x * x - want) % n == 0 for x in range(n))


def _prefix(mods: list[int], count: int) -> int:
    prod = 1
    for value in mods[:count]:
        prod *= value
    return prod


def gaussian_tables() -> tuple[list[int], list[int], list[int]]:
    real = _coprime_descending(list(range(256, 1, -1)), 40)
    split = _coprime_descending([n for n in range(255, 2, -2) if _has_root_of_minus_one(n)], 22)
    inert = _coprime_descending(list(range(256, 1, -1)), 18, tuple(split))
    return real, split, inert


def eisenstein_tables() -> tuple[list[int], list[int]]:
    split = _coprime_descending(
        [n for n in range(255, 2, -2) if gcd(n, 3) == 1 and _has_square(n, -3)],
        23,
    )
    inert = _coprime_descending(list(range(256, 1, -1)), 18, tuple(split))
    return split, inert


def _best_channels(split: list[int], inert: list[int], need: int) -> tuple[int, int, int]:
    best: tuple[int, int, int] | None = None
    for a in range(len(split) + 1):
        pa = _prefix(split, a)
        for b in range(len(inert) + 1):
            if pa * _prefix(inert, b) >= need:
                channels = 2 * a + 3 * b
                if best is None or channels < best[0]:
                    best = (channels, a, b)
    require(best is not None, "channel table cannot cover the bit budget")
    return best


def channel_plan(kind: str, bits: int) -> tuple[int, int, int]:
    need = (1 << (bits + REDUNDANT_BITS)) + (1 << (bits + REDUNDANT_BITS - 20))
    if kind == "gaussian":
        _real, split, inert = gaussian_tables()
    elif kind == "eisenstein":
        split, inert = eisenstein_tables()
    else:
        raise ExactError("unknown channel plan")
    return _best_channels(split, inert, need)


# ---------------------------------------------------------------------------
# FP32 baseline. math is used only in this section.
# ---------------------------------------------------------------------------

def fp32_round_int(value: int) -> int:
    """Nearest binary32 integer, ties to even. Exact for every Python int."""
    sign = -1 if value < 0 else 1
    mag = -value if value < 0 else value
    if mag < (1 << 24):
        return sign * mag
    shift = mag.bit_length() - 24
    unit = 1 << shift
    q, r = divmod(mag, unit)
    half = unit >> 1
    if r > half or (r == half and (q & 1) == 1):
        q += 1
    return sign * q * unit


def fp32_round_float(value: float) -> float:
    """Binary32 rounding of a Python float, ties to even. Uses math."""
    if value == 0.0:
        return 0.0
    sign = math.copysign(1.0, value)
    mag = math.fabs(value)
    mant, exp = math.frexp(mag)
    scaled = math.ldexp(mant, 24)
    down = math.floor(scaled)
    frac = scaled - down
    if frac > 0.5 or (frac == 0.5 and (int(down) & 1) == 1):
        down += 1.0
    rounded = math.ldexp(down, exp - 24)
    if sign < 0.0:
        return math.copysign(rounded, sign)
    return rounded


def fp32_baseline() -> dict[str, int]:
    """Show a real binary32 gap next to an integer lane that stays exact.

    2^24 + 1 is not a binary32 value. A running binary32 sum of the odd
    products 127*127 also leaves the 24-bit mantissa. The integer product
    of those same terms is exact.
    """
    gap_input = (1 << 24) + 1
    gap = gap_input - fp32_round_int(gap_input)
    via_math = int(fp32_round_float(float(gap_input)))
    require(via_math == fp32_round_int(gap_input), "math binary32 rounding disagreed")
    term = 127 * 127
    terms = 1041
    acc = 0
    for _ in range(terms):
        acc = fp32_round_int(acc + term)
    exact = term * terms
    return {
        "mantissa_gap": gap,
        "running_exact": exact,
        "running_fp32": acc,
        "running_drift": exact - acc,
    }


# ---------------------------------------------------------------------------
# Verification.
# ---------------------------------------------------------------------------

def _max_abs_diff(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    require(len(a) == len(b), "length mismatch")
    peak = 0
    for left, right in zip(a, b):
        diff = left - right
        if diff < 0:
            diff = -diff
        if diff > peak:
            peak = diff
    return peak


def check_complex_family() -> dict[str, int]:
    prime = 241
    require(is_prime(prime), "241 is not prime")
    gaussian = GaussianSplit(prime)
    eisenstein = EisensteinSplit(prime)
    g_bad = 0
    e_bad = 0
    rot_bad = 0
    share_bad = 0
    g_axis = (gaussian.encode((1, 0)), gaussian.encode((0, 1)))
    e_axis = (eisenstein.encode((1, 0)), eisenstein.encode((0, 1)))
    for ar in range(prime):
        for ai in range(prime):
            elem = (ar, ai)
            if gaussian.decode(gaussian.encode(elem)) != elem:
                g_bad += 1
            if eisenstein.decode(eisenstein.encode(elem)) != elem:
                e_bad += 1
            g_lin = ((ar * g_axis[0][0] + ai * g_axis[1][0]) % prime, (ar * g_axis[0][1] + ai * g_axis[1][1]) % prime)
            e_lin = ((ar * e_axis[0][0] + ai * e_axis[1][0]) % prime, (ar * e_axis[0][1] + ai * e_axis[1][1]) % prime)
            if gaussian.encode(elem) != g_lin:
                g_bad += 1
            if eisenstein.encode(elem) != e_lin:
                e_bad += 1
    # Basis products, homogeneity of the encoding, and every field element
    # times each basis element on either side. Both maps are bilinear, so this
    # fixes the product on the whole plane once the encoding is linear.
    basis2 = ((1, 0), (0, 1))
    for left in basis2:
        for right in basis2:
            if center_tuple(gaussian.mul(left, right), prime) != center_tuple(gaussian_mul(left, right), prime):
                g_bad += 1
            if center_tuple(eisenstein.mul(left, right), prime) != center_tuple(eisenstein_mul(left, right), prime):
                e_bad += 1
        for scale in range(prime):
            elem = ((scale * left[0]) % prime, (scale * left[1]) % prime)
            g_enc = gaussian.encode(elem)
            g_base = gaussian.encode(left)
            if g_enc != ((scale * g_base[0]) % prime, (scale * g_base[1]) % prime):
                g_bad += 1
            e_enc = eisenstein.encode(elem)
            e_base = eisenstein.encode(left)
            if e_enc != ((scale * e_base[0]) % prime, (scale * e_base[1]) % prime):
                e_bad += 1
    for ar in range(prime):
        for ai in range(prime):
            elem = (ar, ai)
            for basis_elem in basis2:
                for mul_g, mul_e, left, right in (
                    (gaussian.mul, eisenstein.mul, elem, basis_elem),
                    (gaussian.mul, eisenstein.mul, basis_elem, elem),
                ):
                    if center_tuple(mul_g(left, right), prime) != center_tuple(gaussian_mul(left, right), prime):
                        g_bad += 1
                    if center_tuple(mul_e(left, right), prime) != center_tuple(eisenstein_mul(left, right), prime):
                        e_bad += 1
    # Every int8 element against its coordinate swap, plus the real 2 by 2 blocks.
    for ar in range(-128, 128):
        for ai in range(-128, 128):
            left = (ar, ai)
            right = (ai, ar)
            g_ref = center_tuple(gaussian_mul(left, right), prime)
            g_got = center_tuple(gaussian.mul(left, right), prime)
            if g_ref != g_got:
                g_bad += 1
            e_ref = center_tuple(eisenstein_mul(left, right), prime)
            e_got = center_tuple(eisenstein.mul(left, right), prime)
            if e_ref != e_got:
                e_bad += 1
            if gaussian_rotary(left, right) != gaussian_rotary_matrix(left, right):
                rot_bad += 1
            unfolded = matvec(gaussian_left_matrix(right), left)
            if unfolded != gaussian_mul(right, left):
                share_bad += 1
            unfolded_e = matvec(eisenstein_left_matrix(right), left)
            if unfolded_e != eisenstein_mul(right, left):
                share_bad += 1
    # 4096 extra pairs past the basis reduction above.
    rng = LCG(1)
    for _ in range(4096):
        left = (rng.below(prime), rng.below(prime))
        right = (rng.below(prime), rng.below(prime))
        if center_tuple(gaussian.mul(left, right), prime) != center_tuple(gaussian_mul(left, right), prime):
            g_bad += 1
        if center_tuple(eisenstein.mul(left, right), prime) != center_tuple(eisenstein_mul(left, right), prime):
            e_bad += 1
    # Small W8A8 layer, exact integer accumulation, both algebras.
    rng = LCG(2)
    width = 4
    x = [(rng.int8(), rng.int8()) for _ in range(width)]
    g_weight = [[(rng.int8(), rng.int8()) for _ in range(width)] for _ in range(width)]
    e_weight = [[(rng.int8(), rng.int8()) for _ in range(width)] for _ in range(width)]
    g_out = linear_layer(gaussian_mul, x, g_weight)
    e_out = linear_layer(eisenstein_mul, x, e_weight)
    for i in range(width):
        g_acc = (0, 0)
        e_acc = (0, 0)
        for j in range(width):
            g_acc = add_tuple(g_acc, gaussian_mul(g_weight[i][j], x[j]))
            e_acc = add_tuple(e_acc, eisenstein_mul(e_weight[i][j], x[j]))
        g_split = (0, 0)
        e_split = (0, 0)
        for j in range(width):
            g_split = add_tuple(g_split, gaussian.mul(g_weight[i][j], x[j]))
            e_split = add_tuple(e_split, eisenstein.mul(e_weight[i][j], x[j]))
        if center_tuple(g_acc, prime) != center_tuple(g_split, prime):
            g_bad += 1
        if center_tuple(e_acc, prime) != center_tuple(e_split, prime):
            e_bad += 1
        if g_out[i] != g_acc or e_out[i] != e_acc:
            share_bad += 1
    # Quantization residual is separate from algebraic drift.
    residual = 0
    for raw in (200, -200, 127, -128, 0, 128, -129):
        q = quantize_int8(raw)
        diff = raw - q
        if diff < 0:
            diff = -diff
        residual += diff
    return {
        "gaussian_drift": g_bad,
        "eisenstein_drift": e_bad,
        "rotary_drift": rot_bad,
        "weight_share_drift": share_bad,
        "quant_residual_sample": residual,
        "gaussian_layer_0": g_out[0][0],
        "eisenstein_layer_0": e_out[0][0],
    }


def check_hurwitz() -> dict[str, int]:
    prime = 251
    require(is_prime(prime), "251 is not prime")
    split = HurwitzSplit(prime)
    basis = tuple(tuple(1 if j == i else 0 for j in range(4)) for i in range(4))
    basis_bad = 0
    for left in basis:
        encoded = hurwitz_decode(
            hurwitz_matrix(left, split.s, split.t, prime),
            split.s,
            split.t,
            split.inv2,
            prime,
        )
        if encoded != left:
            basis_bad += 1
        for right in basis:
            ref = tuple(c % prime for c in hamilton_mul(left, right))
            got = split.mul(left, right)
            if ref != got:
                basis_bad += 1
            unfolded = matvec(hamilton_left_matrix(left), right)
            if unfolded != hamilton_mul(left, right):
                basis_bad += 1
            unfolded_right = matvec(hamilton_right_matrix(right), left)
            if unfolded_right != hamilton_mul(left, right):
                basis_bad += 1
    rng = LCG(3)
    sample_bad = 0
    for _ in range(256):
        left = (rng.int8(), rng.int8(), rng.int8(), rng.int8())
        right = (rng.int8(), rng.int8(), rng.int8(), rng.int8())
        ref = center_tuple(hamilton_mul(left, right), prime)
        got = center_tuple(split.mul(left, right), prime)
        if ref != got:
            sample_bad += 1
    rotary_bad = 0
    rng = LCG(4)
    vectors = [(rng.int8(), rng.int8(), rng.int8(), rng.int8()) for _ in range(32)]
    for unit in LIPSCHITZ_UNITS:
        require(hamilton_norm(unit) == 1, "unit norm")
        for vec in vectors:
            via_mul = quaternion_rotary(vec, unit)
            via_mat = quaternion_rotary_matrix(vec, unit)
            if via_mul != via_mat:
                rotary_bad += 1
            if hamilton_norm(via_mul) != hamilton_norm(vec):
                rotary_bad += 1
    rng = LCG(5)
    width = 3
    x = [(rng.int8(), rng.int8(), rng.int8(), rng.int8()) for _ in range(width)]
    weight = [[(rng.int8(), rng.int8(), rng.int8(), rng.int8()) for _ in range(width)] for _ in range(width)]
    layer_bad = 0
    cayley_out = linear_layer(hamilton_mul, x, weight)
    for i in range(width):
        acc_m = None
        for j in range(width):
            prod = matvec(hamilton_left_matrix(weight[i][j]), x[j])
            acc_m = prod if acc_m is None else add_tuple(acc_m, prod)
        if acc_m != cayley_out[i]:
            layer_bad += 1
        acc_s = (0, 0, 0, 0)
        for j in range(width):
            acc_s = add_tuple(acc_s, split.mul(weight[i][j], x[j]))
        if center_tuple(cayley_out[i], prime) != center_tuple(acc_s, prime):
            layer_bad += 1
    return {
        "d4_obstruction": d4_mod2_obstruction(),
        "basis_drift": basis_bad,
        "sample_drift": sample_bad,
        "rotary_drift": rotary_bad,
        "layer_drift": layer_bad,
        "mod256_rejected": 1,
    }


def _generator_square_failures(generators, squares) -> int:
    bad = 0
    dim = len(generators[0])
    for i, gen in enumerate(generators):
        if not entries_in_unit(gen):
            bad += 1
        if matmul(gen, gen) != eye(dim, squares[i]):
            bad += 1
        for j in range(i + 1, len(generators)):
            ab = matmul(gen, generators[j])
            ba = matmul(generators[j], gen)
            if ab != mat_scale(ba, -1):
                bad += 1
    return bad


def _basis_product_failures(law: CliffordLaw, basis, scale: int) -> int:
    bad = 0
    for i in range(law.rank):
        row = law.table[i]
        for j in range(law.rank):
            sign, k = row[j]
            got = matmul(basis[i], basis[j])
            expect = mat_scale(basis[k], sign)
            if got != expect:
                bad += 1
            elif frobenius(got, basis[k]) != sign * scale:
                bad += 1
    return bad


def check_clifford() -> dict[str, int]:
    rel31 = _generator_square_failures(CL31_GENERATORS, CL31_SQUARES)
    rel06 = _generator_square_failures(CL06_GENERATORS, (-1, -1, -1, -1, -1, -1))
    basis31 = _basis_product_failures(CL31_LAW, CL31_BASIS, CL31_GRAM)
    basis06 = _basis_product_failures(CL06_LAW, CL06_BASIS, CL06_GRAM)
    # Determinant valuation: gram^ (rank/2) = 2^valuation.
    # gram 4 = 2^2 and rank 16 => 2^(2*8) = 2^16.
    # gram 8 = 2^3 and rank 64 => 2^(3*32) = 2^96.
    det31 = (CL31_GRAM.bit_length() - 1) * (len(CL31_BASIS) // 2)
    det06 = (CL06_GRAM.bit_length() - 1) * (len(CL06_BASIS) // 2)
    rng = LCG(6)
    layer31 = 0
    for _ in range(8):
        left = tuple(rng.int8() for _i in range(16))
        right = tuple(rng.int8() for _i in range(16))
        if cl31_mul(left, right) != cl31_mul_matrix(left, right):
            layer31 += 1
    rng = LCG(7)
    width = 2
    x = [tuple(rng.int8() for _i in range(16)) for _ in range(width)]
    weight = [[tuple(rng.int8() for _i in range(16)) for _ in range(width)] for _ in range(width)]
    cayley = linear_layer(cl31_mul, x, weight)
    for i in range(width):
        acc = None
        for j in range(width):
            prod = cl31_mul_matrix(weight[i][j], x[j])
            acc = prod if acc is None else add_tuple(acc, prod)
        if acc != cayley[i]:
            layer31 += 1
    spinor_bad = 0
    rng = LCG(8)
    for _ in range(16):
        left = tuple(rng.int8() for _i in range(16))
        right = tuple(rng.int8() for _i in range(16))
        spinor = (rng.int8(), rng.int8(), rng.int8(), rng.int8())
        if dirac_spinor_product(left, right, spinor) != dirac_spinor_matrices(left, right, spinor):
            spinor_bad += 1
    # Basis spinors too: the representation identity on the four axis columns.
    for i in range(16):
        for j in range(16):
            left = tuple(1 if k == i else 0 for k in range(16))
            right = tuple(1 if k == j else 0 for k in range(16))
            for axis in range(4):
                spinor = tuple(1 if k == axis else 0 for k in range(4))
                if dirac_spinor_product(left, right, spinor) != dirac_spinor_matrices(left, right, spinor):
                    spinor_bad += 1
    rng = LCG(9)
    layer06 = 0
    for _ in range(4):
        left = tuple(rng.int8() for _i in range(64))
        right = tuple(rng.int8() for _i in range(64))
        if cl06_mul(left, right) != cl06_mul_matrix(left, right):
            layer06 += 1
    x6 = [tuple(rng.int8() for _i in range(64)) for _ in range(2)]
    w6 = [[tuple(rng.int8() for _i in range(64)) for _ in range(2)] for _ in range(2)]
    cayley6 = linear_layer(cl06_mul, x6, w6)
    for i in range(2):
        acc = None
        for j in range(2):
            prod = cl06_mul_matrix(w6[i][j], x6[j])
            acc = prod if acc is None else add_tuple(acc, prod)
        if acc != cayley6[i]:
            layer06 += 1
    return {
        "cl31_gram": CL31_GRAM,
        "cl06_gram": CL06_GRAM,
        "cl31_det_two": det31,
        "cl06_det_two": det06,
        "cl31_relation_failures": rel31,
        "cl06_relation_failures": rel06,
        "cl31_basis_failures": basis31,
        "cl06_basis_failures": basis06,
        "cl31_layer_drift": layer31,
        "cl06_layer_drift": layer06,
        "dirac_spinor_drift": spinor_bad,
        "lagrange_witnesses": 0,
    }


def check_zorn() -> dict[str, int]:
    basis_bad = 0
    for i in range(8):
        for j in range(8):
            left = zorn_basis(i)
            right = zorn_basis(j)
            if zorn_mul(left, right) != zorn_mul_cayley(left, right):
                basis_bad += 1
            if zorn_mul(left, right) != zorn_mul_terms(left, right):
                basis_bad += 1
    term_count = len(ZORN_TERMS)
    # Mod 2, every pair. 0 mismatches means the bitmask channel agrees with
    # the Cayley table on the field where simplicity is claimed.
    mod2_bad = 0
    for mask_a in range(256):
        left = tuple((mask_a >> i) & 1 for i in range(8))
        for mask_b in range(256):
            right = tuple((mask_b >> i) & 1 for i in range(8))
            formula = tuple(c & 1 for c in zorn_mul(left, right))
            table = tuple(c & 1 for c in zorn_mul_cayley(left, right))
            if formula != table:
                mod2_bad += 1
    e1 = zorn_basis(0)
    e2 = zorn_basis(7)
    idem = 0
    if zorn_mul(e1, e1) != e1 or zorn_mul(e2, e2) != e2:
        idem += 1
    if zorn_mul(e1, e2) != (0, 0, 0, 0, 0, 0, 0, 0):
        idem += 1
    if zorn_mul(e2, e1) != (0, 0, 0, 0, 0, 0, 0, 0):
        idem += 1
    unit = (1, 0, 0, 0, 0, 0, 0, 1)
    if zorn_norm(unit) != 1 or zorn_mul(unit, e1) != e1:
        idem += 1
    proper = zorn_f2_proper_ideals()
    # Mask agrees with remainder, including negatives, and the two mask
    # schedules agree with each other.
    mask_bad = 0
    for value in list(range(-2048, 2049)) + [-(1 << 20), (1 << 20) - 1, -128 * -128, 127 * -128]:
        if (value & 0xFF) != (value % 256):
            mask_bad += 1
    rng = LCG(10)
    wrap_bad = 0
    norm_bad = 0
    for _ in range(128):
        left = tuple(rng.int8() for _i in range(8))
        right = tuple(rng.int8() for _i in range(8))
        exact = zorn_mul(left, right)
        if zorn_mul_cayley(left, right) != exact or zorn_mul_terms(left, right) != exact:
            wrap_bad += 1
        if zorn_mul_mask(left, right) != zorn_mul_step_mask(left, right):
            wrap_bad += 1
        if zorn_mul_mask(left, right) != zorn_wrap(exact):
            wrap_bad += 1
        if zorn_norm(exact) != zorn_norm(left) * zorn_norm(right):
            norm_bad += 1
        for modulus in (2, 256, 251, 241):
            reduced = tuple(c % modulus for c in exact)
            if zorn_mul_mod(left, right, modulus) != reduced:
                wrap_bad += 1
    moduli = (256, 251, 241, 239)
    for modulus in moduli:
        require(modulus == 256 or is_prime(modulus), "CRT modulus is not prime")
    mprod = 1
    for modulus in moduli:
        mprod *= modulus
    crt_bad = 0
    rng = LCG(11)
    for _ in range(32):
        left = tuple(rng.int8() for _i in range(8))
        right = tuple(rng.int8() for _i in range(8))
        exact = zorn_mul(left, right)
        residues = []
        for index, modulus in enumerate(moduli):
            if index == 0:
                residues.append(zorn_mul_mask(left, right))
            else:
                residues.append(zorn_mul_mod(left, right, modulus))
        for coord in range(8):
            lifted = center_mod(garner([residues[t][coord] for t in range(len(moduli))], moduli), mprod)
            if lifted != exact[coord]:
                crt_bad += 1
    # K = 4 int8 dot. Peak coordinate magnitude is far below M/2.
    rng = LCG(12)
    xs = [tuple(rng.int8() for _i in range(8)) for _ in range(4)]
    ws = [tuple(rng.int8() for _i in range(8)) for _ in range(4)]
    exact_dot = zorn_dot(xs, ws)
    crt_dot = zorn_dot_crt(xs, ws, moduli)
    if exact_dot != crt_dot:
        crt_bad += _max_abs_diff(exact_dot, crt_dot)
    # Worst-case sign-aligned output 0: four products of (-128)*(-128).
    worst_left = (-128, -128, -128, -128, 0, 0, 0, 0)
    worst_right = (-128, 0, 0, 0, -128, -128, -128, 0)
    worst = zorn_mul(worst_left, worst_right)
    require(worst[0] == 4 * 128 * 128, "output 0 did not hit 4 * 128^2")
    half = mprod // 2
    require(abs(worst[0]) < half, "CRT dynamic range does not cover one worst product")
    worst_lift = center_mod(
        garner([zorn_mul_mask(worst_left, worst_right)[0]] + [zorn_mul_mod(worst_left, worst_right, m)[0] for m in moduli[1:]], moduli),
        mprod,
    )
    if worst_lift != worst[0]:
        crt_bad += 1
    # Layer of width 3 against the Cayley table.
    width = 3
    x = [tuple(rng.int8() for _i in range(8)) for _ in range(width)]
    weight = [[tuple(rng.int8() for _i in range(8)) for _ in range(width)] for _ in range(width)]
    layer_bad = 0
    cayley = linear_layer(zorn_mul, x, weight)
    table = linear_layer(zorn_mul_cayley, x, weight)
    terms = linear_layer(zorn_mul_terms, x, weight)
    for i in range(width):
        if cayley[i] != table[i] or cayley[i] != terms[i]:
            layer_bad += 1
    return {
        "basis_drift": basis_bad,
        "structure_terms": term_count,
        "mod2_drift": mod2_bad,
        "idempotent_failures": idem,
        "proper_ideals_f2": proper,
        "mask_drift": mask_bad,
        "wrap_drift": wrap_bad,
        "norm_drift": norm_bad,
        "crt_drift": crt_bad,
        "layer_drift": layer_bad,
        "crt_modulus_product": mprod,
        "worst_coord0": worst[0],
    }


def check_bounds() -> dict[str, int]:
    out = {
        "k1": K1,
        "radius": INT8_RADIUS,
        "peak_k1": lane_peak(K1, 1),
        "peak_overflow": lane_peak(131072, 1),
        "int32_max": INT32_MAX,
        "int32_pow": INT32_POW,
    }
    require(lane_peak(K1, 1) < INT32_POW, "K_1 peak is not under 2^31")
    require(lane_peak(K1, 1) <= INT32_MAX, "K_1 peak exceeds INT32_MAX")
    require(lane_peak(131072, 1) == INT32_POW, "131072 * 128^2 is not 2^31")
    require(k_sharp(1) == 131071, "sharp scalar K is not 131071")
    require(lane_peak(131071, 1) <= INT32_MAX, "sharp scalar peak does not fit")
    require(lane_peak(131072, 1) > INT32_MAX, "overflow length still fits")
    for rank in SPLIT_RANKS:
        kmax = k_operational(rank)
        sharp = k_sharp(rank)
        require(conservation_ok(rank), "conservation law failed")
        require(lane_peak(sharp, rank) <= INT32_MAX, "sharp peak does not fit")
        require(lane_peak(sharp + 1, rank) > INT32_MAX, "sharp+1 still fits")
        out["k_op_%d" % rank] = kmax
        out["k_sharp_%d" % rank] = sharp
        out["ratio_num_%d" % rank] = (rank * kmax) // gcd(rank * kmax, K1)
        out["ratio_den_%d" % rank] = K1 // gcd(rank * kmax, K1)
    # Signed centered Spin(6) tile at prime 251: residues -125..125, rank 8.
    radius = 251 // 2
    sharp_251 = k_sharp(8, radius)
    require(sharp_251 == 17179, "p=251 signed K is not 17179")
    require(lane_peak(17179, 8, radius) <= INT32_MAX, "17179 does not fit")
    require(lane_peak(17180, 8, radius) > INT32_MAX, "17180 still fits")
    out["k_p251_r8_safe"] = sharp_251
    out["k_p251_r8_first_fail"] = sharp_251 + 1
    out["peak_p251_safe"] = lane_peak(17179, 8, radius)
    out["peak_p251_fail"] = lane_peak(17180, 8, radius)
    # Unsigned Zorn channel: four terms, factors in 0..255.
    unsigned_term = 255 * 255
    unsigned_rank = 4
    unsigned_safe = INT32_MAX // (unsigned_rank * unsigned_term)
    require(unsigned_safe * unsigned_rank * unsigned_term <= INT32_MAX, "unsigned safe peak")
    require((unsigned_safe + 1) * unsigned_rank * unsigned_term > INT32_MAX, "unsigned next still fits")
    out["k_zorn_u8_safe"] = unsigned_safe
    out["k_zorn_u8_first_fail"] = unsigned_safe + 1
    # Running sum of 64 worst scalar products equals the closed form.
    running = 0
    for _ in range(64):
        running += INT8_RADIUS * INT8_RADIUS
    require(running == lane_peak(64, 1), "running lane disagreed with the closed form")
    out["running_64"] = running
    return out


def check_footprint() -> list[str]:
    lines = []
    checksum = 0
    for name, components, naive_per, split_per, rank in ALGEBRAS:
        require(naive_per == components * components, "naive multiply count is not n^2")
        require(components % split_per == 0 or naive_per % split_per == 0, "split does not divide the naive count")
        require(naive_per // split_per * split_per == naive_per, "split does not divide naive")
        for width in WIDTHS:
            bytes_row = layer_bytes(components, width)
            muls = layer_muls(naive_per, split_per, components, width)
            require(muls["naive_hypercomplex_muls"] == muls["dense_real_muls"], "dense and naive diverged")
            require(
                muls["naive_hypercomplex_muls"] // muls["split_matrix_muls"] == naive_per // split_per,
                "reduction changed with width",
            )
            checksum += bytes_row["shared_int8"]
            checksum += bytes_row["dense_int8"]
            checksum += bytes_row["dense_fp32"]
            checksum += muls["split_matrix_muls"]
            lines.append(
                "layer %s d=%d shared_int8=%d dense_int8=%d dense_fp32=%d "
                "naive_muls=%d split_muls=%d dense_muls=%d "
                "fit4_shared=%d fit24_shared=%d fit4_dense=%d fit24_dense=%d "
                "copies4=%d copies24=%d compression=%d reduction=%d"
                % (
                    name,
                    width,
                    bytes_row["shared_int8"],
                    bytes_row["dense_int8"],
                    bytes_row["dense_fp32"],
                    muls["naive_hypercomplex_muls"],
                    muls["split_matrix_muls"],
                    muls["dense_real_muls"],
                    bytes_row["fits_4_shared"],
                    bytes_row["fits_24_shared"],
                    bytes_row["fits_4_dense_int8"],
                    bytes_row["fits_24_dense_int8"],
                    bytes_row["shared_copies_4"],
                    bytes_row["shared_copies_24"],
                    bytes_row["compression"],
                    naive_per // split_per,
                )
            )
        lines.append("accum_rank %s S=%d K_op=%d K_sharp=%d" % (name, rank, k_operational(rank), k_sharp(rank)))
    # Single-product tiles. These match the 4 MiB and 24 MiB budgets exactly
    # where the division is exact.
    m8 = 64
    zorn_bytes = 8
    triple_m8 = 3 * m8
    triple_zorn = 3 * zorn_bytes
    require(L2_4_MIB // triple_m8 == 21845, "4 MiB M8 triple count changed")
    require(L2_24_MIB // triple_m8 == 131072, "24 MiB M8 triple count changed")
    require(L2_24_MIB % triple_m8 == 0, "24 MiB is not an exact multiple of the M8 triple")
    require(L2_4_MIB // zorn_bytes == 524288, "4 MiB Zorn element count changed")
    require(L2_24_MIB // zorn_bytes == 3145728, "24 MiB Zorn element count changed")
    lines.append(
        "tiles m8=%d m8_triple=%d triples4=%d triples24=%d zorn=%d zorn_triple=%d zorn4=%d zorn24=%d"
        % (
            m8,
            triple_m8,
            L2_4_MIB // triple_m8,
            L2_24_MIB // triple_m8,
            zorn_bytes,
            triple_zorn,
            L2_4_MIB // zorn_bytes,
            L2_24_MIB // zorn_bytes,
        )
    )
    lines.append("footprint_checksum %d" % checksum)
    return lines


def check_channels() -> list[str]:
    lines = []
    for kind in ("gaussian", "eisenstein"):
        for bits in CHANNEL_BITS:
            channels, split_n, inert_n = channel_plan(kind, bits)
            lines.append(
                "channels %s bits=%d algebraic=%d split_moduli=%d inert_moduli=%d"
                % (kind, bits, channels, split_n, inert_n)
            )
    return lines


def verify_all() -> list[str]:
    require(CL31_GRAM == 4 and CL06_GRAM == 8, "unexpected Clifford gram scale")
    complex_rows = check_complex_family()
    hurwitz_rows = check_hurwitz()
    clifford_rows = check_clifford()
    zorn_rows = check_zorn()
    bound_rows = check_bounds()
    fp32_rows = fp32_baseline()
    require(fp32_rows["mantissa_gap"] == 1, "binary32 did not drop 2^24+1")
    require(fp32_rows["running_drift"] != 0, "binary32 running sum was exact")
    drift_keys = (
        complex_rows["gaussian_drift"]
        + complex_rows["eisenstein_drift"]
        + complex_rows["rotary_drift"]
        + complex_rows["weight_share_drift"]
        + hurwitz_rows["basis_drift"]
        + hurwitz_rows["sample_drift"]
        + hurwitz_rows["rotary_drift"]
        + hurwitz_rows["layer_drift"]
        + hurwitz_rows["d4_obstruction"]
        + clifford_rows["cl31_relation_failures"]
        + clifford_rows["cl06_relation_failures"]
        + clifford_rows["cl31_basis_failures"]
        + clifford_rows["cl06_basis_failures"]
        + clifford_rows["cl31_layer_drift"]
        + clifford_rows["cl06_layer_drift"]
        + clifford_rows["dirac_spinor_drift"]
        + zorn_rows["basis_drift"]
        + zorn_rows["mod2_drift"]
        + zorn_rows["idempotent_failures"]
        + zorn_rows["proper_ideals_f2"]
        + zorn_rows["mask_drift"]
        + zorn_rows["wrap_drift"]
        + zorn_rows["norm_drift"]
        + zorn_rows["crt_drift"]
        + zorn_rows["layer_drift"]
    )
    require(drift_keys == 0, "integer drift is not zero")
    lines = ["holosphere_algebra_bridge exact_integer_verification"]
    lines.append("integer_drift %d" % drift_keys)
    lines.append("lagrange_witnesses %d" % clifford_rows["lagrange_witnesses"])
    lines.append("cl31_gram %d" % clifford_rows["cl31_gram"])
    lines.append("cl06_gram %d" % clifford_rows["cl06_gram"])
    lines.append("cl31_det_two %d" % clifford_rows["cl31_det_two"])
    lines.append("cl06_det_two %d" % clifford_rows["cl06_det_two"])
    lines.append("zorn_structure_terms %d" % zorn_rows["structure_terms"])
    lines.append("zorn_proper_ideals_f2 %d" % zorn_rows["proper_ideals_f2"])
    lines.append("zorn_crt_product %d" % zorn_rows["crt_modulus_product"])
    lines.append("zorn_worst_coord0 %d" % zorn_rows["worst_coord0"])
    lines.append("hurwitz_mod256_split_rejected %d" % hurwitz_rows["mod256_rejected"])
    lines.append("quant_residual_sample %d" % complex_rows["quant_residual_sample"])
    lines.append(
        "fp32_mantissa_gap %d fp32_running_exact %d fp32_running_rounded %d fp32_running_drift %d"
        % (
            fp32_rows["mantissa_gap"],
            fp32_rows["running_exact"],
            fp32_rows["running_fp32"],
            fp32_rows["running_drift"],
        )
    )
    for rank in SPLIT_RANKS:
        lines.append(
            "conservation S=%d K_op=%d K_sharp=%d ratio=%d/%d peak_op=%d"
            % (
                rank,
                bound_rows["k_op_%d" % rank],
                bound_rows["k_sharp_%d" % rank],
                bound_rows["ratio_num_%d" % rank],
                bound_rows["ratio_den_%d" % rank],
                lane_peak(bound_rows["k_op_%d" % rank], rank),
            )
        )
    lines.append(
        "scalar_cutoff K1=%d peak_K1=%d K_overflow=%d peak_overflow=%d sharp=%d"
        % (K1, bound_rows["peak_k1"], 131072, bound_rows["peak_overflow"], k_sharp(1))
    )
    lines.append(
        "spin6_p251_signed safe=%d first_fail=%d peak_safe=%d peak_fail=%d"
        % (
            bound_rows["k_p251_r8_safe"],
            bound_rows["k_p251_r8_first_fail"],
            bound_rows["peak_p251_safe"],
            bound_rows["peak_p251_fail"],
        )
    )
    lines.append(
        "zorn_uint8_channel safe=%d first_fail=%d"
        % (bound_rows["k_zorn_u8_safe"], bound_rows["k_zorn_u8_first_fail"])
    )
    lines.extend(check_channels())
    lines.extend(check_footprint())
    lines.append("status pass")
    return lines


def main() -> int:
    lines = verify_all()
    sys.stdout.write("\n".join(lines))
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
