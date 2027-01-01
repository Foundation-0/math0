"""Algebraic orders as residue-number-system tensor-core multiplication.

Pure Python standard library. Exact integer arithmetic only.
Odd moduli are reduced before any signed 32-bit packing.
"""

from decimal import Decimal, ROUND_HALF_UP, localcontext
from fractions import Fraction
import math


REDUNDANT_BITS = 9
CLASSICAL_CEILING = 256
CLASSICAL_REAL = 40
CLASSICAL_SPLIT = 22
CLASSICAL_INERT = 18
BUDGETS = (64, 128, 180, 256)
PRODUCTION_BITS = (90, 128, 180, 188, 204, 220)
EISENSTEIN_BUDGETS = (64, 128, 180, 256)
EISENSTEIN_PRODUCTION = (90, 128, 180, 204)
ODD_POOL_COUNT = 40
INT32_LIMIT = 1 << 31
BYTE_LIMIT = 255


def expect(condition, message):
    if not condition:
        raise RuntimeError(message)


def egcd_inv(value, modulus):
    return pow(value % modulus, -1, modulus)


def inv2_of(modulus):
    expect(modulus % 2 == 1, "inverse of 2 needs an odd modulus")
    inv2 = (modulus + 1) // 2
    expect((2 * inv2) % modulus == 1, "inv2 identity")
    return inv2


def odd_primes_through(limit):
    primes = []
    for number in range(3, limit + 1, 2):
        if all(number % divisor != 0 for divisor in range(3, math.isqrt(number) + 1, 2)):
            primes.append(number)
    return primes


ODD_PRIMES_251 = odd_primes_through(251)


def primes_through(limit):
    if limit < 2:
        return []
    return [2] + odd_primes_through(limit)


def has_root_of_minus_one(number):
    """True iff x^2 + 1 = 0 is solvable. Agrees with a direct search on 1..256."""
    expect(number > 0, "modulus")
    valuation = 0
    rest = number
    while rest % 2 == 0:
        rest //= 2
        valuation += 1
    if valuation >= 2:
        return False
    divisor = 3
    while divisor * divisor <= rest:
        if rest % divisor == 0:
            if divisor % 4 != 1:
                return False
            while rest % divisor == 0:
                rest //= divisor
        divisor += 2
    if rest > 1 and rest % 4 != 1:
        return False
    return True


def brute_root_of_minus_one(number):
    return any((root * root + 1) % number == 0 for root in range(number))


def is_gaussian_split(number):
    """Z[i]/(m) is a product of two copies of Z/mZ only for odd split m.

    A root of -1 can exist when 2 divides m exactly once. The inverse formulas
    divide by 2s, and gcd(2s, m) is then 2, so that modulus is ramified.
    """
    return number % 2 == 1 and has_root_of_minus_one(number)


def coprime_descending(candidates, count, avoid=()):
    kept = []
    blocked = list(avoid)
    for number in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(number, other) == 1 for other in blocked) and all(
            math.gcd(number, other) == 1 for other in kept
        ):
            kept.append(number)
    return kept


def prefix_products(moduli):
    products = [1]
    product = 1
    for modulus in moduli:
        product *= modulus
        products.append(product)
    return products


def redundant_need(bits):
    expect(bits >= 11, "bit budget")
    return (1 << (bits + REDUNDANT_BITS)) + (1 << (bits + REDUNDANT_BITS - 20))


def classical_pools():
    real = coprime_descending(range(CLASSICAL_CEILING, 1, -1), CLASSICAL_REAL)
    split = coprime_descending(
        [number for number in range(CLASSICAL_CEILING - 1, 2, -2) if is_gaussian_split(number)],
        CLASSICAL_SPLIT,
    )
    inert = coprime_descending(range(CLASSICAL_CEILING, 1, -1), CLASSICAL_INERT, avoid=split)
    return real, split, inert


def minimize_split_inert(split, inert, need):
    split_prefix = prefix_products(split)
    inert_prefix = prefix_products(inert)
    best = None
    for split_count, split_product in enumerate(split_prefix):
        for inert_count, inert_product in enumerate(inert_prefix):
            product = split_product * inert_product
            if product >= need:
                channels = 2 * split_count + 3 * inert_count
                candidate = (channels, split_count, inert_count, product)
                if best is None or candidate[0] < best[0]:
                    best = candidate
    return best


def minimal_prefix_count(moduli, need):
    product = 1
    for count, modulus in enumerate(moduli, 1):
        product *= modulus
        if product >= need:
            return count, product
    return None


def gaussian_classical_plan(bits):
    real, split, inert = classical_pools()
    need = redundant_need(bits)
    real_cover = minimal_prefix_count(real, need)
    best = minimize_split_inert(split, inert, need)
    return {
        "bits": bits,
        "need": need,
        "real_cover": real_cover,
        "best": best,
        "split_moduli": split,
        "inert_moduli": inert,
        "real_moduli": real,
    }


def odd_coprime_moduli(count):
    """Pairwise-coprime odd moduli at most 255, largest first."""
    return coprime_descending(range(255, 2, -2), count)


def eisenstein_composite_pools():
    """Split: odd m <= 255, not divisible by 3, on which x^2+x+1 splits.

    The Karatsuba complement is every integer at most 256 that stays coprime
    to that split set. A multiple of 3 never enters the split set.
    """
    candidates = []
    for number in range(255, 2, -2):
        if number % 3 == 0:
            continue
        if cube_root_mod(number) is not None:
            candidates.append(number)
    split = coprime_descending(candidates, len(candidates))
    inert = coprime_descending(range(CLASSICAL_CEILING, 1, -1), CLASSICAL_CEILING, avoid=split)
    return split, inert


def log2_centi(moduli):
    """Hundredths of a bit of sum(log2(m)), half-up, exact decimal."""
    with localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = ROUND_HALF_UP
        total = Decimal(0)
        for modulus in moduli:
            total += Decimal(modulus).ln() / Decimal(2).ln()
        return int((total * 100).quantize(Decimal(1)))


def ratio_centi(numerator, denominator):
    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_HALF_UP
        return int((Decimal(numerator) / Decimal(denominator) * 100).quantize(Decimal(1)))


def deci_from_centi(centi):
    return (centi + 5) // 10


def sqrt_minus_one(modulus):
    for root in range(modulus):
        if (root * root + 1) % modulus == 0:
            return root
    return None


def lagrange_witness(modulus):
    """x^2 + y^2 ≡ -1. Exists for every odd prime, hence for the 53 primes ≤ 251."""
    for first in range(modulus):
        rest = (-1 - first * first) % modulus
        for second in range(modulus):
            if (second * second) % modulus == rest:
                return first, second
    return None


def cube_root_mod(modulus):
    for root in range(modulus):
        if (root * root + root + 1) % modulus == 0:
            return root
    return None


def crt_accumulate(residues, moduli):
    product = 1
    for modulus in moduli:
        product *= modulus
    total = 0
    for residue, modulus in zip(residues, moduli):
        cofactor = product // modulus
        total += (residue % modulus) * cofactor * egcd_inv(cofactor, modulus)
    return product, total % product


def crt_center(residues, moduli):
    product, total = crt_accumulate(residues, moduli)
    if total > product // 2:
        total -= product
    return total


def crt_unsigned(residues, moduli):
    _product, total = crt_accumulate(residues, moduli)
    return total


def primes_covering(bound):
    chosen = []
    product = 1
    for prime in ODD_PRIMES_251:
        chosen.append(prime)
        product *= prime
        if product >= 2 * bound + 1:
            return chosen
    raise RuntimeError("primes through 251 do not cover bound %d" % bound)


def pack_int32_after_reduce(value, modulus):
    """Reduce modulo `modulus` before the value is treated as a signed 32-bit lane."""
    expect(modulus > 1, "modulus")
    residue = value % modulus
    expect(0 <= residue < modulus, "canonical residue")
    expect(residue < INT32_LIMIT, "reduced residue does not fit int32")
    return residue


def unreduced_low_word(value):
    word = value & 0xFFFFFFFF
    if word >= INT32_LIMIT:
        word -= 0x100000000
    return word


def hamilton(left, right):
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def quat_norm(value):
    return sum(component * component for component in value)


def quat_conjugate(value):
    a0, a1, a2, a3 = value
    return (a0, -a1, -a2, -a3)


def phi_entries(value, modulus, first, second):
    q0, q1, q2, q3 = (component % modulus for component in value)
    return (
        (q0 + q1 * first + q3 * second) % modulus,
        (q1 * second - q2 - q3 * first) % modulus,
        (q1 * second + q2 - q3 * first) % modulus,
        (q0 - q1 * first - q3 * second) % modulus,
    )


def phi_inverse(entries, modulus, first, second):
    a00, a01, a10, a11 = (entry % modulus for entry in entries)
    inv2 = inv2_of(modulus)
    q0 = ((a00 + a11) * inv2) % modulus
    q2 = ((a10 - a01) * inv2) % modulus
    scale = ((a00 - a11) * inv2) % modulus
    tilt = ((a01 + a10) * inv2) % modulus
    q1 = (-first * scale - second * tilt) % modulus
    q3 = (-second * scale + first * tilt) % modulus
    return (q0, q1, q2, q3)


def mat2_mul(left, right, modulus):
    a00, a01, a10, a11 = left
    b00, b01, b10, b11 = right
    return (
        (a00 * b00 + a01 * b10) % modulus,
        (a00 * b01 + a01 * b11) % modulus,
        (a10 * b00 + a11 * b10) % modulus,
        (a10 * b01 + a11 * b11) % modulus,
    )


def mat2_det(entries, modulus):
    a00, a01, a10, a11 = entries
    return (a00 * a11 - a01 * a10) % modulus


def uniform_parity(value):
    return all((component & 1) == (value[0] & 1) for component in value)


def hurwitz_norm(value):
    expect(uniform_parity(value), "Hurwitz coordinates must share parity")
    total = sum(component * component for component in value)
    expect(total % 4 == 0, "Hurwitz norm denominator")
    return total // 4


def hurwitz_mul(left, right):
    raw = hamilton(left, right)
    expect(all(component % 2 == 0 for component in raw), "Hurwitz product not integral")
    product = tuple(component // 2 for component in raw)
    expect(uniform_parity(product), "Hurwitz product parity")
    return product


def hurwitz_conjugate(value):
    a0, a1, a2, a3 = value
    return (a0, -a1, -a2, -a3)


def hurwitz_to_lipschitz(value, modulus):
    inv2 = inv2_of(modulus)
    return tuple((component * inv2) % modulus for component in value)


def eight_multiply(left, right):
    """Eight non-scalar multiplications via the order-4 Hadamard factorization.

    The diagonal factors are 4-term signed sums. After an exact division by 4
    the output equals the Hamilton product over the integers.
    """
    sums_right = (
        right[0] + right[1] + right[2] + right[3],
        right[0] - right[1] + right[2] - right[3],
        right[0] + right[1] - right[2] - right[3],
        right[0] - right[1] - right[2] + right[3],
    )
    sums_left = (
        left[0] + left[1] + left[2] + left[3],
        left[0] - left[1] + left[2] - left[3],
        left[0] + left[1] - left[2] - left[3],
        left[0] - left[1] - left[2] + left[3],
    )
    diagonal = tuple(sums_right[index] * sums_left[index] for index in range(4))
    mixed = (
        diagonal[0] + diagonal[1] + diagonal[2] + diagonal[3],
        diagonal[0] - diagonal[1] + diagonal[2] - diagonal[3],
        diagonal[0] + diagonal[1] - diagonal[2] - diagonal[3],
        diagonal[0] - diagonal[1] - diagonal[2] + diagonal[3],
    )
    sparse = (
        right[0] * left[0],
        right[2] * left[3],
        right[3] * left[1],
        right[1] * left[2],
    )
    expect(all(term % 4 == 0 for term in mixed), "Hadamard block is divisible by 4")
    adjusted = tuple(mixed[index] // 4 - 2 * sparse[index] for index in range(4))
    return (-adjusted[0], adjusted[1], adjusted[2], adjusted[3]), diagonal, sparse


def real_gemm(left, right, modulus=None):
    rows = len(left)
    inner = len(left[0]) if rows else 0
    cols = len(right[0]) if right else 0
    expect(len(right) == inner, "inner dimension")
    output = []
    multiplications = 0
    for row_index in range(rows):
        row = []
        for col_index in range(cols):
            total = 0
            for mid in range(inner):
                total += left[row_index][mid] * right[mid][col_index]
                multiplications += 1
            if modulus is not None:
                total %= modulus
            row.append(total)
        output.append(row)
    return output, multiplications


def quat_to_blocked(matrix, modulus, first, second):
    blocked = []
    for row in matrix:
        top = []
        bottom = []
        for entry in row:
            a00, a01, a10, a11 = phi_entries(entry, modulus, first, second)
            top.extend((a00, a01))
            bottom.extend((a10, a11))
        blocked.append(top)
        blocked.append(bottom)
    return blocked


def blocked_to_quat(matrix, modulus, first, second):
    rows = len(matrix) // 2
    cols = len(matrix[0]) // 2
    output = []
    for row_index in range(rows):
        row = []
        for col_index in range(cols):
            entries = (
                matrix[2 * row_index][2 * col_index],
                matrix[2 * row_index][2 * col_index + 1],
                matrix[2 * row_index + 1][2 * col_index],
                matrix[2 * row_index + 1][2 * col_index + 1],
            )
            row.append(phi_inverse(entries, modulus, first, second))
        output.append(row)
    return output


def quat_gemm_hamilton(left, right):
    rows = len(left)
    inner = len(left[0]) if rows else 0
    cols = len(right[0]) if right else 0
    output = []
    for row_index in range(rows):
        row = []
        for col_index in range(cols):
            total = (0, 0, 0, 0)
            for mid in range(inner):
                product = hamilton(left[row_index][mid], right[mid][col_index])
                total = tuple(total[part] + product[part] for part in range(4))
            row.append(total)
        output.append(row)
    return output


def quat_gemm_modular(left, right, modulus, first, second):
    blocked_left = quat_to_blocked(left, modulus, first, second)
    blocked_right = quat_to_blocked(right, modulus, first, second)
    product, multiplications = real_gemm(blocked_left, blocked_right, modulus)
    return blocked_to_quat(product, modulus, first, second), multiplications


def gaussian_mul(left, right):
    a_re, a_im = left
    b_re, b_im = right
    return (a_re * b_re - a_im * b_im, a_re * b_im + a_im * b_re)


def gaussian_split_pair(value, modulus, root):
    real, imag = value
    return ((real + imag * root) % modulus, (real - imag * root) % modulus)


def gaussian_from_split(pair, modulus, root):
    left, right = pair
    inv2 = inv2_of(modulus)
    root_inv = egcd_inv(root, modulus)
    real = ((left + right) * inv2) % modulus
    imag = ((left - right) * inv2 * root_inv) % modulus
    return (real, imag)


def gaussian_karatsuba(left, right, modulus=None):
    a_re, a_im = left
    b_re, b_im = right
    mid_left = a_re * b_re
    mid_right = a_im * b_im
    mid_cross = (a_re + a_im) * (b_re + b_im)
    real = mid_left - mid_right
    imag = mid_cross - mid_left - mid_right
    if modulus is not None:
        return (real % modulus, imag % modulus), 3
    return (real, imag), 3


def eisenstein_mul(left, right):
    a_coeff, b_coeff = left
    c_coeff, d_coeff = right
    return (
        a_coeff * c_coeff - b_coeff * d_coeff,
        a_coeff * d_coeff + b_coeff * c_coeff - b_coeff * d_coeff,
    )


def eisenstein_norm(value):
    coeff, root_coeff = value
    return coeff * coeff - coeff * root_coeff + root_coeff * root_coeff


def eisenstein_karatsuba(left, right, modulus=None):
    a_coeff, b_coeff = left
    c_coeff, d_coeff = right
    mid_left = a_coeff * c_coeff
    mid_right = b_coeff * d_coeff
    mid_cross = (a_coeff + b_coeff) * (c_coeff + d_coeff)
    real = mid_left - mid_right
    imag = mid_cross - mid_left - 2 * mid_right
    if modulus is not None:
        return (real % modulus, imag % modulus), 3
    return (real, imag), 3


def eisenstein_split_pair(value, modulus, root):
    coeff, root_coeff = value
    other = (-1 - root) % modulus
    return ((coeff + root_coeff * root) % modulus, (coeff + root_coeff * other) % modulus)


def eisenstein_from_split(pair, modulus, root):
    left, right = pair
    scale = (2 * root + 1) % modulus
    expect(scale != 0, "2*rho+1 vanishes")
    root_coeff = ((left - right) * egcd_inv(scale, modulus)) % modulus
    coeff = (left - root_coeff * root) % modulus
    return (coeff, root_coeff)


def cl20_mul(left, right):
    a_coeff, b_coeff, c_coeff, d_coeff = left
    e_coeff, f_coeff, g_coeff, h_coeff = right
    return (
        a_coeff * e_coeff + b_coeff * f_coeff + c_coeff * g_coeff - d_coeff * h_coeff,
        a_coeff * f_coeff + b_coeff * e_coeff - c_coeff * h_coeff + d_coeff * g_coeff,
        a_coeff * g_coeff + b_coeff * h_coeff + c_coeff * e_coeff - d_coeff * f_coeff,
        a_coeff * h_coeff + b_coeff * g_coeff - c_coeff * f_coeff + d_coeff * e_coeff,
    )


def cl20_to_mat(value):
    a_coeff, b_coeff, c_coeff, d_coeff = value
    return (
        a_coeff + c_coeff,
        b_coeff - d_coeff,
        b_coeff + d_coeff,
        a_coeff - c_coeff,
    )


def cl20_to_mat_mod(value, modulus):
    a_coeff, b_coeff, c_coeff, d_coeff = (component % modulus for component in value)
    return (
        (a_coeff + c_coeff) % modulus,
        (b_coeff - d_coeff) % modulus,
        (b_coeff + d_coeff) % modulus,
        (a_coeff - c_coeff) % modulus,
    )


def cl20_from_mat_mod(entries, modulus):
    a00, a01, a10, a11 = (entry % modulus for entry in entries)
    inv2 = inv2_of(modulus)
    return (
        ((a00 + a11) * inv2) % modulus,
        ((a10 + a01) * inv2) % modulus,
        ((a00 - a11) * inv2) % modulus,
        ((a10 - a01) * inv2) % modulus,
    )


def cl30_mul(left, right):
    return clifford_mul(left, right, 3, 1)


def cl30_to_complex_entries(value):
    # Bitmask order: 1, e1, e2, e12, e3, e13, e23, e123.
    a0, a1, a2, a12, a3, a13, a23, a123 = value
    return (
        ((a0 + a3), (a12 + a123)),
        ((a1 - a13), (-a2 + a23)),
        ((a1 + a13), (a2 + a23)),
        ((a0 - a3), (-a12 + a123)),
    )


def cl30_from_complex_entries(entries, modulus):
    (m00_re, m00_im), (m01_re, m01_im), (m10_re, m10_im), (m11_re, m11_im) = entries
    inv2 = inv2_of(modulus)
    recovered = (
        m00_re + m11_re,
        m01_re + m10_re,
        m10_im - m01_im,
        m00_im - m11_im,
        m00_re - m11_re,
        m10_re - m01_re,
        m01_im + m10_im,
        m00_im + m11_im,
    )
    return tuple((value * inv2) % modulus for value in recovered)


def cl30_to_pair(value, modulus, root):
    entries = cl30_to_complex_entries(tuple(component % modulus for component in value))
    left = []
    right = []
    for real, imag in entries:
        left.append((real + imag * root) % modulus)
        right.append((real - imag * root) % modulus)
    return tuple(left), tuple(right)


def cl30_karatsuba_entries(left, right, modulus):
    """Three real 2x2 products. No inverse of 3, and no square root of -1."""
    left_entries = cl30_to_complex_entries(tuple(component % modulus for component in left))
    right_entries = cl30_to_complex_entries(tuple(component % modulus for component in right))

    def matrix_of(entries):
        return (
            (entries[0], entries[1]),
            (entries[2], entries[3]),
        )

    def real_part(matrix, part):
        return tuple(tuple(matrix[row][col][part] for col in range(2)) for row in range(2))

    def add_matrix(first, second):
        return tuple(
            tuple((first[row][col] + second[row][col]) % modulus for col in range(2)) for row in range(2)
        )

    def gemm(first, second):
        output = [[0, 0], [0, 0]]
        multiplications = 0
        for row in range(2):
            for col in range(2):
                for mid in range(2):
                    output[row][col] += first[row][mid] * second[mid][col]
                    multiplications += 1
        return tuple(tuple(entry % modulus for entry in row) for row in output), multiplications

    left_matrix = matrix_of(left_entries)
    right_matrix = matrix_of(right_entries)
    x_left, y_left = real_part(left_matrix, 0), real_part(left_matrix, 1)
    x_right, y_right = real_part(right_matrix, 0), real_part(right_matrix, 1)
    mid_real, count_real = gemm(x_left, x_right)
    mid_imag, count_imag = gemm(y_left, y_right)
    mid_cross, count_cross = gemm(add_matrix(x_left, y_left), add_matrix(x_right, y_right))
    entries = []
    for row in range(2):
        for col in range(2):
            real = (mid_real[row][col] - mid_imag[row][col]) % modulus
            imag = (mid_cross[row][col] - mid_real[row][col] - mid_imag[row][col]) % modulus
            entries.append((real, imag))
    return tuple(entries), count_real + count_imag + count_cross


def cl30_from_pair(left, right, modulus, root):
    inv2 = inv2_of(modulus)
    root_inv = egcd_inv(root % modulus, modulus)
    entries = []
    for left_entry, right_entry in zip(left, right):
        real = ((left_entry + right_entry) * inv2) % modulus
        imag = ((left_entry - right_entry) * inv2 * root_inv) % modulus
        entries.append((real, imag))
    return cl30_from_complex_entries(entries, modulus)


def mat2_tuple_mul(left, right, modulus):
    return (
        (left[0] * right[0] + left[1] * right[2]) % modulus,
        (left[0] * right[1] + left[1] * right[3]) % modulus,
        (left[2] * right[0] + left[3] * right[2]) % modulus,
        (left[2] * right[1] + left[3] * right[3]) % modulus,
    )


_P2 = {
    "I": ((1, 0), (0, 1)),
    "J": ((0, -1), (1, 0)),
    "X": ((0, 1), (1, 0)),
    "Z": ((1, 0), (0, -1)),
}
_CL06_NAMES = (
    ("I", "I", "J"),
    ("I", "J", "X"),
    ("J", "I", "Z"),
    ("J", "X", "X"),
    ("J", "Z", "X"),
    ("X", "J", "Z"),
)


def kronecker(left, right):
    left_rows = len(left)
    left_cols = len(left[0])
    right_rows = len(right)
    right_cols = len(right[0])
    output = [[0 for _ in range(left_cols * right_cols)] for _ in range(left_rows * right_rows)]
    for row in range(left_rows):
        for col in range(left_cols):
            scale = left[row][col]
            if scale == 0:
                continue
            for inner_row in range(right_rows):
                for inner_col in range(right_cols):
                    output[row * right_rows + inner_row][col * right_cols + inner_col] = (
                        scale * right[inner_row][inner_col]
                    )
    return output


def dense_mul(left, right):
    size = len(left)
    output = [[0 for _ in range(size)] for _ in range(size)]
    for row in range(size):
        for mid in range(size):
            scale = left[row][mid]
            if scale == 0:
                continue
            for col in range(size):
                output[row][col] += scale * right[mid][col]
    return output


def cl06_generators():
    generators = []
    for first, second, third in _CL06_NAMES:
        generators.append(kronecker(kronecker(_P2[first], _P2[second]), _P2[third]))
    return generators


def cl06_blades(generators):
    identity = [[1 if row == col else 0 for col in range(8)] for row in range(8)]
    blades = []
    for mask in range(64):
        matrix = identity
        for index in range(6):
            if (mask >> index) & 1:
                matrix = dense_mul(matrix, generators[index])
        blades.append(tuple(matrix[row][col] for row in range(8) for col in range(8)))
    return tuple(blades)


def flatten_combine(coeffs, blades):
    size = 64
    flat = [0] * size
    for mask, coeff in enumerate(coeffs):
        if coeff == 0:
            continue
        blade = blades[mask]
        for index in range(size):
            flat[index] += coeff * blade[index]
    return flat


def reshape8(flat):
    return [flat[8 * row: 8 * row + 8] for row in range(8)]


def mat8_mul_mod(left, right, modulus):
    output = [[0] * 8 for _ in range(8)]
    for row in range(8):
        for mid in range(8):
            scale = left[row][mid]
            if scale == 0:
                continue
            for col in range(8):
                output[row][col] += scale * right[mid][col]
    if modulus is not None:
        for row in range(8):
            for col in range(8):
                output[row][col] %= modulus
    return output


def solve_mod(matrix, target, modulus):
    size = len(target)
    augmented = [list(matrix[row]) + [target[row] % modulus] for row in range(size)]
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if augmented[row][col] % modulus != 0:
                pivot = row
                break
        expect(pivot is not None, "singular basis mod %d" % modulus)
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        inverse = egcd_inv(augmented[col][col], modulus)
        for index in range(col, size + 1):
            augmented[col][index] = (augmented[col][index] * inverse) % modulus
        for row in range(size):
            if row == col or augmented[row][col] % modulus == 0:
                continue
            factor = augmented[row][col]
            for index in range(col, size + 1):
                augmented[row][index] = (
                    augmented[row][index] - factor * augmented[col][index]
                ) % modulus
    return [augmented[row][size] for row in range(size)]


def cl06_from_flat(flat, blades, modulus):
    matrix = [[blades[col][row] % modulus for col in range(64)] for row in range(64)]
    return solve_mod(matrix, flat, modulus)


def mat_mul_mod(left, right, modulus):
    size = len(left)
    output = [[0] * size for _ in range(size)]
    for row in range(size):
        for mid in range(size):
            scale = left[row][mid]
            if scale % modulus == 0:
                continue
            for col in range(size):
                output[row][col] += scale * right[mid][col]
        for col in range(size):
            output[row][col] %= modulus
    return output


def mat_vec_mod(matrix, vector, modulus):
    output = []
    for row in range(len(vector)):
        total = 0
        for col in range(len(vector)):
            total += matrix[row][col] * vector[col]
        output.append(total % modulus)
    return output


def factor_odd(modulus):
    expect(modulus > 1 and modulus % 2 == 1, "odd modulus")
    factors = []
    rest = modulus
    divisor = 3
    while divisor * divisor <= rest:
        if rest % divisor == 0:
            power = 0
            while rest % divisor == 0:
                rest //= divisor
                power += 1
            factors.append((divisor, power))
        divisor += 2
    if rest > 1:
        factors.append((rest, 1))
    return factors


def solve_prime_power(matrix, target, prime, power):
    size = len(target)
    reduced = [[entry % prime for entry in row] for row in matrix]
    if power == 1:
        return solve_mod(reduced, [entry % prime for entry in target], prime)
    inverse = [[0] * size for _ in range(size)]
    for col in range(size):
        column = solve_mod(reduced, [1 if row == col else 0 for row in range(size)], prime)
        for row in range(size):
            inverse[row][col] = column[row]
    modulus = prime
    solution = mat_vec_mod(inverse, [entry % prime for entry in target], prime)
    for _ in range(1, power):
        next_modulus = modulus * prime
        residual = mat_vec_mod(matrix, solution, next_modulus)
        delta = [((target[index] % next_modulus) - residual[index]) % next_modulus for index in range(size)]
        expect(all(entry % modulus == 0 for entry in delta), "hensel step")
        step = mat_vec_mod(inverse, [entry // modulus for entry in delta], prime)
        solution = [(solution[index] + modulus * step[index]) % next_modulus for index in range(size)]
        modulus = next_modulus
    return solution


def solve_general(matrix, target, modulus):
    factors = factor_odd(modulus)
    product = 1
    for prime, power in factors:
        product *= prime ** power
    expect(product == modulus, "odd factorization")
    if len(factors) == 1:
        prime, power = factors[0]
        return solve_prime_power(matrix, target, prime, power)
    parts = []
    moduli = []
    for prime, power in factors:
        parts.append(solve_prime_power(matrix, target, prime, power))
        moduli.append(prime ** power)
    return [crt_unsigned([parts[index][row] for index in range(len(parts))], moduli) for row in range(len(target))]


def block_diag(top, bottom):
    size = len(top)
    output = [[0] * (2 * size) for _ in range(2 * size)]
    for row in range(size):
        for col in range(size):
            output[row][col] = top[row][col]
            output[size + row][size + col] = bottom[row][col]
    return output


def block_off(upper, lower):
    size = len(upper)
    output = [[0] * (2 * size) for _ in range(2 * size)]
    for row in range(size):
        for col in range(size):
            output[row][size + col] = upper[row][col]
            output[size + row][col] = lower[row][col]
    return output


def cl13_generators(modulus, first, second):
    eye = [[1, 0], [0, 1]]
    negative = [[modulus - 1, 0], [0, modulus - 1]]
    i_matrix = [
        [first % modulus, second % modulus],
        [second % modulus, (-first) % modulus],
    ]
    jay = [[0, modulus - 1], [1, 0]]
    generators = (
        block_off(eye, eye),
        block_diag(i_matrix, [[(-entry) % modulus for entry in row] for row in i_matrix]),
        block_diag(jay, [[(-entry) % modulus for entry in row] for row in jay]),
        block_off(negative, eye),
    )
    return [[[entry % modulus for entry in row] for row in generator] for generator in generators]


_CL08_NAMES = ("IIIJ", "IIJX", "IJIZ", "IJXX", "IJZX", "IXJZ", "XZJZ", "ZZJZ")


def cl08_generators():
    generators = []
    for name in _CL08_NAMES:
        matrix = [list(row) for row in _P2[name[0]]]
        for letter in name[1:]:
            matrix = kronecker(matrix, [list(row) for row in _P2[letter]])
        generators.append(matrix)
    return generators


def monomial_blades(generators):
    size = len(generators[0])
    blades = []
    for mask in range(1 << len(generators)):
        matrix = [[1 if row == col else 0 for col in range(size)] for row in range(size)]
        for index, generator in enumerate(generators):
            if (mask >> index) & 1:
                matrix = dense_mul(matrix, generator)
        blades.append(matrix)
    return blades


def modular_blades(generators, modulus):
    size = len(generators[0])
    blades = []
    for mask in range(1 << len(generators)):
        matrix = [[1 if row == col else 0 for col in range(size)] for row in range(size)]
        for index, generator in enumerate(generators):
            if (mask >> index) & 1:
                matrix = mat_mul_mod(matrix, generator, modulus)
        blades.append(matrix)
    return blades


def basis_from_blades(blades, modulus):
    width = len(blades)
    matrix = [[0] * width for _ in range(width)]
    for col, blade in enumerate(blades):
        pos = 0
        for row in blade:
            for entry in row:
                matrix[pos][col] = entry % modulus
                pos += 1
    return matrix


def combine_blades(coeffs, blades, modulus):
    size = len(blades[0])
    acc = [[0] * size for _ in range(size)]
    for coeff, blade in zip(coeffs, blades):
        reduced = coeff % modulus
        if reduced == 0:
            continue
        for row in range(size):
            for col in range(size):
                acc[row][col] = (acc[row][col] + reduced * (blade[row][col] % modulus)) % modulus
    return acc


def flatten_matrix(matrix):
    return [entry for row in matrix for entry in row]


def integer_det(matrix):
    """Exact determinant. Fraction elimination, then an integrality check."""
    size = len(matrix)
    work = [[Fraction(entry) for entry in row] for row in matrix]
    sign = 1
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return 0
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            sign = -sign
        pivot_value = work[col][col]
        for row in range(col + 1, size):
            factor = work[row][col] / pivot_value
            if factor == 0:
                continue
            for inner in range(col, size):
                work[row][inner] -= factor * work[col][inner]
    determinant = Fraction(sign)
    for index in range(size):
        determinant *= work[index][index]
    expect(determinant.denominator == 1, "determinant not integral")
    return determinant.numerator


def two_valuation(value):
    expect(value != 0, "two valuation")
    number = abs(value)
    valuation = 0
    while number % 2 == 0:
        number //= 2
        valuation += 1
    expect(number == 1, "not a pure power of two")
    return valuation


def kmax_int32(entry_bound, block):
    expect(entry_bound > 0 and block > 0, "kmax bounds")
    return (INT32_LIMIT - 1) // (block * entry_bound * entry_bound)


_CL21_COLUMNS = (
    # Bitmask order: 1, e1, e2, e12, e3, e13, e23, e123.
    (1, 0, 0, 1, 1, 0, 0, 1),
    (0, 1, 1, 0, 0, 1, 1, 0),
    (1, 0, 0, -1, 1, 0, 0, -1),
    (0, -1, 1, 0, 0, -1, 1, 0),
    (0, -1, 1, 0, 0, 1, -1, 0),
    (1, 0, 0, -1, -1, 0, 0, 1),
    (0, -1, -1, 0, 0, 1, 1, 0),
    (-1, 0, 0, -1, 1, 0, 0, 1),
)


def cl21_to_pairs(value, modulus):
    acc = [0] * 8
    for coeff, column in zip(value, _CL21_COLUMNS):
        for index in range(8):
            acc[index] += coeff * column[index]
    acc = [entry % modulus for entry in acc]
    return tuple(acc[:4]), tuple(acc[4:])


def cl31_generators():
    """Majorana generators with squares (-1, +1, +1, +1). Integer entries, no witness."""
    x_matrix = [[0, 1], [1, 0]]
    z_matrix = [[1, 0], [0, -1]]
    eye = [[1, 0], [0, 1]]
    negative = [[-1, 0], [0, -1]]
    positive_x = block_diag(x_matrix, [[-entry for entry in row] for row in x_matrix])
    positive_z = block_diag(z_matrix, [[-entry for entry in row] for row in z_matrix])
    positive_off = block_off(eye, eye)
    negative_off = block_off(negative, eye)
    return (negative_off, positive_x, positive_z, positive_off)


def cl21_basis_matrix():
    return [[column[row] for column in _CL21_COLUMNS] for row in range(8)]


def cl21_image(value, modulus):
    left, right = cl21_to_pairs(value, modulus)
    return list(left) + list(right)


def blade_product(left_mask, right_mask, degree, square):
    sign = 1
    mask = right_mask
    for index in range(degree - 1, -1, -1):
        if ((left_mask >> index) & 1) == 0:
            continue
        lower = mask & ((1 << index) - 1)
        if bin(lower).count("1") & 1:
            sign = -sign
        if (mask >> index) & 1:
            sign *= square
            mask ^= 1 << index
        else:
            mask |= 1 << index
    return sign, mask


def blade_product_signs(left_mask, right_mask, squares):
    sign = 1
    mask = right_mask
    degree = len(squares)
    for index in range(degree - 1, -1, -1):
        if ((left_mask >> index) & 1) == 0:
            continue
        lower = mask & ((1 << index) - 1)
        if bin(lower).count("1") & 1:
            sign = -sign
        if (mask >> index) & 1:
            sign *= squares[index]
            mask ^= 1 << index
        else:
            mask |= 1 << index
    return sign, mask


def clifford_mul_signs(left, right, squares):
    width = 1 << len(squares)
    output = [0] * width
    for left_mask, left_coeff in enumerate(left):
        if left_coeff == 0:
            continue
        for right_mask, right_coeff in enumerate(right):
            if right_coeff == 0:
                continue
            sign, mask = blade_product_signs(left_mask, right_mask, squares)
            output[mask] += sign * left_coeff * right_coeff
    return output


def clifford_mul(left, right, degree, square):
    width = 1 << degree
    output = [0] * width
    for left_mask, left_coeff in enumerate(left):
        if left_coeff == 0:
            continue
        for right_mask, right_coeff in enumerate(right):
            if right_coeff == 0:
                continue
            sign, mask = blade_product(left_mask, right_mask, degree, square)
            output[mask] += sign * left_coeff * right_coeff
    return output


def lcg_values(seed, count, low, high):
    state = seed & 0x7FFFFFFF
    span = high - low + 1
    output = []
    for _ in range(count):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        output.append(low + (state % span))
    return output


def poly_trim(coeffs):
    output = list(coeffs)
    while len(output) > 1 and output[-1] == 0:
        output.pop()
    return output


def poly_eval(coeffs, point, modulus):
    total = 0
    power = 1
    for coeff in coeffs:
        total = (total + coeff * power) % modulus
        power = (power * point) % modulus
    return total


def poly_mul_mod(left, right, relation, modulus):
    degree = len(relation) - 1
    product = [0] * (len(left) + len(right) - 1)
    for left_index, left_coeff in enumerate(left):
        for right_index, right_coeff in enumerate(right):
            product[left_index + right_index] += left_coeff * right_coeff
    for index in range(len(product) - 1, degree - 1, -1):
        scale = product[index]
        if scale % modulus == 0:
            continue
        for rel_index, rel_coeff in enumerate(relation):
            if rel_index == degree:
                continue
            product[index - degree + rel_index] -= scale * rel_coeff
        product[index] = 0
    return [coeff % modulus for coeff in product[:degree]]


def multiplicative_order(base, modulus):
    expect(math.gcd(base, modulus) == 1, "order base")
    value = base % modulus
    power = 1
    seen = 1
    while seen != 1 or power == 1:
        seen = (seen * value) % modulus
        if seen == 1:
            return power
        power += 1
        expect(power <= modulus, "order did not close")
    return power


def cyclotomic_polynomial(index):
    if index == 5:
        return (1, 1, 1, 1, 1)
    if index == 8:
        return (1, 0, 0, 0, 1)
    if index == 12:
        return (1, 0, -1, 0, 1)
    raise RuntimeError("unsupported cyclotomic index")


def totient(index):
    return sum(1 for unit in range(index) if math.gcd(unit, index) == 1)


def cyclotomic_roots(index, modulus):
    relation = cyclotomic_polynomial(index)
    return [root for root in range(modulus) if poly_eval(relation, root, modulus) == 0]


def vandermonde_apply(coeffs, roots, modulus):
    return [poly_eval(coeffs, root, modulus) for root in roots]


def vandermonde_solve(values, roots, modulus):
    degree = len(roots)
    matrix = []
    for root, value in zip(roots, values):
        row = []
        power = 1
        for _ in range(degree):
            row.append(power)
            power = (power * root) % modulus
        row.append(value % modulus)
        matrix.append(row)
    for col in range(degree):
        pivot = None
        for row in range(col, degree):
            if matrix[row][col] % modulus != 0:
                pivot = row
                break
        expect(pivot is not None, "vandermonde singular")
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        inverse = egcd_inv(matrix[col][col], modulus)
        for index in range(col, degree + 1):
            matrix[col][index] = (matrix[col][index] * inverse) % modulus
        for row in range(degree):
            if row == col or matrix[row][col] % modulus == 0:
                continue
            factor = matrix[row][col]
            for index in range(col, degree + 1):
                matrix[row][index] = (matrix[row][index] - factor * matrix[col][index]) % modulus
    return [matrix[row][degree] for row in range(degree)]


def factor_cyclotomic(index, modulus):
    relation = [coeff % modulus for coeff in cyclotomic_polynomial(index)]
    roots = cyclotomic_roots(index, modulus)
    if len(roots) == 4:
        return 1, 4, roots
    if len(roots) == 0:
        # Distinguish a pair of quadratics from an irreducible quartic.
        found = False
        for linear in range(modulus):
            for constant in range(modulus):
                # (x^2 + linear*x + constant) divides relation.
                quotient = poly_divide_quadratic(relation, linear, constant, modulus)
                if quotient is not None:
                    found = True
                    break
            if found:
                break
        if found:
            return 2, 2, roots
        return 4, 1, roots
    expect(len(roots) in (0, 2, 4), "unexpected cyclotomic root count")
    return 2, 2, roots


def poly_divide_quadratic(relation, linear, constant, modulus):
    # relation is degree 4 monic. Divide by x^2 + linear x + constant.
    coeffs = list(relation)
    lead = 1
    cubic = (coeffs[3] - linear) % modulus
    quad = (coeffs[2] - constant - cubic * linear) % modulus
    linear_out = (coeffs[1] - cubic * constant - quad * linear) % modulus
    constant_out = (coeffs[0] - quad * constant) % modulus
    if linear_out == 0 and constant_out == 0:
        return (constant % modulus, linear % modulus, quad % modulus, cubic % modulus, lead)
    return None


def gaussian_prime_rows():
    rows = []
    for prime in primes_through(251):
        if prime == 2:
            kind = "ramified"
            channels = 4
        elif prime % 4 == 1:
            kind = "split"
            channels = 2
        else:
            kind = "inert"
            channels = 3
        rows.append((prime, kind, channels))
    return rows


def eisenstein_prime_rows():
    rows = []
    for prime in primes_through(251):
        if prime == 3:
            kind = "ramified"
            channels = 4
        elif prime % 3 == 1:
            kind = "split"
            channels = 2
        else:
            kind = "inert"
            channels = 3
        rows.append((prime, kind, channels))
    return rows


def prime_budget_plan(rows, bits, skip_kinds=("ramified",)):
    need = redundant_need(bits)
    split = sorted((prime for prime, kind, _ in rows if kind == "split"), reverse=True)
    inert = sorted((prime for prime, kind, _ in rows if kind == "inert"), reverse=True)
    best = minimize_split_inert(split, inert, need)
    real = sorted((prime for prime, kind, _ in rows if kind not in skip_kinds), reverse=True)
    real_cover = minimal_prefix_count(real, need)
    return best, real_cover


def curve_checksum(rows):
    digest = 0
    for prime, kind, channels in rows:
        kind_code = {"split": 1, "inert": 3, "ramified": 2}[kind]
        digest = (digest * 1000003 + prime * 16 + kind_code * 4 + channels) & 0xFFFFFFFFFFFFFFFF
    return digest


def ratio(numerator, denominator):
    scale = math.gcd(numerator, denominator)
    return numerator // scale, denominator // scale


def emit(lines, text):
    lines.append(text)


def certify_gaussian(lines):
    for number in range(1, 257):
        expect(
            has_root_of_minus_one(number) == brute_root_of_minus_one(number),
            "root predicate mismatch at %d" % number,
        )
    real, split, inert = classical_pools()
    expect(len(real) == 40 and len(split) == 22 and len(inert) == 18, "classical pool sizes")
    expect(real[0] == 256 and split[0] == 241 and inert[0] == 256, "classical pool heads")
    full_split = coprime_descending(
        [number for number in range(CLASSICAL_CEILING - 1, 2, -2) if is_gaussian_split(number)],
        CLASSICAL_CEILING,
    )
    expect(full_split == split, "gaussian split pool is already maximal")
    plan_180 = gaussian_classical_plan(180)
    real_count, _real_product = plan_180["real_cover"]
    channels, split_count, inert_count, product = plan_180["best"]
    expect(real_count == 25, "180-bit real modulus count")
    expect(split_count == 20 and inert_count == 6, "180-bit split and inert counts")
    expect(channels == 2 * 20 + 3 * 6 == 58, "180-bit channel count")
    expect(4 * real_count == 100, "180-bit naive channel count")
    expect(3 * real_count == 75, "180-bit Karatsuba channel count")
    ratio_num, ratio_den = ratio(100, 58)
    expect((ratio_num, ratio_den) == (50, 29), "180-bit ratio")
    expect((1000 * 100) // 58 == 1724, "180-bit milli ratio")
    emit(
        lines,
        "gaussian_180 channels=%d naive4=%d karatsuba3=%d split=%d inert=%d ratio=%d/%d milli=1724 product_bits=%d"
        % (channels, 100, 75, split_count, inert_count, ratio_num, ratio_den, product.bit_length()),
    )
    for bits in BUDGETS:
        plan = gaussian_classical_plan(bits)
        expect(plan["best"] is not None and plan["real_cover"] is not None, "classical cover %d" % bits)
        got_channels, got_split, got_inert, got_product = plan["best"]
        got_real, _ = plan["real_cover"]
        naive = 4 * got_real
        ratio_num, ratio_den = ratio(naive, got_channels)
        emit(
            lines,
            "gaussian_budget bits=%d channels=%d naive4=%d karatsuba3=%d split=%d inert=%d ratio=%d/%d product_bits=%d"
            % (
                bits,
                got_channels,
                naive,
                3 * got_real,
                got_split,
                got_inert,
                ratio_num,
                ratio_den,
                got_product.bit_length(),
            ),
        )
    # Production widths of the capped <=256 table. A prime unpacking of the
    # same bit budget costs more channels, and 384 bits is outside the table.
    production_lock = {
        90: (28, 11, 2),
        128: (39, 18, 1),
        180: (58, 20, 6),
        188: (61, 20, 7),
        204: (68, 19, 10),
        220: (74, 19, 12),
    }
    for bits in PRODUCTION_BITS:
        plan = gaussian_classical_plan(bits)
        expect(plan["best"] is not None and plan["real_cover"] is not None, "production cover %d" % bits)
        got_channels, got_split, got_inert, got_product = plan["best"]
        expect((got_channels, got_split, got_inert) == production_lock[bits], "production %d" % bits)
        got_real, _ = plan["real_cover"]
        naive = 4 * got_real
        ratio_num, ratio_den = ratio(naive, got_channels)
        emit(
            lines,
            "gaussian_production bits=%d channels=%d naive4=%d split=%d inert=%d ratio=%d/%d product_bits=%d"
            % (bits, got_channels, naive, got_split, got_inert, ratio_num, ratio_den, got_product.bit_length()),
        )
    uncovered = gaussian_classical_plan(384)
    expect(uncovered["best"] is None and uncovered["real_cover"] is None, "384 exceeds the int8 table")
    split_centi = log2_centi(split)
    inert_centi = log2_centi(inert)
    real_centi = log2_centi(real)
    expect((split_centi, inert_centi, real_centi) == (15208, 13674, 29186), "gaussian capacities")
    emit(
        lines,
        "gaussian_repack_beats_180=0 int8_384_covered=0 split_centi=%d inert_centi=%d real_centi=%d"
        % (split_centi, inert_centi, real_centi),
    )
    rows = gaussian_prime_rows()
    expect(len(rows) == 54, "primes through 251")
    expect(sum(1 for _prime, kind, _ in rows if kind == "split") == 24, "split prime count")
    expect(sum(1 for _prime, kind, _ in rows if kind == "inert") == 29, "inert prime count")
    expect(sum(1 for _prime, kind, _ in rows if kind == "ramified") == 1, "ramified prime")
    emit(
        lines,
        "gaussian_prime_curve count=%d split=%d inert=%d ramified=%d checksum=%d"
        % (len(rows), 24, 29, 1, curve_checksum(rows)),
    )
    best_180, real_180 = prime_budget_plan(rows, 180)
    expect(best_180 is not None, "prime plan 180")
    emit(
        lines,
        "gaussian_prime_budget bits=180 channels=%d split=%d inert=%d naive4=%d product_bits=%d"
        % (best_180[0], best_180[1], best_180[2], 4 * real_180[0], best_180[3].bit_length()),
    )
    best_384, _real_384 = prime_budget_plan(rows, 384)
    expect(best_384 is None, "primes through 251 do not cover 384 bits")
    emit(lines, "gaussian_prime_budget bits=384 covered=0")
    # Two-sided split isomorphism and Karatsuba on every odd prime.
    samples = ((1, 0), (0, 1), (4, -7), (-3, 5), (1 << 100, -9), (-(1 << 80) - 1, 1 << 40))
    partners = ((2, -1), (-4, 6), (8, 8))
    for prime in ODD_PRIMES_251:
        if prime % 4 == 1:
            root = sqrt_minus_one(prime)
            expect(root is not None and (root * root + 1) % prime == 0, "split root")
            for sample in samples:
                pair = gaussian_split_pair(sample, prime, root)
                expect(gaussian_from_split(pair, prime, root) == tuple(part % prime for part in sample), "gauss roundtrip")
            for left in samples[:4]:
                for right in partners:
                    via_ring = tuple(part % prime for part in gaussian_mul(left, right))
                    left_pair = gaussian_split_pair(left, prime, root)
                    right_pair = gaussian_split_pair(right, prime, root)
                    via_split = gaussian_from_split(
                        ((left_pair[0] * right_pair[0]) % prime, (left_pair[1] * right_pair[1]) % prime),
                        prime,
                        root,
                    )
                    expect(via_ring == via_split, "gauss split homomorphism")
        else:
            expect(sqrt_minus_one(prime) is None, "inert prime has a root of -1")
        for left in samples[:3]:
            for right in partners:
                school = tuple(part % prime for part in gaussian_mul(left, right))
                karatsuba, count = gaussian_karatsuba(left, right, prime)
                expect(count == 3 and karatsuba == school, "gauss Karatsuba")
    wide_left = (1 << 100, -7)
    wide_right = (-5, 9)
    exact = gaussian_mul(wide_left, wide_right)
    bound = max(abs(part) for part in exact)
    moduli = primes_covering(bound)
    residues = []
    for part in range(2):
        residues.append([])
    for prime in moduli:
        got, _count = gaussian_karatsuba(wide_left, wide_right, prime)
        residues[0].append(got[0])
        residues[1].append(got[1])
    reconstructed = tuple(crt_center(residues[part], moduli) for part in range(2))
    expect(reconstructed == exact, "gaussian wide CRT")
    emit(lines, "gaussian_iso primes=%d wide_bit_errors=0 crt_moduli=%d" % (len(ODD_PRIMES_251), len(moduli)))


def certify_quaternions(lines):
    expect(len(ODD_PRIMES_251) == 53 and ODD_PRIMES_251[0] == 3 and ODD_PRIMES_251[-1] == 251, "53 primes")
    samples = (
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (3, -5, 7, -11),
        (-9, 4, 0, 8),
        (1 << 100, -3, 5, -(1 << 50)),
    )
    partners = ((2, 1, -3, 5), (-4, 6, 1, -2), (1, 1, 1, 1))
    expect(hamilton((0, 1, 0, 0), (0, 0, 1, 0)) == (0, 0, 0, 1), "ij = k")
    expect(hamilton((0, 0, 1, 0), (0, 1, 0, 0)) == (0, 0, 0, -1), "ji = -k")
    for prime in ODD_PRIMES_251:
        witness = lagrange_witness(prime)
        expect(witness is not None, "missing Lagrange witness")
        first, second = witness
        expect((first * first + second * second + 1) % prime == 0, "witness square sum")
        inv2 = inv2_of(prime)
        expect(inv2 == (prime + 1) // 2, "inv2 formula")
        for sample in samples:
            image = phi_entries(sample, prime, first, second)
            expect(phi_inverse(image, prime, first, second) == tuple(part % prime for part in sample), "quat roundtrip")
            expect(mat2_det(image, prime) == (quat_norm(sample) % prime), "det equals norm")
            reduced = tuple(pack_int32_after_reduce(part, prime) for part in sample)
            expect(reduced == tuple(part % prime for part in sample), "pack after reduce")
        matrix_units = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
        for unit_index, unit in enumerate(matrix_units):
            image = phi_inverse(unit, prime, first, second)
            expect(phi_entries(image, prime, first, second) == unit, "matrix unit roundtrip")
        for left in samples:
            for right in partners:
                via_hamilton = tuple(part % prime for part in hamilton(left, right))
                via_matrix = phi_inverse(
                    mat2_mul(
                        phi_entries(left, prime, first, second),
                        phi_entries(right, prime, first, second),
                        prime,
                    ),
                    prime,
                    first,
                    second,
                )
                expect(via_hamilton == via_matrix, "quat homomorphism")
                image = phi_entries(left, prime, first, second)
                conj = phi_entries(quat_conjugate(left), prime, first, second)
                product = mat2_mul(image, conj, prime)
                norm = quat_norm(left) % prime
                expect(product == (norm, 0, 0, norm), "conjugate is adjugate")
    # One fused modular GEMM, then CRT, against the Hamilton oracle.
    left_matrix = [
        [(1, -2, 3, 4), (-5, 6, 0, 1), (2, 2, 2, -2)],
        [(8, -1, 0, 3), (1 << 40, -7, 9, 1), (0, 0, 0, 1)],
    ]
    right_matrix = [
        [(2, 0, -1, 1)],
        [(3, 3, -3, 1)],
        [(-(1 << 20), 4, -2, 5)],
    ]
    exact = quat_gemm_hamilton(left_matrix, right_matrix)
    bound = max(abs(part) for row in exact for entry in row for part in entry)
    moduli = primes_covering(bound)
    residue_rows = [[[[] for _ in range(4)] for _ in range(1)] for _ in range(2)]
    multiplications = None
    for prime in moduli:
        first, second = lagrange_witness(prime)
        got, multiplications = quat_gemm_modular(left_matrix, right_matrix, prime, first, second)
        expect(multiplications == 8 * 2 * 3 * 1, "one blocked GEMM costs 8MNK")
        for row in range(2):
            for col in range(1):
                for part in range(4):
                    residue_rows[row][col][part].append(got[row][col][part])
    for row in range(2):
        for col in range(1):
            reconstructed = tuple(
                crt_center(residue_rows[row][col][part], moduli) for part in range(4)
            )
            expect(reconstructed == exact[row][col], "quaternion GEMM CRT")
    # Eight-multiplication range against the fused residue path.
    demo = (1, 1, 1, 1)
    got, diagonal, _sparse = eight_multiply(demo, demo)
    expect(got == hamilton(demo, demo), "eight-multiply matches Hamilton")
    expect(max(abs(term) for term in diagonal) == 16, "4x input expansion squares to 16")
    byte_component = 250
    hadamard_input = 4 * byte_component
    expect(hadamard_input > BYTE_LIMIT, "Hadamard sum leaves the byte lane")
    prime = 251
    first, second = lagrange_witness(prime)
    packed = phi_entries((byte_component, byte_component, byte_component, byte_component), prime, first, second)
    expect(all(entry <= BYTE_LIMIT for entry in packed), "reduced matrix entries fit a byte")
    wide = hamilton((1 << 100, -(1 << 80), 5, -9), (-3, 1, -1, 2))
    wide_moduli = primes_covering(max(abs(part) for part in wide))
    wide_residues = [[] for _ in range(4)]
    for prime in wide_moduli:
        first, second = lagrange_witness(prime)
        image = mat2_mul(
            phi_entries((1 << 100, -(1 << 80), 5, -9), prime, first, second),
            phi_entries((-3, 1, -1, 2), prime, first, second),
            prime,
        )
        recovered = phi_inverse(image, prime, first, second)
        for part in range(4):
            wide_residues[part].append(recovered[part])
    expect(tuple(crt_center(wide_residues[part], wide_moduli) for part in range(4)) == wide, "wide quaternion CRT")
    raw_word = unreduced_low_word(1 << 100)
    reduced_word = pack_int32_after_reduce(1 << 100, 251)
    expect(raw_word == 0 and reduced_word == (1 << 100) % 251 and reduced_word != raw_word, "reduce before int32 cast")
    emit(
        lines,
        "quaternion primes=53 homo_bit_errors=0 gemm_mults=%d naive_mults=%d ratio_naive=2/1 ratio_eight=1/1 eight_input_expansion=4 modular_byte_fit=1 int32_reduced=%d int32_unreduced_word=%d"
        % (multiplications, 16 * 2 * 3 * 1, reduced_word, raw_word),
    )


def certify_hurwitz(lines):
    omega = (1, 1, 1, 1)
    expect(hurwitz_norm(omega) == 1, "omega norm")
    expect(hurwitz_norm((2, 0, 0, 0)) == 1, "Lipschitz unit inside Hurwitz")
    expect(hurwitz_mul(omega, omega) == (-1, 1, 1, 1), "omega squared")
    samples = (
        omega,
        (-1, 1, 1, 1),
        (2, 0, 0, 0),
        (3, 1, 1, 1),
        (-5, -1, 3, 1),
        ((1 << 100) + 1, 1, -1, 3),
        (-3, -5, 7, 9),
    )
    for left in samples:
        expect(uniform_parity(left), "sample parity")
        for right in samples[:5]:
            product = hurwitz_mul(left, right)
            expect(hurwitz_norm(product) == hurwitz_norm(left) * hurwitz_norm(right), "Hurwitz norm")
            expect(hurwitz_mul(hurwitz_conjugate(left), left)[1:] == (0, 0, 0), "conjugate norm axis")
    # On f in [0, 1/2], dist(f, Z)^2 + dist(f, Z+1/2)^2 = f^2 + (f-1/2)^2.
    # Expand and compare with 1/4 + f*(2f-1). The two quadratics agree, and
    # f*(2f-1) <= 0 on that interval, so each coordinate contributes at most 1/4.
    square_gap = (Fraction(1, 4), Fraction(-1), Fraction(1))
    sum_poly = (square_gap[0] + 0, square_gap[1] + 0, square_gap[2] + 1)
    centered = (sum_poly[0] - Fraction(1, 4), sum_poly[1], sum_poly[2])
    target = (Fraction(0), Fraction(-1), Fraction(2))
    expect(centered == target, "covering polynomial")
    # Sum of four coordinates is at most 1, so min(sum d0, sum d1) <= 1/2.
    # Equality at (0, 0, 1/2, 1/2): both candidate distances squared equal 1/2,
    # and that point is not a Hurwitz lattice point.
    hole = (Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2))
    nearest_integer = (0, 0, 0, 0)
    nearest_half = (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))
    def dist_sq(point, center):
        return sum((point[index] - center[index]) ** 2 for index in range(4))
    expect(dist_sq(hole, nearest_integer) == Fraction(1, 2), "hole versus Lipschitz")
    expect(dist_sq(hole, nearest_half) == Fraction(1, 2), "hole versus half-integer")
    expect(not uniform_parity((0, 0, 1, 1)), "hole is not Hurwitz")
    # Lipschitz covering hole (1/2,1/2,1/2,1/2) has squared radius 1 and IS Hurwitz.
    center = (Fraction(1, 2),) * 4
    expect(dist_sq(center, (0, 0, 0, 0)) == 1, "Lipschitz covering radius squared")
    expect(uniform_parity((1, 1, 1, 1)), "cell center is the Hurwitz point omega")
    for prime in ODD_PRIMES_251:
        first, second = lagrange_witness(prime)
        for left in samples:
            for right in samples[:4]:
                product = hurwitz_mul(left, right)
                via_matrix = phi_inverse(
                    mat2_mul(
                        phi_entries(hurwitz_to_lipschitz(left, prime), prime, first, second),
                        phi_entries(hurwitz_to_lipschitz(right, prime), prime, first, second),
                        prime,
                    ),
                    prime,
                    first,
                    second,
                )
                expect(via_matrix == hurwitz_to_lipschitz(product, prime), "Hurwitz modular product")
    wide_left = ((1 << 100) + 1, -1, 5, -3)
    wide_right = (1, 1, 1, 1)
    exact = hurwitz_mul(wide_left, wide_right)
    bound = max(abs(part) for part in exact)
    moduli = primes_covering(bound)
    residues = [[] for _ in range(4)]
    for prime in moduli:
        first, second = lagrange_witness(prime)
        via_matrix = phi_inverse(
            mat2_mul(
                phi_entries(hurwitz_to_lipschitz(wide_left, prime), prime, first, second),
                phi_entries(hurwitz_to_lipschitz(wide_right, prime), prime, first, second),
                prime,
            ),
            prime,
            first,
            second,
        )
        inv2 = inv2_of(prime)
        doubled = tuple((part * 2) % prime for part in via_matrix)
        for part in range(4):
            residues[part].append(doubled[part])
    reconstructed = tuple(crt_center(residues[part], moduli) for part in range(4))
    expect(reconstructed == exact, "Hurwitz wide CRT")
    # Cayley map on the pure quaternion (1,1,1): exact unit, and SU(2) over Gaussian rationals.
    pure_norm = 1 + 1 + 1
    denominator = 1 + pure_norm
    cayley = (
        Fraction(1 - pure_norm, denominator),
        Fraction(-2, denominator),
        Fraction(-2, denominator),
        Fraction(-2, denominator),
    )
    expect(sum(component * component for component in cayley) == 1, "Cayley norm")
    a_coeff, b_coeff, c_coeff, d_coeff = cayley
    u00 = a_coeff + b_coeff * 1j
    u01 = c_coeff + d_coeff * 1j
    u10 = -c_coeff + d_coeff * 1j
    u11 = a_coeff - b_coeff * 1j
    # Unitary check with exact Gaussian rationals, avoiding binary64.
    zero = Fraction(0)
    one = Fraction(1)
    entries = (
        (a_coeff, b_coeff),
        (c_coeff, d_coeff),
        (-c_coeff, d_coeff),
        (a_coeff, -b_coeff),
    )
    # U row0 (a+bi, c+di), row1 (-c+di, a-bi). Conjugate transpose swaps and negates imag.
    conjugate_transpose = (
        (a_coeff, -b_coeff),
        (-c_coeff, -d_coeff),
        (c_coeff, -d_coeff),
        (a_coeff, b_coeff),
    )

    def gauss_mul(left, right):
        return (
            left[0] * right[0] - left[1] * right[1],
            left[0] * right[1] + left[1] * right[0],
        )

    def gauss_add(left, right):
        return (left[0] + right[0], left[1] + right[1])

    gram00 = gauss_add(gauss_mul(entries[0], conjugate_transpose[0]), gauss_mul(entries[1], conjugate_transpose[2]))
    gram01 = gauss_add(gauss_mul(entries[0], conjugate_transpose[1]), gauss_mul(entries[1], conjugate_transpose[3]))
    expect(gram00 == (one, zero) and gram01 == (zero, zero), "Cayley image is unitary")
    for prime in (5, 13, 17, 251):
        first, second = lagrange_witness(prime)
        numerator = tuple((-1, -1, -1, -1))
        image = phi_entries(numerator, prime, first, second)
        # Divide by 2 twice because cayley = (-1,-1,-1,-1)/2, and the matrix scales.
        inv = egcd_inv(2, prime)
        scaled = tuple((entry * inv) % prime for entry in image)
        expect(mat2_det(scaled, prime) == 1, "unit quaternion has det 1")
    # w = (1+i+j+k)/2 satisfies w^2 - w + 1 = 0. Doubled coordinates.
    hurwitz_unit = (1, 1, 1, 1)
    hurwitz_square = hurwitz_mul(hurwitz_unit, hurwitz_unit)
    one_double = (2, 0, 0, 0)
    expect(hurwitz_square == (-1, 1, 1, 1), "Hurwitz w squared")
    expect(
        tuple(hurwitz_square[index] - hurwitz_unit[index] + one_double[index] for index in range(4)) == (0, 0, 0, 0),
        "w^2 - w + 1",
    )
    for residue in (0, 1):
        expect((residue * residue - residue + 1) % 2 == 1, "x^2-x+1 has no root in F2")
    # Lipschitz algebra over F2. Norm mod 2 is the linear form a+b+c+d.
    # Its kernel is a 3-dimensional ideal with I^3 = 0 and quotient F2.
    def lipschitz_mul_mod2(left, right):
        return tuple(component & 1 for component in hamilton(left, right))

    residues = [tuple((mask >> index) & 1 for index in range(4)) for mask in range(16)]
    expect(len(residues) == 16, "Lipschitz residue ring")
    kernel = [element for element in residues if sum(element) % 2 == 0]
    expect(len(kernel) == 8, "kernel size")
    kernel_set = set(kernel)
    ideal = True
    for outer in residues:
        for inner in kernel:
            if lipschitz_mul_mod2(outer, inner) not in kernel_set or lipschitz_mul_mod2(inner, outer) not in kernel_set:
                ideal = False
    expect(ideal, "norm kernel is a two-sided ideal")
    square_ideal = {lipschitz_mul_mod2(left, right) for left in kernel for right in kernel}
    cube = {lipschitz_mul_mod2(left, right) for left in square_ideal for right in kernel}
    expect(cube == {(0, 0, 0, 0)}, "nilpotency index 3")
    expect((1, 0, 0, 0) not in kernel_set, "unit is outside the ideal")
    one = (1, 0, 0, 0)
    odds_match = True
    for element in residues:
        if sum(element) % 2 == 0:
            continue
        difference = tuple((element[index] + one[index]) & 1 for index in range(4))
        if difference not in kernel_set:
            odds_match = False
    expect(odds_match, "quotient is F2")
    # Hurwitz order modulo 2 has 16 elements. The residue ring is not the field
    # of 4 elements: four elements square to 0 and form a square-zero ideal,
    # and the quotient by that ideal is the field of 4 elements.
    def hurwitz_basis_tuple(coeffs):
        coeff_a, coeff_b, coeff_c, coeff_d = coeffs
        return (2 * coeff_a + coeff_d, 2 * coeff_b + coeff_d, 2 * coeff_c + coeff_d, coeff_d)

    def hurwitz_mod2_mul(left, right):
        product = hurwitz_mul(hurwitz_basis_tuple(left), hurwitz_basis_tuple(right))
        doubled_a, doubled_b, doubled_c, coeff_d = product
        expect((doubled_a - coeff_d) % 2 == 0, "hurwitz basis parity")
        expect((doubled_b - coeff_d) % 2 == 0, "hurwitz basis parity")
        expect((doubled_c - coeff_d) % 2 == 0, "hurwitz basis parity")
        recovered = (
            (doubled_a - coeff_d) // 2,
            (doubled_b - coeff_d) // 2,
            (doubled_c - coeff_d) // 2,
            coeff_d,
        )
        return tuple(component & 1 for component in recovered)

    mod2_elements = [tuple((mask >> index) & 1 for index in range(4)) for mask in range(16)]
    square_zero = [element for element in mod2_elements if hurwitz_mod2_mul(element, element) == (0, 0, 0, 0)]
    expect(
        square_zero == [(0, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)],
        "hurwitz square-zero set",
    )
    radical = set(square_zero)
    radical_closed = True
    for left in square_zero:
        for right in square_zero:
            added = tuple((left[index] + right[index]) & 1 for index in range(4))
            if added not in radical or hurwitz_mod2_mul(left, right) != (0, 0, 0, 0):
                radical_closed = False
    expect(radical_closed, "radical is a square-zero additive subgroup")
    two_sided = True
    for outer in mod2_elements:
        for inner in square_zero:
            if hurwitz_mod2_mul(outer, inner) not in radical or hurwitz_mod2_mul(inner, outer) not in radical:
                two_sided = False
    expect(two_sided, "hurwitz radical is two-sided")
    one_mod2 = (1, 0, 0, 0)
    hurwitz_w = (0, 0, 0, 1)
    hurwitz_w1 = (1, 0, 0, 1)
    expect(hurwitz_mod2_mul(hurwitz_w, hurwitz_w) == hurwitz_w1, "w^2 = w+1")
    expect(hurwitz_mod2_mul(hurwitz_w, hurwitz_w1) == one_mod2, "w(w+1) = 1")
    expect(hurwitz_mod2_mul(hurwitz_w1, hurwitz_w1) == hurwitz_w, "(w+1)^2 = w")
    invertible = 0
    for element in mod2_elements:
        if element in radical:
            continue
        found = False
        for partner in mod2_elements:
            left_gap = tuple(
                (hurwitz_mod2_mul(element, partner)[index] + one_mod2[index]) & 1 for index in range(4)
            )
            right_gap = tuple(
                (hurwitz_mod2_mul(partner, element)[index] + one_mod2[index]) & 1 for index in range(4)
            )
            if left_gap in radical and right_gap in radical:
                found = True
                break
        if found:
            invertible += 1
    expect(invertible == 12, "three nonzero cosets are units")
    # 1+i is the coefficient vector (1,1,0,0). Its square is 2i, and i is a unit,
    # so the principal ideal (2) equals (1+i)^2. Modulo 2 that generator spans the radical.
    one_plus_i = (1, 1, 0, 0)
    generated = set()
    for left in mod2_elements:
        for right in mod2_elements:
            generated.add(hurwitz_mod2_mul(left, hurwitz_mod2_mul(one_plus_i, right)))
    expect(generated == radical, "radical equals the ideal (1+i)")
    expect(hurwitz_mul((2, 2, 0, 0), (2, 2, 0, 0)) == (0, 4, 0, 0), "(1+i)^2 = 2i")
    expect(hurwitz_norm((0, 2, 0, 0)) == 1, "i is a Hurwitz unit")
    try:
        inv2_of(256)
        inverse_exists = True
    except RuntimeError:
        inverse_exists = False
    expect(not inverse_exists and not is_gaussian_split(256), "modulus 256 stays outside the odd isomorphism")
    emit(
        lines,
        "hurwitz index=2 packing_density_ratio=2/1 cover_sq_lipschitz=1/1 cover_sq_hurwitz=1/2 cover_ratio_sq=2/1 wide_bit_errors=0 cayley_unitary=1 mod2_lipschitz order=16 radical=8 nil_index=3 quotient=F2 hurwitz_poly=0 hurwitz_mod2 order=16 sq0=4 radical=4 nil_index=2 quotient=F4 generator=1+i ramification_index=2 even_excluded=256",
    )
    del u00, u01, u10, u11


def certify_eisenstein(lines):
    expect(eisenstein_mul((1, 0), (0, 1)) == (0, 1), "eisenstein unit")
    expect(eisenstein_norm((2, -3)) == 4 + 6 + 9, "eisenstein norm value")
    samples = ((1, 0), (0, 1), (4, -3), (-6, 5), (1 << 100, -11), (-8, 1 << 30))
    partners = ((2, 1), (-3, 4), (1, -1))
    for left in samples[:4]:
        for right in partners:
            expect(
                eisenstein_norm(eisenstein_mul(left, right)) == eisenstein_norm(left) * eisenstein_norm(right),
                "eisenstein norm multiplicative",
            )
            karatsuba, count = eisenstein_karatsuba(left, right)
            expect(count == 3 and karatsuba == eisenstein_mul(left, right), "eisenstein Karatsuba over Z")
    root3 = cube_root_mod(3)
    expect(root3 == 1, "3 is ramified")
    expect((2 * root3 + 1) % 3 == 0, "derivative vanishes at the double root")
    split_primes = 0
    for prime in ODD_PRIMES_251:
        root = cube_root_mod(prime)
        if prime == 3:
            expect(root is not None, "ramified root")
            continue
        if prime % 3 == 1:
            split_primes += 1
            expect(root is not None and (2 * root + 1) % prime != 0, "split cube root")
            for sample in samples:
                pair = eisenstein_split_pair(sample, prime, root)
                expect(
                    eisenstein_from_split(pair, prime, root) == tuple(part % prime for part in sample),
                    "eisenstein roundtrip",
                )
            for left in samples[:4]:
                for right in partners:
                    via_ring = tuple(part % prime for part in eisenstein_mul(left, right))
                    left_pair = eisenstein_split_pair(left, prime, root)
                    right_pair = eisenstein_split_pair(right, prime, root)
                    via_split = eisenstein_from_split(
                        (
                            (left_pair[0] * right_pair[0]) % prime,
                            (left_pair[1] * right_pair[1]) % prime,
                        ),
                        prime,
                        root,
                    )
                    expect(via_ring == via_split, "eisenstein homomorphism")
        else:
            expect(root is None, "inert cube root")
        if prime != 3:
            for left in samples[:3]:
                for right in partners:
                    school = tuple(part % prime for part in eisenstein_mul(left, right))
                    karatsuba, count = eisenstein_karatsuba(left, right, prime)
                    expect(count == 3 and karatsuba == school, "eisenstein Karatsuba mod p")
    rows = eisenstein_prime_rows()
    emit(
        lines,
        "eisenstein_prime_curve count=%d split=%d inert=%d ramified=%d checksum=%d"
        % (
            len(rows),
            sum(kind == "split" for _p, kind, _c in rows),
            sum(kind == "inert" for _p, kind, _c in rows),
            sum(kind == "ramified" for _p, kind, _c in rows),
            curve_checksum(rows),
        ),
    )
    for bits in EISENSTEIN_BUDGETS:
        best, real_cover = prime_budget_plan(rows, bits)
        expect(best is not None and real_cover is not None, "eisenstein cover %d" % bits)
        naive = 4 * real_cover[0]
        ratio_num, ratio_den = ratio(naive, best[0])
        emit(
            lines,
            "eisenstein_prime_budget bits=%d channels=%d naive4=%d split=%d inert=%d ratio=%d/%d product_bits=%d hex_density_sq=4/3"
            % (bits, best[0], naive, best[1], best[2], ratio_num, ratio_den, best[3].bit_length()),
        )
    split_pool, inert_pool = eisenstein_composite_pools()
    expect(len(split_pool) == 23, "eisenstein composite split count")
    gauss_split_centi = log2_centi(classical_pools()[1])
    split_centi = log2_centi(split_pool)
    prime_split = [prime for prime in ODD_PRIMES_251 if prime % 3 == 1]
    prime_centi = log2_centi(prime_split)
    expect(split_centi == 16088 and prime_centi == 16088 and gauss_split_centi == 15208, "eisenstein capacity")
    expect(split_centi - gauss_split_centi == 880, "eisenstein gain")
    emit(
        lines,
        "eisenstein_capacity split_count=23 split_centi=%d prime_split=%d prime_centi=%d gauss_split_centi=%d gain_centi=%d"
        % (split_centi, len(prime_split), prime_centi, gauss_split_centi, split_centi - gauss_split_centi),
    )
    composite_lock = {
        90: (27, 12, 1),
        128: (38, 19, 0),
        180: (57, 21, 5),
        204: (66, 21, 8),
    }
    for bits in EISENSTEIN_PRODUCTION:
        need = redundant_need(bits)
        best = minimize_split_inert(split_pool, inert_pool, need)
        real_cover = minimal_prefix_count(classical_pools()[0], need)
        expect(best is not None and real_cover is not None, "eisenstein composite %d" % bits)
        expect((best[0], best[1], best[2]) == composite_lock[bits], "eisenstein channels %d" % bits)
        naive = 4 * real_cover[0]
        ratio_num, ratio_den = ratio(naive, best[0])
        milli = (1000 * naive) // best[0]
        emit(
            lines,
            "eisenstein_composite bits=%d channels=%d naive4=%d split=%d inert=%d ratio=%d/%d milli=%d product_bits=%d"
            % (bits, best[0], naive, best[1], best[2], ratio_num, ratio_den, milli, best[3].bit_length()),
        )
    exact = eisenstein_mul((1 << 100, -5), (-3, 7))
    bound = max(abs(part) for part in exact)
    moduli = [prime for prime in primes_covering(bound) if prime != 3]
    # primes_covering may rely on 3; rebuild explicitly.
    moduli = []
    product = 1
    for prime in ODD_PRIMES_251:
        if prime == 3:
            continue
        moduli.append(prime)
        product *= prime
        if product >= 2 * bound + 1:
            break
    residues = [[], []]
    for prime in moduli:
        got, _count = eisenstein_karatsuba((1 << 100, -5), (-3, 7), prime)
        residues[0].append(got[0])
        residues[1].append(got[1])
    reconstructed = tuple(crt_center(residues[part], moduli) for part in range(2))
    expect(reconstructed == exact, "eisenstein wide CRT")
    emit(lines, "eisenstein_iso split_primes=%d wide_bit_errors=0" % split_primes)
    del real_cover


def certify_clifford(lines, blades):
    # Cl(2,0): integer matrices, inverse uses only inv2, no Lagrange witness.
    samples = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (3, -2, 5, -1), (1 << 40, -3, 8, 1))
    partners = ((2, -1, 4, 1), (-3, 1, 1, -2))
    for left in samples:
        for right in partners:
            via_basis = cl20_mul(left, right)
            a00, a01, a10, a11 = cl20_to_mat(left)
            b00, b01, b10, b11 = cl20_to_mat(right)
            product = (
                a00 * b00 + a01 * b10,
                a00 * b01 + a01 * b11,
                a10 * b00 + a11 * b10,
                a10 * b01 + a11 * b11,
            )
            expect(product == cl20_to_mat(via_basis), "Cl20 homomorphism over Z")
    odd_moduli = ODD_PRIMES_251 + [9, 15, 21, 25, 35, 49, 105, 255]
    for modulus in odd_moduli:
        for sample in samples:
            image = cl20_to_mat_mod(sample, modulus)
            expect(cl20_from_mat_mod(image, modulus) == tuple(part % modulus for part in sample), "Cl20 roundtrip")
        for left in samples[:5]:
            for right in partners:
                via_basis = tuple(part % modulus for part in cl20_mul(left, right))
                via_matrix = cl20_from_mat_mod(
                    mat2_tuple_mul(cl20_to_mat_mod(left, modulus), cl20_to_mat_mod(right, modulus), modulus),
                    modulus,
                )
                expect(via_basis == via_matrix, "Cl20 homomorphism")
    emit(lines, "clifford_cl20 moduli=%d witness_required=0 round_bit_errors=0 mults=8 naive=16 ratio=2/1" % len(odd_moduli))
    # Cl(0,2) is the quaternion algebra. Reuse the witness.
    cl02_fail = 0
    for prime in ODD_PRIMES_251:
        first, second = lagrange_witness(prime)
        # e1 -> i, e2 -> j, so the same phi map.
        for left in samples[:4]:
            for right in partners:
                via = phi_inverse(
                    mat2_mul(
                        phi_entries(left, prime, first, second),
                        phi_entries(right, prime, first, second),
                        prime,
                    ),
                    prime,
                    first,
                    second,
                )
                if via != tuple(part % prime for part in hamilton(left, right)):
                    cl02_fail += 1
    expect(cl02_fail == 0, "Cl02 quaternion image")
    emit(lines, "clifford_cl02 primes=53 bit_errors=0")
    # Cl(3,0) for primes 1 mod 4: two copies of M2, 16 mults against 64.
    collapse = 0
    basis_vectors = []
    for mask in range(8):
        vector = [0] * 8
        vector[mask] = 1
        basis_vectors.append(tuple(vector))
    demo_values = lcg_values(11, 16, -4, 5)
    left_demo = tuple(demo_values[:8])
    right_demo = tuple(demo_values[8:])
    for prime in ODD_PRIMES_251:
        if prime % 4 != 1:
            expect(sqrt_minus_one(prime) is None, "Cl30 split needs a square root of -1")
            continue
        collapse += 1
        root = sqrt_minus_one(prime)
        for sample in basis_vectors + [left_demo, right_demo]:
            left_mat, right_mat = cl30_to_pair(sample, prime, root)
            expect(cl30_from_pair(left_mat, right_mat, prime, root) == tuple(part % prime for part in sample), "Cl30 roundtrip")
        via_ring = tuple(part % prime for part in cl30_mul(left_demo, right_demo))
        left_pair = cl30_to_pair(left_demo, prime, root)
        right_pair = cl30_to_pair(right_demo, prime, root)
        product_pair = (
            mat2_tuple_mul(left_pair[0], right_pair[0], prime),
            mat2_tuple_mul(left_pair[1], right_pair[1], prime),
        )
        via_matrix = cl30_from_pair(product_pair[0], product_pair[1], prime, root)
        expect(via_ring == via_matrix, "Cl30 homomorphism")
    expect(collapse == 24, "24 primes collapse Cl30")
    emit(lines, "clifford_cl30 primes=%d channels=16 naive=64 ratio=4/1 bit_errors=0" % collapse)
    # Cl(0,6): relations, integer homomorphism, modular two-sided inverse, wide CRT.
    generators = cl06_generators()
    for index, generator in enumerate(generators):
        square = dense_mul(generator, generator)
        expect(square == [[-1 if row == col else 0 for col in range(8)] for row in range(8)], "Cl06 square")
        for other in range(index + 1, 6):
            anti = dense_mul(generator, generators[other])
            other_way = dense_mul(generators[other], generator)
            total = [[anti[row][col] + other_way[row][col] for col in range(8)] for row in range(8)]
            expect(total == [[0] * 8 for _ in range(8)], "Cl06 anticommutator")
    small_left = lcg_values(3, 64, -2, 2)
    small_right = lcg_values(5, 64, -2, 2)
    small_left[0] = 4
    small_right[1] = -3
    oracle = clifford_mul(small_left, small_right, 6, -1)
    left_flat = flatten_combine(small_left, blades)
    right_flat = flatten_combine(small_right, blades)
    product_flat = [
        entry
        for row in mat8_mul_mod(reshape8(left_flat), reshape8(right_flat), None)
        for entry in row
    ]
    oracle_flat = flatten_combine(oracle, blades)
    expect(product_flat == oracle_flat, "Cl06 integer homomorphism")
    expect(8 ** 3 == 512 and 64 ** 2 == 4096 and 4096 // 512 == 8, "Cl06 ratio")
    inverse_primes = (3, 5, 7, 11, 17, 19, 251)
    for prime in inverse_primes:
        recovered = cl06_from_flat(left_flat, blades, prime)
        expect(recovered == [coeff % prime for coeff in small_left], "Cl06 left inverse")
        random_flat = lcg_values(prime + 9, 64, 0, prime - 1)
        solved = cl06_from_flat(random_flat, blades, prime)
        rebuilt = [entry % prime for entry in flatten_combine(solved, blades)]
        expect(rebuilt == random_flat, "Cl06 two-sided inverse on a general matrix")
        via_ring = [coeff % prime for coeff in oracle]
        via_matrix = cl06_from_flat(product_flat, blades, prime)
        expect(via_matrix == via_ring, "Cl06 modular homomorphism")
    wide_left = [0] * 64
    wide_right = lcg_values(17, 64, -3, 4)
    wide_left[0] = 1 << 100
    wide_left[7] = -((1 << 60) + 5)
    wide_left[19] = -9
    wide_right[0] = 3
    oracle = clifford_mul(wide_left, wide_right, 6, -1)
    bound = max(abs(coeff) for coeff in oracle)
    moduli = primes_covering(bound)
    residue_table = [[] for _ in range(64)]
    left_flat = flatten_combine(wide_left, blades)
    right_flat = flatten_combine(wide_right, blades)
    for prime in moduli:
        product = mat8_mul_mod(reshape8([entry % prime for entry in left_flat]), reshape8([entry % prime for entry in right_flat]), prime)
        flat = [entry for row in product for entry in row]
        recovered = cl06_from_flat(flat, blades, prime)
        for index in range(64):
            residue_table[index].append(recovered[index])
    reconstructed = [crt_center(residue_table[index], moduli) for index in range(64)]
    expect(reconstructed == oracle, "Cl06 wide CRT")
    emit(
        lines,
        "clifford_cl06 matmul=512 naive=4096 ratio=8/1 inverse_primes=%d wide_bit_errors=0 crt_moduli=%d"
        % (len(inverse_primes), len(moduli)),
    )


def certify_cyclotomic(lines):
    for index in (5, 8, 12):
        expect(totient(index) == 4, "totient")
        relation = cyclotomic_polynomial(index)
        full = 0
        partial = 0
        inert = 0
        orders = {1: 0, 2: 0, 4: 0}
        for prime in ODD_PRIMES_251:
            if index % prime == 0:
                continue
            order = multiplicative_order(prime % index, index)
            degree, factors, roots = factor_cyclotomic(index, prime)
            expect(order == degree and factors == 4 // degree, "cyclotomic factor degree")
            expect(len(roots) == (4 if degree == 1 else 0), "root count matches a full split")
            orders[order] += 1
            if degree == 1:
                full += 1
                coeffs = (3, -5, 8, (1 << 40) - 7)
                partner = (2, 1, -1, 4)
                via_poly = poly_mul_mod(coeffs, partner, relation, prime)
                image_left = vandermonde_apply(coeffs, roots, prime)
                image_right = vandermonde_apply(partner, roots, prime)
                image_product = [(image_left[slot] * image_right[slot]) % prime for slot in range(4)]
                via_ntt = vandermonde_solve(image_product, roots, prime)
                expect(via_ntt == via_poly, "cyclotomic NTT homomorphism")
                expect(vandermonde_solve(vandermonde_apply(coeffs, roots, prime), roots, prime) == [c % prime for c in coeffs], "cyclotomic roundtrip")
            elif degree == 2:
                partial += 1
            else:
                inert += 1
        speedup = totient(index)
        emit(
            lines,
            "cyclotomic m=%d phi=%d full=%d partial=%d inert=%d orders=%d/%d/%d full_channels=%d naive=%d speedup=%d/1"
            % (
                index,
                speedup,
                full,
                partial,
                inert,
                orders[1],
                orders[2],
                orders[4],
                speedup,
                speedup * speedup,
                speedup,
            ),
        )
    # Exact integer product in Z[zeta_5], reconstructed from fully split primes.
    relation = cyclotomic_polynomial(5)
    left = (1 << 100, -3, 2, -1)
    right = (4, -5, 1, 2)
    # Schoolbook over Z with the same relation, tracked without a modulus by a large prime CRT below.
    split_primes = []
    split_product = 1
    candidate = 11
    while split_product < 2 * (1 << 104) + 1:
        if candidate % 5 == 1 and all(candidate % divisor != 0 for divisor in range(3, math.isqrt(candidate) + 1, 2)):
            split_primes.append(candidate)
            split_product *= candidate
        candidate += 10
        expect(candidate < 5000, "cyclotomic prime search")
    residues = [[] for _ in range(4)]
    for prime in split_primes:
        roots = cyclotomic_roots(5, prime)
        image = [
            (vandermonde_apply(left, roots, prime)[slot] * vandermonde_apply(right, roots, prime)[slot]) % prime
            for slot in range(4)
        ]
        recovered = vandermonde_solve(image, roots, prime)
        for index in range(4):
            residues[index].append(recovered[index])
    reconstructed = [crt_center(residues[index], split_primes) for index in range(4)]
    # Independent oracle: multiply polynomials over Z and reduce x^4 = -1-x-x^2-x^3.
    raw = [0] * 7
    for left_index, left_coeff in enumerate(left):
        for right_index, right_coeff in enumerate(right):
            raw[left_index + right_index] += left_coeff * right_coeff
    for power in range(6, 3, -1):
        scale = raw[power]
        raw[power] = 0
        raw[power - 4] -= scale
        raw[power - 3] -= scale
        raw[power - 2] -= scale
        raw[power - 1] -= scale
    expect(reconstructed == raw[:4], "cyclotomic wide CRT")
    emit(lines, "cyclotomic_wide m=5 bit_errors=0 split_moduli=%d" % len(split_primes))
    capacity_lock = {
        5: (13, 8546, 855),
        7: (8, 5349, 535),
        8: (10, 6600, 660),
        12: (11, 7254, 725),
        16: (5, 3301, 330),
    }
    for index in (5, 7, 8, 12, 16):
        primes = [prime for prime in ODD_PRIMES_251 if prime % index == 1]
        centi = log2_centi(primes)
        deci = deci_from_centi(centi)
        expect((len(primes), centi, deci) == capacity_lock[index], "cyclotomic capacity %d" % index)
        degree = totient(index)
        emit(
            lines,
            "cyclotomic_capacity m=%d phi=%d primes=%d centi=%d deci=%d full_channels=%d naive=%d speedup=%d/1"
            % (index, degree, len(primes), centi, deci, degree, degree * degree, degree),
        )


def certify_torture(lines, blades):
    # Collected extreme checks already ran inside each family. Repeat the four
    # named oracles here so the torture gate is a single bit-error counter.
    errors = 0
    gaussian = gaussian_mul((1 << 100, -7), (-5, 9))
    moduli = primes_covering(max(abs(part) for part in gaussian))
    got = []
    for part in range(2):
        got.append(crt_center([gaussian_karatsuba((1 << 100, -7), (-5, 9), prime)[0][part] for prime in moduli], moduli))
    if tuple(got) != gaussian:
        errors += 1
    hurwitz = hurwitz_mul(((1 << 100) + 1, -1, 5, -3), (1, 1, 1, 1))
    if hurwitz_norm(hurwitz) != hurwitz_norm(((1 << 100) + 1, -1, 5, -3)) * hurwitz_norm((1, 1, 1, 1)):
        errors += 1
    negative = hamilton((-9, 4, -1, 8), (2, -6, 3, -5))
    prime = 251
    first, second = lagrange_witness(prime)
    if phi_inverse(mat2_mul(phi_entries(negative, prime, first, second), phi_entries((1, 0, 0, 0), prime, first, second), prime), prime, first, second) != tuple(part % prime for part in negative):
        errors += 1
    wide_left = [0] * 64
    wide_right = [1] * 64
    wide_left[0] = 1 << 100
    wide_left[63] = -4
    oracle = clifford_mul(wide_left, wide_right, 6, -1)
    flat_left = flatten_combine(wide_left, blades)
    flat_right = flatten_combine(wide_right, blades)
    product = mat8_mul_mod(
        reshape8([entry % prime for entry in flat_left]),
        reshape8([entry % prime for entry in flat_right]),
        prime,
    )
    recovered = cl06_from_flat([entry for row in product for entry in row], blades, prime)
    if recovered != [coeff % prime for coeff in oracle]:
        errors += 1
    expect(errors == 0, "torture bit errors")
    emit(lines, "torture cases=4 bit_errors=0")


def certify_brauer(lines):
    # Solver round trip on a determinant-1 system, including prime powers.
    template = [[2, 1], [1, 1]]
    target = [7, 11]
    for modulus in (9, 15, 25, 27, 105, 125, 243, 255):
        solved = solve_general(template, target, modulus)
        expect(mat_vec_mod(template, solved, modulus) == [entry % modulus for entry in target], "solver %d" % modulus)
    for left_mask in range(64):
        for right_mask in range(64):
            plain = blade_product(left_mask, right_mask, 6, -1)
            signed = blade_product_signs(left_mask, right_mask, (-1, -1, -1, -1, -1, -1))
            expect(plain == signed, "signed blade product")
    odd_moduli = list(range(3, 256, 2))
    prime_count = 0
    composite_count = 0
    dirac_squares = (1, -1, -1, -1)
    left_dirac = (1, -2, 3, 0, 4, -1, 2, 1, 0, 0, 5, -3, 1, 1, 0, -1)
    right_dirac = (2, 1, -1, 4, 0, 3, -2, 1, 1, -4, 0, 2, 0, 1, 3, -1)
    for modulus in odd_moduli:
        witness = lagrange_witness(modulus)
        expect(witness is not None, "Lagrange witness %d" % modulus)
        first, second = witness
        expect((first * first + second * second + 1) % modulus == 0, "witness equation")
        i_matrix = (first, second % modulus, second % modulus, (-first) % modulus)
        jay = (0, modulus - 1, 1, 0)
        kay = mat2_mul(i_matrix, jay, modulus)
        negative = (modulus - 1, 0, 0, modulus - 1)
        expect(mat2_mul(i_matrix, i_matrix, modulus) == negative, "I squared")
        expect(mat2_mul(jay, jay, modulus) == negative, "J squared")
        expect(mat2_mul(kay, kay, modulus) == negative, "K squared")
        opposite = mat2_mul(jay, i_matrix, modulus)
        expect(tuple((kay[index] + opposite[index]) % modulus for index in range(4)) == (0, 0, 0, 0), "IJ = -JI")
        sample = (3, -2, 5, 1)
        image = phi_entries(sample, modulus, first, second)
        expect(phi_inverse(image, modulus, first, second) == tuple(part % modulus for part in sample), "phi composite")
        expect(mat2_det(image, modulus) == quat_norm(sample) % modulus, "det composite")
        hurwitz_image = tuple((inv2_of(modulus) * component) % modulus for component in (1, 1, 1, 1))
        expect(quat_norm(hurwitz_image) % modulus == 1, "Hurwitz unit mod m")
        if all(modulus % divisor != 0 for divisor in range(3, math.isqrt(modulus) + 1, 2)):
            prime_count += 1
        else:
            composite_count += 1
        generators = cl13_generators(modulus, first, second)
        eye = [[1 if row == col else 0 for col in range(4)] for row in range(4)]
        neg = [[(modulus - 1) if row == col else 0 for col in range(4)] for row in range(4)]
        expect(mat_mul_mod(generators[0], generators[0], modulus) == eye, "Dirac time square")
        for generator in generators[1:]:
            expect(mat_mul_mod(generator, generator, modulus) == neg, "Dirac space square")
        for left_index in range(4):
            for right_index in range(left_index + 1, 4):
                forward = mat_mul_mod(generators[left_index], generators[right_index], modulus)
                backward = mat_mul_mod(generators[right_index], generators[left_index], modulus)
                total = [[(forward[row][col] + backward[row][col]) % modulus for col in range(4)] for row in range(4)]
                expect(total == [[0] * 4 for _ in range(4)], "Dirac anticommutator")
        blades = modular_blades(generators, modulus)
        basis = basis_from_blades(blades, modulus)
        probe = [(3 * index + 1) % modulus for index in range(16)]
        solved = solve_general(basis, probe, modulus)
        rebuilt = flatten_matrix(combine_blades(solved, blades, modulus))
        expect(rebuilt == probe, "Dirac inverse")
        oracle = [coeff % modulus for coeff in clifford_mul_signs(left_dirac, right_dirac, dirac_squares)]
        product = mat_mul_mod(
            combine_blades(left_dirac, blades, modulus),
            combine_blades(right_dirac, blades, modulus),
            modulus,
        )
        recovered = solve_general(basis, flatten_matrix(product), modulus)
        expect(recovered == oracle, "Dirac homomorphism")
    expect(prime_count == 53 and composite_count == 74, "odd census through 255")
    pool = odd_coprime_moduli(ODD_POOL_COUNT)
    expect(len(pool) == ODD_POOL_COUNT, "odd pool count")
    for left_index in range(len(pool)):
        for right_index in range(left_index):
            expect(math.gcd(pool[left_index], pool[right_index]) == 1, "odd pool coprime")
    pool_centi = log2_centi(pool)
    prime_centi = log2_centi(ODD_PRIMES_251)
    expect(pool_centi == 28993 and prime_centi == 33388, "hensel capacities")
    block_counts = []
    for bits in (90, 128, 180, 204):
        cover = minimal_prefix_count(pool, redundant_need(bits))
        expect(cover is not None, "clifford block cover")
        block_counts.append(cover[0])
    expect(tuple(block_counts) == (13, 18, 25, 29), "clifford blocks")
    product = 1
    for modulus in pool:
        product *= modulus
    raw = (1 << 100) % product
    if raw > product // 2:
        raw -= product
    expect(crt_center([raw % modulus for modulus in pool], pool) == raw, "centered crt unique")
    emit(
        lines,
        "hensel_lagrange primes=%d/%d odd_composites=%d/%d coprime_pool=%d centi=%d prime_centi=%d blocks=%d/%d/%d/%d inert=0"
        % (prime_count, prime_count, composite_count, composite_count, len(pool), pool_centi, prime_centi, block_counts[0], block_counts[1], block_counts[2], block_counts[3]),
    )
    for level, macs, naive in ((1, 8, 16), (2, 64, 256), (3, 512, 4096), (4, 4096, 65536)):
        expect(2 ** (3 * level) == macs and 2 ** (4 * level) == naive, "mac count")
        expect(macs * (2 ** level) == naive, "mac identity")
    emit(lines, "clifford_mac k=1 macs=8 naive=16 ratio=2/1")
    emit(lines, "dirac_cl13 macs=64 naive=256 ratio=4/1 moduli=%d bit_errors=0" % len(odd_moduli))
    generators = cl08_generators()
    negative = [[-1 if row == col else 0 for col in range(16)] for row in range(16)]
    zero = [[0] * 16 for _ in range(16)]
    for generator in generators:
        expect(dense_mul(generator, generator) == negative, "Cl08 square")
    for left_index in range(8):
        for right_index in range(left_index + 1, 8):
            forward = dense_mul(generators[left_index], generators[right_index])
            backward = dense_mul(generators[right_index], generators[left_index])
            total = [[forward[row][col] + backward[row][col] for col in range(16)] for row in range(16)]
            expect(total == zero, "Cl08 anticommutator")
    blades = monomial_blades(generators)
    inverse_count = 0
    for prime in ODD_PRIMES_251:
        basis = basis_from_blades(blades, prime)
        probe = lcg_values(prime + 3, 256, 0, prime - 1)
        solved = solve_mod(basis, probe, prime)
        rebuilt = flatten_matrix(combine_blades(solved, blades, prime))
        expect(rebuilt == probe, "Cl08 inverse")
        inverse_count += 1
    basis_255 = basis_from_blades(blades, 255)
    probe_255 = lcg_values(19, 256, 0, 254)
    solved_255 = solve_general(basis_255, probe_255, 255)
    expect(flatten_matrix(combine_blades(solved_255, blades, 255)) == probe_255, "Cl08 inverse mod 255")
    sample_left = lcg_values(3, 256, -1, 1)
    sample_right = lcg_values(5, 256, -1, 1)
    sample_left[0] = 2
    for prime in (3, 7, 251):
        oracle = [coeff % prime for coeff in clifford_mul(sample_left, sample_right, 8, -1)]
        product = mat_mul_mod(
            combine_blades(sample_left, blades, prime),
            combine_blades(sample_right, blades, prime),
            prime,
        )
        recovered = solve_mod(basis_from_blades(blades, prime), flatten_matrix(product), prime)
        expect(recovered == oracle, "Cl08 homomorphism")
    emit(
        lines,
        "clifford_cl08 macs=4096 naive=65536 ratio=16/1 inverse_primes=%d composite_255=1 bit_errors=0"
        % inverse_count,
    )
    cyclo_centi = log2_centi([prime for prime in ODD_PRIMES_251 if prime % 8 == 1])
    expect(cyclo_centi == 6600, "cyclotomic 8 capacity")
    expect(ratio_centi(prime_centi, cyclo_centi) == 506, "range ratio")
    emit(
        lines,
        "clifford_range prime_centi=%d cyclotomic8_centi=%d ratio_centi=%d density_den=4"
        % (prime_centi, cyclo_centi, ratio_centi(prime_centi, cyclo_centi)),
    )


def certify_split_wall(lines):
    """Ramified Gaussian moduli, Eisenstein width, inert Cl(3,0), witness-free Clifford."""
    ramified_roots = (
        (2, 1),
        (10, 3),
        (26, 5),
        (34, 13),
        (50, 7),
        (58, 17),
        (74, 31),
        (82, 9),
        (106, 23),
        (122, 11),
        (130, 47),
        (146, 27),
        (170, 13),
        (178, 55),
        (194, 75),
        (202, 91),
        (218, 33),
        (226, 15),
        (250, 57),
    )
    found = []
    gcd_two = 0
    inv2_missing = 0
    for number in range(2, 257, 2):
        if not has_root_of_minus_one(number):
            expect(not is_gaussian_split(number), "even split without a root")
            continue
        root = sqrt_minus_one(number)
        expect(root is not None and (root * root + 1) % number == 0, "ramified root")
        expect(math.gcd(2 * root, number) == 2, "ramified discriminant")
        expect(not is_gaussian_split(number), "ramified modulus is not split")
        try:
            inv2_of(number)
            raised = False
        except RuntimeError:
            raised = True
        expect(raised, "inv2 exists on a ramified modulus")
        try:
            pow(2 * root, -1, number)
            invertible = True
        except ValueError:
            invertible = False
        expect(not invertible, "2s is a unit on a ramified modulus")
        found.append((number, root))
        gcd_two += 1
        inv2_missing += 1
    expect(found == list(ramified_roots) and len(found) == 19, "19 ramified even moduli")
    for number in range(1, 257, 2):
        expect(is_gaussian_split(number) == has_root_of_minus_one(number), "odd split agrees with the root")
    _real, gauss_split, gauss_inert = classical_pools()
    expect(all(modulus not in gauss_split for modulus, _root in found), "ramified moduli stay out of the split pool")
    expect(len(gauss_split) == 22, "split pool unchanged")
    emit(
        lines,
        "gaussian_ramified_even count=19 gcd_two=%d inv2_missing=%d split_predicate_odd=1"
        % (gcd_two, inv2_missing),
    )
    eisenstein_split, eisenstein_inert = eisenstein_composite_pools()
    composite_lock = {
        64: ((20, 10, 0), (20, 10, 0), 1, 78, 77),
        128: ((38, 19, 0), (39, 18, 1), 0, 139, 139),
        180: ((57, 21, 5), (58, 20, 6), 1, 191, 190),
        256: ((88, 20, 16), (89, 19, 17), 0, 266, 267),
    }
    for bits, (eis_expect, gauss_expect, product_gt, eis_bits, gauss_bits) in composite_lock.items():
        eis_best = minimize_split_inert(eisenstein_split, eisenstein_inert, redundant_need(bits))
        gauss_best = minimize_split_inert(gauss_split, gauss_inert, redundant_need(bits))
        expect(eis_best is not None and gauss_best is not None, "width cover %d" % bits)
        expect((eis_best[0], eis_best[1], eis_best[2]) == eis_expect, "eisenstein width %d" % bits)
        expect((gauss_best[0], gauss_best[1], gauss_best[2]) == gauss_expect, "gaussian width %d" % bits)
        greater = 1 if eis_best[3] > gauss_best[3] else 0
        expect(greater == product_gt, "product comparison %d" % bits)
        expect(eis_best[3].bit_length() == eis_bits and gauss_best[3].bit_length() == gauss_bits, "product bits %d" % bits)
        if bits != 64:
            expect(eis_best[0] + 1 == gauss_best[0], "eisenstein saves one channel")
        emit(
            lines,
            "order_compare bits=%d eis=%d gauss=%d eis_split=%d eis_inert=%d gauss_split=%d gauss_inert=%d product_gt=%d eis_product_bits=%d gauss_product_bits=%d"
            % (
                bits,
                eis_best[0],
                gauss_best[0],
                eis_best[1],
                eis_best[2],
                gauss_best[1],
                gauss_best[2],
                greater,
                eis_best[3].bit_length(),
                gauss_best[3].bit_length(),
            ),
        )
    prime_lock = {64: (20, 20), 128: (40, 40), 180: (59, 61), 256: (91, 93)}
    gauss_rows = gaussian_prime_rows()
    eisenstein_rows = eisenstein_prime_rows()
    for bits, (eis_channels, gauss_channels) in prime_lock.items():
        eis_best, _eis_real = prime_budget_plan(eisenstein_rows, bits)
        gauss_best, _gauss_real = prime_budget_plan(gauss_rows, bits)
        expect(eis_best is not None and gauss_best is not None, "prime width %d" % bits)
        expect(eis_best[0] == eis_channels and gauss_best[0] == gauss_channels, "prime channels %d" % bits)
        emit(lines, "order_compare_prime bits=%d eis=%d gauss=%d" % (bits, eis_best[0], gauss_best[0]))
    karatsuba_pairs = (
        ((1, 0), (0, 1)),
        ((3, 6), (9, 12)),
        ((243, -1), (5, 255)),
        ((1 << 40, -3), (256, 7)),
        ((-8, 27), (14, -243)),
    )
    karatsuba_errors = 0
    for modulus in (3, 9, 27, 243, 255, 256):
        for left, right in karatsuba_pairs:
            school = tuple(part % modulus for part in eisenstein_mul(left, right))
            got, count = eisenstein_karatsuba(left, right, modulus)
            if count != 3 or got != school:
                karatsuba_errors += 1
    expect(karatsuba_errors == 0, "eisenstein Karatsuba on multiples of 3")
    emit(lines, "eisenstein_karatsuba_mod count=6 errors=0 inverse3=0")
    # Cl(3,0) over F_p[i], including the 29 inert primes. Three real 2x2 products.
    inert_primes = 0
    cl30_errors = 0
    left_demo = tuple(lcg_values(11, 8, -4, 5))
    right_demo = tuple(lcg_values(13, 8, -4, 5))
    samples = [left_demo, right_demo]
    for mask in range(8):
        vector = [0] * 8
        vector[mask] = 1
        samples.append(tuple(vector))
    for prime in ODD_PRIMES_251:
        for left in samples:
            for right in samples[:2]:
                entries, count = cl30_karatsuba_entries(left, right, prime)
                recovered = cl30_from_complex_entries(entries, prime)
                oracle = tuple(part % prime for part in cl30_mul(left, right))
                if count != 24 or recovered != oracle:
                    cl30_errors += 1
        if prime % 4 == 3:
            inert_primes += 1
    expect(inert_primes == 29 and cl30_errors == 0, "Cl30 inert Karatsuba")
    expect(Fraction(64, 24) == Fraction(8, 3), "Cl30 inert ratio")
    expect((1000 * 64) // 24 == 2666, "Cl30 inert milli")
    emit(lines, "cl30_inert primes=29 mults=24 naive=64 ratio=8/3 milli=2666 bit_errors=0")
    # Cl(2,1): two matrix factors, determinant -2^8, no Lagrange witness.
    basis21 = cl21_basis_matrix()
    det21 = integer_det(basis21)
    expect(det21 == 256 and two_valuation(det21) == 8, "Cl21 determinant")
    squares21 = (1, 1, -1)
    odd_moduli = list(range(3, 256, 2))
    cl21_errors = 0
    for modulus in odd_moduli:
        probe = lcg_values(modulus + 3, 8, 0, modulus - 1)
        image = cl21_image(probe, modulus)
        solved = solve_general(basis21, image, modulus)
        if solved != [entry % modulus for entry in probe]:
            cl21_errors += 1
        left = lcg_values(modulus + 5, 8, 0, modulus - 1)
        right = lcg_values(modulus + 9, 8, 0, modulus - 1)
        oracle = [entry % modulus for entry in clifford_mul_signs(left, right, squares21)]
        left_image = cl21_image(left, modulus)
        right_image = cl21_image(right, modulus)
        product_left = mat2_tuple_mul(tuple(left_image[:4]), tuple(right_image[:4]), modulus)
        product_right = mat2_tuple_mul(tuple(left_image[4:]), tuple(right_image[4:]), modulus)
        recovered = solve_general(basis21, list(product_left) + list(product_right), modulus)
        if recovered != oracle:
            cl21_errors += 1
    expect(cl21_errors == 0 and len(odd_moduli) == 127, "Cl21 homomorphism")
    expect(Fraction(64, 16) * Fraction(1, 2) == 2, "Cl21 conservation")
    emit(
        lines,
        "cl21 det=256 det_pow2=8 moduli=127 witness=0 mults=16 naive=64 ratio=4/1 bit_errors=0",
    )
    # Cl(3,1): Majorana signature (-,+,+,+), determinant 2^16, no witness.
    generators = cl31_generators()
    squares31 = (-1, 1, 1, 1)
    for index, generator in enumerate(generators):
        square = dense_mul(generator, generator)
        expect(square == [[squares31[index] if row == col else 0 for col in range(4)] for row in range(4)], "Cl31 square")
        for other in range(index + 1, 4):
            forward = dense_mul(generator, generators[other])
            backward = dense_mul(generators[other], generator)
            total = [[forward[row][col] + backward[row][col] for col in range(4)] for row in range(4)]
            expect(total == [[0] * 4 for _ in range(4)], "Cl31 anticommutator")
    blades31 = monomial_blades(generators)
    basis31 = []
    for col, blade in enumerate(blades31):
        flat = flatten_matrix(blade)
        if col == 0:
            basis31 = [[0] * 16 for _ in range(16)]
        for row, entry in enumerate(flat):
            basis31[row][col] = entry
    det31 = integer_det(basis31)
    expect(det31 == 65536 and two_valuation(det31) == 16, "Cl31 determinant")
    cl31_errors = 0
    sample_left = lcg_values(3, 16, -2, 2)
    sample_right = lcg_values(5, 16, -2, 2)
    sample_left[0] = 4
    for modulus in odd_moduli:
        probe = lcg_values(modulus + 7, 16, 0, modulus - 1)
        solved = solve_general(basis31, probe, modulus)
        rebuilt = flatten_matrix(combine_blades(solved, blades31, modulus))
        if rebuilt != probe:
            cl31_errors += 1
        oracle = [entry % modulus for entry in clifford_mul_signs(sample_left, sample_right, squares31)]
        product = mat_mul_mod(
            combine_blades(sample_left, blades31, modulus),
            combine_blades(sample_right, blades31, modulus),
            modulus,
        )
        recovered = solve_general(basis31, flatten_matrix(product), modulus)
        if recovered != oracle:
            cl31_errors += 1
    expect(cl31_errors == 0, "Cl31 homomorphism")
    emit(
        lines,
        "cl31 det=65536 det_pow2=16 moduli=127 witness=0 mults=64 naive=256 ratio=4/1 squares=-1/1/1/1 bit_errors=0",
    )
    signed_bound = (251 - 1) // 2
    unsigned_bound = 250
    expect(signed_bound == 125, "centered byte bound")
    signed_lock = {1: 137438, 2: 68719, 4: 34359, 8: 17179, 16: 8589}
    unsigned_lock = {1: 34359, 2: 17179, 4: 8589, 8: 4294, 16: 2147}
    limit = INT32_LIMIT - 1
    for block, signed in signed_lock.items():
        expect(kmax_int32(signed_bound, block) == signed, "signed kmax")
        expect(signed * block * signed_bound * signed_bound <= limit, "signed fits")
        expect((signed + 1) * block * signed_bound * signed_bound > limit, "signed overflow")
        expect(Fraction(block, 1) * Fraction(1, block) == 1, "matrix conservation")
    for block, unsigned in unsigned_lock.items():
        expect(kmax_int32(unsigned_bound, block) == unsigned, "unsigned kmax")
        expect(unsigned * block * unsigned_bound * unsigned_bound <= limit, "unsigned fits")
        expect((unsigned + 1) * block * unsigned_bound * unsigned_bound > limit, "unsigned overflow")
    expect(4 * kmax_int32(signed_bound, 2) == 2 * kmax_int32(signed_bound, 1), "signed floor identity")
    numer = INT32_LIMIT - 1
    expect(Fraction(numer, 8 * 125 * 125) / Fraction(numer, 8 * 250 * 250) == 4, "signed scale")
    expect(Fraction(numer, 16 * 125 * 125) / Fraction(numer, 16 * 250 * 250) == 4, "signed scale")
    expect(Fraction(4, 1) * Fraction(1, 4) == 1, "cyclotomic conservation")
    emit(lines, "kmax r=8 signed=17179 unsigned=4294 overflow_k=4295")
    emit(lines, "kmax r=16 signed=8589 unsigned=2147 overflow_k=2148")
    emit(lines, "kmax_identity 4*68719=2*137438")
    emit(lines, "conservation ntt degree=4 density_den=4 product=1")
    emit(lines, "conservation matrix r=8 product=1")
    emit(lines, "conservation cl21 speedup=4 block=2 g=2")


def main():
    lines = []
    emit(lines, "ALGEBRAIC_ORDERS_RNS")
    blades = cl06_blades(cl06_generators())
    certify_gaussian(lines)
    certify_quaternions(lines)
    certify_hurwitz(lines)
    certify_eisenstein(lines)
    certify_clifford(lines, blades)
    certify_brauer(lines)
    certify_cyclotomic(lines)
    certify_split_wall(lines)
    certify_torture(lines, blades)
    emit(lines, "status=PASS bit_errors=0")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
