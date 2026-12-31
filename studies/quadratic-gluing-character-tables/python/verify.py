"""Independent finite oracle using dense character tables and direct enumeration."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import prod
from random import Random


counts = Counter()


def require(condition, label, case=None):
    if not condition:
        raise ArithmeticError((label, case))
    counts[label] += 1


@cache
def matrix(size):
    return tuple(tuple((-1) ** ((r & x).bit_count()) for x in range(size))
                 for r in range(size))


@cache
def faces(size):
    return tuple(tuple(x for x in range(size) if x & s == x) for s in range(size))


def transform(u):
    return tuple(sum(sign * val for sign, val in zip(row, u, strict=True))
                 for row in matrix(len(u)))


def products(u):
    return tuple(prod(u[x] for x in f) for f in faces(len(u)))


def integral(w, k=0):
    modulus = len(w) << k
    return all(a % modulus == 0 for a in w)


def agreement(a, b, k):
    return all((x - y) % (len(a) << k) == 0 for x, y in zip(a, b, strict=True))


def tests(p, q, k):
    return all((x - y) % (1 << (s.bit_count() + k)) == 0
               for s, (x, y) in enumerate(zip(p, q, strict=True)))


def colour(p, base, k=0):
    return tuple(((x - y) >> (s.bit_count() + k)) & 1
                 for s, (x, y) in enumerate(zip(p, base, strict=True))
                 if s.bit_count() + k >= 2)


def absolute(u):
    w, p = transform(u), products(u)
    require(integral(w) == tests(p, (1,) * len(u), 0), "product_criterion", u)
    return w, p


def relative(a, b, k):
    w, p = a
    z, q = b
    require(agreement(w, z, k) == tests(p, q, k), "relative_criterion", (w, z, k))


def raw_census():
    """One representative of each normalised word modulo twice the size."""
    table = []
    for n in range(4):
        size = 1 << n
        modulus = size * 2
        ones = (1,) * size
        histogram = Counter()
        inverse = set()
        reps = {}
        raw = 0
        for u in product(range(1, modulus, 4), repeat=size):
            raw += 1
            w, p = absolute(u)
            reduced = tuple(x % modulus for x in p)
            require(reduced not in inverse, "uniform_injectivity", u)
            inverse.add(reduced)
            if integral(w):
                key = colour(p, ones)
                histogram[key] += 1
                reps.setdefault(key, u)
                require(agreement(w, transform(ones), 1) == (not any(key)),
                        "join_with_constant", u)
        bits = size - n - 1
        valid = sum(histogram.values())
        expected = 1 << sum(max(0, n + 1 - max(2, s.bit_count())) for s in range(size))
        require(valid == expected, "raw_integral_count", n)
        require(len(histogram) == 1 << bits, "exact_palette", n)
        require(set(histogram.values()) == {valid >> bits}, "equal_fibres", n)
        for i, v in reps.items():
            for j, u in reps.items():
                require(integral(transform(u + v)) == (i == j), "join_representatives", (i, j))
        table.append(dict(rank=n, raw=raw, integral=valid, colours=len(histogram),
                          words_per_colour=valid >> bits))
    return table


def all_odd_pairs():
    # All odd residues at the indicated moduli. Both signs occur.
    for n, modulus, top in ((0, 16, 4), (1, 16, 3), (2, 8, 1)):
        cases = [absolute(u) for u in product(range(1, modulus, 2), repeat=1 << n)]
        for a in cases:
            if integral(a[0]):
                for b in cases:
                    for k in range(top + 1):
                        relative(a, b, k)


def sample_integral(n, rng):
    # Choose integral Fourier coefficients. Force total 1 mod 4 and even
    # parity on every coordinate, so all reconstructed labels are 1 mod 4.
    a = [rng.randrange(-9, 10) for _ in range(1 << n)]
    for i in range(n):
        t = 1 << i
        a[t] += sum(a[j] for j in range(len(a)) if j & t) % 2
    a[0] += (1 - sum(a)) % 4
    u = transform(a)
    require(all(x % 4 == 1 for x in u), "normalisation", n)
    w, p = absolute(u)
    require(tuple(Fraction(x, len(u)) for x in w) == tuple(a), "rational_inverse", n)
    return u, (w, p)


def change(u, k, active, mask):
    # Add indicator monomials. No inversion of the face product map.
    increments = [(s, 1 << (k + s.bit_count())) for j, s in enumerate(active) if mask >> j & 1]
    return tuple(a + sum(t for s, t in increments if s & x == s) for x, a in enumerate(u))


def palette_checks(rng):
    table = []
    for n, k in ((2, 0), (3, 0), (4, 0), (3, 1), (3, 2), (3, 5)):
        active = [s for s in range(1 << n) if s.bit_count() + k >= 2]
        size = 1 << len(active)
        require(len(active) == (1 << n) - (n + 1 if k == 0 else int(k == 1)),
                "slot_count", (n, k))
        u, a = sample_integral(n, rng)
        keys, spectra = set(), set()
        for mask in range(size):
            v = change(u, k, active, mask)
            w, p = absolute(v)
            require(integral(w) and agreement(a[0], w, k), "certified_perturbation", (n, k, mask))
            relative(a, (w, p), k)
            relative(a, (w, p), k + 1)
            key = colour(p, a[1], k)
            syndrome = tuple((x // (len(w) << k)) % 2 for x in w)
            require(key not in keys and syndrome not in spectra, "separation", (n, k, mask))
            if k == 0:
                require(integral(transform(u + v)) == (not any(key)), "fixed_half", mask)
            keys.add(key)
            spectra.add(syndrome)
        require(len(keys) == size and len(spectra) == size, "attained_colours", (n, k))
        table.append(dict(rank=n, extra=k, bits=len(active), attained=len(keys)))
    return table


def larger_checks(rng):
    for n in range(1, 8):
        for _ in range(12):
            u, a = sample_integral(n, rng)
            v, b = sample_integral(n, rng)
            ones = (1,) * len(u)
            key = colour(a[1], ones)
            require((key == colour(b[1], ones)) == integral(transform(u + v)), "join_dense", n)
            for k in (0, 1, 2, 4, 9):
                active = [s for s in range(1 << n) if s.bit_count() + k >= 2]
                mask = rng.getrandbits(len(active))
                shifted = change(u, k, active, mask)
                perturbed = absolute(shifted)
                for other in (b, perturbed):
                    relative(a, other, k)
                    relative(a, other, k + 1)
                # Two distinct inputs in the same class at the current precision.
                alt = change(u, k, active, rng.getrandbits(len(active)))
                alt_data = absolute(alt)
                eq = colour(perturbed[1], a[1], k) == colour(alt_data[1], a[1], k)
                require(agreement(perturbed[0], alt_data[0], k + 1) == eq, "next_bit", (n, k))
                # The same mask plus an integral perturbation one bit deeper.
                alt2 = change(shifted, k + 1, active, rng.getrandbits(len(active)))
                alt2_data = absolute(alt2)
                require(agreement(perturbed[0], alt2_data[0], k + 1) and
                        colour(perturbed[1], a[1], k) == colour(alt2_data[1], a[1], k),
                        "within_colour", (n, k))
            arbitrary = tuple(2 * rng.randrange(-39, 40) + 1 for _ in u)
            nonuniform = absolute(arbitrary)
            relative(a, nonuniform, 0)
            relative(a, nonuniform, 2)


def coordinate_checks():
    rng = Random(3701)
    for n in range(2, 7):
        size = 1 << n
        u, a = sample_integral(n, rng)
        shift = tuple(x + 4 for x in u)
        sw, sp = absolute(shift)
        require(integral(sw) and integral(transform(u + shift)) and
                all((x - y) % (2 * size) != 0 for x, y in zip(u, shift, strict=True))
                and tests(a[1], sp, 1), "strict_all_labels", n)
        for i in range(size):
            v = tuple(x + size * (j == i) for j, x in enumerate(u))
            w, p = absolute(v)
            require(integral(w) and not integral(transform(u + v)) and
                    all(abs(x-y) == size for x, y in zip(w, a[0], strict=True))
                    and not tests(a[1], p, 1), "single_label_sharpness", (n, i))


def controls():
    # A missing low-dimensional face cannot be replaced by the whole product.
    u = (5, 13) + (1,) * 14
    require(prod(u) % 16 == 1 and not integral(transform(u)), "control_whole_product")
    # A single corner invisible on every proper face.
    for n in range(3, 8):
        size = 1 << n
        u = (1,) * (size - 1) + (1 + size // 2,)
        require(products(u)[:-1] == (1,) * (size - 1) and not integral(transform(u)),
                "control_top_face", n)
    # An even, zero coordinate can destroy all product information.
    u, v = (0,) * 4, (0, 0, 0, 2)
    require(products(u) == products(v) and not integral(transform(v)), "control_even")
    # Removing integrality of the reference breaks the precision law.
    u = (5,) + (1,) * 7
    v = tuple(x + 4 for x in u)
    require(not integral(transform(u)) and agreement(transform(u), transform(v), 2)
            and not tests(products(u), products(v), 2), "control_reference")
    # Omit the sign choice and the one-coordinate bit matters.
    require(not integral(transform((1, 1, 1, -1))), "control_sign")
    # Constant labels already give different old colours in the same new class.
    for n in range(2, 8):
        size = 1 << n
        u, v = (1,) * size, (5,) * size
        require(1 % (size * 2) != 5 % (size * 2) and integral(transform(u + v)),
                "control_strict", n)


def main():
    rng = Random(149)
    census = raw_census()
    all_odd_pairs()
    palettes = palette_checks(rng)
    larger_checks(rng)
    coordinate_checks()
    controls()
    print(json.dumps(dict(census=census, palettes=palettes, checks=dict(counts),
                          total=sum(counts.values()), status="pass"), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
