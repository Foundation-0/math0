"""Construct and replay the integer certificates without any native code."""

import hashlib
import json
from math import isqrt
import struct
import sys

LIMIT = 4096
PRIME_LIMIT = 2000
DIVISIONS = 4096
BATCH_SIZE = 65551


def require(ok, message):
    if not ok:
        raise ValueError(message)


def norm(v):
    return sum(t * t for t in v)


def primes():
    sieve = bytearray([1]) * (LIMIT + 1)
    for p in range(2, LIMIT + 1):
        if sieve[p]:
            yield p
            for composite in range(p * p, LIMIT + 1, p):
                sieve[composite] = 0


def split(p):
    # A quadratic non-residue to the quarter power gives a root of -1.
    g = next(k for k in range(2, p) if pow(k, (p - 1) // 2, p) == p - 1)
    root = pow(g, (p - 1) // 4, p)
    t = min(root, p - root)
    require((t * t + 1) % p == 0, "root of -1")
    u, a = p, t
    while a > isqrt(p):
        u, a = a, u % a
    b = isqrt(p - a * a)
    require(a >= b > 0 and norm((a, b)) == p, "Cornacchia")
    return p, t, a, b


def inert_obstructions():
    # The multiples of p^e which are not multiples of p^(e+1)
    # have exact valuation e. Visit only odd e.
    blocked = {}
    for p in primes():
        if p % 4 != 3:
            continue
        require(pow(-1, (p - 1) // 2, p) == p - 1, "inert prime")
        power, e = p, 1
        while power <= LIMIT:
            for n in range(power, LIMIT + 1, power):
                if n % (power * p):
                    blocked.setdefault(n, (p, e))
            power *= p * p
            e += 2
    return blocked


def reduce_four(n):
    a = 0
    while n and n % 4 == 0:
        n //= 4
        a += 1
    return a, n


def residue_proof():
    squares = sorted({x * x % 8 for x in range(8)})
    triples = sorted({(x+y+z) % 8 for x in squares for y in squares for z in squares})
    # Modulo 4 each odd coordinate contributes exactly 1.
    odd_counts = [k for k in range(4) if k % 4 == 0]
    require(squares == [0, 1, 4] and triples == list(range(7)), "residues mod 8")
    require(odd_counts == [0], "descent mod 4")
    return {"squares_mod_8": squares, "three_squares_mod_8": triples,
            "odd_coordinates_when_divisible_by_4": odd_counts}


def representations():
    # Extend sorted tuples, accounting for the possible positions and
    # signs of the new coordinate. Equal coordinates are indistinguishable.
    first = [{}, {}, {}, {}, {}]
    counts = [[0] * (LIMIT + 1) for _ in range(5)]

    def extend(prefix, total, weight):
        k = len(prefix) + 1
        for t in range(prefix[0] if prefix else 0, isqrt(LIMIT - total) + 1):
            row = (t,) + prefix
            n = total + t * t
            first[k].setdefault(n, row)
            ways = weight * k * (2 if t else 1) // row.count(t)
            counts[k][n] += ways
            if k < 4:
                extend(row, n, ways)

    extend((), 0, 1)
    return first[2], first[3], first[4], counts


def square_rows():
    two, three, four, counts = representations()
    blocked = inert_obstructions()
    jacobi = [1] + [0] * LIMIT
    for d in range(1, LIMIT + 1):
        if d % 4:
            for n in range(d, LIMIT + 1, d):
                jacobi[n] += 8 * d
    require(jacobi == counts[4], "Jacobi count")
    for n in range(LIMIT + 1):
        a, m = reduce_four(n)
        forbidden = m % 8 == 7
        require((n not in two) == (n in blocked), "two-square obstruction")
        require((n not in three) == forbidden, "three-square obstruction")
        for table in (two, three, four):
            if n in table:
                require(norm(table[n]) == n, "square witness")
        require(n in four, "four-square coverage")
        ab = (a, m // 8) if forbidden else (-1, -1)
        yield (n, *two.get(n, (-1, -1)), *blocked.get(n, (0, 0)),
               *three.get(n, (-1, -1, -1)), *four[n], counts[4][n], *ab, counts[2][n], counts[3][n])


def gaussian(a, b):
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u


def hamilton(a, b):
    w, x, y, z = a
    s, u, v, t = b
    return (w*s - x*u - y*v - z*t, w*u + x*s + y*t - z*v,
            w*v - x*t + y*s + z*u, w*t + x*v - y*u + z*s)


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def divide(a, b, product, scale):
    # a and b have the same scale, so the ratio has denominator N(b).
    numer = product(a, (b[0], *(-x for x in b[1:])))
    d = norm(b)
    require(d > 0, "division by zero")
    integral = tuple(scale * ((2*x + d) // (2*d)) for x in numer)
    q = integral
    if scale == 2:
        half = tuple(2 * (x // d) + 1 for x in numer)

        def error(v):
            return norm(tuple(2*x - d*y for x, y in zip(numer, v)))

        if error(half) < error(integral):
            q = half
    r = difference(a, tuple(x // scale for x in product(q, b)))
    require(tuple(scale*x for x in difference(a, r)) == product(q, b), "reconstruction")
    require(2 * norm(r) <= d and norm(r) < d, "Euclidean bound")
    return q, r


def sample(tag, index):
    return hashlib.sha256(tag + struct.pack("<I", index)).digest()


def gaussian_rows():
    for i in range(DIVISIONS):
        if i == 0:
            a, b = (1, 1), (2, 0)
        else:
            data = sample(b"G", i)
            a = tuple(x % 127 - 63 for x in data[:2])
            b = tuple(x % 127 - 63 for x in data[2:4])
            if not any(b):
                b = (1, 0)
        ab = gaussian(a, b)
        require(norm(ab) == norm(a) * norm(b), "Brahmagupta-Fibonacci")
        q, r = divide(a, b, gaussian, 1)
        yield (*a, *b, *ab, *q, *r)


def hurwitz_rows():
    examples = [
        ((0, 2, 0, 0), (0, 0, 2, 0)),
        ((1, 1, 1, 1), (2, 0, 0, 0)),
        ((2, 2, 0, 0), (4, 0, 0, 0)),
        ((2, 2, 2, 2), (4, 0, 0, 0)),
    ]
    for i in range(DIVISIONS):
        if i < len(examples):
            a, b = examples[i]
        else:
            data = sample(b"H", i)
            a = tuple(2 * (x % 63 - 31) + i % 2 for x in data[:4])
            b = tuple(2 * (x % 63 - 31) + (i // 2) % 2 for x in data[4:8])
            if not any(b):
                b = (2, 0, 0, 0)
        ab, ba = hamilton(a, b), hamilton(b, a)
        require(norm(ab) == norm(ba) == norm(a) * norm(b), "Euler identity")
        q, r = divide(a, b, hamilton, 2)
        products = []
        for raw in (ab, ba):
            require(all(x % 2 == 0 for x in raw), "product scale")
            products.append(tuple(x // 2 for x in raw))
        for v in (a, b, *products, q, r):
            require(len({x % 2 for x in v}) == 1, "Hurwitz coset")
        if i == 0:
            require(products == [(0, 0, 0, 2), (0, 0, 0, -2)], "ij and ji")
        if i in (1, 3):
            # Each component of a/b is 1/2. Check every closest corner.
            for bits in range(16):
                corner = tuple((bits >> j) & 1 for j in range(4))
                require(norm(difference(a, hamilton(corner, b))) == norm(b),
                        "Lipschitz covering radius")
            require(norm(r) == 0, "Hurwitz centre")
        yield (*a, *b, *products[0], *products[1], *q, *r)


def collision():
    # The only binary64 conversion in the oracle.
    x = 94906266
    lo, hi = norm((x, 0)), norm((x, 1))
    bits = [struct.unpack("<Q", struct.pack("<d", n))[0] for n in (lo, hi)]
    require(2**53 < lo < hi < 2**54 and bits[0] == bits[1], "binary64 collision")
    return x, lo, hi, bits[0]


def batch_inputs(splits, squares, gs, hs):
    unit = (1, 0, 0, 0)
    yield (64,) * 4, (-64, 64, -64, 64)
    yield (0,) * 4, (0,) * 4
    for _, _, x, y in splits:
        yield (x, y, 0, 0), unit
    for row in squares:
        yield row[8:12], unit
        if row[5] >= 0:
            yield (*row[5:8], 0), unit
        if row[1] >= 0:
            yield (*row[1:3], 0, 0), unit
    # Replay both products in each division and the two norms in the bound.
    for table, dim in ((gs, 2), (hs, 4)):
        pad = (0,) * (4 - dim)
        for row in table:
            b = row[dim:2*dim] + pad
            yield row[:dim] + pad, b
            yield row[-2*dim:-dim] + pad, b
            yield row[-dim:] + pad, unit
            yield b, unit
    for i in range(3**8):
        v = tuple(64 * ((i // 3**j) % 3 - 1) for j in range(8))
        yield v[:4], v[4:]
    for i in range(BATCH_SIZE):
        data = sample(b"B", i)
        yield tuple(x % 129 - 64 for x in data[:4]), tuple(x % 129 - 64 for x in data[4:8])


def batch(inputs):
    record = struct.Struct("<24i")
    data = bytearray()
    for _, (a, b) in zip(range(BATCH_SIZE), inputs):
        require(all(-64 <= x <= 64 for x in a+b), "batch domain")
        ab, ba = hamilton(a, b), hamilton(b, a)
        g = gaussian(a[:2], b[:2])
        data.extend(record.pack(*a, *b, *ab, *ba[1:], norm(ab), norm(a)*norm(b), norm(ba),
                                *g, norm(g), norm(a[:2])*norm(b[:2]),
                                norm(difference(ab, ba)), reduce_four(norm(a))[1]))
    require(len(data) == BATCH_SIZE * record.size, "batch length")
    return data


def text_rows(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def construct():
    split_rows = [split(p) for p in primes() if p <= PRIME_LIMIT and p % 4 == 1]
    squares = list(square_rows())
    gs, hs = list(gaussian_rows()), list(hurwitz_rows())
    data = batch(batch_inputs(split_rows, squares, gs, hs))
    facts = {
        **residue_proof(),
        "limit": LIMIT, "prime_limit": PRIME_LIMIT, "split_primes": len(split_rows),
        "two_squares": sum(row[1] >= 0 for row in squares),
        "three_squares": sum(row[5] >= 0 for row in squares),
        "four_squares": len(squares), "ordered_signed_total": sum(row[12] for row in squares),
        "gaussian_divisions": len(gs), "hurwitz_divisions": len(hs),
        "half_integral_quotients": sum(row[16] % 2 for row in hs),
        "batch_rows": BATCH_SIZE, "batch_sha256": digest(data)
    }
    tables = {
        "primes.txt": text_rows(split_rows), "squares.txt": text_rows(squares),
        "gaussian.txt": text_rows(gs), "hurwitz.txt": text_rows(hs),
        "collision.txt": text_rows([collision()]),
        "summary.json": (json.dumps(facts, sort_keys=True, indent=2) + "\n").encode("ascii"),
    }
    tables["SHA256SUMS"] = "".join(
        f"{digest(tables[name])}  {name}\n" for name in sorted(tables)
    ).encode("ascii")
    return tables, data


def check_tables(root, tables):
    for name, content in tables.items():
        with open(root + "/" + name, "rb") as f:
            require(f.read() == content, "certificate mismatch in " + name)


def main(args):
    writing = len(args) == 3 and args[0] == "--write"
    if args and not writing and not (len(args) == 2 and args[0] == "--check"):
        raise SystemExit("usage: oracle.py [--check DIR | --write DIR BATCH_FILE]")
    root = args[1] if args else "certificates"
    tables, data = construct()
    if writing:
        for name, content in tables.items():
            with open(root + "/" + name, "wb") as f:
                f.write(content)
        with open(args[2], "wb") as f:
            f.write(data)
    else:
        check_tables(root, tables)
    print("PASS oracle", digest(tables["SHA256SUMS"]), digest(data))


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        raise SystemExit("rejected: " + str(error)) from error
