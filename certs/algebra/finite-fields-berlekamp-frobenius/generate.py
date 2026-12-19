"""Deterministic witness construction. The verifiers do not import this module."""

import argparse
import hashlib
import json
from math import comb, gcd
from pathlib import Path

LIMITS = {2: 10, 3: 6, 5: 4, 7: 3}


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def decode(code, p):
    a = []
    while code:
        code, digit = divmod(code, p)
        a.append(digit)
    return a or [0]


def encode(a, p):
    return sum(c * p**i for i, c in enumerate(a))


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [0]


def multiply(a, b, p):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return trim([x % p for x in result])


def product(polynomials, p):
    result = [1]
    for f in polynomials:
        result = multiply(result, f, p)
    return result


def divide(a, b, p):
    r = a.copy()
    q = [0] * (len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while r != [0] and len(r) >= len(b):
        j = len(r) - len(b)
        q[j] = r[-1] * inv % p
        for i, c in enumerate(b):
            r[i + j] = (r[i + j] - q[j] * c) % p
        trim(r)
    return trim(q), r


def quotient(a, b, p):
    q, r = divide(a, b, p)
    check(r == [0], "inexact division")
    return q


def monic_gcd(a, b, p):
    while b != [0]:
        a, b = b, divide(a, b, p)[1]
    return multiply(a, [pow(a[-1], -1, p)], p)


def cyclic_powers(f, p):
    """Multiply by x until the first return to 1 in the quotient field."""
    n = len(f) - 1
    a = [1] + [0] * (n - 1)
    powers = []
    for _ in range(p**n - 1):
        powers.append(encode(a, p))
        lead = a.pop()
        a.insert(0, 0)
        if lead:
            a = [(x - lead * c) % p for x, c in zip(a, f)]
        if not any(a):  # f = x
            return []
        if a == [1] + [0] * (n - 1):
            return powers
    raise ArithmeticError("no return to identity")


def element_table(p, n, powers):
    order = len(powers)
    rows = [[-1, 0, 0, 0, 0]] + [None] * order
    digits = [decode(x, p) for x in range(order + 1)]
    for log, a in enumerate(powers):
        orbit = [powers[log * p**k % order] for k in range(n)]
        trace = [0] * n
        for b in orbit:
            for i, c in enumerate(digits[b]):
                trace[i] = (trace[i] + c) % p
        norm = powers[log * (order // (p - 1)) % order]
        rows[a] = [log, powers[-log], orbit[1 % n], encode(trace, p), norm]
    check(None not in rows, "incomplete log table")
    return rows


def necklaces(p, n):
    q = p**n
    for w in range(q):
        v = w
        for _ in range(1, n):
            v = v * p % q + v // (q // p)
            if v <= w:
                break
        else:
            yield w


def enumerate_fields(p, limit):
    # A reducible monic f has a monic irreducible divisor of degree <= n/2.
    previous = []
    for n in range(1, limit + 1):
        divisors = [a for a in previous if 2 * (len(a) - 1) <= n]
        irreducibles, primitive, powers = [], [], []
        q = p**n
        for code in range(q, 2 * q):
            f = decode(code, p)
            if any(divide(f, d, p)[1] == [0] for d in divisors):
                continue
            irreducibles.append(code)
            previous.append(f)
            cycle = cyclic_powers(f, p)
            if len(cycle) == q - 1:
                primitive.append(code)
                if not powers:
                    powers = cycle
        yield dict(p=p, n=n, irreducibles=irreducibles, primitive=primitive,
                   modulus=primitive[0], generator=powers[1 % len(powers)],
                   elements=element_table(p, n, powers), necklaces=list(necklaces(p, n)))


def left_kernel(Q, p):
    d = len(Q)
    rows = [[(Q[j][i] - int(i == j)) % p for j in range(d)] for i in range(d)]
    pivots = []
    for j in range(d):
        k = len(pivots)
        r = next((r for r in range(k, d) if rows[r][j]), None)
        if r is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[k][j], -1, p)
        rows[k] = [x * inv % p for x in rows[k]]
        for i in range(d):
            if i != k and rows[i][j]:
                rows[i] = [(x - rows[i][j] * y) % p for x, y in zip(rows[i], rows[k])]
        pivots.append(j)

    for col in range(d):
        if col not in pivots:
            v = [0] * d
            v[col] = 1
            for row, j in enumerate(pivots):
                v[j] = -rows[row][col] % p
            yield v


def split(f, basis, p):
    blocks = [f]
    for h in basis:
        refined = []
        for block in blocks:
            for c in range(p):
                part = monic_gcd(block, trim([(h[0] - c) % p, *h[1:]]), p)
                if len(part) > 1:
                    refined.append(part)
        check(product(refined, p) == f, "partition lost factors")
        blocks = refined
    check(len(blocks) == len(basis), "unseparated blocks")
    return blocks


def cyclotomics(p):
    values = {}
    for m in range(1, 21):
        if m % p:
            proper = (f for k, f in values.items() if m % k == 0)
            values[m] = quotient([p - 1] + [0] * (m - 1) + [1], product(proper, p), p)
    return values


def specimens(p, catalogue):
    linear, quad, cubic = catalogue[:3]
    pool = [cubic[0], linear[0], quad[0], cubic[1], linear[1]]
    for r in range(1, 6):
        yield "product", r, product(pool[:r], p)
    for m, phi in cyclotomics(p).items():
        yield "cyclotomic", m, phi
    for i in range(1, 4):
        g = catalogue[i - 1][0]
        yield "repeated", i, product([g, g, linear[1]], p)
    for a in range(1, p):
        yield "inseparable", a, [p - a] + [0] * (p - 1) + [1]
    yield "inseparable", p, product([linear[0], quad[0]] * p, p)


def matrices(p, catalogue):
    for kind, index, f in sorted(specimens(p, catalogue)):
        d = len(f) - 1
        Q = []
        for i in range(d):
            coeffs = divide([0] * (p * i) + [1], f, p)[1]
            Q.append(coeffs + [0] * (d - len(coeffs)))
        basis = list(left_kernel(Q, p))
        derivative = trim([i * f[i] % p for i in range(1, d + 1)])
        common = monic_gcd(f, derivative, p)
        root = f[::p] if derivative == [0] else []
        factors = []
        for block in split(f, basis, p):
            if root:
                factors.extend([block[::p]] * p)
            elif kind == "repeated" and len(monic_gcd(block, common, p)) > 1:
                # Here the repeated primary block is g^2. In characteristic
                # two the derivative of the block itself vanishes.
                g = block[::2] if p == 2 else monic_gcd(block, common, p)
                factors.extend([g, quotient(block, g, p)])
            else:
                factors.append(block)
        check(product(factors, p) == f, "reconstruction")
        factors.sort(key=lambda a: (len(a), a[::-1]))
        yield dict(p=p, kind=kind, index=index, f=f, Q=Q, basis=basis, factors=factors,
                   derivative=derivative, gcd=common, root=root)


def obstructions():
    for q in (6, 10, 12, 14, 15):
        r, s = [p for p in LIMITS if q % p == 0]
        u = pow(r, -1, s)
        yield dict(kind="order", q=q, primes=[r, s], bezout=[u, (1 - u*r) // s],
                   zero_divisors=[r, q // r])
    for m in (4, 6, 8, 9, 10, 15):
        a, b = next((a, b) for a in range(1, m) for b in range(a, m)
                    if ((a + b)**m - a**m - b**m) % m)
        yield dict(kind="composite", m=m, pair=[a, b],
                   lhs=pow(a + b, m, m), rhs=(a**m + b**m) % m)
    for p in LIMITS:
        yield dict(kind="prime", p=p, binomial=[comb(p, k) for k in range(1, p)],
                   integer_defect=2**p - 2)


def write_data(target):
    target.mkdir(parents=True, exist_ok=True)
    fields, factors = [], []
    for p, bound in LIMITS.items():
        group = list(enumerate_fields(p, bound))
        fields.extend(group)
        catalogue = [[decode(code, p) for code in row["irreducibles"]] for row in group]
        factors.extend(matrices(p, catalogue))
    manifest = []
    for name, rows in (("factors", factors), ("fields", fields), ("obstructions", obstructions())):
        dest = target / (name + ".jsonl")
        data = "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n"
                       for r in rows).encode("ascii")
        dest.write_bytes(data)
        manifest.append(f"{hashlib.sha256(data).hexdigest()}  data/{dest.name}\n")
    (target / "SHA256SUMS").write_bytes("".join(manifest).encode("ascii"))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target", type=Path, help="destination for JSONL files and SHA256SUMS")
    write_data(cli.parse_args().target)
