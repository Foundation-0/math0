#!/usr/bin/env python3
"""Read exact Gram or sign certificates, independent of the generators."""

from collections import Counter
from contextlib import nullcontext
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import sys


def require(condition, what):
    if not condition:
        raise ValueError(what)


def number(token):
    value = int(token)
    require(str(value) == token, "noncanonical decimal")
    return value


@lru_cache(maxsize=8192)
def prime(p):
    # Sorenson and Webster, https://doi.org/10.1090/mcom/3134
    # The first simultaneous strong pseudoprime exceeds 2^64.
    require(2 <= p < 1 << 64, "prime outside verified range")
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if p in bases:
        return True
    if p % 2 == 0:
        return False
    d = p - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        x = pow(a, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def support(field, det):
    primes = list(map(number, field.split(",")))
    residue = 2 * det
    last = 1
    for p in primes:
        require(last < p and prime(p), "prime list")
        require(residue % p == 0, "extraneous prime")
        while residue % p == 0:
            residue //= p
        last = p
    require(residue == 1, "missing prime")
    return primes


def gram_matrix(n, parts, edits):
    sizes = list(map(number, parts.split(",")))
    require(sum(sizes) == n and min(sizes) > 0, "partition")
    require(sizes == sorted(sizes, reverse=True), "partition order")
    if n % 2:
        same, other = 3, -1
    else:
        require(len(sizes) == 2, "split length")
        same, other = 2, 0
    labels = [k for k, size in enumerate(sizes) for _ in range(size)]
    g = [[same if u == v else other for v in labels] for u in labels]
    for i in range(n):
        g[i][i] = n
    prev = (-1, -1)
    if edits != "-":
        for item in edits.split(","):
            i, j, value = map(number, item.split(":"))
            require(0 <= i < j < n and (i, j) > prev, "edit indices")
            diff = value - g[i][j]
            require(abs(value) < n and diff and diff % 4 == 0, "edit value")
            g[i][j] = g[j][i] = value
            prev = i, j
    return g


def schur(g):
    """Rational check of every trailing principal minor of a control."""
    a = [list(map(Fraction, row)) for row in g]
    out = []
    det = Fraction(1)
    while a:
        row = a.pop()
        pivot = row.pop()
        require(pivot > 0, "nonpositive Schur pivot")
        det *= pivot
        out.append(det)
        for line in a:
            scale = line.pop() / pivot
            if scale:
                for i, x in enumerate(row):
                    line[i] -= scale * x
    return out


def minors(g):
    """Fraction-free symmetric condensation from the bottom right."""
    out = []
    divisor = 1
    # Only the lower triangle is referenced, including the current last row.
    for k in range(len(g) - 1, -1, -1):
        v = g[k]
        pivot = v[k]
        require(pivot > 0, "not positive definite")
        out.append(pivot)
        for i in range(k):
            row = g[i]
            vi = v[i]
            for j in range(i + 1):
                row[j], rem = divmod(row[j] * pivot - vi * v[j], divisor)
                require(rem == 0, "condensation division")
        divisor = pivot
    return out


@lru_cache(maxsize=32768)
def local_class(m, p):
    # Encode the class of positive integer m in Q_p^*/Q_p^{*2}.
    # Bit 0 is valuation parity. For p=2 bits 1 and 2 encode
    # (u-1)/2 and (u^2-1)/8 mod 2 for odd unit u.
    if p == 2:
        e = (m & -m).bit_length() - 1
        u = m >> e
        return (e & 1) | (u & 2) | (4 if u % 8 in (3, 5) else 0)
    sign = 0
    while m % p == 0:
        sign ^= 1
        m //= p
    return sign | (2 if pow(m, (p - 1) // 2, p) != 1 else 0)


def symbol_bit(x, y, p):
    # The Hilbert symbol is (-1) raised to this bit.
    if p == 2:
        return ((x & y & 2) >> 1) ^ ((x >> 2) & y) ^ ((y >> 2) & x)
    return ((p >> 1) & x & y & 1) ^ ((x >> 1) & y) ^ ((y >> 1) & x)


def obstructed(dets, p):
    # Pivot classes come from consecutive minor ratios. Count unordered
    # pairs of pivots by class, including distinct pivots of the same class.
    counts = Counter()
    prev = 0
    for det in dets:
        current = local_class(det, p)
        counts[prev ^ current] += 1
        prev = current
    total = 0
    for x, a in counts.items():
        total += (a * (a - 1) // 2) * symbol_bit(x, x, p)
        for y, b in counts.items():
            if y < x:
                total += a * b * symbol_bit(x, y, p)
    return total % 2


def verify_gram(fields, controls):
    order, parts, edits, determinant, primes, bad, status = fields
    n = number(order)
    require(n in (11, 15, 19, 22, 23, 27, 34, 58), "Gram order")
    g = gram_matrix(n, parts, edits)
    tag = n, edits != "-"
    reference = schur(g) if tag not in controls else None
    dets = minors(g)
    if reference is not None:
        require(dets == reference, "Schur mismatch")
        controls.add(tag)
    det = dets[-1]
    require(det == number(determinant), "Gram determinant")
    places = support(primes, det)
    negative = [p for p in places if obstructed(dets, p)]
    require(len(negative) % 2 == 0, "reciprocity")
    require(bad == (",".join(map(str, negative)) or "-"), "bad places")
    root = isqrt(det)
    if root * root != det:
        result = "N"
    elif root % (1 << (n - 1)):
        result = "D"
    else:
        result = "H" if negative else "P"
    require(status == result, "status")


def abs_det(a):
    """Nonsingular integer determinant with row pivoting."""
    divisor = 1
    for k in range(len(a)):
        i = next((i for i in range(k, len(a)) if a[i][k]), None)
        require(i is not None, "singular witness")
        a[i], a[k] = a[k], a[i]
        pivot = a[k][k]
        for row in a[k + 1:]:
            for j in range(k + 1, len(a)):
                q, r = divmod(pivot * row[j] - row[k] * a[k][j], divisor)
                require(r == 0, "witness division")
                row[j] = q
        divisor = pivot
    return abs(divisor)


def verify_sign(fields):
    order, value, signs = fields
    n = number(order)
    require(n in (15, 19, 22, 23, 27, 34), "witness order")
    require(len(signs) == n * n and set(signs) <= {"+", "-"}, "signs")
    # Switch signs to make the first row and first column positive.
    # Subtract row zero and divide by -2 below it. Expanding in column
    # zero leaves a binary determinant of the requested magnitude.
    b = []
    for i in range(n, n * n, n):
        flip = signs[i] != signs[0]
        b.append([int((signs[i + j] != signs[j]) ^ flip) for j in range(1, n)])
    require(abs_det(b) == number(value), "scaled determinant")


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ("gram", "sign"):
        sys.exit("usage: check.py {gram|sign} FILE")
    mode, path = sys.argv[1:]
    source = nullcontext(sys.stdin.buffer) if path == "-" else open(path, "rb")
    controls = set()
    count = 0
    with source as f:
        while raw := f.readline(32768):
            count += 1
            try:
                require(raw.endswith(b"\n"), "missing LF or too long")
                fields = raw[:-1].decode("ascii").split(" ")
                if mode == "gram":
                    verify_gram(fields, controls)
                else:
                    verify_sign(fields)
            except ValueError as exc:
                sys.exit(f"{mode} line {count} rejected ({exc})")
    if not count:
        sys.exit("empty file")
    print(f"{mode} verified {count}")


if __name__ == "__main__":
    main()
