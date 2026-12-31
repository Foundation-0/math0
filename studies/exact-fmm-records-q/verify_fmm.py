#!/usr/bin/env python3
"""Independent exhaustive verifier for sparse exact matrix multiplication schemes.

Indices are zero-based row-major offsets in A[m,n], B[n,p], and C[m,p].
No generator, catalogue, numerical library or external checker is imported.
"""

import argparse
import gzip
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""


class IdentityError(ValueError):
    """An actual tensor coefficient or an exactly packed row differs."""


def manifest(directory):
    hashes = {}
    for line in (directory / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        entry = re.fullmatch(r"([a-f0-9]{64})  ([^/\\]+\.json(?:\.gz)?)", line)
        if not entry or entry[2] in hashes:
            raise ValueError(f"invalid or duplicate hash line {line!r}")
        hashes[entry[2]] = entry[1]
    files = {f.name for f in directory.iterdir() if f.name.endswith((".json", ".json.gz"))}
    if not hashes or files != set(hashes):
        raise ValueError(
            f"empty or incomplete manifest, unmatched files {sorted(files ^ set(hashes))}"
        )
    for name in sorted(hashes):
        data = (directory / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != hashes[name]:
            raise ValueError(f"SHA-256 mismatch for {name}")
        yield name, gzip.decompress(data) if name.endswith(".gz") else data


def unique_keys(pairs):
    obj = dict(pairs)
    if len(pairs) != len(obj):
        raise ValueError("duplicate JSON key")
    return obj


def coefficient(x):
    if type(x) is int and x:
        return x
    if type(x) is str and re.fullmatch(r"-?[1-9][0-9]*/[1-9][0-9]*", x):
        q = Fraction(x)
        if str(q) == x:
            return q
    raise ValueError(f"expected nonzero integer or reduced fraction, got {x!r}")


def factor(vector, size):
    if type(vector) is not list or not vector:
        raise ValueError("missing or empty sparse factor")
    entries = []
    for pair in vector:
        if type(pair) is not list or len(pair) != 2:
            raise ValueError("expected [offset, coefficient]")
        index, x = pair
        if type(index) is not int or not 0 <= index < size or (entries and index <= entries[-1][0]):
            raise ValueError(f"invalid, duplicate or unordered index {index!r} for length {size}")
        entries.append((index, coefficient(x)))
    return tuple(entries)


def parse(data):
    obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique_keys)
    if type(obj) is not dict:
        raise ValueError("expected a scheme object")
    shape, rank, terms = (obj.get(key) for key in ("shape", "rank", "terms"))
    if (
        type(shape) is not list
        or len(shape) != 3
        or any(type(d) is not int or d < 1 for d in shape)
    ):
        raise ValueError("expected three positive matrix dimensions")
    if type(rank) is not int or rank < 1 or type(terms) is not list or rank != len(terms):
        raise ValueError("invalid term count")
    m, n, p = shape
    sizes = m * n, n * p, m * p
    result = []
    for term in terms:
        if type(term) is not list or len(term) != 3:
            raise ValueError("expected a triple of factors")
        result.append(tuple(factor(v, d) for v, d in zip(term, sizes)))
    return (m, n, p), result


def primitive(vector):
    # A nonzero rational vector = positive content times a primitive integer vector.
    d = lcm(*(x.denominator for _, x in vector))
    scaled = [(i, x.numerator * (d // x.denominator)) for i, x in vector]
    g = gcd(*(a for _, a in scaled))
    return Fraction(g, d), [(i, a // g) for i, a in scaled]


def expand(shape, terms):
    """Construct every entry of D*T, one dense A slice at a time."""
    m, n, p = shape
    integers = []
    D = 1
    for U, V, W in terms:
        a, u = primitive(U)
        b, v = primitive(V)
        c, w = primitive(W)
        q = a * b * c
        D = lcm(D, q.denominator)
        integers.append((q, u, v, w))

    by_a = [[] for _ in range(m * n)]
    for q, u, v, w in integers:
        scale = q.numerator * (D // q.denominator)
        for index, x in u:
            by_a[index].append((scale * x, v, w))
    width = m * p
    for a, active in enumerate(by_a):
        actual = [0] * (n * p * width)
        for x, v, w in active:
            for b, y in v:
                start, xy = b * width, x * y
                for c, z in w:
                    actual[start + c] += xy * z
        i, j = divmod(a, n)
        expected = [0] * len(actual)
        for col in range(p):
            expected[(j * p + col) * width + i * p + col] = D
        if actual != expected:
            t = next(t for t, x in enumerate(actual) if x != expected[t])
            b, c = divmod(t, width)
            raise IdentityError(f"D*T[{a},{b},{c}] = {actual[t]}, expected {expected[t]} (D={D})")
    return D


def packed(shape, terms):
    """Independent check, packing the A axis and expanding the B,C axes.

    Here d clears *all individual entries*. Every error digit in d^3*T is
    bounded in absolute value by d^3 + sum_r ||dU||inf ||dV||inf ||dW||inf.
    Choose base 2^bits strictly above this. A zero integer then implies its
    lowest signed error digit is zero by reduction modulo the base. Divide
    by the base and repeat. There is no probabilistic fingerprint or overflow.
    """
    m, n, p = shape
    d = 1
    for term in terms:
        for vector in term:
            for _, x in vector:
                d = lcm(d, x.denominator)
    D = d**3
    bound = D
    lifted = []
    for term in terms:
        u, v, w = ([(i, x.numerator * d // x.denominator) for i, x in vec] for vec in term)
        bound += max(abs(x) for _, x in u) * max(abs(y) for _, y in v) * max(abs(z) for _, z in w)
        lifted.append((u, v, w))
    bits = bound.bit_length()
    rows = [[] for _ in range(m * p)]
    for u, v, w in lifted:
        code = sum(x << (bits * a) for a, x in u)
        for c, z in w:
            rows[c].append((code * z, v))
    for c, contributions in enumerate(rows):
        actual = [0] * (n * p)
        for code, v in contributions:
            for b, y in v:
                actual[b] += code * y
        i, col = divmod(c, p)
        expected = [0] * (n * p)
        for k in range(n):
            expected[k * p + col] = D << (bits * (i * n + k))
        if actual != expected:
            b = next(b for b, x in enumerate(actual) if x != expected[b])
            raise IdentityError(f"packed tensor differs at B[{b}], C[{c}]")
    return bits


def replace(terms, r, axis, vector):
    changed = terms.copy()
    term = list(changed[r])
    term[axis] = tuple(vector)
    changed[r] = tuple(term)
    return changed


def mutations(shape, terms):
    # T[0,0,0] = 1, so at least one summand is active in all three first entries.
    first = next(i for i, t in enumerate(terms) if all(v[0][0] == 0 for v in t))
    yield "remove-term", terms[:first] + terms[first + 1 :]
    yield "duplicate-term", terms + [terms[first]]
    m, n, p = shape
    for axis, size in enumerate((m * n, n * p, m * p)):
        vec = terms[first][axis]
        x = vec[0][1]
        changes = (
            ("flip", -x),
            ("unit", x + 1 if x > 0 else x - 1),
            ("offset", x + 4 * abs(x) + 3),
        )
        for name, y in changes:
            yield f"{name}-{axis}", replace(terms, first, axis, ((0, y),) + vec[1:])
        if size > 1:
            # Exchange two unequal entries (implicit zeros are allowed).
            for r in [first, *range(len(terms))]:
                values = dict(terms[r][axis])
                j = next((k for k in range(1, size) if values.get(k) != values.get(0)), None)
                if j is not None:
                    values[0], values[j] = values.get(j), values.get(0)
                    swapped = sorted((k, a) for k, a in values.items() if a is not None)
                    yield f"swap-{axis}", replace(terms, r, axis, swapped)
                    break
            else:
                raise ValueError("cannot find distinct entries for index exchange")
    for r, term in enumerate(terms):
        for axis, vec in enumerate(term):
            for t, (i, x) in enumerate(vec):
                if x.denominator > 1:
                    bad = vec[:t] + ((i, x.numerator),) + vec[t + 1 :]
                    yield "drop-denominator", replace(terms, r, axis, bad)
                    return
    # If all entries are integers, first create and check an equivalent
    # rational presentation (U/d, dV, W). Remove one denominator only after
    # both full identities have passed on that presentation.
    u, v, _ = terms[first]
    d = abs(u[0][1]) + 1
    balanced = replace(terms, first, 0, ((i, Fraction(x, d)) for i, x in u))
    balanced = replace(balanced, first, 1, ((j, y * d) for j, y in v))
    expand(shape, balanced)
    packed(shape, balanced)
    corrupt = (u[0],) + balanced[first][0][1:]
    yield "drop-rebalanced-denominator", replace(balanced, first, 0, corrupt)


def adversarial(shape, terms):
    names = []
    for name, bad in mutations(shape, terms):
        for check in (expand, packed):
            try:
                check(shape, bad)
            except IdentityError:
                continue
            raise ValueError(f"{check.__name__} accepted corruption {name}")
        names.append(name)
    if len(set(names)) < 12:
        raise ValueError("insufficient corruption tests")
    return names


def verify(name, data):
    shape, terms = parse(data)
    D = expand(shape, terms)
    bits = packed(shape, terms)
    rejected = adversarial(shape, terms)
    m, n, p = shape
    count = (m * n * p) ** 2
    rank = len(terms)
    nnz = [sum(len(t[a]) for t in terms) for a in range(3)]
    # Straight-line evaluation without sharing, including output accumulation.
    additions = (nnz[0] - rank, nnz[1] - rank, nnz[2] - m * p)
    coeffs = [x for term in terms for vector in term for _, x in vector]
    numerator = max(abs(x.numerator) for x in coeffs)
    denominator = max(x.denominator for x in coeffs)
    nonunit = sum(abs(x) != 1 for x in coeffs)
    print(
        f"PASS {name} shape={m}x{n}x{p} rank={rank} entries={count} D={D} "
        f"packed_bits={bits} nnz={','.join(map(str, nnz))} "
        f"adds={'+'.join(map(str, additions))}={sum(additions)} "
        f"max_abs_num={numerator} max_den={denominator} nonunit={nonunit} "
        f"mutations={len(rejected)} last={rejected[-1]}"
    )
    return count, len(rejected)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--dir",
        type=Path,
        default=Path(__file__).resolve().parent / "schemes",
        help="directory containing SHA256SUMS and scheme files",
    )
    args = cli.parse_args()
    schemes = entries = tests = 0
    for name, data in manifest(args.dir):
        count, rejected = verify(name, data)
        schemes += 1
        entries += count
        tests += rejected
    print(
        f"PASS sha256={schemes} schemes={schemes} exhaustive_entries={entries} "
        f"packed_checks={schemes} corruptions_rejected_by_both={tests}"
    )


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, EOFError) as error:
        sys.exit(f"FAIL {error}")
