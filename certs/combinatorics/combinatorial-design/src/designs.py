"""Finite block designs and arithmetic obstructions to their existence."""

from collections import Counter
from itertools import combinations
from math import prod


# Entries are v (points), b (blocks), r (replication), k (size), lambda_2.
_PARAMETERS = {
    "PG(2,2)": (7, 7, 3, 3, 1),
    "AG(2,3)": (9, 12, 4, 3, 1),
    "PG(2,3)": (13, 13, 4, 4, 1),
    "PG(2,4)": (21, 21, 5, 5, 1),
    "PG(2,5)": (31, 31, 6, 6, 1),
    "Biplane-7": (7, 7, 4, 4, 2),
    "Biplane-11": (11, 11, 5, 5, 2),
    "S(3,4,8)": (8, 14, 7, 4, 3),
}


def _ordinate(q, m, x, c):
    """Compute mx + c in the field of order q."""
    if q == 4:
        # Bits encode a + b T. Reduce the product modulo T^2 + T + 1.
        mx = (x if m & 1 else 0) ^ (x << 1 if m & 2 else 0)
        return mx ^ (0b111 if mx & 4 else 0) ^ c
    return (m * x + c) % q


def _plane(q, projective=True):
    """Number affine points by q*x + y. Direction q denotes vertical lines."""
    for m in range(q + 1):
        for c in range(q):
            if m == q:
                line = [q * c + y for y in range(q)]
            else:
                line = [q * x + _ordinate(q, m, x, c) for x in range(q)]
            if projective:
                line.append(q * q + m)
            yield line
    if projective:
        yield list(range(q * q, q * q + q + 1))


def _blocks(name):
    if name.startswith("PG"):
        return _plane(_PARAMETERS[name][3] - 1)
    if name == "AG(2,3)":
        return _plane(3, projective=False)
    if name == "Biplane-7":
        return (sorted(set(range(7)).difference(line)) for line in _plane(2))
    if name == "Biplane-11":
        squares = {x * x % 11 for x in range(1, 11)}
        return (sorted((x + c) % 11 for x in squares) for c in range(11))
    if name == "S(3,4,8)":
        # An affine plane in the binary cube has XOR sum zero.
        return ([a, b, c, d] for a, b, c, d in combinations(range(8), 4)
                if a ^ b ^ c ^ d == 0)
    raise ValueError("unknown block design")


def incidence(v, blocks):
    """Return the point-by-block incidence matrix with points numbered from 0."""
    return [[int(i in block) for block in blocks] for i in range(v)]


def _check_counts(v, b, r, k, lam):
    if not (1 < k < v and 0 < lam < r <= b):
        raise ValueError("invalid nontrivial design parameters")
    if v * r != b * k or r * (k - 1) != lam * (v - 1):
        raise ValueError("design counting equations fail")


def check_design(parameters, blocks, t=2, lambda_t=None):
    """Verify a simple 2- or 3-design, allowing arbitrary block and point order."""
    if (type(parameters) not in (list, tuple) or len(parameters) != 5
            or any(type(x) is not int for x in parameters)):
        raise ValueError("expected five integer parameters")
    v, b, r, k, lam = parameters
    _check_counts(v, b, r, k, lam)
    if b < v:
        raise ValueError("Fisher's inequality fails")
    if type(t) is not int or t not in (2, 3) or t > k:
        raise ValueError("invalid design strength")
    if t == 2 and lambda_t is None:
        lambda_t = lam
    if type(lambda_t) is not int or lambda_t < 1 or (t == 2 and lambda_t != lam):
        raise ValueError("invalid subset multiplicity")
    if type(blocks) is not list or len(blocks) != b:
        raise ValueError("incorrect number of blocks")
    for block in blocks:
        if (type(block) is not list or len(block) != k
                or any(type(p) is not int or not 0 <= p < v for p in block)
                or len(set(block)) != k):
            raise ValueError("each block must have k distinct points")
    if len(set(map(frozenset, blocks))) != b:
        raise ValueError("blocks must be distinct")

    rows = incidence(v, blocks)
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            dot = sum(x * y for x, y in zip(row, other))
            if dot != (r if i == j else lam):
                raise ValueError("incidence Gram identity fails")
    if t == 3:
        counts = Counter(triple for block in blocks for triple in combinations(sorted(block), 3))
        if any(counts[x] != lambda_t for x in combinations(range(v), 3)):
            raise ValueError("triple coverage fails")


def _design_header(name):
    parameters = list(_PARAMETERS[name])
    t, lambda_t = (3, 1) if name == "S(3,4,8)" else (2, parameters[-1])
    return {"kind": "design", "name": name, "parameters": parameters,
            "t": t, "lambda_t": lambda_t}


def _fisher(parameters):
    v, b, r, k, lam = parameters
    _check_counts(v, b, r, k, lam)
    # The proposed Gram has one eigenvalue on the constant vector and
    # another on its orthogonal complement. Full rank would force b >= v.
    determinant = (r + (v - 1) * lam) * (r - lam) ** (v - 1)
    if b >= v or determinant == 0:
        raise ValueError("no Fisher obstruction")
    return {"kind": "fisher", "name": f"Fisher-{v}",
            "parameters": list(parameters), "gram_determinant": determinant}


def _factors(n):
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if exponent:
            yield p, exponent
        p += 1
    if n > 1:
        yield n, 1


def _residue_witness(p):
    """List the squares and check the local condition at an odd prime."""
    residues = sorted({i * i % p for i in range(p)})
    if p - 1 in residues:
        raise ValueError("minus one is a square modulo p")
    return residues


def _brc(n):
    """Certify the arithmetic obstruction under the Bruck–Ryser–Chowla theorem.

    Modulo p, the only solution of x² + y² = 0 is the zero pair. Dividing
    both x and y by p repeatedly shows that any nonzero sum of two squares
    has even p-adic valuation. But n z² has odd valuation whenever z != 0.
    """
    if n < 2 or n % 4 not in (1, 2):
        raise ValueError("the projective plane criterion does not apply")
    factors = dict(_factors(n))
    squarefree = prod(p for p, e in factors.items() if e % 2)
    for p, e in factors.items():
        if p % 4 == 3 and e % 2:
            residues = _residue_witness(p)
            return {"kind": "brc", "name": f"BRC-{n}", "order": n,
                    "squarefree_part": squarefree, "prime": p,
                    "valuation": e, "residues": residues}
    raise ValueError("no sum-of-two-squares obstruction")


def records():
    """Build the finite catalog with fresh block lists on each call."""
    designs = [dict(_design_header(name), blocks=sorted(_blocks(name)))
               for name in _PARAMETERS]
    return designs + [_fisher((16, 8, 3, 6, 1)), _brc(6), _brc(14)]


def _matches(actual, expected):
    """Compare flat record metadata with exact integer and list types."""
    if actual != expected:
        return False
    for key, value in expected.items():
        if type(actual[key]) is not type(value):
            return False
        if type(value) is list and any(type(i) is not int for i in actual[key]):
            return False
    return True


def verify(record):
    """Check a named certificate, raising ValueError for any discrepancy."""
    if type(record) is not dict or type(record.get("name")) is not str:
        raise ValueError("missing certificate name")
    name = record["name"]
    if name in _PARAMETERS:
        header = record.copy()
        blocks = header.pop("blocks", None)
        if not _matches(header, _design_header(name)):
            raise ValueError("incorrect design claim")
        check_design(header["parameters"], blocks, header["t"], header["lambda_t"])
        if blocks != sorted(_blocks(name)):
            raise ValueError("blocks differ from the named construction")
        return
    if name == "Fisher-16":
        expected = _fisher((16, 8, 3, 6, 1))
    elif name in ("BRC-6", "BRC-14"):
        expected = _brc(int(name[4:]))
    else:
        raise ValueError("unknown certificate")
    if not _matches(record, expected):
        raise ValueError("incorrect obstruction witness")
