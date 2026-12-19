"""Check Berlekamp certificates directly from their coefficient arrays."""

import itertools
from collections import Counter
from math import gcd

ZERO, ONE, X = (0,), (1,), (0, 1)
KEYS = {"p", "kind", "index", "f", "Q", "basis", "factors", "derivative", "gcd", "root"}


def require(test, message):
    if not test:
        raise ValueError(message)


def trim(a):
    end = len(a)
    while end and a[end - 1] == 0:
        end -= 1
    return a[:end] or ZERO


def multiply(a, b, p):
    def coefficient(k):
        terms = range(max(0, k + 1 - len(b)), min(k + 1, len(a)))
        return sum(a[i] * b[k - i] for i in terms) % p
    return trim(tuple(coefficient(k) for k in range(len(a) + len(b) - 1)))


def product(parts, p):
    result = ONE
    for part in parts:
        result = multiply(result, part, p)
    return result


def derivative(a, p):
    return trim(tuple(i * a[i] % p for i in range(1, len(a))))


def shift_add(a, c, f, p):
    """Horner step xa+c modulo monic f, assuming deg(a)<deg(f)."""
    b = (c,) + a
    if len(b) == len(f):
        b = tuple((y - b[-1] * z) % p for y, z in zip(b[:-1], f))
    return trim(b)


def remainder(a, f, p):
    if f == ONE:
        return ZERO
    state = ZERO
    for c in reversed(a):
        state = shift_add(state, c, f, p)
    return state


def common_factor(a, b, p):
    """Monic gcd with monic first input."""
    while b != ZERO:
        scale = pow(b[-1], -1, p)
        b = tuple(t * scale % p for t in b)
        a, b = b, remainder(a, b, p)
    return a


def check_irreducible(f, p):
    """Every reducible degree d polynomial has a factor of degree at most d/2."""
    d = len(f) - 1
    x = remainder(X, f, p)
    power = x
    for i in range(1, d + 1):
        power = remainder(product([power] * p, p), f, p)
        if i <= d // 2:
            # Subtract x even when the residue is constant.
            diff = [*power, 0]
            diff[1] = (diff[1] - 1) % p
            require(common_factor(f, trim(tuple(diff)), p) == ONE, "proper factor detected")
    require(power == x, "failed Frobenius period")


def frobenius_rows(f, p):
    d = len(f) - 1
    a = ONE
    for _ in range(d):
        yield a + (0,) * (d - len(a))
        for _ in range(p):
            a = shift_add(a, 0, f, p)


def relations(q, p):
    """Track dependencies in row order. A dependent row gives one free variable."""
    pivots = {}
    for i, row in enumerate(q):
        v = list(row)
        v[i] = (v[i] - 1) % p
        coeff = [int(i == j) for j in range(len(q))]
        for j in range(len(q)):
            if not v[j]:
                continue
            if j not in pivots:
                scale = pow(v[j], -1, p)
                pivots[j] = ([x * scale % p for x in v], [x * scale % p for x in coeff])
                break
            u, witness = pivots[j]
            scale = v[j]
            v = [(x - scale * y) % p for x, y in zip(v, u)]
            coeff = [(x - scale * y) % p for x, y in zip(coeff, witness)]
        else:
            yield tuple(coeff)


def checked_basis(q, p):
    basis = list(relations(q, p))
    for h in basis:
        image = tuple(sum(a * b for a, b in zip(h, col)) % p for col in zip(*q))
        require(image == h, "nonzero left kernel residual")
    return basis


def split(f, basis, p):
    """Intersect gcd fibres of all fixed vectors, preserving primary powers."""
    blocks = [f]
    for h in basis:
        refined = []
        for old in blocks:
            for c in range(p):
                test = trim(((h[0] - c) % p,) + h[1:])
                piece = common_factor(old, test, p)
                if piece != ONE:
                    require(remainder(old, piece, p) == ZERO, "inexact split")
                    refined.append(piece)
        require(product(refined, p) == f, "incomplete partition")
        blocks = refined
    require(len(blocks) == len(basis), "nullity disagrees with block count")
    result = {}
    for block in blocks:
        # On a primary block, the derivative gcd decreases the exponent by
        # one unless p divides it. In that case extract a p-th root first.
        g = block
        while True:
            dg = derivative(g, p)
            if dg == ZERO:
                root = g[::p]
                require(product([root] * p, p) == g, "invalid primary root")
                g = root
            else:
                common = common_factor(g, dg, p)
                if common == ONE:
                    break
                g = common
        check_irreducible(g, p)
        exponent = (len(block) - 1) // (len(g) - 1)
        require(product([g] * exponent, p) == block, "invalid primary block")
        require(g not in result, "duplicate primary block")
        result[g] = exponent
    return result


def check_cyclotomic(f, factors, m, p):
    # Distinct primitive m-th roots, in the full number phi(m), determine Phi_m.
    phi = sum(gcd(j, m) == 1 for j in range(1, m + 1))
    require(len(f) == phi + 1, "cyclotomic degree")
    order = next(i for i in range(1, phi + 1) if pow(p, i, m) == 1 % m)
    for g in factors:
        require(len(g) == order + 1, "cyclotomic splitting degree")
        residue = ONE
        for i in range(1, m + 1):
            residue = shift_add(residue, 0, g, p)
            require((residue == ONE) == (i == m), "cyclotomic root order")


def check_row(row, p, kind, index):
    require(type(row) is dict and row.keys() == KEYS, "Berlekamp record keys")
    require(type(row["p"]) is int and type(row["index"]) is int
            and (row["p"], row["kind"], row["index"]) == (p, kind, index), "Berlekamp case order")

    def vector(value):
        require(type(value) is list, "expected coefficient list")
        require(all(type(c) is int and 0 <= c < p for c in value), "coefficient range")
        return tuple(value)

    def vectors(values):
        require(type(values) is list, "expected list of vectors")
        return [vector(v) for v in values]

    f = vector(row["f"])
    require(2 <= len(f) <= 33 and f[-1] == 1, "expected positive degree monic polynomial")
    df = derivative(f, p)
    common = common_factor(f, df, p)
    require(vector(row["derivative"]) == df, "derivative")
    require(vector(row["gcd"]) == common, "derivative gcd")
    root = vector(row["root"])
    require(root == (f[::p] if df == ZERO else ()), "p-th root")
    q = vectors(row["Q"])
    require(q == list(frobenius_rows(f, p)), "Frobenius matrix")
    basis = vectors(row["basis"])
    require(basis == checked_basis(q, p), "canonical left kernel basis")

    powers = split(f, basis, p)
    factors = sorted(Counter(powers).elements(), key=lambda g: (len(g), g[::-1]))
    require(factors == vectors(row["factors"]), "factor list")
    require(product(factors, p) == f, "factor product")
    require(len(powers) == len(basis), "distinct factor count")
    if kind in ("product", "cyclotomic"):
        require(common == ONE and len(factors) == len(basis), "squarefree case")
        if kind == "product":
            require(len(factors) == index, "product size")
        else:
            check_cyclotomic(f, factors, index, p)
    else:
        require(common != ONE and len(factors) > len(basis), "multiplicity obstruction")
        if kind == "repeated":
            require(sorted(powers.values()) == [1, 2], "expected g^2 h")
            g = next(a for a in powers if powers[a] == 2)
            h = next(a for a in powers if powers[a] == 1)
            require(len(g) == index + 1 and len(h) == 2, "repeated factor degrees")
            require(common == (multiply(g, g, p) if p == 2 else g), "repeated factor gcd")
        else:
            require(df == ZERO and common == f, "inseparable derivative")
            require(product([root] * p, p) == f, "inseparable power")
            if index < p:
                require(root == (p - index, 1), "expected x^p - a")
            else:
                require(len(root) == 4 and len(powers) == 2 and X in powers
                        and set(powers.values()) == {p}, "expected (x times quadratic)^p")
    return len(basis), len(factors)


def verify(rows):
    """Check the full ordered family and count distinct and repeated factors."""
    cases = sorted(
        (p, kind, i)
        for p in (2, 3, 5, 7)
        for kind, stop in (("cyclotomic", 20), ("product", 5), ("repeated", 3), ("inseparable", p))
        for i in range(1, stop + 1) if kind != "cyclotomic" or i % p
    )
    require(type(rows) is list and len(rows) == len(cases), "Berlekamp case count")
    counts = Counter()
    for row, case in zip(rows, cases):
        try:
            dimension, total = check_row(row, *case)
        except ValueError as exc:
            raise ValueError(f"Berlekamp {case} failed on {exc}") from exc
        counts[case[1]] += 1
        counts["nullity_sum"] += dimension
        counts["factors_with_multiplicity"] += total
    counts["matrices"] = len(rows)
    counts["squarefree"] = counts["product"] + counts["cyclotomic"]
    return dict(counts)


def encode(f, p):
    code = 0
    for c in reversed(f):
        code = p * code + c
    return code


def verify_grid(field_rows):
    """Factor every monic in the verified field grid, including all powers."""
    catalogue = {(row["p"], row["n"]): set(row["irreducibles"]) for row in field_rows}
    counts = Counter()
    for (p, n), expected in catalogue.items():
        found = set()
        matrices = squarefree = distinct = multiplicity = 0
        for coefficients in itertools.product(range(p), repeat=n):
            f = coefficients + ONE
            q = list(frobenius_rows(f, p))
            basis = checked_basis(q, p)
            powers = split(f, basis, p)
            require(len(powers) == len(basis), "grid dimension")
            expanded = Counter(powers)
            require(product(expanded.elements(), p) == f, "grid factor product")
            for g in powers:
                require(encode(g, p) in catalogue[p, len(g) - 1], "grid factor absent from catalogue")
            if f in powers:
                found.add(encode(f, p))
            total = sum(powers.values())
            simple = common_factor(f, derivative(f, p), p) == ONE
            require(simple == (total == len(basis)), "grid multiplicity")
            matrices += 1
            squarefree += simple
            distinct += len(basis)
            multiplicity += total
        require(matrices == p**n, "grid monic count")
        require(found == expected, "grid irreducibles disagree with enumeration")
        require(squarefree == (p if n == 1 else p**n - p**(n - 1)), "grid squarefree count")
        # Each irreducible g of degree d divides p^(n-d) monics.
        # Count divisibility by g^k for every k to include repeated factors.
        by_degree = {d: len(catalogue[p, d]) for d in range(1, n + 1)}
        require(distinct == sum(r * p**(n - d) for d, r in by_degree.items()),
                "grid nullity sum")
        require(multiplicity == sum(r * p**(n - j) for d, r in by_degree.items()
                                    for j in range(d, n + 1, d)), "grid multiplicity sum")
        counts["grid_matrices"] += matrices
        counts["grid_nullity_sum"] += distinct
        counts["grid_factors_with_multiplicity"] += multiplicity
        counts["grid_squarefree"] += squarefree
    return dict(counts)
