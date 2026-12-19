"""Generate exact root-system witnesses using only the standard library."""

import argparse
import hashlib
import json
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path


BASE = Path(__file__).resolve().parent
TYPES = ("A1", "A2", "A3", "A4", "A5", "B2", "B3", "B4", "C2", "C3",
         "C4", "D4", "G2", "F4", "E6", "E7", "E8")


def combine(x, y, k=1):
    """Return x + k y."""
    return tuple(a + k * b for a, b in zip(x, y))


def coordinates(label):
    """Explicit Euclidean models. Every coordinate is doubled."""
    family, rank = label[0], int(label[1:])
    dim = {"A": rank + 1, "G": 3, "E": 8}.get(family, rank)
    e = [tuple(2 * int(i == j) for j in range(dim)) for i in range(dim)]
    chain = [combine(a, b, -1) for a, b in zip(e, e[1:])]
    if family == "A":
        return {combine(a, b, -1) for a, b in permutations(e, 2)}, chain
    if family == "G":
        roots = set(permutations((2, -2, 0)))
        for sign in (-1, 1):
            roots.update(permutations((-4 * sign, 2 * sign, 2 * sign)))
        return roots, [chain[0], (-4, 2, 2)]

    # Start with all signed two-coordinate vectors of type D.
    roots = {
        tuple(s * x + t * y for x, y in zip(a, b))
        for a, b in combinations(e, 2) for s, t in product((-1, 1), repeat=2)
    }
    if family == "D":
        return roots, chain + [combine(e[-2], e[-1])]
    if family in ("B", "C", "F"):
        scale = 2 if family == "C" else 1
        roots.update(tuple(s * v for v in a) for a in e for s in (-scale, scale))
        if family == "F":
            roots.update(product((-1, 1), repeat=4))
            return roots, chain[1:] + [e[3], (1, -1, -1, -1)]
        return roots, chain + [tuple(scale * v for v in e[-1])]

    # Type E. Intersect E8 with x7 = -x8 for E7, then x6 = x7 for E6.
    roots.update(v for v in product((-1, 1), repeat=8) if prod(v) == 1)
    if rank <= 7:
        roots = {v for v in roots if v[6] == -v[7]}
    if rank == 6:
        roots = {v for v in roots if v[5] == v[6]}
    simple = [(1, -1, -1, -1, -1, -1, -1, 1), combine(e[0], e[1])]
    simple.extend(combine(e[i + 1], e[i], -1) for i in range(rank - 2))
    return roots, simple


def divide(a, b):
    q, r = divmod(a, b)
    if r:
        raise ArithmeticError(f"inexact division of {a} by {b}")
    return q


def pairing(x, y):
    return divide(2 * sum(a * b for a, b in zip(x, y)), sum(t * t for t in y))


def determinant(matrix):
    """Bareiss elimination, allowing a singular leading principal block."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign = previous = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = divide(a[k][k] * a[i][j] - a[i][k] * a[k][j], previous)
            a[i][k] = 0
        previous = a[k][k]
    return sign * a[-1][-1]


def degrees_from_heights(roots, simple):
    """Build positive roots a level at a time, then transpose the height partition."""
    level = set(simple)
    positive = set()
    widths = []
    while level:
        if level & positive:
            raise ValueError("inconsistent heights")
        positive.update(level)
        widths.append(len(level))
        level = {combine(x, y) for x in level for y in simple} & roots
    if 2 * len(positive) != len(roots):
        raise ValueError("incomplete positive roots")
    return [1 + sum(w >= i for w in widths) for i in range(len(simple), 0, -1)]


def weyl_witnesses(cartan, root_count):
    """Store w as the ordered images of the simple roots."""
    rank = len(cartan)
    basis = [tuple(int(i == j) for i in range(rank)) for j in range(rank)]

    def extend(images, i):
        # Right multiplication by s_i sends w(alpha_j) to w(alpha_j - A_ji alpha_i).
        return [combine(v, images[i], -cartan[j][i]) for j, v in enumerate(images)]

    def coxeter_step(images):
        for i in range(rank):
            images = extend(images, i)
        return images

    c = power = coxeter_step(basis)
    h = 1
    while power != basis:
        if h >= root_count:
            raise ValueError("Coxeter order exceeds root count")
        power = coxeter_step(power)
        h += 1

    # Extend a reduced word by any s_i with w(alpha_i) positive.
    word = []
    images = basis
    while True:
        i = next((j for j, v in enumerate(images) if min(v) >= 0), None)
        if i is None:
            break
        if len(word) >= root_count // 2:
            raise ValueError("word exceeds the number of positive roots")
        word.append(i + 1)
        images = extend(images, i)
    return list(zip(*c)), h, word


def finite(label):
    roots, simple = coordinates(label)
    cartan = [[pairing(x, y) for y in simple] for x in simple]
    degrees = degrees_from_heights(roots, simple)
    coxeter, h, word = weyl_witnesses(cartan, len(roots))
    return {
        "type": label, "roots": sorted(roots), "simple": simple, "cartan": cartan,
        "det": determinant(cartan), "degrees": degrees, "order": prod(degrees),
        "h": h, "coxeter": coxeter, "longest": word,
    }


def angles(row):
    products = [0, 0, 0, 0]
    ratios = [0, 0, 0]
    vectors = [(sum(x * x for x in v), v) for v in row["roots"]]
    for (u, a), (v, b) in combinations(vectors, 2):
        dot = sum(x * y for x, y in zip(a, b))
        if dot * dot == u * v:
            continue
        # Each unordered pair contributes both orientations.
        products[divide(4 * dot * dot, u * v)] += 2
        ratios[divide(max(u, v), min(u, v)) - 1] += 2
    return {"type": row["type"], "products": products, "ratios": ratios}


def extension(n):
    cartan = [[2 * int(i == j) for j in range(n)] for i in range(n)]
    edges = [(i, i + 1) for i in range(7)] + [(5, 8)]
    if n == 10:
        edges.append((9, 0))
    for i, j in edges:
        cartan[i][j] = cartan[j][i] = -1
    det = determinant(cartan)
    marks = []
    if not det:
        # The first column of the adjugate is a primitive null vector here.
        for j in range(n):
            minor = [row[:j] + row[j + 1:] for row in cartan[1:]]
            marks.append((-1) ** j * determinant(minor))
    # Deleting leaf 8 leaves a positive definite chain A_(n-1).
    # The scalar Schur complement has the same sign as the determinant.
    signature = [n - 1 + int(det > 0), int(det < 0), int(det == 0)]
    return {
        "type": f"E{n}", "cartan": cartan, "det": det,
        "marks": marks, "signature": signature,
    }


def fivefold(name, dim):
    """Trace z^k + z^(-k) in the basis 1, t = z + z^(-1), with z^5 = 1."""
    # Sum of the four nontrivial fifth roots of unity is -1.
    trace = [(2, 0), (0, 1), (-1, -1)]
    planar = [trace[min(k, 5-k)] for k in range(1, 6)]
    return {
        "type": name,
        "dimension": dim,
        "products": [(2+a, b) for a, b in planar[:2]],
        "traces": [(dim-2+a, b) for a, b in planar],
    }


def encode(rows):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")
                    .encode("ascii") for row in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    check = parser.parse_args().check
    systems = [finite(label) for label in TYPES]
    files = {
        "data/angles.jsonl": encode(angles(row) for row in systems),
        "data/extensions.jsonl": encode(extension(n) for n in (9, 10)),
        "data/fivefold.jsonl": encode([fivefold("I2(5)", 2), fivefold("H3", 3)]),
        "data/systems.jsonl": encode(systems),
    }
    files["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(files[name]).hexdigest()}  {name}\n" for name in sorted(files)
    ).encode("ascii")
    if not check:
        (BASE / "data").mkdir(exist_ok=True)
    for name, content in files.items():
        path = BASE / name
        if check:
            if not path.is_file() or path.read_bytes() != content:
                raise SystemExit(f"regeneration mismatch in {name}")
        else:
            path.write_bytes(content)
    print("Reproduced" if check else "Generated", ", ".join(files))


if __name__ == "__main__":
    main()
