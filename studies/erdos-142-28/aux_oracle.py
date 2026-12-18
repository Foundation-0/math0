"""Additional independent finite counts by graph search and polynomial evaluation."""

import json
from math import isqrt


def clebsch():
    """Extend independent sets by their common admissible neighbours."""
    steps = {1, 2, 4, 8, 15}
    layers = [[()]]
    for _ in range(6):
        layer = []
        for group in layers[-1]:
            choices = set(range(1 + max(group, default=-1), 16))
            for a in group:
                choices.difference_update(a ^ step for step in steps)
            layer.extend(group + (x,) for x in sorted(choices))
        layers.append(layer)

    def size(left, right):
        return len({x ^ y for x in left for y in right})

    return [len(layers[k]) for k in (4, 5, 6)] + [
        min(size(a, a) for a in layers[5]),
        min(size(a, b) for a in layers[5] for b in layers[4]),
    ]


def sidon(p):
    """Recover convolution coefficients as digits of a single squared integer."""
    alphabet = set(range(5 * p))
    alphabet.update(4 * p * i + 2 * p + i**2 % p for i in range(1, p + 1))
    # Each first summand determines the second, so this radix prevents carries.
    width = (len(alphabet).bit_length() + 7) // 8
    data = bytearray(width * (1 + max(alphabet)))
    for a in alphabet:
        data[width * a] = 1
    square = int.from_bytes(data, "little") ** 2
    digits = square.to_bytes(2 * len(data), "little")
    counts = [int.from_bytes(digits[i:i + width], "little")
              for i in range(width * (10 * p - 1), width * (4 * p**2 + 7 * p), width)]
    return [p, min(counts), max(counts), sum(counts)]


def transversal(p, s):
    """Branch on the first selected vertex in an uncovered progression."""
    n = p * (p - 1) + s
    universe = (1 << n) - 1
    edges = []
    for step in range(1, 1 + (n - 1) // (p - 1)):
        for start in range(n - (p - 1) * step):
            edges.append(sum(1 << j for j in range(start, start + p * step, step)))
    classes = [sum(1 << j for j in range(a, n, p)) for a in range(p)]

    def visit(chosen, available, pending, budget):
        if not pending:
            yield chosen
            return
        if budget == 0:
            return
        # A disjoint collection of residual edges gives a lower bound.
        occupied = 0
        needed = 0
        smallest = p + 1
        for edge in pending:
            candidates = edge & available
            if not candidates:
                return
            if not candidates & occupied:
                occupied |= candidates
                needed += 1
                if needed > budget:
                    return
            if candidates.bit_count() < smallest:
                smallest = candidates.bit_count()
                pivot = candidates
        while pivot:
            bit = pivot & -pivot
            pivot -= bit
            available ^= bit
            remaining = [edge for edge in pending if not edge & bit]
            yield from visit(chosen | bit, available, remaining, budget - 1)

    # Disjoint consecutive blocks supply the starting lower bound.
    for budget in range(n // p, n + 1):
        total = rigid = 0
        for mask in visit(0, universe, edges, budget):
            total += 1
            rigid += any(mask & residue == residue for residue in classes)
        if total:
            return [p, s, budget, total, rigid]
    raise AssertionError("no transversal found")


def finite(p, excess):
    """Multiply the largest prime powers that fit in the run."""
    length = -((1 + excess - p) // (1 + excess))
    multiple = 1
    for q in range(2, length + 1):
        if all(q % d for d in range(2, isqrt(q) + 1)):
            power = q
            while power * q <= length:
                power *= q
            multiple *= power
    return [p, excess, length, multiple // p**(2 * (excess + 1))]


def verify():
    return {
        "clebsch": clebsch(),
        "sidon": [sidon(p) for p in (3, 5, 7, 11, 17, 31, 61)],
        "transversal": [transversal(p, s) for p, s in ((5, 0), (5, 1), (5, 2), (7, 0), (7, 1))],
        "finite": [finite(p, e) for p, e in ((101, 3), (173, 3), (1009, 7), (10007, 22))],
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
