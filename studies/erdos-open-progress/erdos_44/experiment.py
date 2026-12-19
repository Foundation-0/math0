"""Deterministic exact enumerator for prescribed Sidon prefixes."""
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import argparse
import json

PREFIXES = ((1,), (1, 2), (1, 2, 4))
END = 40
PRIMES = (3, 5, 7, 11)
COEFFICIENTS = {
    "Singer": ((2, 0, 1), (2, 0, 1), (3, 0, 1), (2, 0, 1)),
    "Bose": ((1, 1), (2, 2), (2, 2), (3, 1)),
    "Ruzsa": ((2,), (2,), (3,), (2,)),
}
OUTPUT = Path(__file__).resolve().with_name("results.json")


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def sidon(X, modulus=None):
    seen = set()
    for x, y in combinations_with_replacement(X, 2):
        s = x + y if modulus is None else (x + y) % modulus
        if s in seen:
            return False
        seen.add(s)
    return True


def small_search(A):
    """Keep a maximum-cardinality ruler ending exactly at each integer."""
    best = [()] * (END + 1)
    initial = sum(1 << (x - y) for x in A for y in A if y < x)

    def visit(X, used):
        if len(best[X[-1]]) < len(X):
            best[X[-1]] = X
        for z in range(X[-1] + 1, END + 1):
            new = 0
            for x in X:
                bit = 1 << (z - x)
                if used & bit:
                    break
                new |= bit
            else:
                visit(X + (z,), used | new)

    visit(A, initial)
    X = A
    for M in range(A[-1] + 1, END + 1):
        if len(X) < len(best[M]):
            X = best[M]
        require(X[:len(A)] == A and X[-1] <= M and sidon(X), "invalid ruler")
        yield dict(A=list(A), M=M, k=len(X), X=list(X))


def seed(q, coefficients):
    """Cycle z on the nonzero elements modulo z^d - sum_j coefficients[j] z^j."""
    d = len(coefficients)
    one = (1,) + (0,) * (d - 1)
    v = one
    powers = []
    for _ in range(q ** d - 1):
        powers.append(v)
        v = tuple((a + c * v[-1]) % q for a, c in zip((0,) + v, coefficients))
    require(v == one and len(set(powers)) == len(powers)
            and (0,) * d not in powers, "failed field cycle")
    if d == 3:
        M = q * q + q + 1
        S = [i for i in range(M) if powers[i][2] == 0]
    elif d == 2:
        M = q * q - 1
        S = [i for i in range(M) if powers[i][1] == 1]
    else:
        M = q * (q - 1)
        S = [i for i in range(M) if i % q == powers[i % (q - 1)][0]]
    require(len(S) == q + d - 2 and sidon(S, M), "invalid modular seed")
    return M, S


def conflict_masks(A, B):
    """All mixed sum collisions, ordered triples, triple edges."""
    n = A[-1]
    bits = {b: 1 << i for i, b in enumerate(B)}
    prior = {}
    all_edges = set()
    triple_edges = set()
    count = 0
    for x, y in combinations_with_replacement(A + B, 2):
        s = x + y
        mask = bits.get(x, 0) | bits.get(y, 0)
        weight = 0 if y <= n else 1 if x <= n else 2
        for old, num in prior.get(s, ()):
            edge = old | mask
            require(edge != 0, "input prefix violates Sidon property")
            all_edges.add(edge)
            if weight + num == 3:
                # combinations_with_replacement processes mixed sums first
                require(weight == 2, "unexpected pair order")
                triple_edges.add(edge)
                count += 1 if x == y else 2
        prior.setdefault(s, []).append((mask, weight))
    return tuple(sorted(all_edges)), count, tuple(sorted(triple_edges))


def cover(edges):
    """Minimum hitting set mask, with a branch for each vertex of the first edge."""
    if not edges:
        return 0
    choices = edges[0]
    best = None
    while choices:
        bit = choices & -choices
        choices ^= bit
        others = tuple(edge for edge in edges[1:] if not edge & bit)
        selected = bit | cover(others)
        if best is None or selected.bit_count() < best.bit_count():
            best = selected
            if best.bit_count() == 1:
                break
    return best


def affine_search(family, q, M, S, A):
    k = -1
    seen = set()
    n = 0
    tmin = hmin = M ** 3
    tmax = hmax = 0
    for u in range(1, M):
        if gcd(u, M) != 1:
            continue
        for c in range(M):
            n += 1
            lift = ((u * s + c - 1) % M + 1 for s in S)
            B = tuple(sorted(x for x in lift if x > A[-1]))
            if B in seen:
                continue
            seen.add(B)
            edges, t, triples = conflict_masks(A, B)
            deleted = cover(edges)
            h = (deleted if edges == triples else cover(triples)).bit_count()
            tmin, tmax = min(t, tmin), max(t, tmax)
            hmin, hmax = min(h, hmin), max(h, hmax)
            size = len(A) + len(B) - deleted.bit_count()
            if size > k:
                k = size
                X = A + tuple(b for i, b in enumerate(B) if not (deleted >> i) & 1)
                require(len(X) == k and sidon(X), "invalid extension")
                best_u, best_c = u, c
    return dict(A=list(A), family=family, q=q, M=M, S=S, n=n, k=k, X=list(X),
                u=best_u, c=best_c, tmin=tmin, tmax=tmax, hmin=hmin, hmax=hmax)


def compute():
    small = [row for A in PREFIXES for row in small_search(A)]
    affine = []
    for family, entries in COEFFICIENTS.items():
        for q, coefficients in zip(PRIMES, entries):
            M, S = seed(q, coefficients)
            for A in PREFIXES:
                affine.append(affine_search(family, q, M, S, A))
    return dict(small=small, affine=affine)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate canonical results.json")
    options = parser.parse_args()
    data = compute()
    encoded = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode("ascii")
    if options.write:
        OUTPUT.write_bytes(encoded)
    require(OUTPUT.read_bytes() == encoded, "results.json differs from exact enumeration")
    print("PASS experiment.py", len(data["small"]), "small maxima,",
          len(data["affine"]), "affine rows,",
          sum(row["n"] for row in data["affine"]), "parameter pairs including multiplicities")


if __name__ == "__main__":
    main()
