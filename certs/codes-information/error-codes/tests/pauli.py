"""Cross-check the support rank test against individual Pauli strings."""

import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from errorcodes import quantum


def pack(word):
    n = len(word)
    x = sum(1 << i for i, p in enumerate(word) if p in "XY")
    z = sum(1 << i for i, p in enumerate(word) if p in "ZY")
    return x | (z << n)


def commute(a, b):
    # Distinct nonidentity letters anticommute on a single site.
    return sum(p != q and p != "I" and q != "I" for p, q in zip(a, b)) % 2 == 0


def check_pair(a, b, words):
    n = len(a)
    rows = pack(a), pack(b)
    group = {0, *rows, rows[0] ^ rows[1]}
    centralizer = {pack(p) for p in words if commute(a, p) and commute(b, p)}
    weight = {pack(p): n - p.count("I") for p in words}
    distance = min(weight[p] for p in centralizer - group)

    counts_a, counts_b, basis = quantum._enumerate(rows, n)
    if set(quantum._span(basis)) != centralizer:
        raise RuntimeError(f"incorrect centralizer for {a}, {b}")
    for space, counts in ((group, counts_a), (centralizer, counts_b)):
        expected = tuple(sum(weight[p] == i for p in space) for i in range(n + 1))
        if counts != expected:
            raise RuntimeError(f"incorrect enumerator for {a}, {b}")
    for d in range(1, n + 1):
        try:
            quantum._check_supports(rows, n, d)
            accepted = True
        except ValueError as exc:
            if str(exc) != "low-weight logical Pauli":
                raise
            accepted = False
        if accepted != (distance >= d):
            raise RuntimeError(f"support check disagrees for {a}, {b}, d={d}")


def check_broken():
    data = next(quantum.records())
    if data[:3] != [5, 1, 3]:
        raise RuntimeError("expected the five-qubit code")
    quantum.verify(data)
    data[7] ^= 1
    try:
        quantum.verify(data)
    except ValueError as exc:
        if str(exc) != "noncommuting stabilizer":
            raise
        return
    raise RuntimeError("accepted noncommuting rows")


def main():
    words = ["".join(p) for p in product("IXYZ", repeat=3)]
    count = 0
    for a, b in combinations(words[1:], 2):
        if commute(a, b):
            check_pair(a, b, words)
            count += 1
    if count != 945:
        raise RuntimeError("unexpected three-qubit pair count")
    # Include a positive instance with a nontrivial distance lower bound.
    check_pair("XXXX", "ZZZZ", ["".join(p) for p in product("IXYZ", repeat=4)])
    check_broken()
    print(f"Pauli checks passed for {count} three-qubit pairs and [[4,2,2]]. "
          "Rejected noncommuting five-qubit rows.")


if __name__ == "__main__":
    main()
