"""Replay the finite certificates and check their algebraic and topological laws."""

from collections import Counter
from functools import lru_cache
import hashlib
from itertools import chain
import json
from pathlib import Path
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

import artin
import burau
import dag_check
import examples
import garside
import fox


class Invalid(ValueError):
    """A certificate or identity failed."""


def require(condition, label):
    if not condition:
        raise Invalid(label)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def match(row, **expected):
    for key, value in expected.items():
        require(key in row and encode(row[key]) == encode(value), f"wrong {key}")


def projection(n, word):
    """Trace each point from the rightmost crossing to the leftmost."""
    def image(k):
        for s in reversed(word):
            if k == abs(s):
                k += 1
            elif k == abs(s) + 1:
                k -= 1
        return k
    return tuple(map(image, range(1, n + 1)))


def crossing_counts(n, word):
    labels = list(range(1, n + 1))
    counts = Counter()
    for g in word:
        j = abs(g)
        a, b = labels[j - 1:j + 1]
        counts[min(a, b), max(a, b)] += 1 if g > 0 else -1
        labels[j - 1:j + 1] = b, a
    return {pair: x for pair, x in counts.items() if x}


def delete_last(n, word):
    position = n
    result = []
    for letter in word:
        i = abs(letter)
        if position in (i, i + 1):
            position = 2 * i + 1 - position
        else:
            result.append((i - int(position < i)) * (1 if letter > 0 else -1))
    require(position == n, "deleted strand does not end at n")
    return tuple(result)


def preserve_form(m, reduced):
    # Unreduced alternating form has all +1 above the diagonal.
    # Its restriction to e_i - e_{i+1} has +1 on the first superdiagonal.
    d = len(m)
    upper = [(i, j) for i in range(d) for j in range(i + 1, d)
             if not reduced or j == i + 1]
    if d % 2:
        radical = [int(i % 2 == 0) if reduced else (-1)**i for i in range(d)]
        require([sum(x * y for x, y in zip(row, radical)) for row in m] == radical,
                "fixed radical at -1")
    for i in range(d):
        for j in range(i + 1, d):
            value = sum(m[u][i] * m[v][j] - m[v][i] * m[u][j] for u, v in upper)
            require(value == int((i, j) in upper), "alternating form at -1")


def check_matrices(n, w, e, perm, u, r):
    expected = {e: -1 if e % 2 else 1}
    for m, d in ((u, n), (r, n - 1)):
        require(len(m) == d and all(len(row) == d for row in m), "matrix shape")
        require(burau.determinant(m) == expected, "determinant/writhe")
        preserve_form(burau.specialize(m, -1), d == n - 1)
    p = [[int(i == k) for k in perm] for i in range(1, n + 1)]
    require(burau.specialize(u, 1) == p, "permutation at 1")
    # Inclusion D of the sum-zero submodule. U D = D R exactly over Z[t,t^-1].
    inclusion = [[{0: 1} if i == j else {0: -1} if i == j + 1 else {}
                  for j in range(n - 1)] for i in range(n)]
    require(burau.multiply(u, inclusion) == burau.multiply(inclusion, r), "restriction")
    for matrix, fn in ((u, burau.unreduced), (r, burau.reduced)):
        k = len(w) // 2
        require(burau.multiply(fn(n, w[:k]), fn(n, w[k:])) == matrix, "homomorphism")


class Report(NamedTuple):
    exponent: int
    permutation: tuple
    normal: tuple
    unreduced: list
    reduced: list
    images: tuple


@lru_cache(None)
def examine(n, w, large=False):
    perm = projection(n, w)
    exponent = len(w) - 2 * sum(s < 0 for s in w)
    u, r = burau.unreduced(n, w), burau.reduced(n, w)
    check_matrices(n, w, exponent, perm, u, r)
    form = garside.normal(n, w)
    require(garside.is_normal(n, form), "left weighting")
    lift = garside.expand(n, form)
    require(garside.normal(n, lift) == form, "renormalization")
    if large:
        # Compose first. Equal words may have very different binary parses.
        require(artin.equivalent(n, lift, w), "normal lift action")
        require(burau.reduced(n, lift) == r, "lift matrix")
        images = ()
    else:
        images = artin.images(n, w)
        require(artin.images(n, lift) == images, "normal lift action")
        base = tuple(range(1, n + 1))
        require(artin.reduce_word(chain.from_iterable(images)) == base, "boundary product")
        for x, k in zip(images, perm):
            require(artin.reduce_word(x) == x, "free reduction")
            require(tuple(x.count(i) - x.count(-i) for i in base) ==
                    tuple(int(i == k) for i in base), "free abelianization")
    return Report(exponent, perm, form, u, r, images)


COMMON = {"n", "word", "writhe", "permutation", "normal", "unreduced", "reduced"}


def check_record(row, n, w, extras, large=False):
    expected = COMMON | set(extras) | ({"nodes", "roots", "lengths"} if large else {"images"})
    require(set(row) == expected, "record fields")
    match(row, n=n, word=w)
    a = examine(n, w, large)
    match(row, writhe=a.exponent, permutation=a.permutation, normal=a.normal)
    for key, m in (("reduced", a.reduced), ("unreduced", a.unreduced)):
        match(row, **{key: [[sorted(cell.items()) for cell in line] for line in m]})
    if not large:
        match(row, images=a.images)
    fox.verify(n, row)
    return a


def verify_pair(row, pair):
    n, kind, w, v, equal = pair
    a = check_record(row, n, w, ("right", "kind", "equal"))
    match(row, kind=kind, right=v, equal=equal)
    b = examine(n, v)
    for key in ("images", "unreduced", "reduced", "normal"):
        require((getattr(a, key) == getattr(b, key)) == equal, f"{kind} {key}")
    require(artin.equivalent(n, w, v) == equal, "compressed word decision")
    if equal:
        require((a.exponent, a.permutation) == (b.exponent, b.permutation), "projections")

    base = tuple(range(1, n + 1))
    if kind == "half":
        require(2 * len(w) == n * (n - 1) and a.permutation == base[::-1], "half twist")
        require(a.normal == (1, ()), "half twist normal form")
    if kind.startswith("pure") or kind in ("full", "even_power"):
        require(a.permutation == b.permutation == base, "purity")
    if kind == "full":
        require(len(w) == n * (n - 1) and a.normal == (2, ()), "full twist")
        require(a.images == tuple(artin.reduce_word(base + (i,) + tuple(-j for j in base[::-1]))
                                  for i in base), "boundary conjugation")
        require(a.reduced == [[{n: 1} if i == j else {} for j in range(n - 1)]
                              for i in range(n - 1)], "full twist scalar")
        require(artin.equivalent(n - 1, delete_last(n, w), examples.delta(n - 1) * 2),
                "forget last strand")
    if kind == "pure":
        i, j = min(map(abs, w)), max(map(abs, w)) + 1
        require(a.exponent == 2 and crossing_counts(n, w) == {(i, j): 2}, "pure linking")
        require(not artin.equivalent(n, w, ()), "pure generator vanished")
    if kind == "pure_distinct":
        require(a.exponent == b.exponent and a.permutation == b.permutation, "lost information")
    if kind == "even_power":
        require(a.exponent == len(w) > 0 and a.exponent % 2 == 0, "positive even power")
    if kind == "commutator":
        require(a.exponent == 0 and a.permutation != base, "adjacent commutator")


def verify_closure(row, case):
    knot, n, word, target = case
    a = check_record(row, n, word, ("knot", "numerator", "quotient", "alexander"))
    numerator, quotient, normalized = burau.alexander(a.reduced)
    require(normalized == target, "Alexander polynomial")
    require(numerator == burau.mul(quotient, {j: 1 for j in range(n)}), "Alexander division")
    match(row, knot=knot, numerator=sorted(numerator.items()),
          quotient=sorted(quotient.items()), alexander=sorted(target.items()))


def verify_kernel(row, case):
    name, n, a, b = case
    w = examples.commutator(a, b)
    match(row, construction=name, a=a, b=b)
    result = check_record(row, n, w, ("construction", "a", "b"), large=True)
    require(result.exponent == 0 and result.permutation == tuple(range(1, n + 1)), "kernel purity")
    for matrix, rep in ((result.reduced, burau.reduced), (result.unreduced, burau.unreduced)):
        require(matrix == burau.identity(len(matrix)), "nonidentity Burau image")
        x, y = rep(n, a), rep(n, b)
        require(burau.multiply(x, y) == burau.multiply(y, x), "matrix commutator")
    require(result.normal != (0, ()) and not artin.equivalent(n, w, ()), "trivial kernel word")
    sizes = dag_check.validate(n, w, row["nodes"], row["roots"])
    nodes, roots, lengths = artin.compressed(n, w)
    match(row, nodes=nodes, roots=roots, lengths=lengths)
    require(sizes == lengths and lengths[0] > 1, "free word witness")
    if name == "derived_5":
        _, _, first, second = next(examples.kernels())
        require(artin.equivalent(n, a, first), "first conjugate")
        require(artin.equivalent(n, b, examples.inverse(second) + first + second),
                "second conjugate")
        require(burau.reduced(n, a) == burau.reduced(n, b), "conjugate matrices")
    else:
        # w=(ba)^-1(ab). Also witness this on x1 with ordinary stacks.
        require(artin.images(n, a + b)[0] != artin.images(n, b + a)[0], "split witness")


SUITES = {
    "closures": (examples.knots, verify_closure),
    "kernels": (examples.kernels, verify_kernel),
    "relations": (examples.pairs, verify_pair),
}


def load(root):
    data = root / "data"
    files = {f"{key}.jsonl" for key in SUITES}
    require({p.name for p in data.iterdir()} == files, "unexpected dataset inventory")
    datasets, manifest = {}, []
    for key in sorted(SUITES):
        path = data / f"{key}.jsonl"
        raw = path.read_bytes()
        manifest.append(f"{hashlib.sha256(raw).hexdigest()}  data/{path.name}\n")
        rows = [json.loads(s) for s in raw.splitlines()]
        require(raw == "".join(encode(row) + "\n" for row in rows).encode("ascii"),
                f"noncanonical {key}")
        datasets[key] = rows
    require((root / "SHA256SUMS").read_bytes() == "".join(manifest).encode("ascii"),
            "manifest mismatch")
    return datasets


def verify(datasets):
    for key, (inputs, check) in SUITES.items():
        cases = list(inputs())
        require(len(datasets[key]) == len(cases), f"wrong {key} count")
        for i, (row, case) in enumerate(zip(datasets[key], cases), 1):
            try:
                check(row, case)
            except (ValueError, ArithmeticError) as error:
                raise Invalid(f"{key} line {i} {error}") from error


def main():
    data = load(ROOT)
    verify(data)
    stats = garside.self_test()
    rows = data["relations"]
    equal = sum(row["equal"] for row in rows)
    print(f"relations={len(rows)} equal={equal} distinct={len(rows)-equal} "
          f"closures={len(data['closures'])} kernels={len(data['kernels'])} "
          f"word_reports={examine.cache_info().currsize}")
    print("Garside", *(f"{k}={v}" for k, v in stats.items()))
    for row in data["kernels"]:
        print(row["construction"], f"letters={len(row['word'])}",
              f"nodes={len(row['nodes'])} x1_length={row['lengths'][0]}")
    print("exact verification PASS")


if __name__ == "__main__":
    main()
