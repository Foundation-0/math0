"""Independent exact check of the sharp Lubell bound and the rigidity theorem.

Sets are bit masks and weights are fractions. Nothing here is taken from the Lean files: legality is
tested on triples directly, and families are enumerated by adding one set at a time.

Usage:
  python3 -I -B src/verify_independent.py            all checks, families up to n = 5
  python3 -I -B src/verify_independent.py --full     also every legal family for n = 6 (about 30 s)
  python3 -I -B src/verify_independent.py --emit     rewrite LubellRigidity/ParityData.lean
"""

import itertools
import random
import sys
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PARITY = ROOT / "LubellRigidity" / "ParityData.lean"


class CheckError(Exception):
    """A claim did not match the recomputed value."""


def need(ok, text):
    if not ok:
        raise CheckError(text)


# ---------------------------------------------------------------- basic notions

def size(x):
    return bin(x).count("1")


def comparable(a, b):
    return a & b == a or a & b == b


def illegal_triple(a, b, c):
    """Exactly one comparable pair among three distinct sets."""
    return comparable(a, b) + comparable(b, c) + comparable(a, c) == 1


def is_legal(n, family):
    if 0 in family or 2 ** n - 1 in family:
        return False
    return not any(illegal_triple(*t) for t in itertools.combinations(family, 3))


def weight(n, family):
    return sum((Fraction(1, comb(n, size(x))) for x in family), Fraction(0))


def special_family(n, m):
    """Singletons inside m, then m, then complements of singletons outside m."""
    full = 2 ** n - 1
    return frozenset([1 << i for i in range(n) if m >> i & 1] + [m] +
                     [full ^ (1 << i) for i in range(n) if not m >> i & 1])


def legal_families(n, ground=None):
    """Yield (family, weight) for every family without a forbidden triple, once each."""
    ground = list(range(1, 2 ** n - 1)) if ground is None else ground
    w = {x: Fraction(1, comb(n, size(x))) for x in ground}
    comp = {(a, b): comparable(a, b) for a in ground for b in ground}

    def grow(candidates, family, total):
        yield family, total
        for i, x in enumerate(candidates):
            rest = [y for y in candidates[i + 1:]
                    if all(comp[a, x] + comp[a, y] + comp[x, y] != 1 for a in family)]
            yield from grow(rest, family + (x,), total + w[x])

    yield from grow(ground, (), Fraction(0))


# ---------------------------------------------------------------- the claims under test

@dataclass(frozen=True)
class Claims:
    """Every claimed quantity, so that the tamper tests can alter one at a time."""
    maximum: object = lambda n: 1 + Fraction(1, comb(n, 2))
    second: object = lambda n: 1 + Fraction(1, comb(n, 3))
    low_size: int = 2
    high_gap: int = 2
    family: object = special_family
    threshold: Fraction = Fraction(1)
    whole_extra: int = 2
    ramsey: object = lambda k: k + 2
    counts: dict = field(default_factory=lambda: {1: 1, 2: 4, 3: 30, 4: 374, 5: 11479, 6: 7977308})
    saving_inner: int = 1
    saving_gap_two: int = 2
    saving_bottom: int = 1


# ---------------------------------------------------------------- checks

def check_exhaustive(c, top):
    """Compare all legal families with the rigidity theorem, for every n up to `top`."""
    lines = []
    for n in range(1, top + 1):
        predicted = {c.family(n, m): 1 + Fraction(1, comb(n, size(m)))
                     for m in range(2 ** n) if c.low_size <= size(m) <= n - c.high_gap}
        count, best, heavy = 0, Fraction(0), {}
        for fam, w in legal_families(n):
            count += 1
            best = max(best, w)
            if w > c.threshold:
                heavy[frozenset(fam)] = w
        need(count == c.counts[n], f"n={n}: {count} legal families")
        need(heavy == predicted, f"n={n}: families above the threshold differ")
        need(best == (c.maximum(n) if n >= 4 else (0 if n == 1 else 1)), f"n={n}: maximum {best}")
        if n >= 4:
            top_fams = {f for f, w in heavy.items() if w == best}
            expect = {c.family(n, m) for m in range(2 ** n) if size(m) in (2, n - 2)}
            need(top_fams == expect, f"n={n}: equality cases differ")
            need(len(heavy) == 2 ** n - 2 * n - 2, f"n={n}: number of heavy families")
        if n >= 6:
            runner = max(w for w in heavy.values() if w < best)
            need(runner == c.second(n), f"n={n}: second value {runner}")
        lines.append(f"n={n}: {count} legal families, {len(heavy)} above one, maximum {best}")
    return lines


def check_whole_lattice(c, top=4):
    """The same maximum when the empty and full sets are allowed."""
    for n in range(4, top + 1):
        best = max(w for _, w in legal_families(n, list(range(2 ** n))))
        need(best == c.maximum(n) + c.whole_extra, f"whole lattice n={n}: {best}")
    return [f"whole lattice: maximum 3 + 1/C(n,2) for n=4..{top}"]


def check_special(c, top=9):
    """Legality and weight of every special family, by direct triple test."""
    count = 0
    for n in range(4, top + 1):
        for m in range(2 ** n):
            if c.low_size <= size(m) <= n - c.high_gap:
                fam = c.family(n, m)
                need(is_legal(n, fam), f"special family n={n} m={m} is not legal")
                need(weight(n, fam) == 1 + Fraction(1, comb(n, size(m))), f"weight n={n} m={m}")
                count += 1
    return [f"special families: {count} checked for n=4..{top}"]


def check_layer_estimates(c, top=26):
    """The four numerical layer estimates, for every position (a, j, l, gap) with total n <= top."""
    count = 0
    for n in range(2, top + 1):
        unit, pair = factorial(n - 1), 2 * factorial(n - 2)
        for a in range(n + 1):
            for j in range(1, n - a + 1):
                for l in range(n - a - j + 1):
                    g = n - a - j - l
                    d = j + l
                    left = factorial(a + j) * factorial(l + g) * factorial(d)
                    loc = factorial(j) * factorial(l)
                    if a == 0 or l + g >= 1:
                        need(left <= d * unit * loc, f"width estimate {a, j, l, g}")
                        count += 1
                    if a >= 1 and l >= 1 and g >= 1:
                        need(left + c.saving_inner * pair * loc <= d * unit * loc, f"inner {a, j, l, g}")
                        count += 1
                    if a >= 1 and l >= 1 and g >= 2:
                        need(left + c.saving_gap_two * pair * loc <= d * unit * loc, f"gap two {a, j, l, g}")
                        count += 1
                    if a == 0 and j >= 2 and g >= 2:
                        need(left + c.saving_bottom * pair * loc <= d * unit * loc, f"bottom {j, l, g}")
                        count += 1
    return [f"layer estimates: {count} instances for n=2..{top}"]


def check_profiles(c, top=30):
    """Upper bound over all stacks of layers, by dynamic programming over layer positions."""
    for n in range(4, top + 1):
        w = [Fraction(1, comb(n, k)) for k in range(n + 1)]
        # best[r][s]: largest cost of a stack above rank r; s says rank r is already a one-set layer
        best = [[Fraction(0)] * 2 for _ in range(n + 1)]
        for r in range(n - 1, -1, -1):
            for s in (1, 0):
                value = max(best[r + 1][0], Fraction(0))
                if r >= 1 and not s:
                    value = max(value, w[r] + best[r][1])
                for t in range(r + 2, n + 1):
                    layer = max(Fraction(comb(t - r, k - r), comb(n, k)) for k in range(r + 1, t))
                    value = max(value, layer + best[t][0])
                best[r][s] = value
        need(best[0][0] == c.maximum(n), f"profile bound n={n}: {best[0][0]}")
    return [f"layer profiles: optimum equals the claimed maximum for n=4..{top}"]


def mono(n, colour):
    """Whether a colouring (list indexed by mask) has a one-coloured forbidden triple."""
    classes = {}
    for x, col in enumerate(colour):
        classes.setdefault(col, []).append(x)
    return any(illegal_triple(*t) for xs in classes.values() for t in itertools.combinations(xs, 3))


def check_ramsey(c):
    """Colouring by size avoids a triple below the threshold; search finds none at it for k <= 3."""
    for k in range(1, 6):
        n = c.ramsey(k) - 1
        need(len({size(x) for x in range(1, 2 ** n - 1)}) <= k, f"k={k}: too many sizes")
        colour = [min(max(size(x) - 1, 0), k - 1) for x in range(2 ** n)]
        need(not mono(n, colour), f"k={k}: size colouring has a triple on {n} points")
    for k in (1, 2, 3):
        n = c.ramsey(k)
        need(not avoiding_colouring(n, k), f"k={k}: an avoiding colouring exists on {n} points")
    return ["Ramsey number k+2: size colourings for k=1..5, exhaustive search for k=1..3"]


def avoiding_colouring(n, k):
    """Backtracking search for a k-colouring of the nonempty proper subsets without a triple."""
    order = sorted(range(1, 2 ** n - 1), key=lambda x: (min(size(x), n - size(x)), size(x), x))
    classes = [[] for _ in range(k)]

    def place(i):
        if i == len(order):
            return True
        x = order[i]
        for cls in classes:
            if not any(illegal_triple(a, b, x) for a, b in itertools.combinations(cls, 2)):
                cls.append(x)
                if place(i + 1):
                    return True
                cls.pop()
            if not cls:
                break
        return False

    return place(0)


# ---------------------------------------------------------------- parity with Lean

def parity_rows():
    """Deterministic list of (n, masks, legal, numerator, denominator)."""
    rng = random.Random(20261228)
    rows = []

    def add(n, fam):
        w = weight(n, fam)
        rows.append((n, tuple(fam), is_legal(n, fam), w.numerator, w.denominator))

    for n in (4, 5, 6):
        for m in range(2 ** n):
            if 2 <= size(m) <= n - 2:
                add(n, sorted(special_family(n, m)))
    legal4 = [f for f, _ in legal_families(4)]
    for fam in rng.sample(legal4, 60):
        add(4, fam)
    for n in (3, 4, 5):
        for _ in range(40):
            add(n, sorted(rng.sample(range(2 ** n), rng.randint(1, 5))))
    for n in (4, 5):
        for m in (3, 5):
            fam = sorted(special_family(n, m))
            for i in range(len(fam)):
                add(n, fam[:i] + fam[i + 1:])
            add(n, sorted(set(fam) | {0b0110}))
    return rows


PARTS = 4


def render(rows):
    out = ["/-! Generated by `src/verify_independent.py --emit`. Each row is a ground set size, a family of",
           "bit masks, whether the family is legal, and its Lubell weight in lowest terms. The rows are",
           "dealt into parts so that Lean can check them in parallel. -/", "",
           "namespace LubellRigidity", ""]
    for part in range(PARTS):
        body = [f"  ({n}, [{', '.join(map(str, fam))}], {'true' if ok else 'false'}, {p}, {q})"
                for n, fam, ok, p, q in rows[part::PARTS]]
        out += [f"/-- Rows computed by the independent Python program, part {part}. -/",
                f"def rows{part} : List (Nat × List Nat × Bool × Nat × Nat) := [", ",\n".join(body) + "]", ""]
    return "\n".join(out + ["end LubellRigidity", ""])


def check_parity(text=None):
    text = PARITY.read_text(encoding="utf-8") if text is None else text
    rows = parity_rows()
    need(text == render(rows), "ParityData.lean differs from the recomputed rows")
    legal = sum(r[2] for r in rows)
    return [f"parity table: {len(rows)} rows, {legal} legal, {len(rows) - legal} not legal"]


def run_all(c=Claims(), top=5):
    lines = []
    for part in (lambda: check_exhaustive(c, top), lambda: check_whole_lattice(c), lambda: check_special(c),
                 lambda: check_layer_estimates(c), lambda: check_profiles(c), lambda: check_ramsey(c)):
        lines += part()
    return lines


def main(argv):
    if "--emit" in argv:
        PARITY.write_text(render(parity_rows()), encoding="utf-8")
        return 0
    try:
        for line in run_all(top=6 if "--full" in argv else 5) + check_parity():
            print(line)
    except CheckError as err:
        print(f"FAIL {err}")
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
