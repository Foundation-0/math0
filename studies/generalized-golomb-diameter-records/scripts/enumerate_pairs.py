"""Verify rulers by counting pairs of indices. No search code is imported."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

# (g, n) maps to the 2021 entry, modular comparison and claimed diameter.
EXPECTED = {
    (2, 20): (162, 156, 148),
    (2, 21): (174, 174, 166),
    (3, 19): (87, 87, 83),
    (3, 20): (116, 116, 94),
    (3, 21): (122, 119, 105),
    (3, 22): (129, 129, 117),
    (3, 23): (144, 144, 130),
    (3, 24): (150, 150, 145),
    (3, 25): (161, 161, 159),
    (3, 26): (189, 189, 177),
    (3, 27): (197, 197, 191),
    (3, 28): (216, 216, 209),
}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def verify(witnesses, theory):
    rows = witnesses.read_text(encoding="ascii").splitlines()
    source = theory.read_text(encoding="utf-8").splitlines()
    total = vacancies = 0
    require(len(rows) == len(EXPECTED), "wrong number of rulers")
    for expected_key, line in zip(EXPECTED, rows, strict=True):
        require(re.fullmatch(r"(?:0|[1-9][0-9]*)(?: (?:0|[1-9][0-9]*))+", line),
                "noncanonical integers")
        g, n, span, seed, *marks = map(int, line.split())
        require((g, n) == expected_key, "unexpected cell or row order")
        prior, modular, goal = EXPECTED[expected_key]
        require(span == goal and span < min(prior, modular), "diameter claim")
        require(0 <= seed < 2**32, "seed range")
        require(len(marks) == n and len(set(marks)) == n, "cardinality")
        require(marks == sorted(marks) and marks[0] == 0 and marks[-1] == span,
                "order or endpoints")
        require(all(1 <= x+1 <= span+1 for x in marks), "interval")
        histogram = Counter(marks[j] - marks[i] for i, j in combinations(range(n), 2))
        require(histogram.total() == n*(n-1)//2, "pair total")
        require(all(0 < gap <= span and 1 <= k <= g for gap, k in histogram.items()),
                "excess multiplicity")
        require(g in histogram.values(), "unattained cap")
        for z in range(span+1):
            if z in marks:
                continue
            inc = Counter(abs(x-z) for x in marks)
            require(any(histogram[d]+k > g for d, k in inc.items()), "extendible")
            vacancies += 1
        total += histogram.total()
        name = f"{g}_{n}"
        definition = f"def a{name} : List Nat := {marks}"
        claim = (f"theorem bound{name} : Ruler {g} {n} {span} a{name} ∧ "
                 f"{span} < {prior} ∧ {span} < {modular} := by")
        translated = f"theorem interval{name} : Packs {g} {n} {span+1} :="
        for item in (definition, claim, translated):
            require(source.count(item) == 1, f"Lean mismatch for {name}")
    print(f"Index pairs verified for {len(rows)} rulers, {total} pairs, {vacancies} vacancies")


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    if len(sys.argv) > 2:
        raise SystemExit("usage: enumerate_pairs.py [witness file]")
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else root / "data/rulers.txt",
           root / "lean/Rulers.lean")
