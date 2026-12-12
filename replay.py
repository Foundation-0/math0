"""Reconstruct the five-stage ideal certificate solely from JSONL and tree labels."""

from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path

STAGES = range(1, 6)
NAMES = [f"a{i}{j}" for i in STAGES for j in STAGES if i > j] + [f"b{i}" for i in STAGES]
# A monomial's key is a product of distinct variable primes with multiplicity.
# Integer multiplication adds exponents. Coefficients stay outside the keys.
PRIME = dict(zip(NAMES, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47), strict=True))


class Invalid(ValueError):
    pass


def residual(code):
    """Construct Phi - 1/gamma from a single tree of order at most five."""
    if not 2 <= len(code) <= 10:
        raise Invalid("tree length")
    stack, edges, count, density = [], [], 0, 1
    for index, token in enumerate(code):
        if token == "(":
            if stack:
                edges.append((stack[-1][0], count))
            elif count:
                raise Invalid("multiple roots")
            stack.append((count, index))
            count += 1
        elif token == ")" and stack:
            _, start = stack.pop()
            density *= (index - start + 1) // 2
        else:
            raise Invalid("tree syntax")
    if stack:
        raise Invalid("unclosed tree")
    terms = Counter()
    for stage in product(STAGES, repeat=count):
        if all(stage[r] > stage[s] for r, s in edges):
            root = PRIME[f"b{stage[0]}"]
            terms[root * prod(PRIME[f"a{stage[r]}{stage[s]}"] for r, s in edges)] += 1
    terms[1] = Fraction(-1, density)
    return terms


def replay(records):
    known = {}
    if len(records) != 47:
        raise Invalid("proof length")
    for index, row in enumerate(records):
        key = row["key"]
        if key in known:
            raise Invalid("overwritten line")
        if index < 14:
            known[key] = residual(row["tree"])
            continue
        total = Counter()
        for source, terms in row["multipliers"].items():
            if source not in known:
                raise Invalid("unproved dependency")
            for scale, variables in terms:
                monomial = prod(PRIME[x] for x in variables)
                if type(scale) is not str:
                    raise Invalid("inexact coefficient")
                coefficient = Fraction(scale)
                for m, v in known[source].items():
                    total[m * monomial] += coefficient * v
        known[key] = {m: v for m, v in total.items() if v}
    if known.get("contradiction") != {1: 1}:
        raise Invalid("the result is not the unit polynomial")


def main():
    path = Path(__file__).resolve().parent / "data" / "barrier.jsonl"
    records = list(map(json.loads, path.read_bytes().splitlines()))
    replay(records)
    for index, change in [(0, {"tree": "()" * 2}), (1, {"tree": "(((()())))"}),
                          (14, {"multipliers": {"contradiction": []}}),
                          (-1, {"multipliers": {}})]:
        damaged = records.copy()
        damaged[index] = {**records[index], **change}
        try:
            replay(damaged)
        except Invalid:
            continue
        raise Invalid("accepted damaged proof")
    print("Independent ideal replay PASS variables=15 result=1 mutations_rejected=4")


if __name__ == "__main__":
    main()
