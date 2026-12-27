"""Test deleting whole blocks and merging rows with equal forbidden restrictions."""
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path


def reduce_word(basis, value):
    while value and value.bit_length() in basis:
        value ^= basis[value.bit_length()]
    return value


def basis(rows):
    out = {}
    for row in rows:
        v = reduce_word(out, row)
        if v:
            out[v.bit_length()] = v
    return out


def one_or_two(own, opposite, sites):
    span = basis(own)
    by_syndrome = {0: 0}
    for bit in sites:
        syndrome = sum(1 << i for i, row in enumerate(opposite) if row & bit)
        first = by_syndrome.setdefault(syndrome, bit)
        if reduce_word(span, bit ^ first):
            return True
    return False


def sector(rows, forbidden, kept, cap):
    # Retain every untouched row and add pairwise sums inside each fibre.
    singles, groups = set(), defaultdict(list)
    for row in rows:
        key = row & forbidden
        short = row & kept
        if key:
            groups[key].append(short)
        elif short.bit_count() > cap:
            return None, 0
        elif short:
            singles.add(short)
    merges = {u ^ v for group in groups.values() for u, v in combinations(group, 2)
              if 0 < (u ^ v).bit_count() <= cap} - singles
    return sorted(singles | merges), len(merges)


def sweep(name, cap):
    code = json.loads(Path("data/codes", name+".json").read_bytes())
    p, n = code["period"], code["n"]
    sides = [[sum(1 << j for j in row) for row in code["checks"][t]] for t in "XZ"]
    block = [(2**p-1) << j for j in range(0, n, p)]
    cases = valid = merged = populated = small = 0
    for sa in (1, 2):
        for sb in (1, 2):
            for a in combinations(block, sa):
                for b in combinations([t for t in block if t not in a], sb):
                    cases += 1
                    keep = 2**n-1-sum(a)-sum(b)
                    x, u = sector(sides[0], sum(a), keep, cap)
                    if x is None:
                        continue
                    z, v = sector(sides[1], sum(b), keep, cap)
                    if z is None:
                        continue
                    valid += 1
                    merged += int(u+v > 0)
                    if not x or not z:
                        continue
                    populated += 1
                    sites = [1 << j for j in range(n) if keep >> j & 1]
                    if one_or_two(x, z, sites) or one_or_two(z, x, sites):
                        small += 1
    print(name, cap, cases, valid, merged, populated, small, sep=",", flush=True)


print("parent,cap,cuts,all_rows_fit,with_merges,both_nonempty,short_logical")
for tag, budget in [("216-36-10", 5), ("230-46-11", 6), ("272-72-12", 6), ("240-48-14", 6)]:
    sweep(tag, budget)
