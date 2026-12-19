"""Bottom-up verification of full order certificates and all 12 factorizations."""
from pathlib import Path
import json
from math import prod
from collections import Counter
from copy import deepcopy


def evaluate(doc):
    data, chain = doc
    proved = {2}
    for r in sorted(map(int, chain)):
        base, sq = chain[str(r)]
        if type(base) != int or not (1 < base < r):
            return None
        if not all(type(d) == int and d in proved for d in sq) or prod(sq) != r-1:
            return None
        if pow(base, r-1, r) != 1:
            return None
        if any(pow(base, (r-1)//d, r) == 1 for d in set(sq)):
            return None
        proved.add(r)
    if len(data) != 12:
        return None
    n = 176131537700074724313493267320
    t = []
    for k,factors in enumerate(data, start=1):
        if not all(type(d) == int and d in proved for d in factors):
            return None
        if prod(factors) != n-k:
            return None
        t.append(prod(exponent+1 for exponent in Counter(factors).values()))
    if next((h for h,v in enumerate(t, 1) if v>h+2), None) != 11:
        return None
    return t


with open(Path(__file__).resolve().parent.joinpath("prime_proofs.json"), encoding="ascii") as file:
    original = json.load(file)
result = evaluate(original)
if result is None:
    raise ValueError('incorrect certificate')
count = 0
for key in original[1]:
    trial = deepcopy(original)
    trial[1][key][0] = 1
    if evaluate(trial) is not None:
        raise ValueError('accepted invalid order')
    count += 1
for j in range(12):
    trial = deepcopy(original)
    trial[0][j].pop()
    if evaluate(trial) is not None:
        raise ValueError('missing factor')
    count += 1
print('negative',count)
print('tau',result)
