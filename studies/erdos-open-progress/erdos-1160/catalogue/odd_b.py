"""Independent partition / binomial-word audit of the mixed odd bands."""
import json
from math import comb
from pathlib import Path


def partitions(total, limit):
    if total == 0:
        yield ()
    for head in range(min(total, limit), 0, -1):
        for tail in partitions(total-head, head):
            yield (head,) + tail


def bands():
    endpoints = json.loads(Path(__file__).with_name("certificate.json").read_text())["orbit_supply"]
    primes = []
    cand = 3
    while len(primes) < 38:
        if all(cand % p for p in primes):
            primes.append(cand)
        cand += 2
    targets = {}
    for k in range(13, 61):
        targets[k] = (endpoints[k-2]**6 if k < 27 else
                      2**((4*k**3-24*k**2)//9))
    result = {k: [] for k in targets}
    atoms = 2
    while 3**atoms < 2**60:
        for runs in partitions(atoms, atoms-1):
            smallest = 1
            choices = 1
            used = 0
            terms = []
            for q, mult in zip(primes, runs):
                smallest *= q**mult
                choices *= comb(used+mult, mult) * 2**(mult-1)
                used += mult
                terms.append(mult**2-1 + 3*(atoms-mult))
            if smallest > 2**60:
                continue
            peak = max(terms)
            penalties = sorted([mult*(peak-h) for mult, h in zip(runs, terms)], reverse=True)
            correction = 1
            for index, power in enumerate(penalties):
                correction *= primes[index]**power
            for level, lower in targets.items():
                if (1 << level) < smallest:
                    continue
                # Divide out the small factors before accounting for 2^(level*peak).
                available = lower*correction // (choices**6)
                spare = available.bit_length()-1 - level*peak
                if spare < 0:
                    raise ValueError((runs, level))
                result[level].append((spare, runs))
        atoms += 1
    return [[k, len(v), *min(v)] for k, v in result.items()]


if __name__ == "__main__":
    print(json.dumps(bands(), separators=(",", ":")))
