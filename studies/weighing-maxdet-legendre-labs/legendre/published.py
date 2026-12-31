"""Decode six published LP examples. Coordinates are residues modulo n."""
import json
from math import comb
from pathlib import Path

MOD3 = 'https://arxiv.org/pdf/2101.03116'
MOD5 = 'https://www.ricam.oeaw.ac.at/files/reports/22/rep22-05.pdf'


def expand(n, subgroup, reps, sign):
    occupied = {(r*u) % n for u in subgroup for r in reps}
    return [sign if j in occupied else -sign for j in range(n)]


def lex_unrank(items, k, rank):
    picks = []
    for i, item in enumerate(items):
        if k == 0:
            break
        count = comb(len(items)-1-i, k-1)
        if rank < count:
            picks.append(item)
            k -= 1
        else:
            rank -= count
    if rank or k:
        raise ValueError("out-of-range rank")
    return picks


def records():
    # First negative-support blocks in Section 4
    yield 85, MOD5, [expand(85, [1], block, -1) for block in (
        [5,10,15,20,25,30,35,40,45,50,70,75,3,37,4,21,6,74,8,42,12,63,13,47,29,46,33,67,34,51,39,56,43,77,44,61,48,82,49,66,64,81],
        [5,10,15,20,25,30,35,40,50,55,70,75,2,53,9,26,12,63,13,47,14,31,18,52,24,41,28,62,32,83,34,51,38,72,43,77,44,61,59,76,64,81])]
    # First sequence pair in Section 5
    yield 87, MOD5, [[1 if c == '+' else -1 for c in s] for s in (
        '----+---++-+-+-++--++--+-+-++--+++-----+--+---++++---+-+++-++----++++++--+++-+++++-+-+-',
        '--------++++-++-++-+-++++--++-++-+--+--+++-+-++--+--+++++---+++--+-+--+-+---+--+++-+-+-')]
    # Sections 4.1.1, 4.2, 4.3. Positive-support orbit representatives
    yield 117, MOD3, [expand(117, [1,16,22], reps, 1) for reps in (
        [1,3,4,7,8,13,14,17,19,24,28,29,36,39,40,47,51,56,63,78,95],
        [2,5,7,9,13,14,18,19,20,24,34,36,39,40,42,47,56,58,73,78,79])]
    yield 129, MOD3, [expand(129, [1,49,79], reps, 1) for reps in (
        [1,2,5,13,17,19,21,22,25,26,27,34,39,43,50,55,60,62,63,68,73,78,86],
        [1,3,11,12,13,17,21,26,31,34,35,42,43,47,50,52,57,60,62,68,70,78,86])]
    yield 147, MOD3, [expand(147, [1,67,79], reps, 1) for reps in (
        [1,2,3,5,7,8,10,14,16,17,19,21,27,35,38,39,49,52,57,61,70,72,74,83,87,98],
        [1,2,6,7,9,10,12,16,17,19,23,24,26,35,39,46,48,49,50,59,65,68,70,78,85,98])]
    # Section 4.4. Negative-support orbits, lexicographic ranks starting at zero
    group = [1,11,121]
    reps = [r for r in range(1,133) if r == min(u*r % 133 for u in group)]
    yield 133, MOD3, [expand(133,group,lex_unrank(reps,22,rank),-1)
                      for rank in (128572618842,210086022915)]


if __name__ == '__main__':
    out = Path(__file__).resolve().parents[1] / 'results' / 'legendre'
    out.mkdir(exist_ok=True, parents=True)
    for n, source, (a, b) in records():
        data = dict(n=n, a=a, b=b, source=source, verdict='N0')
        (out / f'LP{n}.json').write_text(json.dumps(data, separators=(',', ':')) + '\n')
