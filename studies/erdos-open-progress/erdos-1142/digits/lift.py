"""Fold modulo 60, undo carries, and lift to 180."""
from collections import defaultdict
from itertools import combinations, product
from math import factorial, gcd, prod
from sys import stderr


def guard(test):
    if not test:
        raise ValueError('digit check')


def orbit(seq, length):
    return min(tuple(sorted((x-y) % length for x in seq)) for y in seq)


def residues(p, period):
    guard(p > 2 and all(p % d for d in range(2,p)))
    guard(pow(2,period,p) == 1)
    return {pow(2,k,p) for k in range(1,61)}


short = (3,5,7,11,13,31,41,61,151,331,1321)
extra = (19,37,73,109,631)
bad = {p: residues(p,60) for p in short}
added = {p: residues(p,180) for p in extra}
guard(all(pow(2,len(f),p)==1 for p,f in (bad | added).items()))
guard(len({pow(2,i,181) for i in range(180)}) == 180)
forced = prod(p for p,f in bad.items() if len(f) == p-1)
left = defaultdict(list)
for w in range(4):
    for bits in combinations(range(1,60),w):
        total = 1 + sum(1<<j for j in bits)
        left[(-total) % forced].append((total,bits))

initial = set()
for w in range(5):
    for bits in combinations(range(1,60),w):
        tail = sum(1<<j for j in bits)
        for total,front in left.get(tail % forced,()):
            if front and bits and front[-1] >= bits[0]:
                continue
            if all((total+tail) % p not in f for p,f in bad.items()):
                initial.add(orbit((0,)+front+bits,60))


def unsplit(seq):
    yield seq
    if len(seq)<8:
        for j,t in enumerate(seq):
            yield from unsplit(seq[:j] + seq[j+1:] + ((t-1)%60,)*2)


words = {orbit(t,60) for b in initial for t in unsplit(b)}
before, final = set(), set()
for t in words:
    for rest in product((0,60,120),repeat=len(t)-1):
        seq = (0,)+tuple(a+b for a,b in zip(t[1:],rest))
        if len(set(seq)) != len(seq):
            continue
        value = sum(1<<i for i in seq)
        if all(value % p not in f for p,f in added.items()):
            key = orbit(seq,180)
            before.add(key)
            if value % 181 == 0:
                final.add(key)
guard((len(initial),len(words),len(before),len(final)) == (96,234,110,21))
guard(all(len(t)==8 for t in before))
late = 0
for t in before:
    for y in t:
        n = sum(1<<((x-y)%180) for x in t)
        if n > 2**150:
            late += 1
            guard(gcd(factorial(509),prod(n-2**j for j in range(1,150))) > 1)
guard(late == 651)
guard(all(sum(2**j for j in t) % (2**90+1) == 0 for t in final))
for t in sorted(final):
    print(*t)
print('before=110 after=21 checked_rotations=651',file=stderr)
