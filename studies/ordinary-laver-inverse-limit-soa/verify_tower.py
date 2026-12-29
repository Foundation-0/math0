"""Audit the complete interned row dictionary. Use block multiplicities
to compute full period histograms and partition counts at high widths.
"""
import csv
import hashlib
import struct
from collections import Counter
from pathlib import Path

CERT = Path(__file__).resolve().parent/"cert"


def check(condition, *reason):
    if not condition:
        raise ValueError(reason)


def read(name):
    with (CERT/name).open(encoding="ascii") as f:
        return list(csv.reader(f))[1:]


def main():
    raw = (CERT/"tower.blocks").read_bytes()
    last, shift, count = struct.unpack_from("<3I",raw)
    check(last == 32 and shift == 9 and 1 <= count < 65536, "header")
    block = 1 << shift
    cut = 12 + 8*count*block
    check(len(raw) == cut+2*(1 << (last-shift)), "length")
    words = memoryview(raw)[12:cut].cast("Q")
    ids = memoryview(raw)[cut:].cast("H")
    check(set(ids) == set(range(count)), "indices")
    prefix = memoryview((CERT/"prefix.u32").read_bytes()).cast("I")

    def descriptor(z):
        return words[ids[z>>shift]*block+(z%block)]

    def evaluate(z,b):
        value = 0
        while z:
            top = 1 << (z.bit_length()-1)
            code = descriptor(z)
            if 0 < b%(1 << (code%64)) <= code//64+1:
                value += top
            z -= top
        return value

    check(all(descriptor(z) == (d//32)*64+d%32 for z,d in enumerate(prefix)), "20-bit prefix")
    blocks = [tuple(words[i*block:(i+1)*block]) for i in range(count)]
    check(len(set(blocks)) == count, "duplicate block")
    by_exp = [Counter(d%64 for d in row) for row in blocks]
    local = [x.bit_count() for x in range(block)]
    deficits = [Counter((d%64)-local[x] for x,d in enumerate(row)) for row in blocks]
    stats = read("stats.csv")
    first = read("first.csv")
    parts = read("parts.csv")
    extended = read("tower.csv")
    check(len(extended) == last-shift+1, "tower length")
    for m,item in enumerate(extended,shift):
        n = 1 << m
        width,k,total,period,*row = map(int,item)
        check(width == m and period == len(row) == 1 << (descriptor(n-2)%64), "period", m)
        check(row == [(-evaluate(n-2,b))%n for b in range(1,period+1)], "row",m)
        for a,b in zip(row,row[1:]):
            check(a != 0 and (-evaluate(n-1-a,2))%n == b, "row recurrence",m)
        check(row[0]==2 and row[-1]==0 and row[:-1] == sorted(set(row[:-1])), "cycle",m)
        K = n//block
        mult = Counter(ids[:K])
        check(set(mult) == set(range(k)), "block support",m)
        hist = [0]*(m+1)
        for b,times in mult.items():
            for e,q in by_exp[b].items():
                hist[e] += times*q
        check(sum(hist)==n and sum(q<<e for e,q in enumerate(hist))==total, "hist",m)
        # Deficit e - popcount(local) cannot exceed popcount(block index).
        # Equality detects fullness. Complement pairs only require e+f=m.
        freq = Counter((ids[j],j.bit_count()) for j in range(K))
        maximal = 0
        for (b,h),times in freq.items():
            check(max(deficits[b]) <= h, "weight bound",m,b)
            maximal += deficits[b][h]*times
        freq = Counter(zip(ids[:K], ids[:K][::-1]))
        split = [0]*(m+1)
        for (a,b),times in freq.items():
            for p,q in zip(blocks[a],reversed(blocks[b])):
                if (p%64)+(q%64) == m:
                    split[p%64] += times
        check(all(split) and split == split[::-1], "missing split",m)
        if m <= 28:
            st = stats[m-1]
            check((period,total,maximal,sum(split)) == tuple(map(int,st[2:6])) and
                  hist == list(map(int,st[6].split())), "stats comparison",m)
            check([m,period,*row] == list(map(int,first[m-1])), "row comparison",m)
        if m <= 16:
            check(split == [int(r[3]) for r in parts if int(r[0])==m], "pair counts",m)
        digest = hashlib.sha256(struct.pack(f"<{period}I",*row)).hexdigest()
        print(f"A{m:02} p={period} mass={total} max={maximal} pairs={sum(split)} "
              f"first_le32_sha256={digest} by_i={','.join(map(str,split))}")
    print("PASS dictionary_sha256=" + hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
