"""CPU-only additional checks independent of engine code, using Python int.
Compressed operation oracle and a second, singletons-based interpretation.
"""
import csv
import hashlib
from pathlib import Path
from random import Random
from struct import iter_unpack

CERT = Path(__file__).resolve().parent / "cert"


def check(condition, *why):
    if not condition:
        raise ValueError(why)


def read_csv(name):
    with (CERT / name).open(encoding="ascii") as f:
        return list(csv.DictReader(f))


def packed_check():
    # Validate the complete descriptor certificate by the descending
    # recursion on each high segment, independent of the C lifting shortcut.
    raw = (CERT / "prefix.u32").read_bytes()
    desc = [d for (d,) in iter_unpack("<I", raw)]
    check(len(desc) == 2**20 and desc[0] == 0, "descriptor length or seed")
    periods = [1 << (d % 32) for d in desc]
    high = [d // 32 + 1 for d in desc]

    def value(z, b):
        v = 0
        while z:
            h = 1 << (z.bit_length() - 1)
            if 0 < b % periods[z] <= high[z]:
                v += h
            z -= h
        return v

    for z in range(1, len(desc)):
        h = 1 << (z.bit_length()-1)
        d = periods[z-h]
        check(1 <= high[z] <= d and periods[z] == (2*d if high[z] == d else d),
              "descriptor shape", z)
        v = z
        for b in range(1, high[z]+1):
            check(v >= h, "early drop", z, b)
            v = value(v-1, -z)
        check(v < h, "late drop", z)
    print("descriptor_recurrence=1048576 sha256=" + hashlib.sha256(raw).hexdigest())
    return periods


def build(n):
    # Ordinary coordinates. Store entries 1..period inclusive.
    table = [None] * n
    table[0] = tuple(range(1, n)) + (0,)
    for a in range(n-1, 0, -1):
        v = (a+1) % n
        row = []
        while v:
            row.append(v)
            v = table[v][a % len(table[v])]
            check(v == 0 or v > row[-1], "growth", a, v)
        row.append(0)
        table[a] = tuple(row)
    return table


def typed_multiply(num, order, next_cut, sets, plus, zero, one):
    # Apply the least-positive-solution formula. For equal factors x=y>=2
    # the strict lower bound z>x skips the first positive candidate.
    def reach(a, b):
        edges = [(s,t) for s,u,t in plus if u == b]
        # Intersect *all* closed supersets in the full set sort.
        result = set(num)
        for s in sets:
            if a in s and all(c not in s or d in s for c,d in edges):
                result.intersection_update(s)
        return result

    multiples = {y: reach(zero,y) for y in num}
    pred = {v:u for u,v in next_cut.items()}
    result = set()
    for x in num:
        for y in num:
            if x == zero or y == zero:
                vals = {zero}
            elif x == one or y == one:
                vals = {y if x == one else x}
            elif (x,y) in order or x == y:
                candidates = {z for w,b,z in plus if b == x and z in multiples[y]
                              and w in multiples[pred[y]] and (x,z) in order}
                vals = {z for z in candidates if not any((v,z) in order for v in candidates)}
            else:
                continue
            for z in vals:
                result.add((x,y,z))
                result.add((y,x,z))
    return result


def decode(domain, star):
    """Everything in this function works on opaque tokens, including set keys."""
    (top,) = (x for x in domain if star(x,x) == x)
    cuts = {x for x in domain if star(x,x) == top}
    nums = cuts - {top}
    lt = {(x,y) for x in cuts for y in cuts if x != y and star(x,y) == top}
    nxt = {}
    for x in nums:
        (nxt[x],) = (y for y in cuts if (x,y) in lt and
                     not any((x,t) in lt and (t,y) in lt for t in cuts))
    (zero,) = (x for x in nums if not any((y,x) in lt for y in nums))
    one = nxt[zero] if nxt[zero] in nums else None
    supports = {s:frozenset(i for i in nums if star(nxt[i],s) != star(i,s)) for s in domain}
    inverse = {b:s for s,b in supports.items()}
    check(all(inverse[b] == s for s,b in supports.items()), "extensionality")
    generator = inverse[frozenset(nums)]
    plus = set()
    records = {}
    for k in cuts:
        below = frozenset(i for i in nums if (i,k) in lt)
        # Representatives fixed by projection suffice. For each row at
        # this width, detect its period with the least annihilated cut.
        full = {}
        for p in domain:
            if star(k,p) != p:
                continue
            w = star(k,star(p,generator))
            probe = {i:star(k,star(p,i)) for i in cuts}
            (e,) = (i for i in cuts if probe[i] == top and
                    not any((j,i) in lt and probe[j] == top for j in nums))
            if supports[w] == frozenset(v for v in probe.values() if v != top):
                full[supports[w]] = e
        records[k] = full
        for mask,e in full.items():
            if below-mask in full:
                plus.add((e,full[below-mask],k))
    add = {(x,y,z) for x,y,z in plus if top not in (x,y,z)}
    mul = typed_multiply(nums,lt,nxt,supports.values(),add,zero,one)
    return top, zero, one, lt, supports, records, plus, mul


def audit(m, periods, expected, spectrum, first):
    n = 1 << m
    table = build(n)
    check(list(table[1]) == first, "first row", m)
    raw = (CERT / f"rows{m:02}.bin").read_bytes()
    check(len(raw) == n*4, "row records")
    for a,r in enumerate(table):
        z = n-1-a
        e,crit,mx,idempotent = raw[4*z:4*z+4]
        check(len(r) == periods[z] == 1 << e, "row period", m,a)
        check(crit == ((a & -a).bit_length()-1 if a else m), "critical point", m,a)
        check(mx == (z.bit_count() == e) and idempotent == (a % len(r) == 0), "flags", m,a)
    if m <= 12:
        dense = memoryview((CERT / f"A{m:02}.bin").read_bytes()).cast("H")
        check(len(dense) == n*n, "dense size")
        for a,row in enumerate(table):
            check(tuple(dense[a*n:(a+1)*n]) == (row[-1:]+row[:-1])*(n//len(row)), "dense", m,a)
        del dense
    ids = [object() for _ in table]
    shuffled = ids.copy()
    Random(37*m).shuffle(shuffled)
    ordinary = {x:a for a,x in enumerate(ids)}

    def star(x,y):
        r = table[ordinary[x]]
        return ids[r[(ordinary[y]-1) % len(r)]]

    top,zero,one,lt,support,records,plus,mul = decode(shuffled,star)
    cut = [ids[-(1 << i)] for i in range(m+1)]
    index = {x:i for i,x in enumerate(cut)}
    check(top == cut[m] and zero == cut[0] and one == (cut[1] if m>1 else None), "constants")
    check(lt == {(cut[i],cut[j]) for i in range(m+1) for j in range(i+1,m+1)}, "order")
    for a,s in enumerate(ids):
        check(sum(1 << index[i] for i in support[s]) == (-a)%n, "digit", a)
    check(plus == {(cut[x],cut[y],cut[x+y]) for x in range(m+1) for y in range(m+1-x)}, "add")
    check(mul == {(cut[x],cut[y],cut[x*y]) for x in range(m) for y in range(m) if x*y<m}, "mul")
    for k,full in records.items():
        q = index[k]
        exact = {z:periods[z] for z in range(1<<q) if periods[z] == 1 << z.bit_count()}
        check({sum(1 << index[i] for i in w):1 << index[e] for w,e in full.items()} == exact,
              "maximality", m,q)
        if q:
            counts = [0]*(q+1)
            for w,d in exact.items():
                if (1<<q)-1-w in exact:
                    counts[d.bit_length()-1] += 1
            check(counts == expected[q], "partitions", m,q)
    # Direct image iteration of R on actual pairs through m=9.
    if m <= 9:
        image = set(range(n*n))
        ranks = [len(image)]
        while True:
            image = {table[a][(b-1)%len(table[a])]*n+a for a,b in map(lambda u:divmod(u,n), image)}
            ranks.append(len(image))
            if ranks[-1] == ranks[-2]:
                break
        blocks = [ranks[i-1]+ranks[i+1]-2*ranks[i] for i in range(1,len(ranks)-1)]
        check(ranks[-1] == 2*n-1 and ranks[1] == int(spectrum["rank"]) and
              blocks == list(map(int,spectrum["nilpotent_blocks_by_size"].split())), "spectrum",m)
    print(f"A{m:02} codes={m} cut_sums={len(plus)} products={len(mul)} membership={m*n} PASS", flush=True)


def main():
    periods = packed_check()
    expected = {}
    for item in read_csv("parts.csv"):
        q = int(item["m"])
        expected.setdefault(q, []).append(int(item["count"]))
    with (CERT/"first.csv").open(encoding="ascii") as f:
        values = list(csv.reader(f))[1:]
    stats = read_csv("stats.csv")
    check(len(stats) == len(values) == 28, "coverage")
    for m,(item,line) in enumerate(zip(stats,values),1):
        n = 1 << m
        width,d,*row = map(int,line)
        hist = list(map(int,item["histogram_by_exponent"].split()))
        check(int(item["m"]) == width == m and int(item["N"]) == n and len(hist) == m+1 and
              sum(hist) == n and sum(x << e for e,x in enumerate(hist)) == int(item["period_cells"]),
              "statistics",m)
        check(d == len(row) == int(item["period_1"]) and row[0] == 2%n and row[-1] == 0
              and all(0 < x < y < n for x,y in zip(row[:-2],row[1:-1])), "cycle",m)
        if m > 1:
            check([v%(n//2) for v in row] == prev*(d//len(prev)), "first row reduction",m)
        prev = row
    yb = read_csv("yb.csv")
    for m in range(1,17):
        audit(m,periods,expected,yb[m-1],list(map(int,values[m-1][2:])))
    print("PASS dense=1..12 packed=1..20 decoder=1..16 Jordan_direct=1..9 first_projection=2..28")


if __name__ == "__main__":
    main()
