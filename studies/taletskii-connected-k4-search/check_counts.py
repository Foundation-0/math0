"""Recount each reported extremizer from all subsets, without nauty."""

from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def graph6(code):
    n = ord(code[0]) - 63
    require(1 <= n <= 16 and all(63 <= ord(ch) <= 126 for ch in code), code)
    stream = "".join(f"{ord(ch)-63:06b}" for ch in code[1:])
    pairs = [(u, v) for v in range(n) for u in range(v)]
    require(0 <= len(stream)-len(pairs) < 6 and "1" not in stream[len(pairs):], code)
    adj = [0] * n
    for (u, v), value in zip(pairs, stream):
        if value == "1":
            adj[u] += 1 << v
            adj[v] += 1 << u
    return adj


def connected(adj, skip=None):
    seen = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for v in range(len(adj)):
            if v not in seen and adj[u] >> v & 1 and {u, v} != skip:
                seen.add(v)
                todo.append(v)
    return len(seen) == len(adj)


def counts(adj, s):
    # Enumerate the dominating set itself. In z the power sums attachments
    # to vertices outside the independent set.
    n = len(adj)
    d = z = 0
    for mask in range(1 << n):
        if all(mask >> v & 1 or (adj[v] & mask).bit_count() + s[v] >= 4 for v in range(n)):
            d += 1
        if all(not (mask >> v & 1 and adj[v] & mask) for v in range(n)):
            z += 1 << sum(s[v] for v in range(n) if not mask >> v & 1)
    return d, z


def census():
    rows = Path(__file__).with_name("census.tsv").read_text(encoding="ascii").splitlines()
    require(len(rows) == 16, "incomplete census")
    checked = {}
    eligible = ties = 0
    for index, line in enumerate(rows):
        data = line.split("\t")
        n, total, admitted, wins, reg, other, cores, bad, excess = map(int, data[:9])
        require(len(data) == 12 and 0 <= reg <= admitted <= total and cores <= total, line)
        require(wins == other == bad == excess == 0, line)
        if index < 11:
            require(n == index + 1, "wrong order")
            eligible += admitted
            ties += reg
        for j, entry in enumerate(data[9:]):
            present = (admitted - reg, total - reg - int(n == 6), cores)[j]
            require((entry != "-") == (present > 0), line)
            if entry == "-":
                continue
            code, *fields = entry.split(",")
            m, d, i, times = map(int, fields)
            adj = graph6(code)
            degrees = [b.bit_count() for b in adj]
            require(len(adj) == n and connected(adj) and sum(degrees) == 2*m, code)
            require(1 <= times <= present and set(degrees) != {4}, entry)
            if code not in checked:
                checked[code] = counts(adj, [0]*n)
            require(checked[code] == (d, i), entry)
            if j == 0:
                require(m <= 2*n and d < i, entry)
            else:
                require(d*d << (2*n) <= i*i << m, entry)
            if j == 2:
                require(4 <= min(degrees) and max(degrees) <= 6, code)
                require(all(connected(adj, {u, v}) for u in range(n) for v in range(u)
                            if adj[v] >> u & 1), "bridge")
    require((eligible, ties) == (91627205, 350), "through-11 totals")
    print(f"direct representatives={len(checked)} eligible={eligible} ties={ties}")


def components():
    rows = Path(__file__).with_name("attachments.txt").read_text(encoding="ascii").splitlines()
    require(len(rows) == 10, "incomplete component results")
    parts = Path(__file__).with_name("ten-partials.txt").read_text(encoding="ascii").splitlines()
    require(len(parts) == 4, "missing order-ten part")
    split = [line.split() for line in parts]
    sums = [str(sum(int(row[j]) for row in split)) for j in range(1, 5)]
    top = max(split, key=lambda row: Fraction(row[5]))
    require(["10"] + sums + top[5:] == rows[-1].split(), "order-ten aggregation")
    graphs = tested = 0
    for j, line in enumerate(rows + parts, start=1):
        h = min(j, 10)
        order, total, full, scanned, hits, score, code, digits, *fields = line.split()
        m, b, d, z = map(int, fields)
        require(int(order) == h and int(full) >= int(scanned) > 0 and hits == "0", line)
        adj = graph6(code)
        s = tuple(map(int, digits))
        require(len(adj) == h == len(s) and connected(adj), line)
        require(sum(a.bit_count() for a in adj) == 2*m and sum(s) == b > 0, line)
        require(all(s[v]+adj[v].bit_count() >= 4 for v in range(h)), line)
        require(counts(adj, s) == (d, z), line)
        require(Fraction(d*d << (2*h+b), z*z << m) == Fraction(score) < 1, line)
        if j <= 10:
            graphs += int(total)
            tested += int(scanned)
    print(f"component representatives={len(rows)} graphs={graphs} vectors={tested}")


def incident_vectors(adj):
    h = len(adj)
    m = sum(a.bit_count() for a in adj) // 2
    for p in range(1, 4):
        if h+p not in {12, 13}:
            continue
        for e in range(p*(p-1)//2 + 1):
            b = 2*(h+p)-m-e
            if b <= 0 or b + e < p or b + 2*e > 3*p:
                continue
            for where in combinations_with_replacement(range(h), b):
                s = tuple(where.count(i) for i in range(h))
                if max(s) <= p and all(adj[i].bit_count() + s[i] >= 4 for i in range(h)):
                    yield s


def boundary():
    rows = Path(__file__).with_name("boundary.txt").read_text(encoding="ascii").splitlines()
    require(len(rows) == 3, "incomplete boundary")
    for h, line in enumerate(rows, start=10):
        order, total, usable, tested, hits, code, digits, *fields = line.split()
        require(int(order) == h and int(total) >= int(usable) > 0 and hits == "0", line)
        m, b, d, z = map(int, fields)
        adj = graph6(code)
        s = tuple(map(int, digits))
        require(len(adj) == h == len(s) and connected(adj), line)
        require(sum(a.bit_count() for a in adj) == 2*m and sum(s) == b, line)
        require(s in set(incident_vectors(adj)), line)
        require(counts(adj, s) == (d, z), line)
        score = Fraction(d*d << (2*h+b), z*z << m)
        require(score < 1, line)
        print(f"h={h} tested={tested} representative Q={score}")


if __name__ == "__main__":
    # Controls reproduce the dense exception and a disconnected violation.
    clique = [63 ^ (1 << v) for v in range(6)]
    require(counts(clique, [0]*6) == (22, 7), "K6")
    require(counts(clique + [128, 64], [0]*8) == (22, 21), "K6 plus K2")
    census()
    components()
    boundary()
