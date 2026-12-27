"""Round 2 independent Laver check. Fresh table recursion (ascending backward),
then the load-bearing combinatorial lemmas of the addition/multiplication
definability: maximal-mask = word-criterion = popcount-rank, the cover(i,j)
partition construction, and the maximal-interval lowbit characterization.
The word criterion is cross-checked against the submask-definition semantics.
Standard library only, exact integers, no asserts.
"""
import json


def need(c, *t):
    if not c:
        raise ArithmeticError(t)


def table(n):
    # Ascending backward recursion, independent of the descending build.
    t = [list(range(n))]
    for p in range(1, n):
        row = [0] * n
        for j in reversed(range(1, n)):
            row[j] = t[row[(j + 1) % n]][p - 1]
        t.append(row)
    return t


def word(w):
    # Independent re-implementation: read monochromatic dyadic blocks from LSB.
    if w == 0:
        return True
    rem = w.bit_count() - 1
    while rem:
        size = 1 << (rem.bit_length() - 1)
        gap = (w & -w).bit_length() - 1
        if gap % size or ((w >> gap) + 1) % (1 << size):
            return False
        w >>= gap + size
        rem -= size
    return w.bit_count() == 1


def cover(i, j):
    blocks = [(1, 1)] * bool(i) + [(1, 0)] * bool(j)
    blocks += sorted((1 << s, b) for k, b in [(i, 1), (j, 0)] if k
                     for s in range(k.bit_length()) if (k - 1) >> s & 1)
    w = 0
    for length, b in blocks:
        w = (w << length) + b * ((1 << length) - 1)
    return w


def run(m):
    n = 1 << m
    T = table(n)
    C = [[(row[q - 1] + 1) % n for q in range(n)] for row in T]
    # left distributivity and composition action
    for p in range(n):
        for q in range(n):
            need([T[p][x] for x in T[q]] == T[C[p][q]], "LD", m, p, q)
            need([T[p][x] for x in T[q]] == [T[T[p][q]][x] for x in T[p]],
                 "comp", m, p, q)
    cuts = [1 << i for i in range(m)]
    cuts_full = cuts + [0]
    # probe identity T[2^i][s] = s mod 2^i, mask = s
    for i in range(m):
        need(all(T[cuts[i]][s] == s % (1 << i) for s in range(n)), "probe", m, i)
    full = n - 1
    ranks = {}
    maximal_count = 0
    for p in range(n):
        row = T[p]
        w = row[full]
        image = set(row)
        maximal_def = all(t in image for t in range(n) if not t & ~w)
        rank = next(i for i in range(m + 1) if C[p][cuts_full[i]] == p)
        per = len(image)
        need(per == 1 << rank, "period_rank", m, p)
        need(maximal_def == word(w) == (rank == w.bit_count()),
             "maximal_equiv", m, p, w)
        if maximal_def:
            ranks[w] = rank
            maximal_count += 1
    # cover construction gives disjoint maximal masks partitioning [i+j]
    part = 0
    for i in range(m + 1):
        for j in range(m + 1):
            k = i + j
            if k > m:
                continue
            a = cover(i, j)
            b = ((1 << k) - 1) ^ a
            need(a.bit_count() == i and b.bit_count() == j, "cover_pop", i, j)
            need(a & b == 0 and a | b == (1 << k) - 1, "cover_partition", i, j)
            need(ranks.get(a) == i and ranks.get(b) == j, "cover_rank", i, j)
            part += 1
    # maximal-interval characterization
    iv = 0
    for c in range(m):
        for d in range(c + 1, m + 1):
            w = (1 << d) - (1 << c)
            pred = (c == 0) or (d - c <= 2 * (c & -c))
            need(word(w) == pred, "interval", m, c, d)
            iv += 1
    return {"width": m, "LD": n ** 3, "maximal": maximal_count,
            "cover_partitions": part, "interval_cases": iv}


if __name__ == "__main__":
    out = [run(m) for m in range(1, 7)]
    # cross-check word against cover for larger ranks (pure integer, no table)
    big = 0
    for i in range(0, 15):
        for j in range(0, 15):
            a = cover(i, j)
            k = i + j
            b = ((1 << k) - 1) ^ a
            need(word(a) and word(b), "cover_word_big", i, j)
            need(a.bit_count() == i and b.bit_count() == j, "cover_pop_big", i, j)
            big += 1
    print(json.dumps({"tables": out, "cover_big": big}, sort_keys=True), flush=True)
    print("ROUND2_LAVER_OK", flush=True)
