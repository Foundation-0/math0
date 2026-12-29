#!/usr/bin/env python3
"""Independent exact CPU verifier. No local imports, shared code or external packages.

Read cert/A01.bin ... cert/A10.bin by default. The file ABI is a dense little
endian uint16 array indexed by ordinary residues [0,N) in both dimensions,
row first. Only the audit code knows labels. interpret() and multiply() use
the star operation, equality and quantification over opaque shuffled tokens.
All checks are active under python -O.
"""
import argparse
import hashlib
import random
import struct
from collections import defaultdict
from pathlib import Path
from typing import NamedTuple


def require(ok, *diagnostic):
    if not ok:
        raise ValueError(diagnostic)


def unique(xs):
    (value,) = xs
    return value


def rebuild(n):
    """Fill a full square in negated coordinates. Never stop at a period."""
    negate = [(-x) % n for x in range(n)]
    rows = [list(range(n))]
    for p in range(1, n):
        # p * (-1) = p-1 and p * (q-1) = (p*q) * (p-1).
        t = p - 1
        row = [None] * n
        for q in reversed(range(n)):
            row[q] = t
            t = rows[t][p - 1]
        require(t == p - 1, "recursion wrap", n, p)
        rows.append(row)
    return [[negate[rows[p][q]] for q in negate] for p in negate]


def compare(table, path):
    n = len(table)
    require(path.stat().st_size == 2*n*n, "file size", path)
    pack = struct.Struct(f"<{n}H").pack
    calculated = b"".join(pack(*row) for row in table)
    stored = path.read_bytes()
    digest = hashlib.sha256(calculated).hexdigest()
    if stored != calculated:
        bad = next(i for i, (x, y) in enumerate(zip(calculated, stored)) if x != y)
        raise ValueError(("table mismatch", path, "row, column", divmod(bad//2, n)))
    require(hashlib.sha256(stored).hexdigest() == digest, "SHA-256 mismatch", path)
    return digest


def laws(t, previous):
    """Certify all pairs of compositions as functions, then all triples of LD."""
    n = len(t)
    h = n // 2
    require(t[0] == list(range(n)), "left identity", n)
    period = []
    for a, row in enumerate(t):
        require(row[0] == 0 and row[1] == (a+1) % n, "column", n, a)
        d = row.index(0, 1) if a else n
        require(d & (d-1) == 0 and len(set(row[:d])) == d and
                row == row[:d] * (n//d), "exact period", n, a)
        period.append(d)
        require([v % h for v in row] == previous[a % h] * 2, "reduction", n, a)
    # The candidate follows by evaluation at the ordinary generator 1.
    comp = [[(row[(b+1) % n]-1) % n for b in range(n)] for row in t]
    for a, row in enumerate(t):
        for b, inner in enumerate(t):
            c = comp[a][b]
            out = t[c]
            require(period[b] % period[c] == 0, "kernel refinement", n, a, b)
            # Both functions repeat with period[b], checked above.
            for x in range(period[b]):
                if out[x] != row[inner[x]]:
                    raise ValueError(("composition", n, a, b, x))
            require(c == comp[row[b]][a], "left distributivity", n, a, b)
    require({a for a in range(n) if comp[a][a] == a} ==
            {0} | {n - (1 << i) for i in range(n.bit_length()-1)}, "idempotents", n)
    return period[1]


def prescribed(t, a, b):
    """Forced value from entries *outside* the tested site (a,b)."""
    n = len(t)
    if a == 0:
        return b
    if b == 1:
        return (a+1) % n
    prev = t[a][(b-1) % n]
    require(prev != a, "recursion independence", n, a, b)
    return t[prev][(a+1) % n]


def cell_mutations(t):
    # Any change at this site leaves the RHS of prescribed() untouched.
    # Actually inject every wrong value through 16, then one per cell.
    n = len(t)
    trials = 0
    for a, row in enumerate(t):
        for b, old in enumerate(row):
            require(old == prescribed(t, a, b), "local law", n, a, b)
            for new in (range(n) if n <= 16 else (old ^ 1,)):
                if new != old:
                    row[b] = new
                    require(row[b] != prescribed(t, a, b), "missed mutation", n, a, b, new)
                    trials += 1
            row[b] = old
    return trials


# Beginning of the parameter-free interpretation. No coordinate information,
# widths, ordering on tokens, arithmetic, bit operations or C results enter it.
class Mask(NamedTuple):
    image: frozenset
    maximal: bool
    exponent: object
    complement: object


def kernel(domain, row):
    """An exact equality type for a unary function on the entire domain."""
    fibers = defaultdict(set)
    for x in domain:
        fibers[row[x]].add(x)
    return frozenset(map(frozenset, fibers.values()))


def multiply(nums, zero, one, lt, succ, supports, add):
    # z is divisible by x iff all sets closed under adding x that contain
    # zero also contain z. Use every set token, including the full set.
    divides = {}
    for x in nums:
        edges = {(s, t) for s, a, t in add if a == x}
        closed = [s for s in supports.values() if zero in s and
                  all(a not in s or b in s for a, b in edges)]
        divides[x] = frozenset.intersection(*closed)
    pred = {y: x for x, y in succ.items()}
    # For 0 < x < y, take the least positive z divisible by y
    # with w+x=z for some w divisible by the predecessor of y.
    least = set()
    for x, y in lt:
        if x == zero or y not in nums:
            continue
        eligible = {z for w, a, z in add if a == x and z != zero and
                    z in divides[y] and w in divides[pred[y]]}
        least.update((x, y, z) for z in eligible if
                     not any((t, z) in lt for t in eligible))
    return {(x, y, z) for x in nums for y in nums for z in nums if
            ((x == zero or y == zero) and z == zero) or
            (x == one and y == z) or (y == one and x == z) or
            (x, y, z) in least or (y, x, z) in least or
            (x == y and x != zero and x != one and
             any((pred[x], x, w) in least and (w, x, z) in add for w in nums))}


def interpret(op):
    """Only equality of objects and the lookup op[x][y] interpret the language."""
    domain = tuple(op)
    top = unique(x for x in domain if op[x][x] == x)
    cuts = {x for x in domain if op[x][x] == top}
    require(cuts == {x for x in domain if all(op[x][y] == y for y in op[x].values())},
            "quantifier-free cuts vs idempotent translations")
    nums = cuts - {top}
    lt = {(x, y) for x in cuts for y in cuts if x != y and op[x][y] == top}
    succ = {x: unique(y for y in cuts if (x, y) in lt and
                      not any((x, z) in lt and (z, y) in lt for z in cuts))
            for x in nums}
    zero = unique(x for x in nums if not any((y, x) in lt for y in nums))
    one = succ[zero] if succ[zero] in nums else None
    supports = {s: frozenset(x for x in nums if op[succ[x]][s] != op[x][s]) for s in domain}
    inverse = {v: s for s, v in supports.items()}
    require(all(inverse[supports[s]] == s for s in domain), "extensionality")
    full = inverse[frozenset(nums)]
    # Every cut is fixed by its position in this chain. Extensionality
    # then gives an explicit rigidity witness for each element.
    by_kernel = {kernel(domain, op[i]): i for i in cuts}
    require(set(by_kernel.values()) == cuts, "distinct cut kernels")
    records = {}
    plus = set()
    for k in cuts:
        project = op[k]
        below = frozenset(x for x in nums if (x, k) in lt)
        reps = frozenset(project.values())
        require(all(supports[project[s]] == supports[s] & below for s in domain),
                "truncation by cut")
        # L_k is an idempotent endomorphism. The row u |-> k*(p*u)
        # depends only on k*p. One representative covers its entire class.
        masks = {}
        for p in reps:
            row = {u: project[op[p][u]] for u in domain}
            w = row[full]
            require(w not in masks, "nonunique row for a mask")
            exponent = by_kernel[kernel(domain, row)]
            image = frozenset(row.values())
            require(all(supports[v] <= supports[w] for v in image), "not submask")
            maximal = all(v in image for v in reps if supports[v] <= supports[w])
            masks[w] = Mask(image, maximal, exponent, inverse[below - supports[w]])
        require(masks.keys() == reps, "missing mask")
        records[k] = masks
        for data in masks.values():
            other = masks[data.complement]
            if data.maximal and other.maximal:
                plus.add((data.exponent, other.exponent, k))
    add = {(x, y, z) for x, y, z in plus if x in nums and y in nums and z in nums}
    mul = multiply(nums, zero, one, lt, succ, supports, add)
    return top, zero, one, lt, supports, records, plus, add, mul
# End of the parameter-free interpretation.


def aligned(word):
    """Independent high-to-low binary partition test (Biane, Cor. 9.3)."""
    if word == 0:
        return True
    bits = bin(word)[2:]
    extra = word.bit_count() - 1
    sizes = [1] + [1 << i for i in range(extra.bit_length()) if extra & (1 << i)]
    for size in sizes:
        if not bits.startswith("1"*size):
            return False
        bits = bits[size:]
        tail = bits.lstrip("0")
        if (len(bits) - len(tail)) % size:
            return False
        bits = tail
    return not bits


def check_masks(m, table, tokens, cuts, supports, records):
    n = len(table)
    label = {x: (-a) % n for a, x in enumerate(tokens)}
    rank = {x: i for i, x in enumerate(cuts)}
    mutations = pairs = 0
    for k in range(m+1):
        width = 1 << k
        last = width-1
        masks = records[cuts[k]]
        require(len(masks) == width, "prefix size", m, k)
        observed = [0]* (k+1)
        expected = [0]* (k+1)
        grammar = list(map(aligned, range(width)))
        for w in range(width):
            token = tokens[-w]
            data = masks[token]
            p = (w+1) % width
            actual = {label[t] for t in data.image}
            reference = {(-a) % width for a in table[-p][:width]}
            require(actual == reference, "image", m, k, w)
            require(label[data.complement] == last-w, "complement", m, k, w)
            require(1 << rank[data.exponent] == len(reference), "period", m, k, w)
            require(all((v | w) == w for v in reference), "row support", m, k, w)
            complete = len(reference) == 1 << w.bit_count()
            require(data.maximal == complete == grammar[w], "maximality", m, k, w)
            # Flip Max at each site, then delete or insert each possible
            # submask in the claimed image. The independent grammar and
            # exact image/period tests must reject these alternatives.
            broken = data._replace(maximal=not data.maximal)
            require(broken.maximal != grammar[w], "missed Max mutation", m, k, w)
            mutations += 1
            v = w
            while True:
                actual.symmetric_difference_update((v,))
                require(len(actual) != 1 << rank[data.exponent], "missed image mutation", m, k, w, v)
                actual.symmetric_difference_update((v,))
                mutations += 1
                if not v:
                    break
                v = (v-1) & w
            if data.maximal and masks[data.complement].maximal:
                observed[rank[data.exponent]] += 1
            if grammar[w] and grammar[last-w]:
                expected[w.bit_count()] += 1
        require(observed == expected and all(expected), "partition lemma", m, k)
        # Explicitly test every pair at this ambient width. Smaller widths
        # have their own pass in the outer loop.
        if k == m:
            for w, left in enumerate(tokens[-i] for i in range(width)):
                a = masks[left]
                for v, right in enumerate(tokens[-i] for i in range(width)):
                    found = a.complement == right and a.maximal and masks[right].maximal
                    want = (w ^ v) == last and grammar[w] and grammar[v]
                    if found != want:
                        raise ValueError(("pair", m, w, v))
                    pairs += 1
    for a, token in enumerate(tokens):
        word = (-a) % n
        got = sum(1 << rank[x] for x in supports[token])
        require(got == word, "membership", m, a)
        for j in range(m):
            flipped = supports[token] ^ {cuts[j]}
            require(sum(1 << rank[x] for x in flipped) != word, "missed digit mutation", m, a, j)
            mutations += 1
    return observed, pairs, mutations


def audit(m, table):
    n = len(table)
    tokens = [object() for _ in range(n)]
    order = list(range(n))
    random.Random(1967 + m).shuffle(order)
    op = {tokens[a]: {tokens[b]: tokens[table[a][b]] for b in order} for a in order}
    top, zero, one, lt, supports, records, plus, add, mul = interpret(op)
    cuts = [tokens[-(1 << i)] for i in range(m+1)]
    require(set(cuts) == records.keys() and top == cuts[m], "number sort", m)
    require(zero == cuts[0] and one == (cuts[1] if m > 1 else None), "constants", m)
    require(lt == {(x, y) for i, x in enumerate(cuts) for y in cuts[i+1:]}, "order", m)
    require(plus == {(cuts[x], cuts[y], cuts[x+y]) for x in range(m+1)
                     for y in range(m+1-x)}, "cut addition", m)
    require(add == {(cuts[x], cuts[y], cuts[x+y]) for x in range(m)
                    for y in range(m-x)}, "addition", m)
    require(mul == {(cuts[x], cuts[y], cuts[x*y]) for x in range(m)
                    for y in range(m) if x*y < m}, "multiplication", m)
    return check_masks(m, table, tokens, cuts, supports, records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert-dir", type=Path, default=Path(__file__).resolve().parent/"cert")
    parser.add_argument("--max-m", type=int, default=10, choices=range(1, 11))
    args = parser.parse_args()
    previous = [[0]]
    pairs = cells = masks = triples = 0
    for m in range(1, args.max_m+1):
        n = 1 << m
        table = rebuild(n)
        digest = compare(table, args.cert_dir/f"A{m:02}.bin")
        p = laws(table, previous)
        cells += cell_mutations(table)
        counts, tested, rejected = audit(m, table)
        pairs += tested
        masks += rejected
        triples += n**3
        print(f"A{m:02} p={p} max_pair_counts={','.join(map(str, counts))} sha256={digest}")
        previous = table
    print(f"PASS m=1..{args.max_m} composition_pairs={pairs} partition_pairs={pairs} "
          f"LD_triples_by_composition={triples} cell_mutations={cells} mask_mutations={masks}")


if __name__ == "__main__":
    main()
