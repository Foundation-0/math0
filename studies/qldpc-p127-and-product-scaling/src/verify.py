"""Independent GF(2) verifier. No imports from the construction or search."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def packed(row):
    return sum(1 << q for q in row)


def eliminate(rows):
    pivots = {}
    for value in rows:
        while value:
            q = value.bit_length() - 1
            if q not in pivots:
                pivots[q] = value
                break
            value ^= pivots[q]
    return pivots


def transpose(rows, n):
    result = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        for j in row:
            result[j].append(i)
    return result


def valid(row, n):
    return (type(row) is list and row == sorted(set(row)) and
            all(type(q) is int and 0 <= q < n for q in row))


def audit(data):
    n, k, w = (data[key] for key in ("n", "k", "w"))
    check(all(type(v) is int for v in (n, k, w)) and 0 < k < n and w in (6, 8), "parameters")
    x, z = data["H_X"], data["H_Z"]
    logical = data["logical_witnesses"]
    for h in (x, z):
        check(len(h) and all(len(r) == w and valid(r, n) for r in h), "checks")
    inc = transpose(z, n)
    for row in x:
        odd = set()
        for q in row:
            odd.symmetric_difference_update(inc[q])
        check(not odd, "commutation")
    del inc
    for name, other in (("X", z), ("Z", x)):
        v = logical[name]
        check(valid(v, n) and len(v) == data["upper_" + name], "witness weight")
        support = set(v)
        check(all(not (len(support.intersection(r)) % 2) for r in other), "syndrome")
    if "multiplier" in data:
        check(len(set(logical["X"]).intersection(logical["Z"])) % 2 == 1, "logical pairing")
    else:
        for name, h in (("X", x), ("Z", z)):
            piv = eliminate(map(packed, h))
            check(len(piv) == data["rank_" + name], "binary rank")
            v = packed(logical[name])
            check(len(eliminate([*piv.values(), v])) == len(piv)+1, "stabilizer")
    check(n-data["rank_X"]-data["rank_Z"] == k, "dimension")


def check_square(rows, m, turn):
    # Normalize the two column squares for this sector. Extract the left
    # factor and the right factor from disjoint slices of the actual input.
    area = m*m
    check(len(rows) == area, "square size")
    f = [[q % m if turn else q // m for q in rows[i*m] if q < area] for i in range(m)]
    t = [[(q-area) // m if turn else q % m for q in rows[j] if q >= area] for j in range(m)]
    check(t == transpose(f, m), "adjoint")
    left = [[a if turn else a*m for a in r] for r in f]
    right = [[area+(b*m if turn else b) for b in r] for r in t]
    for i in range(m):
        off = i if turn else i*m
        for j in range(m):
            shift = j*m if turn else j
            check(rows[i*m+j] == [a+shift for a in left[i]] + [b+off for b in right[j]],
                  "product entry")
    # Gaussian elimination in the left square is identical in each fibre.
    # Track combinations of original rows that eliminate to zero.
    pivots, dependencies = {}, []
    for i, row in enumerate(f):
        u, v = packed(row), 1 << i
        while u:
            b = (u & -u).bit_length()-1
            if b not in pivots:
                pivots[b] = (u, v)
                break
            r, s = pivots[b]
            u ^= r
            v ^= s
        if not u:
            dependencies.append(v)
    # Remaining rows are b tensor t[j]. Row-reduce b to systematic form,
    # then eliminate each disjoint copy of t on its pivot coordinates.
    basis = eliminate(dependencies)
    for j in sorted(basis):
        for i in basis:
            if i > j and (basis[i] >> j) & 1:
                basis[i] ^= basis[j]
    check(len(basis) == m-len(pivots), "dependency rank")
    rank = m*len(pivots)
    for _ in basis:
        rank += len(eliminate(map(packed, t)))
    return f, rank


def images(rows, p, even):
    # Solve for all bits except layer zero by descending-column elimination.
    m = len(rows)
    piv = eliminate(map(packed, rows))
    check(set(piv) == set(range(p, m)) | ({p-1} if even else set()), "seed projection")
    if even:
        check(piv[p-1] == (1 << p)-1, "seed parity")
    for i in range(p):
        word = (1 << i) ^ ((1 << (p-1)) if even else 0)
        for j in range(p, m):
            word |= ((word & piv[j]).bit_count() % 2) << j
        check(all((word & packed(row)).bit_count() % 2 == 0 for row in rows), "kernel image")
        yield [(word >> j) % (1 << p) for j in range(0, m, p)]


def product(data, solver):
    n, p, g, w = (data[key] for key in ("n", "period", "multiplier", "w"))
    m = math.isqrt(n//2)
    check(2*m*m == n and 5 <= p <= 43 and m == p*(p//2), "size")
    check(all(p % i for i in range(2, p)), "prime period")
    l = p//2
    check(1 < g < p and pow(g, l, p) in (1, p-1), "multiplier")
    f, rx = check_square(data["H_X"], m, False)
    other, rz = check_square(data["H_Z"], m, True)
    check(f == other and (rx, rz) == (data["rank_X"], data["rank_Z"]), "sector ranks")
    # Test both generators on the actual factor, with the same permutations
    # on checks and bits. Their inverses also act on the transpose.
    for perm in ([j//p*p+(j+1)%p for j in range(m)],
                 [((j//p+1)%l)*p+(j*g)%p for j in range(m)]):
        check(len(set(perm)) == m, "permutation")
        for i, row in enumerate(f):
            check(sorted(perm[a] for a in row) == f[perm[i]], "layer automorphism")
    d = data["d_X"]
    check(data["status"] == "d_exact" and d == data["d_Z"] == data["upper_X"] == data["upper_Z"],
          "exact distances")
    check(data["score"] == str(Fraction(data["k"]*d*d, n)), "score")
    text = [f"{p} {l} {d} {int(w == 6)}"]
    for mat in (f, transpose(f, m)):
        text.extend(" ".join(map(str, r)) for r in images(mat, p, w == 6))
    subprocess.run([solver], input="\n".join(text)+"\n", text=True, check=True)


def rectangle(data, solver):
    p = data["period"]
    check(p == 127 and data["n"] == 10*p and data["w"] == 8, "rectangle")
    h = [81, 81, 63, 63, 125, 125, 67, 67, 87, 87]
    def reflect(q):
        j, x = divmod(q, p)
        return (j ^ 1)*p+(h[j]-x)%p
    check({tuple(sorted(map(reflect, r))) for r in data["H_X"]} ==
          set(map(tuple, data["H_Z"])), "reflection")
    check(data["status"] == "interval" and data["lower_X"] == data["lower_Z"] == 25
          and data["upper_X"] == data["upper_Z"] == 32, "interval")
    def encode(a, b):
        lines = ["1270 127 508 508"]
        lines.extend(" ".join(map(str, row)) for row in data[a] + data[b])
        return ("\n".join(lines)+"\n").encode()
    digest = hashlib.sha256(encode("H_X", "H_Z")).hexdigest()
    check(digest == "d051a406494ac3e6a203f6cbaacc970dd9a5e7a381287ee77e7d26c2bf706ab6", "instance")
    # The original search used ker H_X. Replay directly on ker H_Z.
    problem = encode("H_Z", "H_X")

    def replay(part):
        result = subprocess.run([solver, "24", "0", "10", str(part), "3"],
                                input=problem, stdout=subprocess.PIPE, check=True)
        lines = result.stdout.decode().splitlines()
        check(len(lines) == 10, "incomplete exclusion")
        for root, line in enumerate(lines):
            fields = line.split()
            check(len(fields) == 9 and fields[-1] == "UNSAT" and
                  list(map(int, fields[:6])) == [127, 24, root, part, 3, (root+8)%10]
                  and int(fields[6]) > 0 and int(fields[7]) >= 0, "exclusion failed")
        return result.stdout.decode()

    with ThreadPoolExecutor(max_workers=3) as workers:
        for log in workers.map(replay, range(3)):
            print(log, end="", flush=True)


def main():
    data = json.loads(Path(sys.argv[1]).read_bytes())
    audit(data)
    if "multiplier" in data:
        product(data, sys.argv[2])
    else:
        rectangle(data, sys.argv[2])
    print("verified", *(data[key] for key in ("n", "k", "rank_X", "rank_Z", "w", "status")))


if __name__ == "__main__":
    main()
